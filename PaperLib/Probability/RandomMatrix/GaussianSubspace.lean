module

public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Cover

import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Gaussian Subspace Embeddings via Sphere Nets

Non-asymptotic concentration and almost-sure full column rank of standard real Gaussian matrices
acting on fixed vectors, linear subspaces, matrix column spaces, and row spaces via symmetric
quadratic-form quarter-nets on unit spheres, together with nontrivial dimension-reducing and
codimension-one sharpness witnesses:

1. **Single-vector Gaussian matrix norm concentration**: two-sided exponential tail bounds with
   rate constant `ProbabilityTheory.johnsonConst = 1 / 12` for `‖P *ᵥ x‖₂²` under
   `TauCeti.Probability.stdGaussianMatrix d n`, valid across all ambient and target dimensions.
2. **Symmetric quadratic-form sphere-net perturbation**: polarization and quarter-net (`η = 1 / 4`)
   discretization for symmetric linear operators on finite-dimensional real inner product spaces,
   producing a deterministic net of size at most `9 ^ (Module.finrank ℝ E)` independent of `B`.
3. **Gaussian subspace, matrix-range, row-space embeddings, and almost-sure Gram invertibility**:
   uniform `(1 ± ε)` Euclidean squared-norm preservation on subspaces
   `V ≤ EuclideanSpace ℝ (Fin n)`, column spaces of rectangular matrices `G : Matrix (Fin n) κ ℝ`,
   and transposes `Pᵀ`, together with almost-sure injectivity and Gram positive-definiteness when
   `Fintype.card κ ≤ d`.
4. **Base-case and subspace-dimension sharpness witnesses**: a dimension-reducing one-dimensional
   subspace witness and a codimension-one (`d - 1`) counterexample with probability at most `4 / d`.

## Main declarations

* `ProbabilityTheory.johnsonConst`, `ProbabilityTheory.johnsonConst_def`,
  `ProbabilityTheory.johnsonConst_pos`,
  `ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le`,
  `ProbabilityTheory.measureReal_norm_sq_mulVec_stdGaussianMatrix_mem_Icc_ge`.
* `ProbabilityTheory.abs_inner_symm_le_of_forall_sphere_le`,
  `ProbabilityTheory.abs_inner_self_le_of_isCover_sphere_quarter`,
  `ProbabilityTheory.exists_finset_sphere_quarter_net_quadForm`.
* `ProbabilityTheory.measureReal_subspace_norm_sq_stdGaussianMatrix_bad_le`,
  `ProbabilityTheory.measureReal_subspace_norm_sq_stdGaussianMatrix_ge`,
  `ProbabilityTheory.measureReal_mulVec_mul_stdGaussianMatrix_bad_le`,
  `ProbabilityTheory.measureReal_mulVec_mul_stdGaussianMatrix_ge`,
  `ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_bad_le`,
  `ProbabilityTheory.measureReal_transpose_mulVec_stdGaussianMatrix_ge`.
* `ProbabilityTheory.measurePreserving_splitFirstCol_stdGaussianMatrix`,
  `ProbabilityTheory.measure_submodule_stdGaussian_eq_zero`,
  `ProbabilityTheory.measure_not_injective_mulVec_stdGaussianMatrix_eq_zero`,
  `ProbabilityTheory.measure_not_posDef_transpose_mul_stdGaussianMatrix_eq_zero`.
* `ProbabilityTheory.exists_nontrivial_gaussian_subspace_embedding_witness`,
  `ProbabilityTheory.measureReal_subspace_embedding_sub_one_le`.

## References

* Ryota Nozawa, Pierre-Louis Poirion, Akiko Takeda, *Randomized subspace gradient method for
  constrained optimization*, arXiv:2307.03335 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Single-vector Gaussian matrix norm concentration -/

section SingleVector

/-- Universal exponential rate constant `1 / 12` for two-sided Gaussian Johnson–Lindenstrauss
squared-norm concentration across `ε ∈ (0, 1)`. -/
def johnsonConst : ℝ := 1 / 12

/-- Definitional unfolding of `johnsonConst`. -/
theorem johnsonConst_def : johnsonConst = 1 / 12 := by rfl

/-- `johnsonConst` is strictly positive. -/
@[simp]
theorem johnsonConst_pos : 0 < johnsonConst := by rw [johnsonConst_def]; norm_num

private lemma measurePreserving_toJlGaussianMatrixMeasure (d n : ℕ) :
    MeasurePreserving (fun P : Matrix (Fin d) (Fin n) ℝ ↦ fun i j ↦ P i j)
      (stdGaussianMatrix d n) (jlGaussianMatrixMeasure d n) := by
  rw [jlGaussianMatrixMeasure_def]
  let e : (i : Fin d) × Fin n ≃ Fin d × Fin n := Equiv.sigmaEquivProd (Fin d) (Fin n)
  have h1 := ((measurePreserving_piCongrLeft (fun _ : Fin d × Fin n ↦ gaussianReal 0 1) e).symm
      (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Fin n ↦ ℝ) e)).comp
    (measurePreserving_entry_stdGaussianMatrix d n)
  have h2 := (TauCeti.measurePreserving_piCurry
    (fun (_ : Fin d) (_ : Fin n) ↦ gaussianReal (0 : ℝ) 1)).comp h1
  exact h2.congr (by fun_prop) (ae_of_all _ fun _ ↦ rfl)

private lemma norm_sq_toLp_mulVec_eq {d n : ℕ} (P : Matrix (Fin d) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 = ∑ i : Fin d, (∑ j : Fin n, P i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

/-- **Single-vector Gaussian matrix bad-event tail bound**: for all dimensions `d, n : ℕ`,
`0 < ε < 1`, and `x : EuclideanSpace ℝ (Fin n)`, the probability under `stdGaussianMatrix d n`
that `‖P *ᵥ x‖₂²` falls strictly outside `[(1 - ε) d ‖x‖², (1 + ε) d ‖x‖²]` is at most
`2 * exp (-johnsonConst * ε ^ 2 * d)`. -/
theorem measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le (d : ℕ) {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin n)) :
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 - ε) * (d : ℝ) * ‖x‖ ^ 2 ∨
            (1 + ε) * (d : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2} ≤
      2 * Real.exp (-johnsonConst * ε ^ 2 * (d : ℝ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hempty :
        {P : Matrix (Fin 0) (Fin n) ℝ |
          ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 - ε) * ((0 : ℕ) : ℝ) * ‖x‖ ^ 2 ∨
            (1 + ε) * ((0 : ℕ) : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2} = ∅ := by
      ext P; simp
    rw [hempty, measureReal_empty]; positivity
  · have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd_pos
    have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let badJL : Set (Fin d → Fin n → ℝ) :=
      {G | ‖gaussianProjectionLinearMap G x‖ ^ 2 < (1 - ε) * ‖x‖ ^ 2 ∨
        (1 + ε) * ‖x‖ ^ 2 < ‖gaussianProjectionLinearMap G x‖ ^ 2}
    have hmeasJL : MeasurableSet badJL := by
      have hfn : Measurable (fun G : Fin d → Fin n → ℝ ↦
          ‖gaussianProjectionLinearMap G x‖ ^ 2) := by
        simp_rw [norm_sq_gaussianProjectionLinearMap]; fun_prop
      exact (hfn measurableSet_Iio).union (hfn measurableSet_Ioi)
    have hpre :
        {P : Matrix (Fin d) (Fin n) ℝ |
          ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 - ε) * (d : ℝ) * ‖x‖ ^ 2 ∨
            (1 + ε) * (d : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2} =
        (fun P : Matrix (Fin d) (Fin n) ℝ ↦ fun i j ↦ P i j) ⁻¹' badJL := by
      ext P
      simp only [badJL, Set.mem_ofPred_eq, mem_preimage, norm_sq_gaussianProjectionLinearMap,
        norm_sq_toLp_mulVec_eq, div_lt_iff₀ hd_real, lt_div_iff₀ hd_real]
      constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
    rw [hpre, (measurePreserving_toJlGaussianMatrixMeasure d n).measureReal_preimage
      hmeasJL.nullMeasurableSet]
    refine (measureReal_norm_sq_gaussianProjectionLinearMap_two_sided_le hd1 hε0.le hε1 x).trans ?_
    gcongr
    rw [johnsonConst_def]
    have hrate : ε ^ 2 / 6 ≤ ε ^ 2 / 2 - ε ^ 3 / 3 := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hrate hd_real.le]

/-- **Single-vector Gaussian matrix good-event concentration bound**: for all `d, n : ℕ`,
`0 < ε < 1`, and `x : EuclideanSpace ℝ (Fin n)`, `(1 / d) ‖P *ᵥ x‖₂²` lies in
`[(1 - ε) ‖x‖², (1 + ε) ‖x‖²]` with probability at least `1 - 2 * exp (-johnsonConst * ε ^ 2 * d)`
under `stdGaussianMatrix d n`. -/
theorem measureReal_norm_sq_mulVec_stdGaussianMatrix_mem_Icc_ge (d : ℕ) {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (x : EuclideanSpace ℝ (Fin n)) :
    1 - 2 * Real.exp (-johnsonConst * ε ^ 2 * (d : ℝ)) ≤
      (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          (1 - ε) * ‖x‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
            (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact (by norm_num : 1 - 2 * Real.exp (-johnsonConst * ε ^ 2 * ((0 : ℕ) : ℝ)) ≤ 0).trans
      measureReal_nonneg
  · have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    let bad : Set (Matrix (Fin d) (Fin n) ℝ) :=
      {P | ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 < (1 - ε) * (d : ℝ) * ‖x‖ ^ 2 ∨
        (1 + ε) * (d : ℝ) * ‖x‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2}
    have hmeas : MeasurableSet bad := by
      have hfn : Measurable (fun P : Matrix (Fin d) (Fin n) ℝ ↦
          ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2) := by simp_rw [norm_sq_toLp_mulVec_eq]; fun_prop
      exact (hfn measurableSet_Iio).union (hfn measurableSet_Ioi)
    have hcompl :
        {P : Matrix (Fin d) (Fin n) ℝ |
          (1 - ε) * ‖x‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ∧
            (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖x‖ ^ 2} = badᶜ := by
      ext P
      simp only [bad, Set.mem_ofPred_eq, mem_compl_iff, not_or, not_lt, one_div,
        le_inv_mul_iff₀ hd_real, inv_mul_le_iff₀ hd_real]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hcompl, measureReal_compl hmeas, probReal_univ]
    linarith [measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d hε0 hε1 x]

end SingleVector

/-! ### 2. Symmetric quadratic-form sphere-net perturbation -/

section SphereNetPerturbation

private lemma norm_inv_smul_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : E} (hw : w ≠ 0) : ‖‖w‖⁻¹ • w‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne'

private lemma abs_inner_self_le_mul_norm_sq_of_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →ₗ[ℝ] E} {M : ℝ}
    (hM : ∀ u : E, ‖u‖ = 1 → |⟪B u, u⟫_ℝ| ≤ M) (w : E) :
    |⟪B w, w⟫_ℝ| ≤ M * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    set u : E := ‖w‖⁻¹ • w
    have hw_eq : w = ‖w‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hw_pos.ne']
    conv_lhs => rw [hw_eq]
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul,
      abs_of_pos hw_pos]
    calc ‖w‖ * (‖w‖ * |⟪B u, u⟫_ℝ|) = ‖w‖ ^ 2 * |⟪B u, u⟫_ℝ| := by ring
      _ ≤ ‖w‖ ^ 2 * M := mul_le_mul_of_nonneg_left (hM u (norm_inv_smul_self hw)) (sq_nonneg _)
      _ = M * ‖w‖ ^ 2 := by ring

/-- **Polarization bound for symmetric linear operators**: if `B : E →ₗ[ℝ] E` is symmetric on a
real inner product space and `|⟪B u, u⟫_ℝ| ≤ M` on the unit sphere, then
`|⟪B x, y⟫_ℝ| ≤ M * ‖x‖ * ‖y‖` for all `x, y : E`. -/
theorem abs_inner_symm_le_of_forall_sphere_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {B : E →ₗ[ℝ] E} (hB : ∀ x y : E, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ)
    {M : ℝ} (hM : ∀ u : E, ‖u‖ = 1 → |⟪B u, u⟫_ℝ| ≤ M) (x y : E) :
    |⟪B x, y⟫_ℝ| ≤ M * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hquad := abs_inner_self_le_mul_norm_sq_of_sphere hM
  set u : E := ‖x‖⁻¹ • x; set v : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := norm_inv_smul_self hx
  have hv : ‖v‖ = 1 := norm_inv_smul_self hy
  have hsymm_uv : ⟪B v, u⟫_ℝ = ⟪B u, v⟫_ℝ := by rw [hB v u, real_inner_comm]
  have hpol : 4 * ⟪B u, v⟫_ℝ = ⟪B (u + v), u + v⟫_ℝ - ⟪B (u - v), u - v⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsymm_uv]; ring
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    linarith [norm_add_sq_real u v, norm_sub_sq_real u v,
      show ‖u‖ ^ 2 = 1 by rw [hu, one_pow], show ‖v‖ ^ 2 = 1 by rw [hv, one_pow]]
  have h4 : 4 * |⟪B u, v⟫_ℝ| ≤ 4 * M := by
    calc 4 * |⟪B u, v⟫_ℝ| = |4 * ⟪B u, v⟫_ℝ| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      _ = |⟪B (u + v), u + v⟫_ℝ - ⟪B (u - v), u - v⟫_ℝ| := by rw [hpol]
      _ ≤ |⟪B (u + v), u + v⟫_ℝ| + |⟪B (u - v), u - v⟫_ℝ| := abs_sub _ _
      _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad (u + v)) (hquad (u - v))
      _ = M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
      _ = 4 * M := by rw [hpara]; ring
  have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']
  have hy_eq : y = ‖y‖ • v := by simp [v, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  conv_lhs => rw [hx_eq, hy_eq]
  rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, abs_mul, abs_mul,
    abs_of_pos hx_pos, abs_of_pos hy_pos]
  calc ‖x‖ * (‖y‖ * |⟪B u, v⟫_ℝ|) = (‖x‖ * ‖y‖) * |⟪B u, v⟫_ℝ| := by ring
    _ ≤ (‖x‖ * ‖y‖) * M := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = M * ‖x‖ * ‖y‖ := by ring

/-- **Quarter-net perturbation bound for symmetric quadratic forms**: if `B : E →ₗ[ℝ] E` is
symmetric on a finite-dimensional real inner product space `E`, `N` is a `(1 / 4)`-cover of the
unit sphere `Metric.sphere (0 : E) 1`, and `|⟪B u, u⟫_ℝ| ≤ δ` for every `u ∈ N`, then
`|⟪B w, w⟫_ℝ| ≤ 2 * δ * ‖w‖ ^ 2` for every `w : E`. -/
theorem abs_inner_self_le_of_isCover_sphere_quarter {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {B : E →ₗ[ℝ] E}
    (hB : ∀ x y : E, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) {N : Set E}
    (hcover : Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : E) 1) N)
    {δ : ℝ} (hN : ∀ u ∈ N, |⟪B u, u⟫_ℝ| ≤ δ) (w : E) :
    |⟪B w, w⟫_ℝ| ≤ 2 * δ * ‖w‖ ^ 2 := by
  by_cases hw : w = 0
  · subst hw; simp
  have hv₀_mem : ‖w‖⁻¹ • w ∈ Metric.sphere (0 : E) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_inv_smul_self hw)
  have hcont : Continuous (fun x : E ↦ |⟪B x, x⟫_ℝ|) :=
    (B.continuous_of_finiteDimensional.inner continuous_id).abs
  obtain ⟨v, hv_mem, hv_max⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨_, hv₀_mem⟩ hcont.continuousOn
  have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_mem
  set M : ℝ := |⟪B v, v⟫_ℝ|
  have hM_nonneg : 0 ≤ M := abs_nonneg _
  let B' : E →ₗ[ℝ] E := if 0 ≤ ⟪B v, v⟫_ℝ then B else -B
  have hB'_symm : ∀ x y : E, ⟪B' x, y⟫_ℝ = ⟪x, B' y⟫_ℝ := fun x y ↦ by
    dsimp only [B']; split_ifs <;> simp [hB x y]
  have hB'_abs : ∀ x : E, |⟪B' x, x⟫_ℝ| = |⟪B x, x⟫_ℝ| := fun x ↦ by
    dsimp only [B']; split_ifs <;> simp
  have hB'_v : ⟪B' v, v⟫_ℝ = M := by
    dsimp only [B', M]; split_ifs with h
    · exact (abs_of_nonneg h).symm
    · push Not at h; simp [abs_of_neg h]
  have hB'_bilin : ∀ x y : E, |⟪B' x, y⟫_ℝ| ≤ M * ‖x‖ * ‖y‖ :=
    abs_inner_symm_le_of_forall_sphere_le hB'_symm fun x hx ↦ by
      rw [hB'_abs]; exact hv_max (mem_sphere_zero_iff_norm.mpr hx)
  have hBv_norm : ‖B' v‖ ≤ M := by
    have hsq : ‖B' v‖ ^ 2 ≤ M * ‖B' v‖ := by
      calc ‖B' v‖ ^ 2 = |⟪B' v, B' v⟫_ℝ| := by rw [real_inner_self_eq_norm_sq, abs_sq]
        _ ≤ M * ‖v‖ * ‖B' v‖ := hB'_bilin v (B' v)
        _ = M * ‖B' v‖ := by rw [hv_norm, mul_one]
    nlinarith [norm_nonneg (B' v)]
  have hBv_eq : B' v = M • v := by
    have hdiff : ‖B' v - M • v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, inner_smul_right, hB'_v, norm_smul, Real.norm_of_nonneg hM_nonneg,
        hv_norm, mul_one]
      nlinarith [norm_nonneg (B' v)]
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (B' v - M • v)])
      (norm_nonneg _)))
  obtain ⟨u, hu_mem, hvu⟩ := hcover.exists_norm_sub_le hv_mem
  have hvu_real : ‖v - u‖ ≤ 1 / 4 := by exact_mod_cast hvu
  set h : E := v - u; set α : ℝ := ⟪v, h⟫_ℝ; set z : E := h - α • v
  have hvz : ⟪v, z⟫_ℝ = 0 := by
    simp only [z, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
  have hh_decomp : h = α • v + z := by simp [z]
  have hh_sq : α ^ 2 + ‖z‖ ^ 2 ≤ 1 / 16 := by
    have horth : ‖h‖ ^ 2 = α ^ 2 + ‖z‖ ^ 2 := by
      conv_lhs => rw [hh_decomp]
      rw [norm_add_sq_real, inner_smul_left, RCLike.conj_to_real, hvz, norm_smul, Real.norm_eq_abs,
        hv_norm, mul_one, sq_abs]; ring
    nlinarith [norm_nonneg h]
  have hα_le : α ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 4), sq_nonneg ‖z‖]
  have hu_decomp : u = (1 - α) • v - z := by
    calc u = v - h := by simp [h]
      _ = v - (α • v + z) := by rw [hh_decomp]
      _ = (1 - α) • v - z := by rw [sub_smul, one_smul, sub_add_eq_sub_sub]
  have hBu : (1 / 2) * M ≤ ⟪B' u, u⟫_ℝ := by
    have hz_abs : |⟪B' z, z⟫_ℝ| ≤ M * ‖z‖ ^ 2 := (hB'_bilin z z).trans_eq (by ring)
    have hBz : -M * ‖z‖ ^ 2 ≤ ⟪B' z, z⟫_ℝ := by linarith [(abs_le.mp hz_abs).1]
    have hzv : ⟪B' z, v⟫_ℝ = 0 := by
      rw [hB'_symm z v, hBv_eq, inner_smul_right, real_inner_comm, hvz, mul_zero]
    have hvz' : ⟪B' v, z⟫_ℝ = 0 := by
      rw [hBv_eq, inner_smul_left, RCLike.conj_to_real, hvz, mul_zero]
    have hexpand : ⟪B' u, u⟫_ℝ = (1 - α) ^ 2 * M + ⟪B' z, z⟫_ℝ := by
      rw [hu_decomp, map_sub, map_smul, inner_sub_left, inner_sub_right ((1 - α) • B' v),
        inner_sub_right (B' z), inner_smul_left, inner_smul_left, inner_smul_right,
        inner_smul_right, RCLike.conj_to_real, hB'_v, hvz', hzv]; ring
    have hfactor : 1 / 2 ≤ (1 - α) ^ 2 - ‖z‖ ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 / 4 - α by linarith) (show 0 ≤ 3 / 4 - α by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hfactor hM_nonneg]
  have hu_le : ⟪B' u, u⟫_ℝ ≤ δ := (le_abs_self _).trans ((hB'_abs u).trans_le (hN u hu_mem))
  have hM_le : M ≤ 2 * δ := by linarith
  exact abs_inner_self_le_mul_norm_sq_of_sphere
    (fun x hx ↦ (hv_max (mem_sphere_zero_iff_norm.mpr hx)).trans hM_le) w

/-- **Existence of a universal finite quarter-net for symmetric quadratic forms**: every
finite-dimensional real inner product space `E` admits a finite subset `N` of its unit sphere of
cardinality at most `9 ^ (Module.finrank ℝ E)` (chosen independently of `B`) such that for every
symmetric linear map `B : E →ₗ[ℝ] E`, bounding `|⟪B u, u⟫_ℝ| ≤ δ` on `N` implies
`|⟪B w, w⟫_ℝ| ≤ 2 * δ * ‖w‖ ^ 2` for all `w : E`. -/
theorem exists_finset_sphere_quarter_net_quadForm (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ N : Finset E, (N : Set E) ⊆ Metric.sphere (0 : E) 1 ∧
      Metric.IsCover (1 / 4 : ℝ≥0) (Metric.sphere (0 : E) 1) (N : Set E) ∧
      (N.card : ℝ) ≤ (9 : ℝ) ^ (Module.finrank ℝ E) ∧
      ∀ (B : E →ₗ[ℝ] E), (∀ x y : E, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) →
        ∀ {δ : ℝ}, (∀ u ∈ N, |⟪B u, u⟫_ℝ| ≤ δ) →
          ∀ w : E, |⟪B w, w⟫_ℝ| ≤ 2 * δ * ‖w‖ ^ 2 := by
  obtain ⟨N, hNs, hNcov, hNcard⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := E) (η := (1 / 4 : ℝ≥0)) (by norm_num)
  rw [show (1 + 2 / ((1 / 4 : ℝ≥0) : ℝ)) = 9 by norm_num] at hNcard
  exact ⟨N, hNs, hNcov, hNcard, fun B hB _ hN w ↦
    abs_inner_self_le_of_isCover_sphere_quarter hB hNcov (fun u hu ↦ hN u hu) w⟩

end SphereNetPerturbation

/-! ### 3. Gaussian subspace, matrix-range, and row-space embeddings -/

section SubspaceEmbedding

private def subspaceDistortionLin {d n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (P : Matrix (Fin d) (Fin n) ℝ) : V →ₗ[ℝ] V where
  toFun x :=
    let z : EuclideanSpace ℝ (Fin n) := (1 / (d : ℝ)) • (Pᵀ * P).toEuclideanLin x.val - x.val
    ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩
  map_add' x y := by
    apply Subtype.ext; simp only [Submodule.coe_add, map_add, smul_add, add_sub_add_comm]
  map_smul' c x := by
    apply Subtype.ext
    change V.starProjection ((1 / (d : ℝ)) • (Pᵀ * P).toEuclideanLin (c • x.val) - c • x.val) =
      c • V.starProjection ((1 / (d : ℝ)) • (Pᵀ * P).toEuclideanLin x.val - x.val)
    rw [map_smul, smul_comm (1 / (d : ℝ)) c, ← smul_sub, map_smul]

private lemma inner_subspaceDistortionLin {d n : ℕ} (V : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (P : Matrix (Fin d) (Fin n) ℝ) (x y : V) :
    ⟪subspaceDistortionLin V P x, y⟫_ℝ =
      (1 / (d : ℝ)) * ⟪WithLp.toLp 2 (P *ᵥ x.val.ofLp), WithLp.toLp 2 (P *ᵥ y.val.ofLp)⟫_ℝ -
        ⟪x.val, y.val⟫_ℝ := by
  set z : EuclideanSpace ℝ (Fin n) := (1 / (d : ℝ)) • (Pᵀ * P).toEuclideanLin x.val - x.val
  have h0 : ⟪z - V.starProjection z, y.val⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' V _).mp
        (Submodule.sub_starProjection_mem_orthogonal z) y.val y.property
  rw [inner_sub_left, sub_eq_zero] at h0
  change ⟪V.starProjection z, y.val⟫_ℝ = _
  rw [← h0]; dsimp only [z]
  rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  congr 1; congr 1
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_subspaceDistortionLin_self {d n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (P : Matrix (Fin d) (Fin n) ℝ) (w : V) :
    ⟪subspaceDistortionLin V P w, w⟫_ℝ =
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ w.val.ofLp)‖ ^ 2 - ‖w.val‖ ^ 2 := by
  rw [inner_subspaceDistortionLin, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private lemma isClosed_subspaceGoodEvent (d : ℕ) {n : ℕ} (ε : ℝ)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsClosed {P : Matrix (Fin d) (Fin n) ℝ |
      ∀ v ∈ V, (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := by
  have hEq :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ∀ v ∈ V, (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
          (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} =
      ⋂ v ∈ (V : Set (EuclideanSpace ℝ (Fin n))),
        {P : Matrix (Fin d) (Fin n) ℝ |
          (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
            (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := by
    ext P; simp
  rw [hEq]
  refine isClosed_biInter fun v _ ↦ ?_
  have hcont : Continuous (fun P : Matrix (Fin d) (Fin n) ℝ ↦
      (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2) := by
    simp_rw [norm_sq_toLp_mulVec_eq]; fun_prop
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- **Gaussian subspace embedding bad-event tail bound**: for `1 ≤ d`, `0 < ε < 1`, and any linear
subspace `V : Submodule ℝ (EuclideanSpace ℝ (Fin n))`, the probability under `stdGaussianMatrix d n`
that `(1 / d) ‖P *ᵥ v‖₂²` fails to stay within `[(1 - ε) ‖v‖², (1 + ε) ‖v‖²]` simultaneously for all
`v ∈ V` is at most `2 * 9 ^ (Module.finrank ℝ V) * exp (-(johnsonConst / 4) * ε ^ 2 * d)`. -/
theorem measureReal_subspace_norm_sq_stdGaussianMatrix_bad_le {d n : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ¬ ∀ v ∈ V,
            (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} ≤
      2 * (9 : ℝ) ^ (Module.finrank ℝ V) * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by
  have hd_real : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  obtain ⟨N, hNs, _, hNcard, hNquad⟩ := exists_finset_sphere_quarter_net_quadForm V
  let badVec (u : V) : Set (Matrix (Fin d) (Fin n) ℝ) :=
    {P | ‖WithLp.toLp 2 (P *ᵥ u.val.ofLp)‖ ^ 2 < (1 - ε / 2) * (d : ℝ) * ‖u.val‖ ^ 2 ∨
      (1 + ε / 2) * (d : ℝ) * ‖u.val‖ ^ 2 < ‖WithLp.toLp 2 (P *ᵥ u.val.ofLp)‖ ^ 2}
  have hsub :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ¬ ∀ v ∈ V,
          (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
            (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} ⊆
      ⋃ u ∈ N, badVec u := by
    intro P hP
    by_contra hnot
    simp only [mem_iUnion, exists_prop, badVec, Set.mem_ofPred_eq, not_exists, not_and, not_or,
      not_lt] at hnot
    apply hP
    intro v hv
    let w : V := ⟨v, hv⟩
    have hsymm : ∀ x y : V,
        ⟪subspaceDistortionLin V P x, y⟫_ℝ = ⟪x, subspaceDistortionLin V P y⟫_ℝ := fun x y ↦ by
      rw [real_inner_comm (subspaceDistortionLin V P y) x, inner_subspaceDistortionLin,
        inner_subspaceDistortionLin, real_inner_comm (WithLp.toLp 2 (P *ᵥ y.val.ofLp)) _,
        real_inner_comm y.val x.val]
    have hN_bound : ∀ u ∈ N, |⟪subspaceDistortionLin V P u, u⟫_ℝ| ≤ ε / 2 := fun u hu ↦ by
      obtain ⟨hlow, hhigh⟩ := hnot u hu
      have hu_norm : ‖u.val‖ = 1 := by
        simpa only [Submodule.norm_coe] using mem_sphere_zero_iff_norm.mp (hNs hu)
      rw [hu_norm, one_pow, mul_one] at hlow hhigh
      rw [inner_subspaceDistortionLin_self, hu_norm, one_pow, one_div]
      have hlow' : 1 - ε / 2 ≤ (d : ℝ)⁻¹ * ‖WithLp.toLp 2 (P *ᵥ u.val.ofLp)‖ ^ 2 :=
        (le_inv_mul_iff₀ hd_real).mpr (by linarith)
      have hhigh' : (d : ℝ)⁻¹ * ‖WithLp.toLp 2 (P *ᵥ u.val.ofLp)‖ ^ 2 ≤ 1 + ε / 2 :=
        (inv_mul_le_iff₀ hd_real).mpr (by linarith)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hw_bound := hNquad (subspaceDistortionLin V P) hsymm hN_bound w
    have hw_norm : ‖w‖ = ‖v‖ := rfl
    rw [inner_subspaceDistortionLin_self, hw_norm] at hw_bound
    obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hw_bound
    exact ⟨by linarith, by linarith⟩
  have hexp_eq : -johnsonConst * (ε / 2) ^ 2 * (d : ℝ) =
      -(johnsonConst / 4) * ε ^ 2 * (d : ℝ) := by ring
  calc (stdGaussianMatrix d n).real _
      ≤ (stdGaussianMatrix d n).real (⋃ u ∈ N, badVec u) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ u ∈ N, (stdGaussianMatrix d n).real (badVec u) := measureReal_biUnion_finset_le N badVec
    _ ≤ ∑ _u ∈ N, 2 * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) :=
        Finset.sum_le_sum fun u _ ↦ by
          simpa only [hexp_eq] using measureReal_norm_sq_mulVec_stdGaussianMatrix_bad_le d
            (ε := ε / 2) (by linarith) (by linarith) u.val
    _ = (N.card : ℝ) * (2 * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 : ℝ) ^ (Module.finrank ℝ V) *
          (2 * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_right hNcard (by positivity)
    _ = 2 * (9 : ℝ) ^ (Module.finrank ℝ V) *
          Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by ring

/-- **Gaussian subspace embedding good-event lower bound**: for all `d, n : ℕ`, `0 < ε < 1`, and
any linear subspace `V : Submodule ℝ (EuclideanSpace ℝ (Fin n))`, `(1 / d) ‖P *ᵥ v‖₂²` lies in
`[(1 - ε) ‖v‖², (1 + ε) ‖v‖²]` simultaneously for all `v ∈ V` with probability at least
`1 - 2 * 9 ^ (Module.finrank ℝ V) * exp (-(johnsonConst / 4) * ε ^ 2 * d)` under
`stdGaussianMatrix d n`. -/
theorem measureReal_subspace_norm_sq_stdGaussianMatrix_ge (d : ℕ) {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    1 - 2 * (9 : ℝ) ^ (Module.finrank ℝ V) * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ∀ v ∈ V,
            (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hpow : (1 : ℝ) ≤ (9 : ℝ) ^ (Module.finrank ℝ V) := one_le_pow₀ (by norm_num)
    have hle : 1 - 2 * (9 : ℝ) ^ (Module.finrank ℝ V) *
        Real.exp (-(johnsonConst / 4) * ε ^ 2 * ((0 : ℕ) : ℝ)) ≤ 0 := by
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; linarith
    exact hle.trans measureReal_nonneg
  · have hd1 : 1 ≤ d := Nat.succ_le_of_lt hd_pos
    let good : Set (Matrix (Fin d) (Fin n) ℝ) :=
      {P | ∀ v ∈ V,
        (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
          (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2}
    have hmeas : MeasurableSet good := (isClosed_subspaceGoodEvent d ε V).measurableSet
    have hbad := measureReal_subspace_norm_sq_stdGaussianMatrix_bad_le hd1 hε0 hε1 V
    have hcompl :
        {P : Matrix (Fin d) (Fin n) ℝ |
          ¬ ∀ v ∈ V,
            (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2} = goodᶜ := rfl
    rw [hcompl, measureReal_compl hmeas, probReal_univ] at hbad
    linarith

private lemma forall_mulVec_iff_forall_mem_range {d n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ε : ℝ) (G : Matrix (Fin n) κ ℝ) (P : Matrix (Fin d) (Fin n) ℝ) :
    (∀ w : κ → ℝ,
      (1 - ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
          (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ∧
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ≤
          (1 + ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2) ↔
    (∀ v ∈ LinearMap.range G.toEuclideanLin,
      (1 - ε) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
        (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖v‖ ^ 2) := by
  simp only [LinearMap.mem_range]
  refine ⟨fun h v ⟨wE, hwE⟩ ↦ ?_, fun h w ↦ ?_⟩
  · subst hwE
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      WithLp.ofLp_toLp] using h wE.ofLp
  · simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      WithLp.ofLp_toLp] using h (G.toEuclideanLin (WithLp.toLp 2 w)) ⟨WithLp.toLp 2 w, rfl⟩

/-- **Matrix column-space Gaussian embedding bad-event bound**: for `1 ≤ d`, `0 < ε < 1`, finite
column index type `κ`, and `G : Matrix (Fin n) κ ℝ`, the probability under `stdGaussianMatrix d n`
that `(1 / d) ‖(P * G) *ᵥ w‖₂²` fails to stay within `[(1 - ε) ‖G *ᵥ w‖₂², (1 + ε) ‖G *ᵥ w‖₂²]`
for all `w : κ → ℝ` is at most
`2 * 9 ^ (Fintype.card κ) * exp (-(johnsonConst / 4) * ε ^ 2 * d)`. -/
theorem measureReal_mulVec_mul_stdGaussianMatrix_bad_le {d n : ℕ} {κ : Type*} [Fintype κ]
    (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (G : Matrix (Fin n) κ ℝ) :
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ¬ ∀ w : κ → ℝ,
            (1 - ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
                (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ≤
                (1 + ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2} ≤
      2 * (9 : ℝ) ^ (Fintype.card κ) * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) := by
  classical
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range G.toEuclideanLin
  have hdim : Module.finrank ℝ V ≤ Fintype.card κ :=
    (LinearMap.finrank_range_le G.toEuclideanLin).trans_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := κ))
  have hpow : (9 : ℝ) ^ (Module.finrank ℝ V) ≤ (9 : ℝ) ^ (Fintype.card κ) :=
    pow_le_pow_right₀ (by norm_num) hdim
  simp_rw [forall_mulVec_iff_forall_mem_range ε G]
  exact (measureReal_subspace_norm_sq_stdGaussianMatrix_bad_le hd hε0 hε1 V).trans (by gcongr)

/-- **Matrix column-space Gaussian embedding good-event bound**: for all `d, n : ℕ`, `0 < ε < 1`,
finite column index type `κ`, and `G : Matrix (Fin n) κ ℝ`, `(1 / d) ‖(P * G) *ᵥ w‖₂²` lies in
`[(1 - ε) ‖G *ᵥ w‖₂², (1 + ε) ‖G *ᵥ w‖₂²]` simultaneously for all `w : κ → ℝ` with probability at
least `1 - 2 * 9 ^ (Fintype.card κ) * exp (-(johnsonConst / 4) * ε ^ 2 * d)` under
`stdGaussianMatrix d n`. -/
theorem measureReal_mulVec_mul_stdGaussianMatrix_ge (d : ℕ) {n : ℕ} {κ : Type*} [Fintype κ]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (G : Matrix (Fin n) κ ℝ) :
    1 - 2 * (9 : ℝ) ^ (Fintype.card κ) * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (d : ℝ)) ≤
      (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ∀ w : κ → ℝ,
            (1 - ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
                (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ∧
              (1 / (d : ℝ)) * ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2 ≤
                (1 + ε) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2} := by
  classical
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range G.toEuclideanLin
  have hdim : Module.finrank ℝ V ≤ Fintype.card κ :=
    (LinearMap.finrank_range_le G.toEuclideanLin).trans_eq
      (finrank_euclideanSpace (𝕜 := ℝ) (ι := κ))
  have hpow : (9 : ℝ) ^ (Module.finrank ℝ V) ≤ (9 : ℝ) ^ (Fintype.card κ) :=
    pow_le_pow_right₀ (by norm_num) hdim
  simp_rw [forall_mulVec_iff_forall_mem_range ε G]
  exact (sub_le_sub_left (by gcongr) 1).trans
    (measureReal_subspace_norm_sq_stdGaussianMatrix_ge d hε0 hε1 V)

/-- **Row-space / transpose Gaussian operator bad-event bound**: for `1 ≤ n` and `0 < ε < 1`, the
probability under `stdGaussianMatrix d n` that `(1 / n) ‖Pᵀ *ᵥ u‖₂²` fails to stay within
`[(1 - ε) ‖u‖², (1 + ε) ‖u‖²]` simultaneously for all `u : EuclideanSpace ℝ (Fin d)` is at most
`2 * 9 ^ d * exp (-(johnsonConst / 4) * ε ^ 2 * n)`. -/
theorem measureReal_transpose_mulVec_stdGaussianMatrix_bad_le (d : ℕ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ¬ ∀ u : EuclideanSpace ℝ (Fin d),
            (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
              (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} ≤
      2 * (9 : ℝ) ^ d * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (n : ℝ)) := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ⊤
  have hmp : MeasurePreserving
      (Matrix.transpose : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ)
      (stdGaussianMatrix d n) (stdGaussianMatrix n d) :=
    ⟨by fun_prop, map_transpose_stdGaussianMatrix d n⟩
  let badTop : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {Q | ¬ ∀ u ∈ V,
      (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ∧
        (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}
  have hmeas : MeasurableSet badTop := (isClosed_subspaceGoodEvent n ε V).measurableSet.compl
  have hpre :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ¬ ∀ u : EuclideanSpace ℝ (Fin d),
          (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
            (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} =
      Matrix.transpose ⁻¹' badTop := by ext P; simp [badTop, V]
  have hdim : Module.finrank ℝ V = d := by rw [finrank_top, finrank_euclideanSpace_fin]
  rw [hpre, hmp.measureReal_preimage hmeas.nullMeasurableSet]
  have h := measureReal_subspace_norm_sq_stdGaussianMatrix_bad_le hn hε0 hε1 V
  rwa [hdim] at h

/-- **Row-space / transpose Gaussian operator good-event bound**: for all `d, n : ℕ` and
`0 < ε < 1`, `(1 / n) ‖Pᵀ *ᵥ u‖₂²` lies in `[(1 - ε) ‖u‖², (1 + ε) ‖u‖²]` simultaneously for all
`u : EuclideanSpace ℝ (Fin d)` with probability at least
`1 - 2 * 9 ^ d * exp (-(johnsonConst / 4) * ε ^ 2 * n)` under `stdGaussianMatrix d n`. -/
theorem measureReal_transpose_mulVec_stdGaussianMatrix_ge (d n : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - 2 * (9 : ℝ) ^ d * Real.exp (-(johnsonConst / 4) * ε ^ 2 * (n : ℝ)) ≤
      (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ∀ u : EuclideanSpace ℝ (Fin d),
            (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
              (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} := by
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ⊤
  have hmp : MeasurePreserving
      (Matrix.transpose : Matrix (Fin d) (Fin n) ℝ → Matrix (Fin n) (Fin d) ℝ)
      (stdGaussianMatrix d n) (stdGaussianMatrix n d) :=
    ⟨by fun_prop, map_transpose_stdGaussianMatrix d n⟩
  let goodTop : Set (Matrix (Fin n) (Fin d) ℝ) :=
    {Q | ∀ u ∈ V,
      (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ∧
        (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Q *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2}
  have hmeas : MeasurableSet goodTop := (isClosed_subspaceGoodEvent n ε V).measurableSet
  have hpre :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ∀ u : EuclideanSpace ℝ (Fin d),
          (1 - ε) * ‖u‖ ^ 2 ≤ (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ∧
            (1 / (n : ℝ)) * ‖WithLp.toLp 2 (Pᵀ *ᵥ u.ofLp)‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2} =
      Matrix.transpose ⁻¹' goodTop := by ext P; simp [goodTop, V]
  have hdim : Module.finrank ℝ V = d := by rw [finrank_top, finrank_euclideanSpace_fin]
  rw [hpre, hmp.measureReal_preimage hmeas.nullMeasurableSet]
  have h := measureReal_subspace_norm_sq_stdGaussianMatrix_ge n hε0 hε1 V
  rwa [hdim] at h

end SubspaceEmbedding

/-! ### 4. Almost-sure full column rank and Gram positive-definiteness -/

section AlmostSureFullRank

/-- Splitting a `d × (1 + m)` standard Gaussian matrix into its first column and the remaining
`d × m` submatrix pushes `stdGaussianMatrix d (1 + m)` forward to the product of
`stdGaussian (EuclideanSpace ℝ (Fin d))` and `stdGaussianMatrix d m`. -/
theorem measurePreserving_splitFirstCol_stdGaussianMatrix (d m : ℕ) :
    MeasurePreserving
      (fun M : Matrix (Fin d) (Fin (1 + m)) ℝ ↦
        (WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd m 0)), M.submatrix id (Fin.natAdd 1)))
      (stdGaussianMatrix d (1 + m))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) := by
  have hT1 : MeasurePreserving
      (Matrix.transpose : Matrix (Fin d) (Fin (1 + m)) ℝ → Matrix (Fin (1 + m)) (Fin d) ℝ)
      (stdGaussianMatrix d (1 + m)) (stdGaussianMatrix (1 + m) d) :=
    ⟨by fun_prop, map_transpose_stdGaussianMatrix d (1 + m)⟩
  have hrow1 : MeasurePreserving
      (fun A : Matrix (Fin 1) (Fin d) ℝ ↦ WithLp.toLp 2 (fun i : Fin d ↦ A 0 i))
      (stdGaussianMatrix 1 d) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hpi : MeasurePreserving (fun A : Matrix (Fin 1) (Fin d) ℝ ↦ fun i : Fin d ↦ A 0 i)
        (stdGaussianMatrix 1 d) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
      ((measurePreserving_piCongrLeft (fun _ : Fin d ↦ gaussianReal 0 1)
          (Equiv.uniqueProd (Fin d) (Fin 1))).comp
        (measurePreserving_entry_stdGaussianMatrix 1 d)).congr (by fun_prop)
        (ae_of_all _ fun A ↦ by
          funext i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply])
    exact (MeasurePreserving.mk (by fun_prop) map_pi_eq_stdGaussian).comp hpi
  have hT2 : MeasurePreserving
      (Matrix.transpose : Matrix (Fin m) (Fin d) ℝ → Matrix (Fin d) (Fin m) ℝ)
      (stdGaussianMatrix m d) (stdGaussianMatrix d m) :=
    ⟨by fun_prop, map_transpose_stdGaussianMatrix m d⟩
  refine ((hrow1.prod hT2).comp ((measurePreserving_splitRows_stdGaussianMatrix 1 m d).comp
    hT1)).congr (by fun_prop) (ae_of_all _ fun _ ↦ Prod.ext (by ext; rfl) (by ext; rfl))

/-- Every proper linear subspace of `EuclideanSpace ℝ (Fin d)` has standard Gaussian measure
zero. -/
theorem measure_submodule_stdGaussian_eq_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W < d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) (W : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  have horth : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = d := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal W
  have hpos : (0 : ℝ) < (Module.finrank ℝ Wᗮ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : (W : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2) ⁻¹' {0} := by
    intro x hx
    have hmem : Wᗮ.starProjection x ∈ Wᗮ := Submodule.starProjection_apply_mem Wᗮ x
    have hdiff : x - Wᗮ.starProjection x ∈ Wᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have hinner1 : ⟪x - Wᗮ.starProjection x, Wᗮ.starProjection x⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' Wᗮ _).mp hdiff _ hmem
    have hinner2 : ⟪x, Wᗮ.starProjection x⟫_ℝ = 0 :=
      real_inner_comm (Wᗮ.starProjection x) x ▸ (Submodule.mem_orthogonal' W _).mp hmem x hx
    rw [inner_sub_left, hinner2, zero_sub, neg_eq_zero, real_inner_self_eq_norm_sq] at hinner1
    simpa only [mem_preimage, mem_singleton_iff] using hinner1
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2) := by
    fun_prop
  refine le_antisymm ?_ bot_le
  calc stdGaussian (EuclideanSpace ℝ (Fin d)) (W : Set (EuclideanSpace ℝ (Fin d)))
      ≤ stdGaussian (EuclideanSpace ℝ (Fin d))
          ((fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2) ⁻¹' {0}) :=
        measure_mono hsub
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
          (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖Wᗮ.starProjection x‖ ^ 2)) {0} :=
        (Measure.map_apply hmeas (measurableSet_singleton 0)).symm
    _ = chiSquaredMeasure (Module.finrank ℝ Wᗮ) {0} := by
        rw [Wᗮ.map_norm_sq_starProjection_stdGaussian]
    _ = 0 := chiSquaredMeasure_singleton hpos 0

private lemma posDef_transpose_mul_iff_injective {d : ℕ} {κ : Type*} [Fintype κ]
    (A : Matrix (Fin d) κ ℝ) :
    (Aᵀ * A).PosDef ↔ Function.Injective A.mulVec := by
  have hH : (Aᵀ * A).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpd⟩ u v huv ↦ ?_, fun hinj ↦ ⟨hH, fun x hx ↦ ?_⟩⟩
  · by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hpos := hpd hsub
    have hzero : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hdot : star (u - v) ⬝ᵥ ((Aᵀ * A) *ᵥ (u - v)) = 0 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, hzero, dotProduct_zero]
    linarith
  · have hAx : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hinj (by rw [h0, Matrix.mulVec_zero]))
    have hdot : star x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simp only [dotProduct, sq]
    rw [hdot]
    exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hAx (congrArg WithLp.ofLp h0))

private lemma det_transpose_mul_eq_zero_iff_not_injective {d q : ℕ} (A : Matrix (Fin d) (Fin q) ℝ) :
    (Aᵀ * A).det = 0 ↔ ¬ Function.Injective A.mulVec := by
  constructor
  · intro hdet hinj
    have hpd : (Aᵀ * A).PosDef := (posDef_transpose_mul_iff_injective A).mpr hinj
    exact hpd.det_pos.ne' hdet
  · intro hnot
    by_contra hne
    have hdet : IsUnit (Aᵀ * A).det := isUnit_iff_ne_zero.mpr hne
    apply hnot
    intro u v huv
    have h1 : (Aᵀ * A) *ᵥ u = (Aᵀ * A) *ᵥ v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv]
    have h2 : (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ u) = (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ v) := by rw [h1]
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at h2

/-- **Almost-sure full column rank of standard Gaussian matrices**: whenever `q ≤ d`, a `d × q`
standard Gaussian matrix has injective column action almost surely under `stdGaussianMatrix d q`. -/
theorem measure_not_injective_mulVec_stdGaussianMatrix_eq_zero {d q : ℕ} (hqd : q ≤ d) :
    stdGaussianMatrix d q {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} = 0 := by
  induction q with
  | zero =>
    have hempty : {A : Matrix (Fin d) (Fin 0) ℝ | ¬ Function.Injective A.mulVec} = ∅ := by
      ext A; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_not]
      exact fun u v _ ↦ Subsingleton.elim u v
    rw [hempty, measure_empty]
  | succ m ihm =>
    have hmd : m ≤ d := by omega
    have h1m : 1 + m = m + 1 := by omega
    let perm : Matrix (Fin (m + 1)) (Fin (1 + m)) ℝ :=
      Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    have hperm : permᵀ * perm = 1 := by
      ext j₁ j₂
      simp only [perm, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hjj : j₁ = j₂
      · subst hjj
        let i₀ : Fin (m + 1) := ⟨j₁.val, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro i _ hi; simp [show i.val ≠ j₁.val from fun hv ↦ hi (Fin.ext hv)]
        · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
      · rw [Matrix.one_apply_ne hjj]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hval : j₁.val ≠ j₂.val := fun hv ↦ hjj (Fin.ext hv)
        by_cases hi1 : i.val = j₁.val <;> simp [hi1, hval]
    let recombine : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ →
        Matrix (Fin d) (Fin (1 + m)) ℝ :=
      fun p ↦ Matrix.of fun i j ↦ Fin.addCases (fun _ : Fin 1 ↦ p.1 i) (fun k ↦ p.2 i k) j
    let S_pair : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ) :=
      {p | ((recombine p)ᵀ * recombine p).det = 0}
    have hS_meas : MeasurableSet S_pair := by
      have hcont_entry : ∀ (i : Fin d) (j : Fin (1 + m)),
          Continuous (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ ↦
            recombine p i j) := fun i j ↦ by
        refine Fin.addCases (fun _ ↦ ?_) (fun k ↦ ?_) j
        · simp only [recombine, Matrix.of_apply, Fin.addCases_left]
          fun_prop
        · simp only [recombine, Matrix.of_apply, Fin.addCases_right]
          fun_prop
      have hcont_gram : ∀ (a b : Fin (1 + m)),
          Continuous (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ ↦
            ((recombine p)ᵀ * recombine p) a b) := fun a b ↦ by
        simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
        fun_prop
      have hcont_det : Continuous (fun p ↦ ((recombine p)ᵀ * recombine p).det) := by
        simp_rw [Matrix.det_apply]
        fun_prop
      exact (isClosed_eq hcont_det continuous_const).measurableSet
    let φ : Matrix (Fin d) (Fin (m + 1)) ℝ →
        EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ :=
      (fun M : Matrix (Fin d) (Fin (1 + m)) ℝ ↦
        (WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd m 0)), M.submatrix id (Fin.natAdd 1))) ∘
        fun A : Matrix (Fin d) (Fin (m + 1)) ℝ ↦ A * perm
    have hφ_mp : MeasurePreserving φ (stdGaussianMatrix d (m + 1))
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) :=
      (measurePreserving_splitFirstCol_stdGaussianMatrix d m).comp
        (measurePreserving_mul_right_stdGaussianMatrix hperm)
    have hrecomb_φ : ∀ A : Matrix (Fin d) (Fin (m + 1)) ℝ, recombine (φ A) = A * perm := fun A ↦ by
      ext i j
      refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
      · fin_cases k; simp [recombine, φ]
      · simp [recombine, φ]
    have hsub : {A : Matrix (Fin d) (Fin (m + 1)) ℝ | ¬ Function.Injective A.mulVec} ⊆
        φ ⁻¹' S_pair := by
      intro A hA
      change ((recombine (φ A))ᵀ * recombine (φ A)).det = 0
      rw [hrecomb_φ, det_transpose_mul_eq_zero_iff_not_injective]
      intro hinj
      apply hA
      intro u v huv
      have hperm_surj : ∀ w : Fin (m + 1) → ℝ, ∃ w' : Fin (1 + m) → ℝ, perm *ᵥ w' = w := fun w ↦ by
        refine ⟨w ∘ Fin.cast h1m, ?_⟩
        ext i
        simp only [perm, Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply]
        let j₀ : Fin (1 + m) := ⟨i.val, by omega⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀]
        · intro j _ hj; simp [show i.val ≠ j.val from fun hv ↦ hj (Fin.ext hv.symm)]
        · intro hj₀; exact absurd (Finset.mem_univ j₀) hj₀
      obtain ⟨u', hu'⟩ := hperm_surj u
      obtain ⟨v', hv'⟩ := hperm_surj v
      have heq : (A * perm) *ᵥ u' = (A * perm) *ᵥ v' := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hu', hv', huv]
      rw [← hu', ← hv', hinj heq]
    have hslice_ae : ∀ᵐ B ∂stdGaussianMatrix d m,
        stdGaussian (EuclideanSpace ℝ (Fin d)) {a₀ | (a₀, B) ∈ S_pair} = 0 := by
      have hB_ae : ∀ᵐ B ∂stdGaussianMatrix d m, Function.Injective B.mulVec := by
        rw [ae_iff]; exact ihm hmd
      filter_upwards [hB_ae] with B hB
      have hslice_sub : {a₀ : EuclideanSpace ℝ (Fin d) | (a₀, B) ∈ S_pair} ⊆
          (LinearMap.range B.toEuclideanLin : Set (EuclideanSpace ℝ (Fin d))) := by
        intro a₀ ha₀
        have hnot : ¬ Function.Injective (recombine (a₀, B)).mulVec :=
          (det_transpose_mul_eq_zero_iff_not_injective _).mp ha₀
        by_contra hnot_mem
        apply hnot
        intro u v huv
        have hdiff : (recombine (a₀, B)) *ᵥ (u - v) = 0 := by
          rw [Matrix.mulVec_sub, huv, sub_self]
        let c : ℝ := (u - v) (Fin.castAdd m 0)
        let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun k ↦ (u - v) (Fin.natAdd 1 k))
        have hlin : c • a₀ + B.toEuclideanLin w = 0 := by
          ext i
          have hi := congrFun hdiff i
          simp only [Matrix.mulVec, dotProduct, recombine, Matrix.of_apply, Pi.zero_apply] at hi
          rw [Fin.sum_univ_add, Fin.sum_univ_one] at hi
          simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, c, w,
            Fin.addCases_left, Fin.addCases_right, mul_comm] using hi
        have hc : c = 0 := by
          by_contra hc0
          apply hnot_mem
          refine ⟨(-c⁻¹) • w, ?_⟩
          have hBa : B.toEuclideanLin w = -(c • a₀) := eq_neg_of_add_eq_zero_right hlin
          rw [map_smul, hBa, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [hc, zero_smul, zero_add] at hlin
        have hw : w = 0 := by
          have hBw : B *ᵥ w.ofLp = B *ᵥ 0 := by
            rw [Matrix.mulVec_zero]
            exact congrArg WithLp.ofLp hlin
          exact WithLp.ofLp_injective 2 (hB hBw)
        ext j
        refine sub_eq_zero.mp ?_
        refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) j
        · fin_cases k; exact hc
        · exact congrFun (congrArg WithLp.ofLp hw) k
      have hdim : Module.finrank ℝ (LinearMap.range B.toEuclideanLin) < d := by
        have hle := (LinearMap.finrank_range_le B.toEuclideanLin).trans_eq
          (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m))
        omega
      exact measure_mono_null hslice_sub (measure_submodule_stdGaussian_eq_zero _ hdim)
    have hprod_zero :
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) S_pair = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      exact (lintegral_congr_ae hslice_ae).trans lintegral_zero
    refine le_antisymm ?_ bot_le
    calc stdGaussianMatrix d (m + 1)
            {A : Matrix (Fin d) (Fin (m + 1)) ℝ | ¬ Function.Injective A.mulVec}
        ≤ stdGaussianMatrix d (m + 1) (φ ⁻¹' S_pair) := measure_mono hsub
      _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) S_pair :=
          hφ_mp.measure_preimage hS_meas.nullMeasurableSet
      _ = 0 := hprod_zero

/-- **Almost-sure positive-definiteness of sketched Gram matrices**: if `G : Matrix (Fin n) κ ℝ`
has injective column action and `Fintype.card κ ≤ d`, then `(P * G)ᵀ * (P * G)` is positive
definite almost surely under `stdGaussianMatrix d n`. -/
theorem measure_not_posDef_transpose_mul_stdGaussianMatrix_eq_zero {d n : ℕ} {κ : Type*}
    [Fintype κ] {G : Matrix (Fin n) κ ℝ} (hG : Function.Injective G.mulVec)
    (hqd : Fintype.card κ ≤ d) :
    stdGaussianMatrix d n {P : Matrix (Fin d) (Fin n) ℝ | ¬ ((P * G)ᵀ * (P * G)).PosDef} = 0 := by
  classical
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range G.toEuclideanLin
  have hGlin_inj : Function.Injective G.toEuclideanLin := fun u v huv ↦
    WithLp.ofLp_injective 2 (hG (congrArg WithLp.ofLp huv))
  have hV_dim : Module.finrank ℝ V = Fintype.card κ := by
    have hker : LinearMap.ker G.toEuclideanLin = ⊥ := LinearMap.ker_eq_bot.mpr hGlin_inj
    have hrn := LinearMap.finrank_range_add_finrank_ker G.toEuclideanLin
    rw [hker, finrank_bot, add_zero, finrank_euclideanSpace] at hrn
    exact hrn
  let q : ℕ := Fintype.card κ
  let b : OrthonormalBasis (Fin q) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hV_dim)
  let Q : Matrix (Fin n) (Fin q) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin n)) i
  have hQQ : Qᵀ * Q = 1 := by
    ext j₁ j₂
    simp only [Q, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    have hinner : ∑ i : Fin n, (b j₁ : EuclideanSpace ℝ (Fin n)) i *
        (b j₂ : EuclideanSpace ℝ (Fin n)) i = ⟪b j₁, b j₂⟫_ℝ := by
      change ∑ i : Fin n, (b j₁ : EuclideanSpace ℝ (Fin n)) i *
        (b j₂ : EuclideanSpace ℝ (Fin n)) i =
        ⟪(b j₁ : EuclideanSpace ℝ (Fin n)), (b j₂ : EuclideanSpace ℝ (Fin n))⟫_ℝ
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, orthonormal_iff_ite.mp b.orthonormal j₁ j₂, Matrix.one_apply]
  let R : Matrix (Fin q) κ ℝ :=
    Matrix.of fun j k ↦ ⟪(b j : EuclideanSpace ℝ (Fin n)),
      G.toEuclideanLin (WithLp.toLp 2 (Pi.single k 1))⟫_ℝ
  have hQR : Q * R = G := by
    ext i k
    have hmem : G.toEuclideanLin (WithLp.toLp 2 (Pi.single k 1)) ∈ V := ⟨_, rfl⟩
    let v : V := ⟨G.toEuclideanLin (WithLp.toLp 2 (Pi.single k 1)), hmem⟩
    have hrepr := b.sum_repr' v
    have hcoe := congrArg (fun x : V ↦ (x : EuclideanSpace ℝ (Fin n)) i) hrepr
    rw [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply] at hcoe
    have hGk : (G.toEuclideanLin (WithLp.toLp 2 (Pi.single k 1))) i = G i k := by
      change (G *ᵥ Pi.single k 1) i = G i k
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
    rw [show (v : EuclideanSpace ℝ (Fin n)) i = G i k from hGk] at hcoe
    rw [← hcoe]
    simp only [Matrix.mul_apply, Q, R, Matrix.of_apply, Submodule.coe_smul_of_tower,
      PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hR_inj : Function.Injective R.mulVec := fun u v huv ↦ hG (by
    rw [← hQR, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, huv])
  have hbad_meas : MeasurableSet
      {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} := by
    have hEq : {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} =
        {A : Matrix (Fin d) (Fin q) ℝ | (Aᵀ * A).det = 0} := by
      ext A; exact (det_transpose_mul_eq_zero_iff_not_injective A).symm
    rw [hEq]
    have hcont_gram : ∀ a b : Fin q,
        Continuous (fun A : Matrix (Fin d) (Fin q) ℝ ↦ (Aᵀ * A) a b) := fun a b ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      fun_prop
    have hcont_det : Continuous (fun A : Matrix (Fin d) (Fin q) ℝ ↦ (Aᵀ * A).det) := by
      simp_rw [Matrix.det_apply]
      fun_prop
    exact (isClosed_eq hcont_det continuous_const).measurableSet
  have hsub : {P : Matrix (Fin d) (Fin n) ℝ | ¬ ((P * G)ᵀ * (P * G)).PosDef} ⊆
      (fun P : Matrix (Fin d) (Fin n) ℝ ↦ P * Q) ⁻¹'
        {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} := by
    intro P hP hPQ_inj
    apply hP
    rw [posDef_transpose_mul_iff_injective]
    intro u v huv
    apply hR_inj
    apply hPQ_inj
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQR]
  have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := d) hQQ
  refine le_antisymm ?_ bot_le
  calc stdGaussianMatrix d n
          {P : Matrix (Fin d) (Fin n) ℝ | ¬ ((P * G)ᵀ * (P * G)).PosDef}
      ≤ stdGaussianMatrix d n ((fun P ↦ P * Q) ⁻¹'
          {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec}) := measure_mono hsub
    _ = stdGaussianMatrix d q {A : Matrix (Fin d) (Fin q) ℝ | ¬ Function.Injective A.mulVec} :=
        hmp.measure_preimage hbad_meas.nullMeasurableSet
    _ = 0 := measure_not_injective_mulVec_stdGaussianMatrix_eq_zero hqd

end AlmostSureFullRank

/-! ### 5. Base-case and subspace-dimension sharpness witnesses -/

section SharpnessWitnesses

/-- **Nontrivial dimension-reducing Gaussian subspace embedding witness**: there exist `1 ≤ d < n`
and a one-dimensional subspace `V ≤ EuclideanSpace ℝ (Fin n)` on which `stdGaussianMatrix d n`
preserves all squared norms within `[1 / 2, 3 / 2]` after `1 / d` normalization with probability at
least `1 / 2`. -/
theorem exists_nontrivial_gaussian_subspace_embedding_witness :
    ∃ (d n : ℕ) (V : Submodule ℝ (EuclideanSpace ℝ (Fin n))),
      1 ≤ d ∧ d < n ∧ Module.finrank ℝ V = 1 ∧
        1 / 2 ≤ (stdGaussianMatrix d n).real
          {P : Matrix (Fin d) (Fin n) ℝ |
            ∀ v ∈ V,
              (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ∧
                (1 / (d : ℝ)) * ‖WithLp.toLp 2 (P *ᵥ v.ofLp)‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2} := by
  let v₀ : EuclideanSpace ℝ (Fin 1001) := EuclideanSpace.single 0 1
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by
    have h1 : v₀ 0 = 0 := by simp [h0]
    simp [v₀] at h1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin 1001)) := ℝ ∙ v₀
  refine ⟨1000, 1001, V, by omega, by omega, finrank_span_singleton hv₀, ?_⟩
  have hge := measureReal_subspace_norm_sq_stdGaussianMatrix_ge 1000
    (ε := 1 / 2) (by norm_num) (by norm_num) V
  rw [finrank_span_singleton hv₀] at hge
  simp only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
    show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] at hge
  refine le_trans ?_ hge
  have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he5 : (36 : ℝ) ≤ Real.exp 5 := by
    have hpow := pow_le_pow_left₀ (by norm_num) he1 5
    have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← exp_natCast_mul]; norm_num
    linarith [show (36 : ℝ) ≤ (5 / 2 : ℝ) ^ 5 by norm_num]
  have hexp_le : Real.exp (-(johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ)) ≤ 1 / 36 := by
    have harg : -(johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ) ≤ -5 := by
      rw [johnsonConst_def]; norm_num
    calc Real.exp (-(johnsonConst / 4) * (1 / 2 : ℝ) ^ 2 * ((1000 : ℕ) : ℝ))
        ≤ Real.exp (-5) := Real.exp_le_exp.mpr harg
      _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
      _ ≤ (36 : ℝ)⁻¹ := inv_anti₀ (by norm_num) he5
      _ = 1 / 36 := by norm_num
  nlinarith

private lemma stdGaussian_norm_sq_starProjection_ge_le {d : ℕ} (hd : 1 ≤ d)
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin d))} (hW : Module.finrank ℝ W = 2) :
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
        {a₀ : EuclideanSpace ℝ (Fin d) | (d : ℝ) / 2 ≤ ‖W.starProjection a₀‖ ^ 2} ≤
      ENNReal.ofReal (4 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun a₀ ↦ ‖W.starProjection a₀‖ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map f = chiSquaredMeasure 2 := by
    simpa only [f, hW, Nat.cast_ofNat] using W.map_norm_sq_starProjection_stdGaussian
  have hf_int_id : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure 2) := by
    simpa using (integrable_rpow_chiSquaredMeasure_iff (by norm_num : (0 : ℝ) < 2) 1).mpr
      (by norm_num)
  have hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    have hmap_int : Integrable (fun x : ℝ ↦ x)
        ((stdGaussian (EuclideanSpace ℝ (Fin d))).map f) := by rwa [hmap]
    exact (integrable_map_measure aestronglyMeasurable_id hf_meas.aemeasurable).mp hmap_int
  have hf_mean : ∫ a₀, f a₀ ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = 2 := by
    calc ∫ a₀, f a₀ ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        = ∫ x, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map f :=
          (integral_map hf_meas.aemeasurable aestronglyMeasurable_id).symm
      _ = ∫ x, x ∂chiSquaredMeasure 2 := by rw [hmap]
      _ = 2 := integral_id_chiSquaredMeasure (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (ae_of_all _ fun a₀ ↦ sq_nonneg (‖W.starProjection a₀‖)) hf_int ((d : ℝ) / 2)
  rw [hf_mean] at hmarkov
  have hreal : (stdGaussian (EuclideanSpace ℝ (Fin d))).real
      {a₀ | (d : ℝ) / 2 ≤ f a₀} ≤ 4 / (d : ℝ) := by rw [le_div_iff₀ hd_pos]; linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma stdGaussian_firstCol_slice_le {d m : ℕ} (hd1 : 1 ≤ d) (hdm : m + 2 = d)
    (B : Matrix (Fin d) (Fin m) ℝ) :
    (stdGaussian (EuclideanSpace ℝ (Fin d)))
        {a₀ : EuclideanSpace ℝ (Fin d) | ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin m)),
          (1 / 2 : ℝ) * (d : ℝ) * (c ^ 2 + ‖u‖ ^ 2) ≤ ‖c • a₀ + B.toEuclideanLin u‖ ^ 2} ≤
      ENNReal.ofReal (4 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
  by_cases hker : LinearMap.ker B.toEuclideanLin = ⊥
  · let R : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range B.toEuclideanLin
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Rᗮ
    have hR_dim : Module.finrank ℝ R = m := by
      have hrn := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
      rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin] at hrn
      exact hrn
    have hW_dim : Module.finrank ℝ W = 2 := by
      have horth := Submodule.finrank_add_finrank_orthogonal R
      rw [hR_dim, finrank_euclideanSpace_fin] at horth
      change Module.finrank ℝ Rᗮ = 2; omega
    have hslice :
        {a₀ : EuclideanSpace ℝ (Fin d) | ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin m)),
          (1 / 2 : ℝ) * (d : ℝ) * (c ^ 2 + ‖u‖ ^ 2) ≤ ‖c • a₀ + B.toEuclideanLin u‖ ^ 2} ⊆
        {a₀ : EuclideanSpace ℝ (Fin d) | (d : ℝ) / 2 ≤ ‖W.starProjection a₀‖ ^ 2} := by
      intro a₀ ha₀
      obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin m), B.toEuclideanLin u = R.starProjection a₀ :=
        Submodule.starProjection_apply_mem R a₀
      have hz_mem : a₀ - R.starProjection a₀ ∈ W := Submodule.sub_starProjection_mem_orthogonal a₀
      have hp_orth : R.starProjection a₀ ∈ Wᗮ :=
        Submodule.le_orthogonal_orthogonal R (Submodule.starProjection_apply_mem R a₀)
      have hW_eq : W.starProjection a₀ = a₀ - R.starProjection a₀ := by
        have h1 := Submodule.starProjection_eq_self_iff.mpr hz_mem
        have h2_mem : W.starProjection (R.starProjection a₀) ∈ W ⊓ Wᗮ :=
          Submodule.mem_inf.mpr ⟨Submodule.starProjection_apply_mem W _, by
            have hdiff := Wᗮ.sub_mem hp_orth
              (Submodule.sub_starProjection_mem_orthogonal (K := W) (R.starProjection a₀))
            simpa only [sub_sub_cancel] using hdiff⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h2_mem
        rw [map_sub, h2_mem, sub_zero] at h1; exact h1
      have htest := ha₀ 1 (-u)
      rw [one_smul, map_neg, hu, ← sub_eq_add_neg, ← hW_eq, one_pow, norm_neg] at htest
      have hdu : 0 ≤ (d : ℝ) * ‖u‖ ^ 2 := mul_nonneg hd_pos.le (sq_nonneg ‖u‖)
      change (d : ℝ) / 2 ≤ ‖W.starProjection a₀‖ ^ 2
      linarith
    exact (measure_mono hslice).trans (stdGaussian_norm_sq_starProjection_ge_le hd1 hW_dim)
  · obtain ⟨u, hu_mem, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hempty :
        {a₀ : EuclideanSpace ℝ (Fin d) | ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin m)),
          (1 / 2 : ℝ) * (d : ℝ) * (c ^ 2 + ‖u‖ ^ 2) ≤ ‖c • a₀ + B.toEuclideanLin u‖ ^ 2} = ∅ := by
      ext a₀
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ha₀
      have htest := ha₀ 0 u
      rw [zero_smul, LinearMap.mem_ker.mp hu_mem, add_zero, norm_zero, zero_pow two_ne_zero,
        zero_add] at htest
      nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hu_ne)]
    rw [hempty, measure_empty]; exact bot_le

/-- **Subspace-dimension sharpness counterexample at `q = d - 1`**: for every `d ≥ 9` and
`n ≥ d - 1`, letting `G : Matrix (Fin n) (Fin (d - 1)) ℝ` embed `ℝ^(d - 1)` onto the first `d - 1`
standard coordinates of `ℝ^n`, the probability under `stdGaussianMatrix d n` that
`(1 / 2) * d * ‖G *ᵥ w‖₂² ≤ ‖(P * G) *ᵥ w‖₂²` holds for all `w : Fin (d - 1) → ℝ` is at most
`4 / d` (in particular strictly below `1 / 2`). -/
theorem measureReal_subspace_embedding_sub_one_le {d n : ℕ} (hd : 9 ≤ d) (hn : d - 1 ≤ n) :
    let G : Matrix (Fin n) (Fin (d - 1)) ℝ := Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
    (stdGaussianMatrix d n).real
        {P : Matrix (Fin d) (Fin n) ℝ |
          ∀ w : Fin (d - 1) → ℝ,
            (1 / 2 : ℝ) * (d : ℝ) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
              ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2} ≤
      4 / (d : ℝ) := by
  intro G
  have hd1 : 1 ≤ d := by omega
  set m : ℕ := d - 2
  have h1m : 1 + m = d - 1 := by omega
  let G' : Matrix (Fin n) (Fin (1 + m)) ℝ := G.submatrix id (Fin.cast h1m)
  have hG'G' : G'ᵀ * G' = 1 := by
    ext j₁ j₂
    simp only [G', G, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.of_apply, Fin.val_cast]
    by_cases hjj : j₁ = j₂
    · subst hjj
      let i₀ : Fin n := ⟨j₁.val, lt_of_lt_of_le (by omega) hn⟩
      rw [Finset.sum_eq_single i₀]
      · simp [i₀]
      · intro i _ hi; simp [show i.val ≠ j₁.val from fun hv ↦ hi (Fin.ext hv)]
      · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
    · rw [Matrix.one_apply_ne hjj]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hval : j₁.val ≠ j₂.val := fun hv ↦ hjj (Fin.ext hv)
      by_cases hi1 : i.val = j₁.val <;> simp [hi1, hval]
  have hG'_norm : ∀ w' : Fin (1 + m) → ℝ,
      ‖WithLp.toLp 2 (G' *ᵥ w')‖ ^ 2 = ‖WithLp.toLp 2 w'‖ ^ 2 := fun w' ↦ by
    have hdot : (G' *ᵥ w') ⬝ᵥ (G' *ᵥ w') = ((G'ᵀ * G') *ᵥ w') ⬝ᵥ w' := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (∑ i : Fin n, (G' *ᵥ w') i ^ 2) = ∑ j : Fin (1 + m), w' j ^ 2
    have h1 : (∑ i : Fin n, (G' *ᵥ w') i ^ 2) = (G' *ᵥ w') ⬝ᵥ (G' *ᵥ w') := by simp [dotProduct, sq]
    have h2 : (∑ j : Fin (1 + m), w' j ^ 2) = w' ⬝ᵥ w' := by simp [dotProduct, sq]
    rw [h1, hdot, hG'G', Matrix.one_mulVec, h2]
  let S_pair : Set (EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ) :=
    {p | ∀ (c : ℝ) (u : EuclideanSpace ℝ (Fin m)),
      (1 / 2 : ℝ) * (d : ℝ) * (c ^ 2 + ‖u‖ ^ 2) ≤ ‖c • p.1 + p.2.toEuclideanLin u‖ ^ 2}
  have hS_meas : MeasurableSet S_pair := by
    have hEq : S_pair = ⋂ (c : ℝ) (u : EuclideanSpace ℝ (Fin m)),
        {p | (1 / 2 : ℝ) * (d : ℝ) * (c ^ 2 + ‖u‖ ^ 2) ≤ ‖c • p.1 + p.2.toEuclideanLin u‖ ^ 2} := by
      ext p; simp [S_pair]
    refine (hEq ▸ isClosed_iInter fun c ↦ isClosed_iInter fun u ↦ isClosed_le continuous_const
      ?_).measurableSet
    have hfn : (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ ↦
          ‖c • p.1 + p.2.toEuclideanLin u‖ ^ 2) =
        fun p ↦ ∑ i : Fin d, (c * p.1 i + ∑ j : Fin m, p.2 i j * u j) ^ 2 := by
      funext p; rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hfn]; fun_prop
  let φ : Matrix (Fin d) (Fin n) ℝ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin m) ℝ :=
    (fun M : Matrix (Fin d) (Fin (1 + m)) ℝ ↦
      (WithLp.toLp 2 (fun i : Fin d ↦ M i (Fin.castAdd m 0)), M.submatrix id (Fin.natAdd 1))) ∘
      fun P : Matrix (Fin d) (Fin n) ℝ ↦ P * G'
  have hφ_mp : MeasurePreserving φ (stdGaussianMatrix d n)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) :=
    (measurePreserving_splitFirstCol_stdGaussianMatrix d m).comp
      (measurePreserving_mul_right_stdGaussianMatrix hG'G')
  have hsub_event :
      {P : Matrix (Fin d) (Fin n) ℝ |
        ∀ w : Fin (d - 1) → ℝ,
          (1 / 2 : ℝ) * (d : ℝ) * ‖WithLp.toLp 2 (G *ᵥ w)‖ ^ 2 ≤
            ‖WithLp.toLp 2 ((P * G) *ᵥ w)‖ ^ 2} ⊆ φ ⁻¹' S_pair := by
    intro P hP c u
    let w' : Fin (1 + m) → ℝ := Fin.addCases (fun _ : Fin 1 ↦ c) u.ofLp
    let w : Fin (d - 1) → ℝ := w' ∘ Fin.cast h1m.symm
    have hGw : G *ᵥ w = G' *ᵥ w' := by
      ext i
      simp only [Matrix.mulVec, dotProduct, G', w, Matrix.submatrix_apply, id_eq,
        Function.comp_apply]
      exact (Equiv.sum_comp (finCongr h1m) _).symm
    have hPw := hP w
    rw [← Matrix.mulVec_mulVec, hGw, hG'_norm] at hPw
    have hw'_norm : ‖WithLp.toLp 2 w'‖ ^ 2 = c ^ 2 + ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      simp only [w', Real.norm_eq_abs, sq_abs, Fin.addCases_left, Fin.addCases_right,
        Fin.sum_univ_one]
      rw [EuclideanSpace.norm_sq_eq]; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hPGw' : WithLp.toLp 2 ((P * G') *ᵥ w') = c • (φ P).1 + (φ P).2.toEuclideanLin u := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, φ, Function.comp_apply,
        Matrix.mulVec, dotProduct]
      rw [Fin.sum_univ_add, Fin.sum_univ_one]
      simp only [w', Fin.addCases_left, Fin.addCases_right, Matrix.submatrix_apply, id_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; ring
    rw [hw'_norm, Matrix.mulVec_mulVec] at hPw
    rwa [← hPGw']
  have hprod_le : ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)) S_pair ≤
      ENNReal.ofReal (4 / (d : ℝ)) := by
    rw [Measure.prod_apply_symm hS_meas]
    exact (lintegral_mono fun B ↦ stdGaussian_firstCol_slice_le hd1 (by omega) B).trans_eq (by simp)
  calc (stdGaussianMatrix d n).real _
      ≤ (stdGaussianMatrix d n).real (φ ⁻¹' S_pair) :=
        measureReal_mono hsub_event (measure_ne_top _ _)
    _ = ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussianMatrix d m)).real S_pair :=
        hφ_mp.measureReal_preimage hS_meas.nullMeasurableSet
    _ ≤ (ENNReal.ofReal (4 / (d : ℝ))).toReal := by
        rw [measureReal_def]; exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
    _ = 4 / (d : ℝ) := ENNReal.toReal_ofReal (by positivity)

end SharpnessWitnesses

end ProbabilityTheory
