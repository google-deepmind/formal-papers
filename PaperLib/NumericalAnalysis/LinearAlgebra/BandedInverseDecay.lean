module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Dist

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exponential Off-Diagonal Decay for Inverses of Stage-Banded Matrices

This module develops Demko-type exponential off-diagonal decay estimates for inverses of
stage-banded real matrices, following S. Demko (*Math. Comp.* 31(139), 1977, 756--765) and
S. Demko, W. F. Moss, and P. W. Smith (*Math. Comp.* 43(168), 1984, 491--499).

Given a finite index type `ι` equipped with a stage map `stage : ι → ℕ`, a matrix `A : Matrix ι ι R`
has *stage bandwidth* `w` if `A i j = 0` whenever `Nat.dist (stage i) (stage j) > w`. Orthogonal
stage projections `stageProj stage k` restrict Euclidean vectors to coordinates at stage `k`.
Using a scaled Neumann series residual identity together with the spectral operator-norm bound for
real symmetric matrices, we establish:

- Exponential off-diagonal decay of `B⁻¹` for symmetric positive-definite stage-banded matrices `B`
  with spectral bounds `0 < a < b`.
- Exponential off-diagonal decay of `A⁻¹` for general (possibly indefinite) symmetric invertible
  stage-banded matrices `A` via reduction to the normal matrix `A * A`, with dimension-independent
  decay rate `Matrix.expDecayRate` and prefactor `Matrix.expDecayConst`.

All results are proved under standard Lean axioms.

## Main declarations

- `Matrix.HasStageBandwidth`, `Matrix.hasStageBandwidth_def`, `Matrix.hasStageBandwidth_iff`,
  `Matrix.hasStageBandwidth_zero`, `Matrix.hasStageBandwidth_one`,
  `Matrix.HasStageBandwidth.mono`, `Matrix.HasStageBandwidth.add`, `Matrix.HasStageBandwidth.neg`,
  `Matrix.HasStageBandwidth.sub`, `Matrix.HasStageBandwidth.smul`,
  `Matrix.HasStageBandwidth.transpose`, `Matrix.HasStageBandwidth.mul`,
  `Matrix.HasStageBandwidth.pow`, `Matrix.HasStageBandwidth.finset_sum`.
- `Matrix.stageProj`, `Matrix.stageProj_def`, `Matrix.stageProj_apply_ofLp`,
  `Matrix.norm_stageProj_le`, `Matrix.stageProj_mulVec_eq_zero_of_support`,
  `Matrix.sum_stageProj_eq_self`, `Matrix.sum_norm_sq_stageProj_eq`.
- `Matrix.l2_opNorm_le_of_isSymm_abs_inner_le`, `Matrix.inv_sub_neumannSum`.
- `Matrix.norm_stageProj_inv_mulVec_le_of_posDef`.
- `Matrix.expDecayRate`, `Matrix.expDecayRate_def`, `Matrix.expDecayRate_pos`,
  `Matrix.expDecayRate_lt_one`, `Matrix.expDecayConst`, `Matrix.expDecayConst_def`,
  `Matrix.expDecayConst_pos`, `Matrix.norm_stageProj_inv_mulVec_le_of_isSymm`.

## References

* Luke Bhan, Michael W. Mahoney, Sen Na, *An Adaptive, Parallel, and Inexact Newton Method for
  Large-scale Nonlinear Optimal Control*, arXiv:2609.33206 (2026) (source licensed under CC BY
  4.0).
-/

public section

open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Matrix

/-! ### Stage-banded matrices -/

section StageBandwidth

/-- A square matrix `A` has stage bandwidth `w` relative to a stage assignment `stage : ι → ℕ`
if every entry `A i j` vanishes whenever `Nat.dist (stage i) (stage j) > w`. -/
def HasStageBandwidth {ι R : Type*} [Zero R] (stage : ι → ℕ) (w : ℕ)
    (A : Matrix ι ι R) : Prop :=
  ∀ i j : ι, w < Nat.dist (stage i) (stage j) → A i j = 0

/-- Definitional unfolding of `Matrix.HasStageBandwidth`. -/
theorem hasStageBandwidth_def {ι R : Type*} [Zero R] (stage : ι → ℕ) (w : ℕ)
    (A : Matrix ι ι R) :
    A.HasStageBandwidth stage w =
      (∀ i j : ι, w < Nat.dist (stage i) (stage j) → A i j = 0) := by
  rw [HasStageBandwidth]

/-- Entrywise characterization of `Matrix.HasStageBandwidth`. -/
theorem hasStageBandwidth_iff {ι R : Type*} [Zero R] (stage : ι → ℕ) (w : ℕ)
    (A : Matrix ι ι R) :
    A.HasStageBandwidth stage w ↔
      ∀ i j : ι, w < Nat.dist (stage i) (stage j) → A i j = 0 :=
  Iff.rfl

/-- The zero matrix has arbitrary stage bandwidth `w`. -/
theorem hasStageBandwidth_zero {ι R : Type*} [Zero R] (stage : ι → ℕ) (w : ℕ) :
    (0 : Matrix ι ι R).HasStageBandwidth stage w :=
  fun _ _ _ ↦ rfl

/-- The identity matrix has arbitrary stage bandwidth `w`. -/
theorem hasStageBandwidth_one {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    (stage : ι → ℕ) (w : ℕ) :
    (1 : Matrix ι ι R).HasStageBandwidth stage w := by
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    simp at hij
  exact one_apply_ne hne

/-- Stage bandwidth is monotone in the bandwidth parameter. -/
theorem HasStageBandwidth.mono {ι R : Type*} [Zero R] {stage : ι → ℕ} {w₁ w₂ : ℕ}
    {A : Matrix ι ι R} (hA : A.HasStageBandwidth stage w₁) (hw : w₁ ≤ w₂) :
    A.HasStageBandwidth stage w₂ :=
  fun i j hij ↦ hA i j (lt_of_le_of_lt hw hij)

/-- The sum of two matrices of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.add {ι R : Type*} [AddZeroClass R] {stage : ι → ℕ} {w : ℕ}
    {A B : Matrix ι ι R} (hA : A.HasStageBandwidth stage w)
    (hB : B.HasStageBandwidth stage w) :
    (A + B).HasStageBandwidth stage w := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- The negation of a matrix of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.neg {ι R : Type*} [NegZeroClass R] {stage : ι → ℕ} {w : ℕ}
    {A : Matrix ι ι R} (hA : A.HasStageBandwidth stage w) :
    (-A).HasStageBandwidth stage w := by
  intro i j hij
  simp [hA i j hij]

/-- The difference of two matrices of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.sub {ι R : Type*} [SubNegZeroMonoid R] {stage : ι → ℕ} {w : ℕ}
    {A B : Matrix ι ι R} (hA : A.HasStageBandwidth stage w)
    (hB : B.HasStageBandwidth stage w) :
    (A - B).HasStageBandwidth stage w := by
  intro i j hij
  simp [hA i j hij, hB i j hij]

/-- A scalar multiple of a matrix of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.smul {ι S R : Type*} [Zero R] [SMulZeroClass S R] {stage : ι → ℕ}
    {w : ℕ} (c : S) {A : Matrix ι ι R} (hA : A.HasStageBandwidth stage w) :
    (c • A).HasStageBandwidth stage w := by
  intro i j hij
  simp [hA i j hij]

/-- The transpose of a matrix of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.transpose {ι R : Type*} [Zero R] {stage : ι → ℕ} {w : ℕ}
    {A : Matrix ι ι R} (hA : A.HasStageBandwidth stage w) :
    Aᵀ.HasStageBandwidth stage w :=
  fun i j hij ↦ hA j i (by rwa [Nat.dist_comm])

/-- The product of matrices of stage bandwidths `w₁` and `w₂` has stage bandwidth `w₁ + w₂`. -/
theorem HasStageBandwidth.mul {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    {stage : ι → ℕ} {w₁ w₂ : ℕ} {A B : Matrix ι ι R}
    (hA : A.HasStageBandwidth stage w₁) (hB : B.HasStageBandwidth stage w₂) :
    (A * B).HasStageBandwidth stage (w₁ + w₂) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hik : w₁ < Nat.dist (stage i) (stage k)
  · rw [hA i k hik, zero_mul]
  · have hkj : w₂ < Nat.dist (stage k) (stage j) := by
      have htri := Nat.dist.triangle_inequality (stage i) (stage k) (stage j)
      omega
    rw [hB k j hkj, mul_zero]

/-- The `r`-th power of a matrix of stage bandwidth `w` has stage bandwidth `r * w`. -/
theorem HasStageBandwidth.pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]
    {stage : ι → ℕ} {w : ℕ} {A : Matrix ι ι R}
    (hA : A.HasStageBandwidth stage w) (r : ℕ) :
    (A ^ r).HasStageBandwidth stage (r * w) := by
  induction r with
  | zero =>
    simpa using hasStageBandwidth_one (R := R) stage 0
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hA

/-- A finite sum of matrices of stage bandwidth `w` has stage bandwidth `w`. -/
theorem HasStageBandwidth.finset_sum {ι κ R : Type*} [AddCommMonoid R]
    {stage : ι → ℕ} {w : ℕ} (s : Finset κ) (f : κ → Matrix ι ι R)
    (hf : ∀ r ∈ s, (f r).HasStageBandwidth stage w) :
    (∑ r ∈ s, f r).HasStageBandwidth stage w := by
  intro i j hij
  rw [Matrix.sum_apply]
  exact Finset.sum_eq_zero fun r hr ↦ hf r hr i j hij

end StageBandwidth

/-! ### Orthogonal stage projections -/

section StageProj

/-- Orthogonal coordinate projection onto the indices at stage `k` in `EuclideanSpace ℝ ι`. -/
def stageProj {ι : Type*} (stage : ι → ℕ) (k : ℕ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 fun i ↦ if stage i = k then v.ofLp i else 0
  map_add' v w := by
    ext i
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := by
    ext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- Definitional formula for applying `Matrix.stageProj`. -/
theorem stageProj_def {ι : Type*} (stage : ι → ℕ) (k : ℕ) (v : EuclideanSpace ℝ ι) :
    stageProj stage k v = WithLp.toLp 2 fun i ↦ if stage i = k then v.ofLp i else 0 := by
  simp only [stageProj, LinearMap.coe_mk, AddHom.coe_mk]

/-- Coordinatewise evaluation of `Matrix.stageProj`. -/
@[simp]
theorem stageProj_apply_ofLp {ι : Type*} (stage : ι → ℕ) (k : ℕ)
    (v : EuclideanSpace ℝ ι) (i : ι) :
    (stageProj stage k v).ofLp i = if stage i = k then v.ofLp i else 0 := by
  rw [stageProj_def, WithLp.ofLp_toLp]

/-- Stage projection is nonexpansive in the Euclidean norm. -/
theorem norm_stageProj_le {ι : Type*} [Fintype ι] (stage : ι → ℕ) (k : ℕ)
    (v : EuclideanSpace ℝ ι) :
    ‖stageProj stage k v‖ ≤ ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [stageProj_apply_ofLp]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_pow (by norm_num)]
    exact sq_nonneg _

/-- If `A` has stage bandwidth `w` and `v` is supported on stage `k`, then `A v` has zero
projection onto every stage `j` at distance greater than `w` from `k`. -/
theorem stageProj_mulVec_eq_zero_of_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    {stage : ι → ℕ} {w j k : ℕ} {A : Matrix ι ι ℝ} (hA : A.HasStageBandwidth stage w)
    {v : EuclideanSpace ℝ ι} (hv : ∀ i : ι, stage i ≠ k → v.ofLp i = 0)
    (hdist : w < Nat.dist j k) :
    stageProj stage j (A.toEuclideanLin v) = 0 := by
  ext i
  simp only [stageProj_apply_ofLp, WithLp.ofLp_zero, Pi.zero_apply]
  split_ifs with hi
  · change (A *ᵥ v.ofLp) i = 0
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : stage l = k
    · have hAil : A i l = 0 := hA i l (by rwa [hi, hl])
      rw [hAil, zero_mul]
    · rw [hv l hl, mul_zero]
  · rfl

/-- Summing stage projections over any finite set containing all occurring stages recovers `v`. -/
theorem sum_stageProj_eq_self {ι : Type*} (stage : ι → ℕ) (s : Finset ℕ)
    (hs : ∀ i : ι, stage i ∈ s) (v : EuclideanSpace ℝ ι) :
    ∑ k ∈ s, stageProj stage k v = v := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [hs i]

/-- Pythagorean decomposition of the squared Euclidean norm across stages. -/
theorem sum_norm_sq_stageProj_eq {ι : Type*} [Fintype ι] (stage : ι → ℕ) (s : Finset ℕ)
    (hs : ∀ i : ι, stage i ∈ s) (v : EuclideanSpace ℝ ι) :
    ∑ k ∈ s, ‖stageProj stage k v‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, stageProj_apply_ofLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : ∀ k ∈ s, ‖if stage i = k then v.ofLp i else 0‖ ^ 2 =
      if stage i = k then ‖v.ofLp i‖ ^ 2 else 0 := fun k _ ↦ by
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  simp [hs i]

end StageProj

/-! ### Symmetric operator norm bound and Neumann residual identity -/

section SpectralAndNeumann

/-- A real symmetric matrix whose Rayleigh quotient is bounded in absolute value by `q` has
Euclidean operator norm at most `q`. -/
theorem l2_opNorm_le_of_isSymm_abs_inner_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ v : EuclideanSpace ℝ ι, |⟪v, M.toEuclideanLin v⟫_ℝ| ≤ q * ‖v‖ ^ 2) :
    ‖M‖ ≤ q := by
  have hH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  rw [hH.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hq).2 fun i ↦ ?_
  let v : EuclideanSpace ℝ ι := hH.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
  have hv_eig : M.toEuclideanLin v = hH.eigenvalues i • v := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_smul, v] using hH.mulVec_eigenvectorBasis i
  have hinner : ⟪v, M.toEuclideanLin v⟫_ℝ = hH.eigenvalues i := by
    rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  rw [Real.norm_eq_abs, ← hinner]
  simpa [hv_norm] using h v

private lemma one_sub_mul_geom_sum_matrix {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (M : Matrix ι ι R) (d : ℕ) :
    (1 - M) * ∑ r ∈ Finset.range (d + 1), M ^ r = 1 - M ^ (d + 1) := by
  induction d with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
    abel

/-- Exact algebraic residual identity for the truncated scaled Neumann series of an invertible
matrix `B`. -/
theorem inv_sub_neumannSum {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    {B : Matrix ι ι R} (hB : IsUnit B) (c : R) (d : ℕ) :
    B⁻¹ - c • ∑ r ∈ Finset.range (d + 1), (1 - c • B) ^ r =
      B⁻¹ * (1 - c • B) ^ (d + 1) := by
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  set M : Matrix ι ι R := 1 - c • B
  set S : Matrix ι ι R := ∑ r ∈ Finset.range (d + 1), M ^ r
  have hmul : B * (B⁻¹ - c • S) = M ^ (d + 1) := by
    have h1 : (1 - M) = c • B := by
      simp [M]
    calc
      B * (B⁻¹ - c • S) = B * B⁻¹ - B * (c • S) := mul_sub _ _ _
      _ = 1 - (c • B) * S := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_smul, Matrix.smul_mul]
      _ = 1 - (1 - M) * S := by rw [← h1]
      _ = 1 - (1 - M ^ (d + 1)) := by rw [one_sub_mul_geom_sum_matrix M d]
      _ = M ^ (d + 1) := by abel
  calc
    B⁻¹ - c • S = (B⁻¹ * B) * (B⁻¹ - c • S) := by
      rw [Matrix.nonsing_inv_mul _ hdet, one_mul]
    _ = B⁻¹ * (B * (B⁻¹ - c • S)) := Matrix.mul_assoc _ _ _
    _ = B⁻¹ * M ^ (d + 1) := by rw [hmul]

end SpectralAndNeumann

/-! ### Exponential off-diagonal decay for SPD stage-banded matrices -/

section PosDefDecay

private lemma isUnit_and_l2_opNorm_inv_le_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB_symm : B.IsSymm) {a : ℝ} (ha : 0 < a)
    (hlo : ∀ v : EuclideanSpace ℝ ι, a * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ) :
    IsUnit B ∧ ‖B⁻¹‖ ≤ a⁻¹ := by
  have hH : B.IsHermitian := isHermitian_iff_isSymm.mpr hB_symm
  have hdet_ne : B.det ≠ 0 := by
    rw [hH.det_eq_prod_eigenvalues]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    let v : EuclideanSpace ℝ ι := hH.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hH.eigenvectorBasis.norm_eq_one i
    have hv_eig : B.toEuclideanLin v = hH.eigenvalues i • v := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_smul, v] using hH.mulVec_eigenvectorBasis i
    have hge : a ≤ hH.eigenvalues i := by
      have hv := hlo v
      rw [hv_eig, inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow,
        mul_one, mul_one] at hv
      exact hv
    simpa using (lt_of_lt_of_le ha hge).ne'
  have hB_unit : IsUnit B := (isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
  refine ⟨hB_unit, ?_⟩
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  set v : EuclideanSpace ℝ ι := toEuclideanCLM (𝕜 := ℝ) B⁻¹ u
  have hBv : B.toEuclideanLin v = u := by
    have hmul : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB_unit)
    rw [show v = B⁻¹.toEuclideanLin u from toEuclideanCLM_apply B⁻¹ u]
    have hcomp : B.toEuclideanLin (B⁻¹.toEuclideanLin u) = (B * B⁻¹).toEuclideanLin u := by
      simp [toEuclideanLin, toLpLin_mul_same]
    rw [hcomp, hmul, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hcs : a * ‖v‖ ^ 2 ≤ ‖v‖ * ‖u‖ := by
    calc
      a * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ := hlo v
      _ = ⟪v, u⟫_ℝ := by rw [hBv]
      _ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm v u
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmul_le : a * ‖v‖ ≤ ‖u‖ := by
      have : (a * ‖v‖) * ‖v‖ ≤ ‖u‖ * ‖v‖ := by
        calc
          (a * ‖v‖) * ‖v‖ = a * ‖v‖ ^ 2 := by ring
          _ ≤ ‖v‖ * ‖u‖ := hcs
          _ = ‖u‖ * ‖v‖ := mul_comm _ _
      exact le_of_mul_le_mul_right this hv_pos
    calc
      ‖v‖ = a⁻¹ * (a * ‖v‖) := by field_simp
      _ ≤ a⁻¹ * ‖u‖ := mul_le_mul_of_nonneg_left hmul_le (by positivity)

private lemma norm_toEuclideanLin_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [← toEuclideanCLM_apply A v, cstar_norm_def]
  exact (toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v

/-- Demko's exponential off-diagonal decay estimate for the inverse of a symmetric
positive-definite stage-banded matrix `B` with spectral bounds `0 < a < b`. -/
theorem norm_stageProj_inv_mulVec_le_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {stage : ι → ℕ} {w : ℕ} (hw : 0 < w) {B : Matrix ι ι ℝ}
    (hB_symm : B.IsSymm) (hB_bw : B.HasStageBandwidth stage w)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hlo : ∀ v : EuclideanSpace ℝ ι, a * ‖v‖ ^ 2 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ)
    (hhi : ∀ v : EuclideanSpace ℝ ι, ⟪v, B.toEuclideanLin v⟫_ℝ ≤ b * ‖v‖ ^ 2)
    (j k : ℕ) {v : EuclideanSpace ℝ ι} (hv : ∀ i : ι, stage i ≠ k → v.ofLp i = 0) :
    ‖stageProj stage j (B⁻¹.toEuclideanLin v)‖ ≤
      a⁻¹ * (((b - a) / (b + a)) ^ ((w : ℝ)⁻¹)) ^ Nat.dist j k * ‖v‖ := by
  obtain ⟨hB_unit, hB_inv_norm⟩ := isUnit_and_l2_opNorm_inv_le_of_posDef hB_symm ha hlo
  set q : ℝ := (b - a) / (b + a)
  set ρ : ℝ := q ^ ((w : ℝ)⁻¹)
  have hba_pos : 0 < b + a := by linarith
  have hq_pos : 0 < q := div_pos (by linarith) hba_pos
  have hq_lt_one : q < 1 := (div_lt_one hba_pos).mpr (by linarith)
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_lt_one : ρ < 1 := Real.rpow_lt_one hq_pos.le hq_lt_one (inv_pos.mpr hw_pos)
  by_cases hjk : j = k
  · subst hjk
    simp only [Nat.dist_self, pow_zero, mul_one]
    calc
      ‖stageProj stage j (B⁻¹.toEuclideanLin v)‖ ≤ ‖B⁻¹.toEuclideanLin v‖ :=
        norm_stageProj_le stage j _
      _ ≤ ‖B⁻¹‖ * ‖v‖ := norm_toEuclideanLin_le_l2_opNorm B⁻¹ v
      _ ≤ a⁻¹ * ‖v‖ := mul_le_mul_of_nonneg_right hB_inv_norm (norm_nonneg v)
  · have hdist_pos : 0 < Nat.dist j k := Nat.dist_pos_of_ne hjk
    set c : ℝ := 2 / (b + a)
    set M : Matrix ι ι ℝ := 1 - c • B
    set d : ℕ := (Nat.dist j k - 1) / w
    set P : Matrix ι ι ℝ := c • ∑ r ∈ Finset.range (d + 1), M ^ r
    have hM_symm : M.IsSymm := by
      simp [M, Matrix.IsSymm, transpose_sub, transpose_one, transpose_smul, hB_symm.eq]
    have hM_norm : ‖M‖ ≤ q := by
      refine l2_opNorm_le_of_isSymm_abs_inner_le hM_symm hq_pos.le fun u ↦ ?_
      have hMu : M.toEuclideanLin u = u - c • B.toEuclideanLin u := by
        simp [M, toEuclideanLin, toLpLin_one]
      have hinner : ⟪u, M.toEuclideanLin u⟫_ℝ = ‖u‖ ^ 2 - c * ⟪u, B.toEuclideanLin u⟫_ℝ := by
        rw [hMu, inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_right]
      have hc_nonneg : 0 ≤ c := by positivity
      have hlo_u := hlo u
      have hhi_u := hhi u
      have h1 : 1 - c * a = q := by
        dsimp only [c, q]
        field_simp
        ring
      have h2 : 1 - c * b = -q := by
        dsimp only [c, q]
        field_simp
        ring
      rw [hinner, abs_le]
      constructor
      · calc
          -(q * ‖u‖ ^ 2) = (1 - c * b) * ‖u‖ ^ 2 := by rw [h2]; ring
          _ = ‖u‖ ^ 2 - c * (b * ‖u‖ ^ 2) := by ring
          _ ≤ ‖u‖ ^ 2 - c * ⟪u, B.toEuclideanLin u⟫_ℝ := by
            linarith [mul_le_mul_of_nonneg_left hhi_u hc_nonneg]
      · calc
          ‖u‖ ^ 2 - c * ⟪u, B.toEuclideanLin u⟫_ℝ ≤ ‖u‖ ^ 2 - c * (a * ‖u‖ ^ 2) := by
            linarith [mul_le_mul_of_nonneg_left hlo_u hc_nonneg]
          _ = (1 - c * a) * ‖u‖ ^ 2 := by ring
          _ = q * ‖u‖ ^ 2 := by rw [h1]
    have hM_bw : M.HasStageBandwidth stage w :=
      (hasStageBandwidth_one stage w).sub (hB_bw.smul c)
    have hP_bw : P.HasStageBandwidth stage (d * w) := by
      refine (HasStageBandwidth.finset_sum _ _ fun r hr ↦ ?_).smul c
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact (hM_bw.pow r).mono (Nat.mul_le_mul_right w hrd)
    have hdw_lt : d * w < Nat.dist j k := by
      have h1 : d * w ≤ Nat.dist j k - 1 := Nat.div_mul_le_self (Nat.dist j k - 1) w
      omega
    have hdw_ge : Nat.dist j k ≤ (d + 1) * w := by
      have h1 : Nat.dist j k - 1 < (d + 1) * w := by
        simpa [d, add_mul, one_mul] using Nat.lt_div_mul_add (a := Nat.dist j k - 1) hw
      omega
    have hP_zero : stageProj stage j (P.toEuclideanLin v) = 0 :=
      stageProj_mulVec_eq_zero_of_support hP_bw hv hdw_lt
    have hsub_eq : stageProj stage j (B⁻¹.toEuclideanLin v) =
        stageProj stage j ((B⁻¹ * M ^ (d + 1)).toEuclideanLin v) := by
      have hres : B⁻¹ - P = B⁻¹ * M ^ (d + 1) := inv_sub_neumannSum hB_unit c d
      rw [← hres, map_sub, LinearMap.sub_apply, map_sub, hP_zero, sub_zero]
    have hρ_pow_w : ρ ^ w = q := by
      dsimp only [ρ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, inv_mul_cancel₀ hw_pos.ne',
        Real.rpow_one]
    have hq_pow_le : q ^ (d + 1) ≤ ρ ^ Nat.dist j k := by
      calc
        q ^ (d + 1) = (ρ ^ w) ^ (d + 1) := by rw [hρ_pow_w]
        _ = ρ ^ ((d + 1) * w) := by rw [← pow_mul, mul_comm]
        _ ≤ ρ ^ Nat.dist j k := pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hdw_ge
    calc
      ‖stageProj stage j (B⁻¹.toEuclideanLin v)‖
          = ‖stageProj stage j ((B⁻¹ * M ^ (d + 1)).toEuclideanLin v)‖ := by rw [hsub_eq]
      _ ≤ ‖(B⁻¹ * M ^ (d + 1)).toEuclideanLin v‖ := norm_stageProj_le stage j _
      _ ≤ ‖B⁻¹ * M ^ (d + 1)‖ * ‖v‖ := norm_toEuclideanLin_le_l2_opNorm _ v
      _ ≤ (‖B⁻¹‖ * ‖M ^ (d + 1)‖) * ‖v‖ := by
        gcongr
        exact l2_opNorm_mul B⁻¹ (M ^ (d + 1))
      _ ≤ (a⁻¹ * ‖M‖ ^ (d + 1)) * ‖v‖ := by
        gcongr
        exact norm_pow_le' M (Nat.succ_pos d)
      _ ≤ (a⁻¹ * q ^ (d + 1)) * ‖v‖ := by
        gcongr
      _ ≤ a⁻¹ * ρ ^ Nat.dist j k * ‖v‖ := by
        gcongr

end PosDefDecay

/-! ### Exponential off-diagonal decay for general symmetric invertible matrices -/

section SymmDecay

/-- Dimension-independent exponential decay rate for inverses of symmetric invertible
stage-banded matrices with bandwidth `w`, operator norm bound `M`, and inverse norm bound `K`. -/
noncomputable def expDecayRate (w : ℕ) (M K : ℝ) : ℝ :=
  ((max (M ^ 2) (K⁻¹ ^ 2) + 1 - K⁻¹ ^ 2) /
    (max (M ^ 2) (K⁻¹ ^ 2) + 1 + K⁻¹ ^ 2)) ^ ((2 * (w : ℝ))⁻¹)

/-- Definitional formula for `Matrix.expDecayRate`. -/
theorem expDecayRate_def (w : ℕ) (M K : ℝ) :
    expDecayRate w M K =
      ((max (M ^ 2) (K⁻¹ ^ 2) + 1 - K⁻¹ ^ 2) /
        (max (M ^ 2) (K⁻¹ ^ 2) + 1 + K⁻¹ ^ 2)) ^ ((2 * (w : ℝ))⁻¹) := by
  rw [expDecayRate]

/-- `Matrix.expDecayRate` is strictly positive whenever `0 < K`. -/
theorem expDecayRate_pos (w : ℕ) (M : ℝ) {K : ℝ} (hK : 0 < K) :
    0 < expDecayRate w M K := by
  rw [expDecayRate_def]
  have ha : 0 < K⁻¹ ^ 2 := by positivity
  have hab : K⁻¹ ^ 2 < max (M ^ 2) (K⁻¹ ^ 2) + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- `Matrix.expDecayRate` is strictly less than `1` whenever `0 < w` and `0 < K`. -/
theorem expDecayRate_lt_one {w : ℕ} (hw : 0 < w) (M : ℝ) {K : ℝ} (hK : 0 < K) :
    expDecayRate w M K < 1 := by
  rw [expDecayRate_def]
  have ha : 0 < K⁻¹ ^ 2 := by positivity
  have hab : K⁻¹ ^ 2 < max (M ^ 2) (K⁻¹ ^ 2) + 1 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hden : 0 < max (M ^ 2) (K⁻¹ ^ 2) + 1 + K⁻¹ ^ 2 := by linarith
  have hq_nonneg : 0 ≤ (max (M ^ 2) (K⁻¹ ^ 2) + 1 - K⁻¹ ^ 2) /
      (max (M ^ 2) (K⁻¹ ^ 2) + 1 + K⁻¹ ^ 2) := div_nonneg (by linarith) hden.le
  have hq_lt : (max (M ^ 2) (K⁻¹ ^ 2) + 1 - K⁻¹ ^ 2) /
      (max (M ^ 2) (K⁻¹ ^ 2) + 1 + K⁻¹ ^ 2) < 1 := (div_lt_one hden).mpr (by linarith)
  have hexp : 0 < (2 * (w : ℝ))⁻¹ := by
    have : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
    positivity
  exact Real.rpow_lt_one hq_nonneg hq_lt hexp

/-- Dimension-independent exponential decay prefactor for inverses of symmetric invertible
stage-banded matrices with bandwidth `w`, operator norm bound `M`, and inverse norm bound `K`. -/
noncomputable def expDecayConst (w : ℕ) (M K : ℝ) : ℝ :=
  (2 * (w : ℝ) + 1) * K ^ 2 * M * (expDecayRate w M K)⁻¹ ^ w

/-- Definitional formula for `Matrix.expDecayConst`. -/
theorem expDecayConst_def (w : ℕ) (M K : ℝ) :
    expDecayConst w M K =
      (2 * (w : ℝ) + 1) * K ^ 2 * M * (expDecayRate w M K)⁻¹ ^ w := by
  rw [expDecayConst]

/-- `Matrix.expDecayConst` is strictly positive whenever `0 < M` and `0 < K`. -/
theorem expDecayConst_pos (w : ℕ) {M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    0 < expDecayConst w M K := by
  rw [expDecayConst_def]
  have hρ : 0 < expDecayRate w M K := expDecayRate_pos w M hK
  have hw : (0 : ℝ) < 2 * (w : ℝ) + 1 := by positivity
  positivity

private lemma nat_dist_gt_of_not_mem_Icc {n k w : ℕ} (h : n ∉ Finset.Icc (k - w) (k + w)) :
    w < Nat.dist n k := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at h
  rcases le_total n k with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hle]
    omega

private lemma nat_dist_le_of_mem_Icc {l k w : ℕ} (h : l ∈ Finset.Icc (k - w) (k + w)) :
    Nat.dist l k ≤ w := by
  rw [Finset.mem_Icc] at h
  rcases le_total l k with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    omega
  · rw [Nat.dist_eq_sub_of_le_right hle]
    omega

/-- Exponential off-diagonal decay for the inverse of a general (possibly indefinite) symmetric
invertible stage-banded matrix `A`, reduced to the SPD normal matrix `A * A`. -/
theorem norm_stageProj_inv_mulVec_le_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {stage : ι → ℕ} {w : ℕ} (hw : 0 < w) {A : Matrix ι ι ℝ}
    (hA_symm : A.IsSymm) (hA_unit : IsUnit A) (hA_bw : A.HasStageBandwidth stage w)
    {M K : ℝ} (hM_pos : 0 < M) (hK_pos : 0 < K) (hM : ‖A‖ ≤ M) (hK : ‖A⁻¹‖ ≤ K)
    (j k : ℕ) {v : EuclideanSpace ℝ ι} (hv : ∀ i : ι, stage i ≠ k → v.ofLp i = 0) :
    ‖stageProj stage j (A⁻¹.toEuclideanLin v)‖ ≤
      expDecayConst w M K * (expDecayRate w M K) ^ Nat.dist j k * ‖v‖ := by
  set B : Matrix ι ι ℝ := A * A
  set a : ℝ := K⁻¹ ^ 2
  set b : ℝ := max (M ^ 2) a + 1
  set ρ : ℝ := expDecayRate w M K
  have hB_symm : B.IsSymm := by
    simp [B, Matrix.IsSymm, transpose_mul, hA_symm.eq]
  have hB_bw : B.HasStageBandwidth stage (2 * w) := by
    rw [two_mul]
    exact hA_bw.mul hA_bw
  have h2w : 0 < 2 * w := by omega
  have ha_pos : 0 < a := by positivity
  have hab : a < b := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hA_det : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA_unit
  have hB_quad : ∀ u : EuclideanSpace ℝ ι,
      ⟪u, B.toEuclideanLin u⟫_ℝ = ‖A.toEuclideanLin u‖ ^ 2 := by
    intro u
    have hinner := A.inner_toEuclideanLin_toEuclideanLin (1 : Matrix ι ι ℝ) u
    have hAh : Aᴴ * (1 : Matrix ι ι ℝ) * A = B := by
      rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hA_symm.eq]
    rw [hAh, toEuclideanLin, toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hinner
    exact hinner.symm
  have hlo : ∀ u : EuclideanSpace ℝ ι, a * ‖u‖ ^ 2 ≤ ⟪u, B.toEuclideanLin u⟫_ℝ := by
    intro u
    rw [hB_quad u]
    have hu_eq : u = A⁻¹.toEuclideanLin (A.toEuclideanLin u) := by
      have hcomp : A⁻¹.toEuclideanLin (A.toEuclideanLin u) = (A⁻¹ * A).toEuclideanLin u := by
        simp [toEuclideanLin, toLpLin_mul_same]
      rw [hcomp, Matrix.nonsing_inv_mul _ hA_det, toEuclideanLin, toLpLin_one, LinearMap.id_apply]
    have hu_le : ‖u‖ ≤ K * ‖A.toEuclideanLin u‖ := by
      calc
        ‖u‖ = ‖A⁻¹.toEuclideanLin (A.toEuclideanLin u)‖ := by rw [← hu_eq]
        _ ≤ ‖A⁻¹‖ * ‖A.toEuclideanLin u‖ := norm_toEuclideanLin_le_l2_opNorm A⁻¹ _
        _ ≤ K * ‖A.toEuclideanLin u‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    have hKinv_le : K⁻¹ * ‖u‖ ≤ ‖A.toEuclideanLin u‖ := by
      calc
        K⁻¹ * ‖u‖ ≤ K⁻¹ * (K * ‖A.toEuclideanLin u‖) :=
          mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = ‖A.toEuclideanLin u‖ := by field_simp
    calc
      a * ‖u‖ ^ 2 = (K⁻¹ * ‖u‖) ^ 2 := by dsimp only [a]; ring
      _ ≤ ‖A.toEuclideanLin u‖ ^ 2 :=
        (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hKinv_le
  have hhi : ∀ u : EuclideanSpace ℝ ι, ⟪u, B.toEuclideanLin u⟫_ℝ ≤ b * ‖u‖ ^ 2 := by
    intro u
    rw [hB_quad u]
    have hAu : ‖A.toEuclideanLin u‖ ≤ M * ‖u‖ :=
      (norm_toEuclideanLin_le_l2_opNorm A u).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg u))
    have hsq : ‖A.toEuclideanLin u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
      calc
        ‖A.toEuclideanLin u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hAu
        _ = M ^ 2 * ‖u‖ ^ 2 := by ring
    have hMb : M ^ 2 ≤ b := (le_max_left (M ^ 2) a).trans (le_of_lt (lt_add_one _))
    exact hsq.trans (mul_le_mul_of_nonneg_right hMb (sq_nonneg _))
  have hB_det : IsUnit B.det := (isUnit_iff_isUnit_det B).mp (hA_unit.mul hA_unit)
  have hAinv_eq : A⁻¹ = B⁻¹ * A := by
    calc
      A⁻¹ = (B⁻¹ * B) * A⁻¹ := by rw [Matrix.nonsing_inv_mul _ hB_det, one_mul]
      _ = B⁻¹ * (A * (A * A⁻¹)) := by simp [B, Matrix.mul_assoc]
      _ = B⁻¹ * A := by rw [Matrix.mul_nonsing_inv _ hA_det, Matrix.mul_one]
  set u : EuclideanSpace ℝ ι := A.toEuclideanLin v
  set S : Finset ℕ := Finset.Icc (k - w) (k + w)
  have hu_decomp : u = ∑ l ∈ S, stageProj stage l u := by
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [stageProj_apply_ofLp, Finset.sum_ite_eq]
    split_ifs with hi
    · rfl
    · have hdist : w < Nat.dist (stage i) k := nat_dist_gt_of_not_mem_Icc hi
      have hzero := stageProj_mulVec_eq_zero_of_support hA_bw hv hdist
      have hcoord := congr_arg (fun x : EuclideanSpace ℝ ι ↦ x.ofLp i) hzero
      simpa [u, stageProj_apply_ofLp] using hcoord
  have hproj_sum : stageProj stage j (A⁻¹.toEuclideanLin v) =
      ∑ l ∈ S, stageProj stage j (B⁻¹.toEuclideanLin (stageProj stage l u)) := by
    have hAv : A⁻¹.toEuclideanLin v = B⁻¹.toEuclideanLin u := by
      rw [hAinv_eq]
      simp [u, toEuclideanLin, toLpLin_mul_same]
    rw [hAv]
    conv_lhs => rw [hu_decomp]
    rw [map_sum, map_sum]
  have hρ_eq : ((b - a) / (b + a)) ^ (((2 * w : ℕ) : ℝ)⁻¹) = ρ := by
    simp only [ρ, expDecayRate_def, a, b, Nat.cast_mul, Nat.cast_ofNat]
  have hρ_pos : 0 < ρ := expDecayRate_pos w M hK_pos
  have hρ_lt_one : ρ < 1 := expDecayRate_lt_one hw M hK_pos
  have hterm_le : ∀ l ∈ S,
      ‖stageProj stage j (B⁻¹.toEuclideanLin (stageProj stage l u))‖ ≤
        (K ^ 2 * M * ρ⁻¹ ^ w) * ρ ^ Nat.dist j k * ‖v‖ := by
    intro l hl
    have hsupp : ∀ i : ι, stage i ≠ l → (stageProj stage l u).ofLp i = 0 := fun i hi ↦ by
      simp [stageProj_apply_ofLp, hi]
    have hdecay := norm_stageProj_inv_mulVec_le_of_posDef h2w hB_symm hB_bw ha_pos hab hlo hhi
      j l hsupp
    rw [hρ_eq] at hdecay
    have ha_inv : a⁻¹ = K ^ 2 := by
      dsimp only [a]
      rw [inv_pow, inv_inv]
    have hdist_le : Nat.dist j k ≤ Nat.dist j l + w := by
      have hlk : Nat.dist l k ≤ w := nat_dist_le_of_mem_Icc hl
      have htri := Nat.dist.triangle_inequality j l k
      omega
    have hρ_shift : ρ ^ Nat.dist j l ≤ ρ⁻¹ ^ w * ρ ^ Nat.dist j k := by
      have hpow : ρ ^ (Nat.dist j l + w) ≤ ρ ^ Nat.dist j k :=
        pow_le_pow_of_le_one hρ_pos.le hρ_lt_one.le hdist_le
      rw [pow_add] at hpow
      have hρw_pos : 0 < ρ ^ w := pow_pos hρ_pos w
      calc
        ρ ^ Nat.dist j l = (ρ ^ Nat.dist j l * ρ ^ w) * ρ⁻¹ ^ w := by
          rw [inv_pow, mul_assoc, mul_inv_cancel₀ hρw_pos.ne', mul_one]
        _ ≤ ρ ^ Nat.dist j k * ρ⁻¹ ^ w :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = ρ⁻¹ ^ w * ρ ^ Nat.dist j k := mul_comm _ _
    have hu_norm : ‖stageProj stage l u‖ ≤ M * ‖v‖ := by
      calc
        ‖stageProj stage l u‖ ≤ ‖u‖ := norm_stageProj_le stage l u
        _ ≤ ‖A‖ * ‖v‖ := norm_toEuclideanLin_le_l2_opNorm A v
        _ ≤ M * ‖v‖ := mul_le_mul_of_nonneg_right hM (norm_nonneg v)
    calc
      ‖stageProj stage j (B⁻¹.toEuclideanLin (stageProj stage l u))‖
          ≤ a⁻¹ * ρ ^ Nat.dist j l * ‖stageProj stage l u‖ := hdecay
      _ = K ^ 2 * ρ ^ Nat.dist j l * ‖stageProj stage l u‖ := by rw [ha_inv]
      _ ≤ K ^ 2 * (ρ⁻¹ ^ w * ρ ^ Nat.dist j k) * (M * ‖v‖) := by gcongr
      _ = (K ^ 2 * M * ρ⁻¹ ^ w) * ρ ^ Nat.dist j k * ‖v‖ := by ring
  have hScard : (S.card : ℝ) ≤ 2 * (w : ℝ) + 1 := by
    have hnat : S.card ≤ 2 * w + 1 := by
      simp only [S, Nat.card_Icc]
      omega
    exact_mod_cast hnat
  calc
    ‖stageProj stage j (A⁻¹.toEuclideanLin v)‖
        = ‖∑ l ∈ S, stageProj stage j (B⁻¹.toEuclideanLin (stageProj stage l u))‖ := by
          rw [hproj_sum]
    _ ≤ ∑ l ∈ S, ‖stageProj stage j (B⁻¹.toEuclideanLin (stageProj stage l u))‖ :=
          norm_sum_le S _
    _ ≤ ∑ _l ∈ S, ((K ^ 2 * M * ρ⁻¹ ^ w) * ρ ^ Nat.dist j k * ‖v‖) :=
          Finset.sum_le_sum hterm_le
    _ = (S.card : ℝ) * ((K ^ 2 * M * ρ⁻¹ ^ w) * ρ ^ Nat.dist j k * ‖v‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (w : ℝ) + 1) * ((K ^ 2 * M * ρ⁻¹ ^ w) * ρ ^ Nat.dist j k * ‖v‖) := by
          gcongr
    _ = expDecayConst w M K * ρ ^ Nat.dist j k * ‖v‖ := by
          rw [expDecayConst_def]
          ring

end SymmDecay

end Matrix
