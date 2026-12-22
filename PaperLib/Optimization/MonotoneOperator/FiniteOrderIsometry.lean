module

public import PaperLib.Analysis.InnerProductSpace.MoorePenrose
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite-Order Linear Isometries, Skew-Symmetric Displacement, and Circular Shifts

Monotone-operator and resolvent calculus for finite-order linear isometries `R : H →L[ℝ] H`
(`Isometry R`, `1 ≤ m`, `R ^ m = 1`) on real inner product and complete Hilbert spaces,
developing the orthogonal averaging projection onto `fixSubmodule R`, the weighted shift
resolvent identity, the skew-symmetric displacement operator `skewDispOp R m`, the closed-range
identity `ran(I - R) = ran(I - R†) = fix(R)ᗮ`, the `(1/2)`-strongly monotone inverse
decomposition `(I - R)⁻¹ = (1/2 I + T) + N_{fix(R)ᗮ}`, and the canonical circular shift
`circularShiftCLM m H` on `PiLp 2 (fun _ : Fin m ↦ H)`.

## Main declarations

* Fixed-point subspace & monotonicity of `I - S`: `fixSubmodule`, `fixSubmodule_def`,
  `mem_fixSubmodule_iff`, `isClosed_fixSubmodule`, `instHasOrthogonalProjectionFixSubmodule`,
  `orthogonal_fixSubmodule_eq_closure_range_adjoint`,
  `orthogonal_fixSubmodule_eq_closure_range_of_norm_le_one`,
  `inner_one_sub_nonneg_of_norm_le_one`, `isMonotoneOperator_one_sub_of_norm_le_one`.
* Averaging projection: `avgProj`, `avgProj_def`, `avgProj_apply`, `comp_avgProj_eq_self`,
  `avgProj_comp_eq_self`, `adjoint_avgProj`, `avgProj_mul_avgProj`,
  `range_avgProj_eq_fixSubmodule`, `avgProj_eq_starProjection_fixSubmodule`,
  `avgProj_eq_nearestPointProj`, `orthogonal_fixSubmodule_eq_ker_avgProj`.
* Weighted shift operator: `weightShiftOp`, `weightShiftOp_def`, `weightShiftOp_apply`,
  `commute_weightShiftOp_self`, `two_smul_weightShiftOp_comp_avgProj`,
  `neg_weightShiftOp_comp_one_sub`, `neg_one_sub_comp_weightShiftOp`.
* Skew-symmetric displacement operator: `skewDispOp`, `skewDispOp_def`, `skewDispOp_apply`,
  `skewDispOp_eq_sub_weightShiftOp`, `adjoint_skewDispOp`, `inner_skewDispOp_self`,
  `isMaximalMonotone_skewDispOp`, `avgProj_comp_skewDispOp`, `skewDispOp_comp_avgProj`,
  `skewDispOp_mem_orthogonal_fixSubmodule`, `half_id_add_skewDispOp_mul_inv`,
  `inv_mul_half_id_add_skewDispOp`, `opInv_half_id_add_skewDispOp`.
* Displacement range & inverse decomposition: `isMaximalMonotone_ofFun_one_sub_isometry`,
  `ker_one_sub_eq_ker_one_sub_adjoint`, `range_one_sub_eq_orthogonal_fixSubmodule`,
  `orthogonal_fixSubmodule_eq_range_one_sub`, `isClosed_range_one_sub`,
  `range_one_sub_adjoint_eq_orthogonal_fixSubmodule`, `opInv_one_sub_eq_opAdd_convexNormalCone`,
  `isCocoercive_one_sub_of_isometry`, `isSetStronglyMonotone_opInv_one_sub`.
* Circular shift & diagonal subspace: `circularShiftCLM`, `circularShiftCLM_def`,
  `circularShiftCLM_apply`, `pow_circularShiftCLM_apply`, `isometry_circularShiftCLM`,
  `pow_circularShiftCLM_eq_one`, `adjoint_circularShiftCLM_apply`, `diagonalSubmodule`,
  `diagonalSubmodule_def`, `mem_diagonalSubmodule_iff`, `isClosed_diagonalSubmodule`,
  `instHasOrthogonalProjectionDiagonalSubmodule`,
  `fixSubmodule_circularShiftCLM_eq_diagonalSubmodule`, `mem_orthogonal_diagonalSubmodule_iff`,
  `avgProj_circularShiftCLM_apply`.
* Nontrivial witnesses and sharpness counterexamples:
  `exists_finiteOrder_isometry_monotone_witness_finThree`,
  `exists_nonisometric_scaling_counterexample_real`,
  `exists_nonisometric_involution_counterexample_finTwo`.

## References

* Salihah Alwadani, Heinz H. Bauschke, Julian P. Revalski, Xianfu Wang, *The difference vectors
  for convex sets and a resolution of the geometry conjecture*, arXiv:2012.04784 (2020) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProduct InnerProductSpace

namespace MonotoneOperator

section InnerProdHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_le_one_of_isometry {R : H →L[ℝ] H} (hR : Isometry R) : ‖R‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound R zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hdist := hR.dist_eq x 0
  simpa [dist_zero_right] using hdist.le

private lemma inner_isometry_map {R : H →L[ℝ] H} (hR : Isometry R) (u v : H) :
    ⟪R u, R v⟫_ℝ = ⟪u, v⟫_ℝ := by
  let f : H →ₗᵢ[ℝ] H :=
    { toLinearMap := R.toLinearMap
      norm_map' := fun x ↦ by simpa [dist_zero_right] using hR.dist_eq x 0 }
  exact f.inner_map_map u v

private lemma pow_isometry {R : H →L[ℝ] H} (hR : Isometry R) :
    ∀ k : ℕ, Isometry (R ^ k)
  | 0 => isometry_id
  | k + 1 => by
      rw [pow_succ']
      exact hR.comp (pow_isometry hR k)

private lemma inner_pow_left_eq_pow_sub_right {R : H →L[ℝ] H} (hR : Isometry R)
    {m : ℕ} (hpow : R ^ m = 1) {k : ℕ} (hk : k ≤ m) (u v : H) :
    ⟪(R ^ k) u, v⟫_ℝ = ⟪u, (R ^ (m - k)) v⟫_ℝ := by
  have hk_add : (R ^ k) ((R ^ (m - k)) v) = v := by
    change ((R ^ k) * (R ^ (m - k))) v = v
    rw [← pow_add, Nat.add_sub_of_le hk, hpow, one_apply_eq_self]
  calc
    ⟪(R ^ k) u, v⟫_ℝ = ⟪(R ^ k) u, (R ^ k) ((R ^ (m - k)) v)⟫_ℝ := by rw [hk_add]
    _ = ⟪u, (R ^ (m - k)) v⟫_ℝ := inner_isometry_map (pow_isometry hR k) u ((R ^ (m - k)) v)

private lemma pow_apply_eq_self_of_eq {R : H →L[ℝ] H} {x : H} (hx : R x = x) :
    ∀ k : ℕ, (R ^ k) x = x
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ, mul_apply_eq_comp, hx, pow_apply_eq_self_of_eq hx k]

private lemma sum_Ico_reflect_apply {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Ico 1 m, f (m - k) = ∑ k ∈ Finset.Ico 1 m, f k := by
  refine Finset.sum_nbij' (fun k ↦ m - k) (fun k ↦ m - k) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl) <;>
    intro k hk <;> rw [Finset.mem_Ico] at hk <;> first | (rw [Finset.mem_Ico]; omega) | omega

end InnerProdHelpers

/-! ### Fixed-Point Subspace and Monotonicity of Nonexpansive Displacements -/

section FixSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The fixed-point submodule `fix(R) = ker(I - R)` of a bounded linear operator `R`. -/
def fixSubmodule (R : H →L[ℝ] H) : Submodule ℝ H :=
  LinearMap.ker ((1 : H →L[ℝ] H) - R).toLinearMap

/-- Definitional unfolding of `MonotoneOperator.fixSubmodule`. -/
theorem fixSubmodule_def (R : H →L[ℝ] H) :
    fixSubmodule R = LinearMap.ker ((1 : H →L[ℝ] H) - R).toLinearMap := by rfl

/-- Membership characterization for `MonotoneOperator.fixSubmodule`. -/
@[simp, grind =]
theorem mem_fixSubmodule_iff {R : H →L[ℝ] H} {x : H} :
    x ∈ fixSubmodule R ↔ R x = x := by
  rw [fixSubmodule_def, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]

/-- The fixed-point submodule `fixSubmodule R` is closed in `H`. -/
theorem isClosed_fixSubmodule (R : H →L[ℝ] H) :
    IsClosed (fixSubmodule R : Set H) :=
  ((1 : H →L[ℝ] H) - R).isClosed_ker

/-- For a nonexpansive linear operator `S` (`‖S‖ ≤ 1`), the displacement `1 - S` has
nonnegative quadratic form `0 ≤ ⟪x, (1 - S) x⟫_ℝ` everywhere. -/
theorem inner_one_sub_nonneg_of_norm_le_one {S : H →L[ℝ] H} (hS : ‖S‖ ≤ 1) (x : H) :
    0 ≤ ⟪x, ((1 : H →L[ℝ] H) - S) x⟫_ℝ := by
  simp only [sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq,
    sub_nonneg]
  calc
    ⟪x, S x⟫_ℝ ≤ ‖x‖ * ‖S x‖ := real_inner_le_norm x (S x)
    _ ≤ ‖x‖ * (‖S‖ * ‖x‖) := mul_le_mul_of_nonneg_left (S.le_opNorm x) (norm_nonneg x)
    _ ≤ ‖x‖ * (1 * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS (norm_nonneg x)) (norm_nonneg x)
    _ = ‖x‖ ^ 2 := by ring

/-- For a nonexpansive linear operator `S` (`‖S‖ ≤ 1`), the displacement `1 - S` is a
monotone operator on `H`. -/
theorem isMonotoneOperator_one_sub_of_norm_le_one {S : H →L[ℝ] H} (hS : ‖S‖ ≤ 1) :
    IsMonotoneOperator ((1 : H →L[ℝ] H) - S) := by
  rw [isMonotoneOperator_iff]
  intro x y
  rw [← map_sub, real_inner_comm]
  exact inner_one_sub_nonneg_of_norm_le_one hS (x - y)

/-- For any linear isometry `R`, the range of `1 - R` lies in `(fixSubmodule R)ᗮ`. -/
theorem one_sub_apply_mem_orthogonal_fixSubmodule {R : H →L[ℝ] H} (hR : Isometry R) (x : H) :
    ((1 : H →L[ℝ] H) - R) x ∈ (fixSubmodule R)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro z hz
  rw [mem_fixSubmodule_iff] at hz
  rw [sub_apply, one_apply_eq_self, inner_sub_right]
  have hisom : ⟪z, R x⟫_ℝ = ⟪z, x⟫_ℝ := by
    calc
      ⟪z, R x⟫_ℝ = ⟪R z, R x⟫_ℝ := by rw [hz]
      _ = ⟪z, x⟫_ℝ := inner_isometry_map hR z x
  rw [hisom, sub_self]

section Complete

variable [CompleteSpace H]

/-- On a complete Hilbert space, `fixSubmodule R` admits an orthogonal projection. -/
scoped instance instHasOrthogonalProjectionFixSubmodule (R : H →L[ℝ] H) :
    (fixSubmodule R).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ H _ _ _ (fixSubmodule R)
    (isClosed_fixSubmodule R).completeSpace_coe

/-- On a complete Hilbert space, `(fixSubmodule R)ᗮ` equals the closure of the range of
`(1 - R).adjoint`. -/
theorem orthogonal_fixSubmodule_eq_closure_range_adjoint (R : H →L[ℝ] H) :
    (fixSubmodule R)ᗮ = ((1 : H →L[ℝ] H) - R).adjoint.range.topologicalClosure := by
  rw [fixSubmodule_def]
  exact ContinuousLinearMap.orthogonal_ker ((1 : H →L[ℝ] H) - R)

/-- For a nonexpansive operator `S` (`‖S‖ ≤ 1`) on a complete Hilbert space,
`(fixSubmodule S)ᗮ` equals the closure of the range of `1 - S`. -/
theorem orthogonal_fixSubmodule_eq_closure_range_of_norm_le_one {S : H →L[ℝ] H}
    (hS : ‖S‖ ≤ 1) :
    (fixSubmodule S)ᗮ = ((1 : H →L[ℝ] H) - S).range.topologicalClosure := by
  rw [orthogonal_fixSubmodule_eq_closure_range_adjoint]
  exact (ContinuousLinearMap.topologicalClosure_range_eq_adjoint_of_forall_inner_nonneg
    (inner_one_sub_nonneg_of_norm_le_one hS)).symm

end Complete

end FixSubmodule

/-! ### Averaging Projection `avgProj` -/

section AvgProj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Cesàro averaging operator `P = (1/m) ∑_{k=0}^{m-1} R^k` associated with `R` and `m`. -/
noncomputable def avgProj (R : H →L[ℝ] H) (m : ℕ) : H →L[ℝ] H :=
  ((m : ℝ)⁻¹) • ∑ k ∈ Finset.range m, R ^ k

/-- Definitional unfolding of `MonotoneOperator.avgProj`. -/
theorem avgProj_def (R : H →L[ℝ] H) (m : ℕ) :
    avgProj R m = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.range m, R ^ k := by rfl

/-- Pointwise evaluation of `MonotoneOperator.avgProj`. -/
@[simp, grind =]
theorem avgProj_apply (R : H →L[ℝ] H) (m : ℕ) (x : H) :
    avgProj R m x = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.range m, (R ^ k) x := by
  simp [avgProj_def]

private lemma sum_range_pow_succ_eq {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ∑ k ∈ Finset.range m, R ^ (k + 1) = ∑ k ∈ Finset.range m, R ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  rw [Finset.sum_range_succ, hpow, Finset.sum_range_succ' (fun k ↦ R ^ k) n, pow_zero]

/-- Left composition invariance `R * avgProj R m = avgProj R m` when `1 ≤ m` and `R ^ m = 1`. -/
theorem comp_avgProj_eq_self {R : H →L[ℝ] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    R * avgProj R m = avgProj R m := by
  rw [avgProj_def, mul_smul_comm, Finset.mul_sum]
  have hsum : (∑ k ∈ Finset.range m, R * R ^ k) = ∑ k ∈ Finset.range m, R ^ k := by
    calc
      (∑ k ∈ Finset.range m, R * R ^ k) = ∑ k ∈ Finset.range m, R ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ (pow_succ' R k).symm
      _ = ∑ k ∈ Finset.range m, R ^ k := sum_range_pow_succ_eq hm hpow
  rw [hsum]

/-- Right composition invariance `avgProj R m * R = avgProj R m` when `1 ≤ m` and `R ^ m = 1`. -/
theorem avgProj_comp_eq_self {R : H →L[ℝ] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    avgProj R m * R = avgProj R m := by
  rw [avgProj_def, smul_mul_assoc, Finset.sum_mul]
  have hsum : (∑ k ∈ Finset.range m, R ^ k * R) = ∑ k ∈ Finset.range m, R ^ k := by
    calc
      (∑ k ∈ Finset.range m, R ^ k * R) = ∑ k ∈ Finset.range m, R ^ (k + 1) :=
        Finset.sum_congr rfl fun k _ ↦ (pow_succ R k).symm
      _ = ∑ k ∈ Finset.range m, R ^ k := sum_range_pow_succ_eq hm hpow
  rw [hsum]

private lemma pow_mul_avgProj_eq_self {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ∀ k : ℕ, R ^ k * avgProj R m = avgProj R m
  | 0 => by rw [pow_zero, one_mul]
  | k + 1 => by
      rw [pow_succ, mul_assoc, comp_avgProj_eq_self hm hpow,
        pow_mul_avgProj_eq_self hm hpow k]

private lemma avgProj_mul_pow_eq_self {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ∀ k : ℕ, avgProj R m * R ^ k = avgProj R m
  | 0 => by rw [pow_zero, mul_one]
  | k + 1 => by
      rw [pow_succ', ← mul_assoc, avgProj_comp_eq_self hm hpow,
        avgProj_mul_pow_eq_self hm hpow k]

/-- Every value `avgProj R m x` lies in `fixSubmodule R` when `1 ≤ m` and `R ^ m = 1`. -/
theorem avgProj_apply_mem_fixSubmodule {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) (x : H) :
    avgProj R m x ∈ fixSubmodule R := by
  rw [mem_fixSubmodule_iff]
  exact DFunLike.congr_fun (comp_avgProj_eq_self hm hpow) x

/-- On fixed points `x ∈ fixSubmodule R`, `avgProj R m x = x` when `1 ≤ m`. -/
theorem avgProj_apply_eq_self_of_mem_fixSubmodule {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) {x : H} (hx : x ∈ fixSubmodule R) :
    avgProj R m x = x := by
  rw [mem_fixSubmodule_iff] at hx
  rw [avgProj_apply]
  have hsum : (∑ k ∈ Finset.range m, (R ^ k) x) = (m : ℝ) • x := by
    calc
      (∑ k ∈ Finset.range m, (R ^ k) x) = ∑ _k ∈ Finset.range m, x :=
        Finset.sum_congr rfl fun k _ ↦ pow_apply_eq_self_of_eq hx k
      _ = (m : ℝ) • x := by
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [hsum, smul_smul, inv_mul_cancel₀ hm0, one_smul]

/-- Idempotence of `avgProj R m` when `1 ≤ m` and `R ^ m = 1`. -/
theorem avgProj_mul_avgProj {R : H →L[ℝ] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    avgProj R m * avgProj R m = avgProj R m := by
  nth_rw 1 [avgProj_def]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hsum :
      (∑ k ∈ Finset.range m, R ^ k * avgProj R m) = (m : ℝ) • avgProj R m := by
    calc
      (∑ k ∈ Finset.range m, R ^ k * avgProj R m) = ∑ _k ∈ Finset.range m, avgProj R m :=
        Finset.sum_congr rfl fun k _ ↦ pow_mul_avgProj_eq_self hm hpow k
      _ = (m : ℝ) • avgProj R m := by
        rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [hsum, smul_smul, inv_mul_cancel₀ hm0, one_smul]

/-- The range of `avgProj R m` equals `fixSubmodule R` when `1 ≤ m` and `R ^ m = 1`. -/
theorem range_avgProj_eq_fixSubmodule {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    LinearMap.range (avgProj R m).toLinearMap = fixSubmodule R := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨x, avgProj_apply_eq_self_of_mem_fixSubmodule hm hx⟩⟩
  rintro ⟨y, rfl⟩
  exact avgProj_apply_mem_fixSubmodule hm hpow y

private lemma inner_avgProj_symm {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) (u v : H) :
    ⟪avgProj R m u, v⟫_ℝ = ⟪u, avgProj R m v⟫_ℝ := by
  simp only [avgProj_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sum, sum_inner]
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ hm, Finset.range_one, Finset.sum_singleton, pow_zero,
    one_apply_eq_self]
  conv_rhs =>
    rw [← Finset.sum_range_add_sum_Ico _ hm, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_apply_eq_self]
  congr 1
  rw [← sum_Ico_reflect_apply m (fun k ↦ ⟪u, (R ^ k) v⟫_ℝ)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  exact inner_pow_left_eq_pow_sub_right hR hpow hk.2.le u v

/-- For a finite-order isometry `R`, `avgProj R m` vanishes on `(fixSubmodule R)ᗮ`. -/
theorem avgProj_apply_eq_zero_of_mem_orthogonal {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) {y : H} (hy : y ∈ (fixSubmodule R)ᗮ) :
    avgProj R m y = 0 := by
  have hinner : ∀ z : H, ⟪z, avgProj R m y⟫_ℝ = 0 := fun z ↦ by
    rw [← inner_avgProj_symm hR hm hpow z y]
    exact (Submodule.mem_orthogonal (fixSubmodule R) y).mp hy
      (avgProj R m z) (avgProj_apply_mem_fixSubmodule hm hpow z)
  exact inner_self_eq_zero.mp (hinner (avgProj R m y))

/-- For a finite-order isometry `R`, `(fixSubmodule R)ᗮ = ker(avgProj R m)`. -/
theorem orthogonal_fixSubmodule_eq_ker_avgProj {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (fixSubmodule R)ᗮ = LinearMap.ker (avgProj R m).toLinearMap := by
  ext y
  rw [Submodule.mem_orthogonal, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  refine ⟨fun hy ↦ avgProj_apply_eq_zero_of_mem_orthogonal hR hm hpow hy, fun hy z hz ↦ ?_⟩
  rw [← avgProj_apply_eq_self_of_mem_fixSubmodule hm hz, inner_avgProj_symm hR hm hpow z y, hy,
    inner_zero_right]

section Complete

variable [CompleteSpace H]

/-- On a complete Hilbert space, `avgProj R m` is self-adjoint for a finite-order isometry `R`. -/
theorem adjoint_avgProj {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (avgProj R m).adjoint = avgProj R m := by
  ext x
  have hdiff : ∀ z : H, ⟪z, (avgProj R m).adjoint x - avgProj R m x⟫_ℝ = 0 := fun z ↦ by
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      inner_avgProj_symm hR hm hpow z x, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))

/-- On a complete Hilbert space, `avgProj R m` equals the orthogonal projection
`(fixSubmodule R).starProjection`. -/
theorem avgProj_eq_starProjection_fixSubmodule {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    avgProj R m = (fixSubmodule R).starProjection := by
  ext x
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (avgProj_apply_mem_fixSubmodule hm hpow x) fun w hw ↦ ?_).symm
  calc
    ⟪x - avgProj R m x, w⟫_ℝ = ⟪x, w⟫_ℝ - ⟪avgProj R m x, w⟫_ℝ := inner_sub_left _ _ _
    _ = ⟪x, w⟫_ℝ - ⟪x, avgProj R m w⟫_ℝ := by rw [inner_avgProj_symm hR hm hpow x w]
    _ = ⟪x, w⟫_ℝ - ⟪x, w⟫_ℝ := by rw [avgProj_apply_eq_self_of_mem_fixSubmodule hm hw]
    _ = 0 := sub_self _

/-- On a complete Hilbert space, `avgProj R m x` equals the metric nearest-point projection
onto `fixSubmodule R`. -/
theorem avgProj_eq_nearestPointProj {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) (x : H) :
    avgProj R m x = Metric.nearestPointProj (fixSubmodule R : Set H) x := by
  have hunp : x ∈ Metric.unpSet (fixSubmodule R : Set H) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨0, (fixSubmodule R).zero_mem⟩
      (isClosed_fixSubmodule R) (fixSubmodule R).convex]
    trivial
  refine Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (fixSubmodule R).convex]
  refine ⟨avgProj_apply_mem_fixSubmodule hm hpow x, fun q hq ↦ ?_⟩
  have hsub : q - avgProj R m x ∈ fixSubmodule R :=
    (fixSubmodule R).sub_mem hq (avgProj_apply_mem_fixSubmodule hm hpow x)
  have hzero : ⟪x - avgProj R m x, q - avgProj R m x⟫_ℝ = 0 := by
    calc
      ⟪x - avgProj R m x, q - avgProj R m x⟫_ℝ
          = ⟪x, q - avgProj R m x⟫_ℝ - ⟪avgProj R m x, q - avgProj R m x⟫_ℝ :=
        inner_sub_left _ _ _
      _ = ⟪x, q - avgProj R m x⟫_ℝ - ⟪x, avgProj R m (q - avgProj R m x)⟫_ℝ := by
        rw [inner_avgProj_symm hR hm hpow x (q - avgProj R m x)]
      _ = ⟪x, q - avgProj R m x⟫_ℝ - ⟪x, q - avgProj R m x⟫_ℝ := by
        rw [avgProj_apply_eq_self_of_mem_fixSubmodule hm hsub]
      _ = 0 := sub_self _
  exact hzero.le

end Complete

end AvgProj

/-! ### Weighted Shift Operator `weightShiftOp` -/

section WeightShiftOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The weighted shift operator `Q = (1/m) ∑_{k=1}^{m-1} k R^k`. -/
noncomputable def weightShiftOp (R : H →L[ℝ] H) (m : ℕ) : H →L[ℝ] H :=
  ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico 1 m, (k : ℝ) • R ^ k

/-- Definitional unfolding of `MonotoneOperator.weightShiftOp`. -/
theorem weightShiftOp_def (R : H →L[ℝ] H) (m : ℕ) :
    weightShiftOp R m = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico 1 m, (k : ℝ) • R ^ k := by rfl

/-- Pointwise evaluation of `MonotoneOperator.weightShiftOp`. -/
@[simp, grind =]
theorem weightShiftOp_apply (R : H →L[ℝ] H) (m : ℕ) (x : H) :
    weightShiftOp R m x = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.Ico 1 m, (k : ℝ) • (R ^ k) x := by
  simp [weightShiftOp_def]

/-- `weightShiftOp R m` commutes with `R`. -/
theorem commute_weightShiftOp_self (R : H →L[ℝ] H) (m : ℕ) :
    Commute (weightShiftOp R m) R := by
  rw [weightShiftOp_def]
  exact Commute.smul_left (Commute.sum_left _ _ _ fun k _ ↦
    Commute.smul_left (Commute.pow_left (Commute.refl R) k) (k : ℝ)) ((m : ℝ)⁻¹)

private lemma weightShiftOp_eq_sum_range (R : H →L[ℝ] H) (m : ℕ) :
    weightShiftOp R m = ((m : ℝ)⁻¹) • ∑ k ∈ Finset.range m, (k : ℝ) • R ^ k := by
  rw [weightShiftOp_def]
  congr 1
  by_cases hm : 1 ≤ m
  · rw [← Finset.sum_range_add_sum_Ico _ hm, Finset.range_one, Finset.sum_singleton,
      Nat.cast_zero, zero_smul, zero_add]
  · have hm0 : m = 0 := by omega
    subst hm0
    simp

/-- Weighted shift projection identity: `2 • Q * P = (m - 1) • P` for `1 ≤ m` and `R ^ m = 1`. -/
theorem two_smul_weightShiftOp_comp_avgProj {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (2 : ℝ) • weightShiftOp R m * avgProj R m = ((m : ℝ) - 1) • avgProj R m := by
  rw [weightShiftOp_eq_sum_range, smul_mul_assoc, smul_mul_assoc, Finset.sum_mul]
  have hterm :
      (∑ k ∈ Finset.range m, ((k : ℝ) • R ^ k) * avgProj R m) =
        (∑ k ∈ Finset.range m, (k : ℝ)) • avgProj R m := by
    calc
      (∑ k ∈ Finset.range m, ((k : ℝ) • R ^ k) * avgProj R m)
          = ∑ k ∈ Finset.range m, (k : ℝ) • avgProj R m :=
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, pow_mul_avgProj_eq_self hm hpow k]
      _ = (∑ k ∈ Finset.range m, (k : ℝ)) • avgProj R m := Finset.sum_smul.symm
  have hsum_real : (2 : ℝ) * ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat : ((2 * ∑ k ∈ Finset.range m, k : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) := by
      exact_mod_cast (mul_comm 2 _ ▸ Finset.sum_range_id_mul_two m)
    push_cast [hm] at hnat
    exact hnat
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [hterm, smul_smul, smul_smul]
  congr 1
  calc
    2 * (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, (k : ℝ)
        = (m : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.range m, (k : ℝ)) := by ring
    _ = (m : ℝ)⁻¹ * ((m : ℝ) * ((m : ℝ) - 1)) := by rw [hsum_real]
    _ = (m : ℝ) - 1 := by field_simp [hm0]

/-- Fundamental weighted-shift resolvent identity: `-(Q * (1 - R)) = 1 - P`. -/
theorem neg_weightShiftOp_comp_one_sub {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    -(weightShiftOp R m * ((1 : H →L[ℝ] H) - R)) = 1 - avgProj R m := by
  rw [weightShiftOp_eq_sum_range, smul_mul_assoc, ← smul_neg, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  have hterm : ∀ k : ℕ, -(((k : ℝ) • R ^ k) * ((1 : H →L[ℝ] H) - R)) =
      (((k + 1 : ℕ) : ℝ) • R ^ (k + 1) - (k : ℝ) • R ^ k) - R ^ (k + 1) := fun k ↦ by
    rw [mul_sub, mul_one, smul_mul_assoc, ← pow_succ, Nat.cast_add, Nat.cast_one, add_smul,
      one_smul]
    abel
  have hsum :
      (∑ k ∈ Finset.range m, -(((k : ℝ) • R ^ k) * ((1 : H →L[ℝ] H) - R))) =
        (m : ℝ) • (1 : H →L[ℝ] H) - ∑ k ∈ Finset.range m, R ^ k := by
    calc
      (∑ k ∈ Finset.range m, -(((k : ℝ) • R ^ k) * ((1 : H →L[ℝ] H) - R)))
          = ∑ k ∈ Finset.range m,
              ((((k + 1 : ℕ) : ℝ) • R ^ (k + 1) - (k : ℝ) • R ^ k) - R ^ (k + 1)) :=
        Finset.sum_congr rfl fun k _ ↦ hterm k
      _ = (∑ k ∈ Finset.range m, (((k + 1 : ℕ) : ℝ) • R ^ (k + 1) - (k : ℝ) • R ^ k)) -
            ∑ k ∈ Finset.range m, R ^ (k + 1) := Finset.sum_sub_distrib _ _
      _ = ((m : ℝ) • R ^ m - (0 : ℝ) • R ^ 0) - ∑ k ∈ Finset.range m, R ^ k := by
        rw [Finset.sum_range_sub (fun k ↦ (k : ℝ) • R ^ k) m, Nat.cast_zero,
          sum_range_pow_succ_eq hm hpow]
      _ = (m : ℝ) • (1 : H →L[ℝ] H) - ∑ k ∈ Finset.range m, R ^ k := by
        rw [hpow, zero_smul, sub_zero]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [hsum, smul_sub, smul_smul, inv_mul_cancel₀ hm0, one_smul, avgProj_def]

/-- Commuted weighted-shift resolvent identity: `-((1 - R) * Q) = 1 - P`. -/
theorem neg_one_sub_comp_weightShiftOp {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    -(((1 : H →L[ℝ] H) - R) * weightShiftOp R m) = 1 - avgProj R m := by
  have hcomm : ((1 : H →L[ℝ] H) - R) * weightShiftOp R m =
      weightShiftOp R m * ((1 : H →L[ℝ] H) - R) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, (commute_weightShiftOp_self R m).eq]
  rw [hcomm, neg_weightShiftOp_comp_one_sub hm hpow]

end WeightShiftOp

/-! ### Skew-Symmetric Displacement Operator `skewDispOp` -/

section SkewDispOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The skew-symmetric displacement operator
`T = (1 / (2m)) ∑_{k=1}^{m-1} (m - 2k) R^k`. -/
noncomputable def skewDispOp (R : H →L[ℝ] H) (m : ℕ) : H →L[ℝ] H :=
  ((2 * (m : ℝ))⁻¹) • ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • R ^ k

/-- Definitional unfolding of `MonotoneOperator.skewDispOp`. -/
theorem skewDispOp_def (R : H →L[ℝ] H) (m : ℕ) :
    skewDispOp R m =
      ((2 * (m : ℝ))⁻¹) • ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • R ^ k := by rfl

/-- Pointwise evaluation of `MonotoneOperator.skewDispOp`. -/
@[simp, grind =]
theorem skewDispOp_apply (R : H →L[ℝ] H) (m : ℕ) (x : H) :
    skewDispOp R m x =
      ((2 * (m : ℝ))⁻¹) • ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • (R ^ k) x := by
  simp [skewDispOp_def]

/-- Relation between `(1/2) • 1 + skewDispOp R m`, `avgProj R m`, and `weightShiftOp R m`:
`(1/2) • 1 + T = (m/2) • P - Q`. -/
theorem skewDispOp_eq_sub_weightShiftOp (R : H →L[ℝ] H) {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m =
      ((m : ℝ) / 2) • avgProj R m - weightShiftOp R m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
  rw [avgProj_def, weightShiftOp_def, skewDispOp_def,
    ← Finset.sum_range_add_sum_Ico _ hm, Finset.range_one, Finset.sum_singleton, pow_zero,
    smul_add, smul_add, smul_smul, smul_smul]
  have hc1 : (m : ℝ) / 2 * (m : ℝ)⁻¹ = 1 / 2 := by field_simp [hm0]
  rw [hc1, add_sub_assoc]
  congr 1
  conv_rhs => rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  field_simp [hm0]

private lemma inner_skewDispOp_skew {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hpow : R ^ m = 1) (u v : H) :
    ⟪skewDispOp R m u, v⟫_ℝ = -⟪u, skewDispOp R m v⟫_ℝ := by
  simp only [skewDispOp_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    inner_sum, sum_inner, ← Finset.sum_neg_distrib, ← mul_neg]
  congr 1
  rw [← sum_Ico_reflect_apply m
    (fun k ↦ ((m : ℝ) - 2 * (k : ℝ)) * -⟪u, (R ^ k) v⟫_ℝ)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hcoeff : ((m : ℝ) - 2 * ((m - k : ℕ) : ℝ)) = -((m : ℝ) - 2 * (k : ℝ)) := by
    rw [Nat.cast_sub hk.2.le]
    ring
  rw [inner_pow_left_eq_pow_sub_right hR hpow hk.2.le u v, hcoeff]
  ring

/-- On a complete Hilbert space, `skewDispOp R m` is skew-adjoint: `T† = -T`. -/
theorem adjoint_skewDispOp [CompleteSpace H] {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hpow : R ^ m = 1) :
    (skewDispOp R m).adjoint = -skewDispOp R m := by
  ext x
  have hdiff : ∀ z : H, ⟪z, (skewDispOp R m).adjoint x - (-skewDispOp R m x)⟫_ℝ = 0 := fun z ↦ by
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, inner_neg_right,
      inner_skewDispOp_skew hR hpow z x, sub_neg_eq_add, neg_add_cancel]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff _))

/-- Skew-symmetry quadratic identity: `⟪x, skewDispOp R m x⟫_ℝ = 0`. -/
theorem inner_skewDispOp_self {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hpow : R ^ m = 1) (x : H) :
    ⟪x, skewDispOp R m x⟫_ℝ = 0 := by
  have h1 := inner_skewDispOp_skew hR hpow x x
  rw [real_inner_comm] at h1
  linarith

/-- For a finite-order isometry `R`, `ofFun (skewDispOp R m)` is maximally monotone. -/
theorem isMaximalMonotone_skewDispOp {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hpow : R ^ m = 1) :
    IsMaximalMonotone (ofFun (skewDispOp R m)) :=
  isMaximalMonotone_ofFun_continuousLinearMap fun x ↦
    (inner_skewDispOp_self hR hpow x).ge

private lemma sum_Ico_sub_two_mul_eq_zero (m : ℕ) :
    ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) = 0 := by
  have hinv :
      ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) =
        -∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) := by
    rw [← Finset.sum_neg_distrib, ← sum_Ico_reflect_apply m (fun k ↦ -((m : ℝ) - 2 * (k : ℝ)))]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [Nat.cast_sub hk.2.le]
    ring
  linarith

/-- Composition with the averaging projection annihilates `skewDispOp R m`: `P * T = 0`. -/
theorem avgProj_comp_skewDispOp {R : H →L[ℝ] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    avgProj R m * skewDispOp R m = 0 := by
  rw [skewDispOp_def, mul_smul_comm, Finset.mul_sum]
  have hsum :
      (∑ k ∈ Finset.Ico 1 m, avgProj R m * (((m : ℝ) - 2 * (k : ℝ)) • R ^ k)) =
        (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ))) • avgProj R m := by
    calc
      (∑ k ∈ Finset.Ico 1 m, avgProj R m * (((m : ℝ) - 2 * (k : ℝ)) • R ^ k))
          = ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • avgProj R m :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, avgProj_mul_pow_eq_self hm hpow k]
      _ = (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ))) • avgProj R m := Finset.sum_smul.symm
  rw [hsum, sum_Ico_sub_two_mul_eq_zero m, zero_smul, smul_zero]

/-- Right composition with `avgProj R m` annihilates `skewDispOp R m`: `T * P = 0`. -/
theorem skewDispOp_comp_avgProj {R : H →L[ℝ] H} {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    skewDispOp R m * avgProj R m = 0 := by
  rw [skewDispOp_def, smul_mul_assoc, Finset.sum_mul]
  have hsum :
      (∑ k ∈ Finset.Ico 1 m, (((m : ℝ) - 2 * (k : ℝ)) • R ^ k) * avgProj R m) =
        (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ))) • avgProj R m := by
    calc
      (∑ k ∈ Finset.Ico 1 m, (((m : ℝ) - 2 * (k : ℝ)) • R ^ k) * avgProj R m)
          = ∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ)) • avgProj R m :=
        Finset.sum_congr rfl fun k _ ↦ by rw [smul_mul_assoc, pow_mul_avgProj_eq_self hm hpow k]
      _ = (∑ k ∈ Finset.Ico 1 m, ((m : ℝ) - 2 * (k : ℝ))) • avgProj R m := Finset.sum_smul.symm
  rw [hsum, sum_Ico_sub_two_mul_eq_zero m, zero_smul, smul_zero]

/-- Every value of `skewDispOp R m` lies in `(fixSubmodule R)ᗮ`. -/
theorem skewDispOp_mem_orthogonal_fixSubmodule {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) (x : H) :
    skewDispOp R m x ∈ ((fixSubmodule R)ᗮ : Set H) := by
  rw [SetLike.mem_coe, orthogonal_fixSubmodule_eq_ker_avgProj hR hm hpow, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]
  exact DFunLike.congr_fun (avgProj_comp_skewDispOp hm hpow) x

/-- Left algebraic inverse identity: `((1/2) • 1 + T) * (1 - R + 2 • P) = 1`. -/
theorem half_id_add_skewDispOp_mul_inv {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m) *
        ((1 : H →L[ℝ] H) - R + (2 : ℝ) • avgProj R m) = 1 := by
  rw [skewDispOp_eq_sub_weightShiftOp R hm, sub_mul, mul_add, mul_add, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  have h1R : avgProj R m * ((1 : H →L[ℝ] H) - R) = 0 := by
    rw [mul_sub, mul_one, avgProj_comp_eq_self hm hpow, sub_self]
  rw [h1R, smul_zero, zero_add, avgProj_mul_avgProj hm hpow, smul_smul,
    show ((m : ℝ) / 2) * 2 = (m : ℝ) by ring]
  have hsub : -(weightShiftOp R m * ((1 : H →L[ℝ] H) - R)) = 1 - avgProj R m :=
    neg_weightShiftOp_comp_one_sub hm hpow
  have h2Q : (2 : ℝ) • (weightShiftOp R m * avgProj R m) = ((m : ℝ) - 1) • avgProj R m := by
    rw [← smul_mul_assoc]
    exact two_smul_weightShiftOp_comp_avgProj hm hpow
  calc
    (m : ℝ) • avgProj R m -
          (weightShiftOp R m * (1 - R) + (2 : ℝ) • (weightShiftOp R m * avgProj R m))
        = (m : ℝ) • avgProj R m + (-(weightShiftOp R m * (1 - R))) -
            (2 : ℝ) • (weightShiftOp R m * avgProj R m) := by abel
    _ = (m : ℝ) • avgProj R m + (1 - avgProj R m) - ((m : ℝ) - 1) • avgProj R m := by
        rw [hsub, h2Q]
    _ = 1 := by rw [sub_smul, one_smul]; abel

/-- Right algebraic inverse identity: `(1 - R + 2 • P) * ((1/2) • 1 + T) = 1`. -/
theorem inv_mul_half_id_add_skewDispOp {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ((1 : H →L[ℝ] H) - R + (2 : ℝ) • avgProj R m) *
        ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m) = 1 := by
  rw [skewDispOp_eq_sub_weightShiftOp R hm, mul_sub, add_mul, add_mul, mul_smul_comm,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have h1R : ((1 : H →L[ℝ] H) - R) * avgProj R m = 0 := by
    rw [sub_mul, one_mul, comp_avgProj_eq_self hm hpow, sub_self]
  have hcommP : avgProj R m * weightShiftOp R m = weightShiftOp R m * avgProj R m := by
    rw [avgProj_def, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (Commute.pow_left (commute_weightShiftOp_self R m).symm k).eq
  rw [h1R, smul_zero, zero_add, avgProj_mul_avgProj hm hpow, smul_smul,
    show ((m : ℝ) / 2) * 2 = (m : ℝ) by ring, hcommP]
  have hsub : -(((1 : H →L[ℝ] H) - R) * weightShiftOp R m) = 1 - avgProj R m :=
    neg_one_sub_comp_weightShiftOp hm hpow
  have h2Q : (2 : ℝ) • (weightShiftOp R m * avgProj R m) = ((m : ℝ) - 1) • avgProj R m := by
    rw [← smul_mul_assoc]
    exact two_smul_weightShiftOp_comp_avgProj hm hpow
  calc
    (m : ℝ) • avgProj R m -
          (((1 : H →L[ℝ] H) - R) * weightShiftOp R m +
            (2 : ℝ) • (weightShiftOp R m * avgProj R m))
        = (m : ℝ) • avgProj R m + (-(((1 : H →L[ℝ] H) - R) * weightShiftOp R m)) -
            (2 : ℝ) • (weightShiftOp R m * avgProj R m) := by abel
    _ = (m : ℝ) • avgProj R m + (1 - avgProj R m) - ((m : ℝ) - 1) • avgProj R m := by
        rw [hsub, h2Q]
    _ = 1 := by rw [sub_smul, one_smul]; abel

/-- Set-valued operator inverse of `(1/2) • 1 + skewDispOp R m` is `ofFun (1 - R + 2 • P)`. -/
theorem opInv_half_id_add_skewDispOp {R : H →L[ℝ] H} {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    opInv (ofFun ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m)) =
      ofFun ((1 : H →L[ℝ] H) - R + (2 : ℝ) • avgProj R m) := by
  ext y x
  rw [mem_opInv_iff, mem_ofFun_iff, mem_ofFun_iff]
  constructor
  · intro hy
    have hcomp := DFunLike.congr_fun (inv_mul_half_id_add_skewDispOp hm hpow) x
    rw [mul_apply_eq_comp, one_apply_eq_self] at hcomp
    rw [hy, hcomp]
  · intro hx
    have hcomp := DFunLike.congr_fun (half_id_add_skewDispOp_mul_inv hm hpow) y
    rw [mul_apply_eq_comp, one_apply_eq_self] at hcomp
    rw [hx, hcomp]

/-- On `(fixSubmodule R)ᗮ`, `1 - R + 2 • avgProj R m` restricts to `1 - R`. -/
theorem one_sub_add_two_smul_avgProj_apply_of_mem_orthogonal {R : H →L[ℝ] H} (hR : Isometry R)
    {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) {y : H} (hy : y ∈ (fixSubmodule R)ᗮ) :
    ((1 : H →L[ℝ] H) - R + (2 : ℝ) • avgProj R m) y = ((1 : H →L[ℝ] H) - R) y := by
  rw [add_apply, smul_apply, avgProj_apply_eq_zero_of_mem_orthogonal hR hm hpow hy, smul_zero,
    add_zero]

/-- On `(fixSubmodule R)ᗮ`, `(1/2) • 1 + skewDispOp R m` is a left inverse of `1 - R`. -/
theorem half_id_add_skewDispOp_one_sub_apply_of_mem_orthogonal {R : H →L[ℝ] H} (hR : Isometry R)
    {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) {y : H} (hy : y ∈ (fixSubmodule R)ᗮ) :
    ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m) (((1 : H →L[ℝ] H) - R) y) = y := by
  rw [← one_sub_add_two_smul_avgProj_apply_of_mem_orthogonal hR hm hpow hy]
  exact DFunLike.congr_fun (half_id_add_skewDispOp_mul_inv hm hpow) y

/-- On `(fixSubmodule R)ᗮ`, `(1/2) • 1 + skewDispOp R m` is a right inverse of `1 - R`. -/
theorem one_sub_half_id_add_skewDispOp_apply_of_mem_orthogonal {R : H →L[ℝ] H} (hR : Isometry R)
    {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) {y : H} (hy : y ∈ (fixSubmodule R)ᗮ) :
    ((1 : H →L[ℝ] H) - R) (((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m) y) = y := by
  have hy' : ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m) y ∈ (fixSubmodule R)ᗮ := by
    rw [add_apply, smul_apply]
    exact (fixSubmodule R)ᗮ.add_mem ((fixSubmodule R)ᗮ.smul_mem _ hy)
      (skewDispOp_mem_orthogonal_fixSubmodule hR hm hpow y)
  rw [← one_sub_add_two_smul_avgProj_apply_of_mem_orthogonal hR hm hpow hy']
  exact DFunLike.congr_fun (inv_mul_half_id_add_skewDispOp hm hpow) y

end SkewDispOp

/-! ### Displacement Range, Adjoint Range, and Inverse Decomposition -/

section DisplacementInverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For a linear isometry `R`, `ofFun ((1 : H →L[ℝ] H) - R)` is maximally monotone. -/
theorem isMaximalMonotone_ofFun_one_sub_isometry {R : H →L[ℝ] H} (hR : Isometry R) :
    IsMaximalMonotone (ofFun ((1 : H →L[ℝ] H) - R)) :=
  isMaximalMonotone_ofFun_one_sub (norm_le_one_of_isometry hR)

/-- On a complete Hilbert space, for any nonexpansive `S` (`‖S‖ ≤ 1`),
`ker(1 - S) = ker(1 - S†)`. -/
theorem ker_one_sub_eq_ker_one_sub_adjoint_of_norm_le_one [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : ‖S‖ ≤ 1) :
    LinearMap.ker ((1 : H →L[ℝ] H) - S).toLinearMap =
      LinearMap.ker ((1 : H →L[ℝ] H) - S.adjoint).toLinearMap := by
  have hker := ContinuousLinearMap.ker_eq_ker_adjoint_of_forall_inner_nonneg
    (inner_one_sub_nonneg_of_norm_le_one hS)
  change LinearMap.ker ((1 : H →L[ℝ] H) - S).toLinearMap =
    LinearMap.ker ((1 : H →L[ℝ] H) - S).adjoint.toLinearMap at hker
  rwa [map_sub, ContinuousLinearMap.adjoint_one] at hker

/-- On a complete Hilbert space, for any linear isometry `R`, `ker(1 - R) = ker(1 - R†)`. -/
theorem ker_one_sub_eq_ker_one_sub_adjoint [CompleteSpace H] {R : H →L[ℝ] H} (hR : Isometry R) :
    LinearMap.ker ((1 : H →L[ℝ] H) - R).toLinearMap =
      LinearMap.ker ((1 : H →L[ℝ] H) - R.adjoint).toLinearMap :=
  ker_one_sub_eq_ker_one_sub_adjoint_of_norm_le_one (norm_le_one_of_isometry hR)

/-- Closed-range theorem for finite-order linear isometries:
`ran(1 - R) = fix(R)ᗮ`. -/
theorem range_one_sub_eq_orthogonal_fixSubmodule {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (LinearMap.range ((1 : H →L[ℝ] H) - R).toLinearMap : Set H) =
      ((fixSubmodule R)ᗮ : Set H) := by
  ext y
  rw [SetLike.mem_coe, SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact one_sub_apply_mem_orthogonal_fixSubmodule hR x
  · intro hy
    refine ⟨-weightShiftOp R m y, ?_⟩
    change (((1 : H →L[ℝ] H) - R) * (-weightShiftOp R m)) y = y
    rw [mul_neg, neg_one_sub_comp_weightShiftOp hm hpow, sub_apply, one_apply_eq_self,
      avgProj_apply_eq_zero_of_mem_orthogonal hR hm hpow hy, sub_zero]

/-- Submodule equality form of `range_one_sub_eq_orthogonal_fixSubmodule`:
`fix(R)ᗮ = ran(1 - R)`. -/
theorem orthogonal_fixSubmodule_eq_range_one_sub {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (fixSubmodule R)ᗮ = LinearMap.range ((1 : H →L[ℝ] H) - R).toLinearMap :=
  SetLike.coe_injective (range_one_sub_eq_orthogonal_fixSubmodule hR hm hpow).symm

/-- For a finite-order linear isometry `R`, the range of `1 - R` is closed in `H`. -/
theorem isClosed_range_one_sub {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    IsClosed (LinearMap.range ((1 : H →L[ℝ] H) - R).toLinearMap : Set H) := by
  rw [range_one_sub_eq_orthogonal_fixSubmodule hR hm hpow]
  exact Submodule.isClosed_orthogonal (fixSubmodule R)

/-- On a complete Hilbert space, `ran(1 - R†) = fix(R)ᗮ` for any finite-order linear isometry
`R`. -/
theorem range_one_sub_adjoint_eq_orthogonal_fixSubmodule [CompleteSpace H] {R : H →L[ℝ] H}
    (hR : Isometry R) {m : ℕ} (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    (LinearMap.range ((1 : H →L[ℝ] H) - R.adjoint).toLinearMap : Set H) =
      ((fixSubmodule R)ᗮ : Set H) := by
  have hadj : R.adjoint = R ^ (m - 1) :=
    ContinuousLinearMap.adjoint_eq_pow_sub_one_of_isometry hR hm hpow
  have hR_adj : Isometry R.adjoint := by
    rw [hadj]
    exact pow_isometry hR (m - 1)
  have hpow_adj : R.adjoint ^ m = 1 := by
    rw [hadj, ← pow_mul, mul_comm, pow_mul, hpow, one_pow]
  have hfix : fixSubmodule R.adjoint = fixSubmodule R := by
    rw [fixSubmodule_def, fixSubmodule_def, ker_one_sub_eq_ker_one_sub_adjoint hR]
  rw [range_one_sub_eq_orthogonal_fixSubmodule hR_adj hm hpow_adj, hfix]

private lemma orthogonal_orthogonal_fixSubmodule {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    ((fixSubmodule R)ᗮ)ᗮ = fixSubmodule R := by
  refine le_antisymm ?_ (fixSubmodule R).le_orthogonal_orthogonal
  intro v hv
  have hdiff : v - avgProj R m v ∈ (fixSubmodule R)ᗮ := by
    rw [← SetLike.mem_coe, ← range_one_sub_eq_orthogonal_fixSubmodule hR hm hpow,
      SetLike.mem_coe, LinearMap.mem_range]
    refine ⟨-weightShiftOp R m v, ?_⟩
    change (((1 : H →L[ℝ] H) - R) * (-weightShiftOp R m)) v = v - avgProj R m v
    rw [mul_neg, neg_one_sub_comp_weightShiftOp hm hpow, sub_apply, one_apply_eq_self]
  have hP : avgProj R m v ∈ ((fixSubmodule R)ᗮ)ᗮ :=
    (fixSubmodule R).le_orthogonal_orthogonal (avgProj_apply_mem_fixSubmodule hm hpow v)
  have hsub : v - avgProj R m v ∈ ((fixSubmodule R)ᗮ)ᗮ := ((fixSubmodule R)ᗮ)ᗮ.sub_mem hv hP
  have hzero : ⟪v - avgProj R m v, v - avgProj R m v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal ((fixSubmodule R)ᗮ) (v - avgProj R m v)).mp hsub
      (v - avgProj R m v) hdiff
  rw [sub_eq_zero.mp (inner_self_eq_zero.mp hzero)]
  exact avgProj_apply_mem_fixSubmodule hm hpow v

/-- Explicit inverse formula for `1 - R` (`[ABRW, Theorem 3.3]`, `[Victoria, Theorem 2.2(iv)]`):
`opInv (ofFun (1 - R)) = opAdd (ofFun ((1/2) • 1 + skewDispOp R m)) (N_{fix(R)ᗮ})`. -/
theorem opInv_one_sub_eq_opAdd_convexNormalCone {R : H →L[ℝ] H} (hR : Isometry R) {m : ℕ}
    (hm : 1 ≤ m) (hpow : R ^ m = 1) :
    opInv (ofFun ((1 : H →L[ℝ] H) - R)) =
      opAdd (ofFun ((1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m))
        (VariationalAnalysis.convexNormalCone (((fixSubmodule R)ᗮ : Submodule ℝ H) : Set H)) := by
  let A : H →L[ℝ] H := (1 / 2 : ℝ) • (1 : H →L[ℝ] H) + skewDispOp R m
  ext y x
  rw [mem_opInv_iff, mem_ofFun_iff, mem_opAdd_iff]
  constructor
  · intro hy
    have hy_orth : y ∈ (fixSubmodule R)ᗮ := by
      rw [← SetLike.mem_coe, ← range_one_sub_eq_orthogonal_fixSubmodule hR hm hpow]
      exact ⟨x, hy.symm⟩
    refine ⟨A y, rfl, x - A y, ?_, add_sub_cancel (A y) x⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hy_orth, fun z hz ↦ ?_⟩
    have hv_fix : x - A y ∈ fixSubmodule R := by
      rw [mem_fixSubmodule_iff, eq_comm, ← sub_eq_zero]
      change ((1 : H →L[ℝ] H) - R) (x - A y) = 0
      rw [map_sub, ← hy,
        one_sub_half_id_add_skewDispOp_apply_of_mem_orthogonal hR hm hpow hy_orth, sub_self]
    have hz_sub : z - y ∈ (fixSubmodule R)ᗮ := (fixSubmodule R)ᗮ.sub_mem hz hy_orth
    exact ((Submodule.mem_orthogonal (fixSubmodule R) (z - y)).mp hz_sub (x - A y) hv_fix).le
  · rintro ⟨u, hu, v, hv, hux⟩
    rw [mem_ofFun_iff] at hu
    subst hu
    rw [VariationalAnalysis.mem_convexNormalCone_iff] at hv
    rcases hv with ⟨hy_orth, hv_cone⟩
    have hv_orth : v ∈ ((fixSubmodule R)ᗮ)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hpos : ⟪v, w⟫_ℝ ≤ 0 := by
        simpa using hv_cone (y + w) ((fixSubmodule R)ᗮ.add_mem hy_orth hw)
      have hneg : -⟪v, w⟫_ℝ ≤ 0 := by
        simpa [inner_neg_right] using hv_cone (y - w) ((fixSubmodule R)ᗮ.sub_mem hy_orth hw)
      rw [real_inner_comm]
      linarith
    rw [orthogonal_orthogonal_fixSubmodule hR hm hpow, mem_fixSubmodule_iff] at hv_orth
    have h1Rv : ((1 : H →L[ℝ] H) - R) v = 0 := by
      rw [sub_apply, one_apply_eq_self, hv_orth, sub_self]
    rw [← hux, map_add,
      one_sub_half_id_add_skewDispOp_apply_of_mem_orthogonal hR hm hpow hy_orth, h1Rv, add_zero]

/-- For any linear isometry `R`, `1 - R` is `(1/2)`-cocoercive. -/
theorem isCocoercive_one_sub_of_isometry {R : H →L[ℝ] H} (hR : Isometry R) :
    IsCocoercive (1 / 2 : ℝ) ((1 : H →L[ℝ] H) - R) := by
  have hquad : ∀ w : H, (1 / 2 : ℝ) * ‖w - R w‖ ^ 2 ≤ ⟪w - R w, w⟫_ℝ := fun w ↦ by
    have hw_norm : ‖R w‖ = ‖w‖ := by simpa [dist_zero_right] using hR.dist_eq w 0
    rw [norm_sub_sq_real, hw_norm, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (R w) w]
    linarith
  rw [isCocoercive_iff]
  intro x y
  have hsub : ((1 : H →L[ℝ] H) - R) x - ((1 : H →L[ℝ] H) - R) y = (x - y) - R (x - y) := by
    rw [← map_sub]
    rfl
  rw [hsub]
  exact hquad (x - y)

/-- For any linear isometry `R`, `opInv (ofFun ((1 : H →L[ℝ] H) - R))` is `(1/2)`-strongly
monotone. -/
theorem isSetStronglyMonotone_opInv_one_sub {R : H →L[ℝ] H} (hR : Isometry R) :
    IsSetStronglyMonotone (1 / 2 : ℝ) (opInv (ofFun ((1 : H →L[ℝ] H) - R))) :=
  isSetStronglyMonotone_opInv_ofFun_iff.mpr (isCocoercive_one_sub_of_isometry hR)

end DisplacementInverse

/-! ### Circular Shift on `PiLp 2 (fun _ : Fin m ↦ H)` and Diagonal Submodule -/

section CircularShift

open scoped Fin.NatCast

/-- The circular right-shift operator `x ↦ (i ↦ x (i - 1))` on `PiLp 2 (fun _ : Fin m ↦ H)`. -/
noncomputable def circularShiftCLM (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    PiLp 2 (fun _ : Fin m ↦ H) →L[ℝ] PiLp 2 (fun _ : Fin m ↦ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin m ↦ x (i - 1))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    1
    fun x ↦ by
      rw [one_mul]
      change ‖WithLp.toLp 2 (fun i : Fin m ↦ x (i - 1))‖ ≤ ‖x‖
      have hsq : ‖WithLp.toLp 2 (fun i : Fin m ↦ x (i - 1))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        exact Fintype.sum_equiv (Equiv.subRight (1 : Fin m))
          (fun i ↦ ‖(WithLp.toLp 2 (fun j : Fin m ↦ x (j - 1))) i‖ ^ 2)
          (fun i ↦ ‖x i‖ ^ 2) fun _ ↦ rfl
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin m ↦ x (i - 1))), norm_nonneg x]

/-- Definitional unfolding of `MonotoneOperator.circularShiftCLM`. -/
theorem circularShiftCLM_def (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : PiLp 2 (fun _ : Fin m ↦ H)) :
    circularShiftCLM m H x = WithLp.toLp 2 (fun i : Fin m ↦ x (i - 1)) := by rfl

/-- Coordinate evaluation of `MonotoneOperator.circularShiftCLM`. -/
@[simp, grind =]
theorem circularShiftCLM_apply (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    circularShiftCLM m H x i = x (i - 1) := by rfl

/-- Iterated power evaluation of `circularShiftCLM`:
`((circularShiftCLM m H) ^ k) x i = x (i - (k : Fin m))`. -/
theorem pow_circularShiftCLM_apply (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (k : ℕ) (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    (circularShiftCLM m H ^ k) x i = x (i - (k : Fin m)) := by
  induction k generalizing i with
  | zero =>
      rw [pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero]
  | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, circularShiftCLM_apply, ih, Nat.cast_add, Nat.cast_one,
        add_comm (k : Fin m) 1, sub_add_eq_sub_sub]

/-- `circularShiftCLM m H` is a linear isometry on `PiLp 2 (fun _ : Fin m ↦ H)`. -/
theorem isometry_circularShiftCLM (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Isometry (circularShiftCLM m H) := by
  refine AddMonoidHomClass.isometry_of_norm (circularShiftCLM m H) fun x ↦ ?_
  have hsq : ‖circularShiftCLM m H x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_equiv (Equiv.subRight (1 : Fin m))
      (fun i ↦ ‖circularShiftCLM m H x i‖ ^ 2) (fun i ↦ ‖x i‖ ^ 2)
      fun i ↦ by rw [circularShiftCLM_apply]; rfl
  nlinarith [norm_nonneg (circularShiftCLM m H x), norm_nonneg x]

/-- `circularShiftCLM m H` has finite order dividing `m`: `circularShiftCLM m H ^ m = 1`. -/
theorem pow_circularShiftCLM_eq_one (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    circularShiftCLM m H ^ m = 1 := by
  ext x i
  rw [pow_circularShiftCLM_apply, Fin.natCast_self, sub_zero, one_apply_eq_self]

/-- Adjoint of the circular right shift is the circular left shift:
`(circularShiftCLM m H).adjoint x i = x (i + 1)`. -/
theorem adjoint_circularShiftCLM_apply (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    (circularShiftCLM m H).adjoint x i = x (i + 1) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [ContinuousLinearMap.adjoint_eq_pow_sub_one_of_isometry (isometry_circularShiftCLM m H)
    hm (pow_circularShiftCLM_eq_one m H), pow_circularShiftCLM_apply]
  have hneg : -((m - 1 : ℕ) : Fin m) = (1 : Fin m) := by
    rw [neg_eq_iff_add_eq_zero, show (1 : Fin m) = ((1 : ℕ) : Fin m) from Nat.cast_one.symm,
      ← Nat.cast_add, Nat.sub_add_cancel hm, Fin.natCast_self]
  rw [sub_eq_add_neg, hneg]

/-- The diagonal submodule `{x | ∀ i j : Fin m, x i = x j}` in `PiLp 2 (fun _ : Fin m ↦ H)`. -/
def diagonalSubmodule (m : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Submodule ℝ (PiLp 2 (fun _ : Fin m ↦ H)) where
  carrier := {x | ∀ i j : Fin m, x i = x j}
  add_mem' hx hy i j := by simp [hx i j, hy i j]
  zero_mem' i j := by simp
  smul_mem' c x hx i j := by simp [hx i j]

/-- Definitional unfolding of `MonotoneOperator.diagonalSubmodule`. -/
theorem diagonalSubmodule_def (m : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    (diagonalSubmodule m H : Set (PiLp 2 (fun _ : Fin m ↦ H))) =
      {x | ∀ i j : Fin m, x i = x j} := by rfl

/-- Membership characterization for `MonotoneOperator.diagonalSubmodule`. -/
@[simp, grind =]
theorem mem_diagonalSubmodule_iff {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : PiLp 2 (fun _ : Fin m ↦ H)} :
    x ∈ diagonalSubmodule m H ↔ ∀ i j : Fin m, x i = x j := by rfl

/-- `diagonalSubmodule m H` is closed in `PiLp 2 (fun _ : Fin m ↦ H)`. -/
theorem isClosed_diagonalSubmodule (m : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsClosed (diagonalSubmodule m H : Set (PiLp 2 (fun _ : Fin m ↦ H))) := by
  have hset : (diagonalSubmodule m H : Set (PiLp 2 (fun _ : Fin m ↦ H))) =
      ⋂ i : Fin m, ⋂ j : Fin m, {x : PiLp 2 (fun _ : Fin m ↦ H) | x i = x j} := by
    ext x
    simp
  rw [hset]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
  exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin m ↦ H) i)
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ H) j)

/-- On a complete Hilbert space `H`, `diagonalSubmodule m H` admits an orthogonal projection. -/
scoped instance instHasOrthogonalProjectionDiagonalSubmodule (m : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (diagonalSubmodule m H).HasOrthogonalProjection :=
  @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (PiLp 2 (fun _ : Fin m ↦ H)) _ _ _
    (diagonalSubmodule m H) (isClosed_diagonalSubmodule m H).completeSpace_coe

/-- The fixed-point subspace of `circularShiftCLM m H` equals `diagonalSubmodule m H`. -/
theorem fixSubmodule_circularShiftCLM_eq_diagonalSubmodule (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    fixSubmodule (circularShiftCLM m H) = diagonalSubmodule m H := by
  ext x
  rw [mem_fixSubmodule_iff, mem_diagonalSubmodule_iff]
  constructor
  · intro h i j
    have hshift : ∀ a : Fin m, x (a - 1) = x a := fun a ↦
      congrArg (fun v : PiLp 2 (fun _ : Fin m ↦ H) ↦ v a) h
    have hsucc : ∀ k : ℕ, x (k : Fin m) = x 0 := by
      intro k
      induction k with
      | zero => rw [Nat.cast_zero]
      | succ k ih =>
          have hstep := (hshift ((k + 1 : ℕ) : Fin m)).symm
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hstep
          simpa [Nat.cast_add, Nat.cast_one] using hstep.trans ih
    have hi : x i = x 0 := by simpa using hsucc i.val
    have hj : x j = x 0 := by simpa using hsucc j.val
    exact hi.trans hj.symm
  · intro h
    ext i
    rw [circularShiftCLM_apply]
    exact h (i - 1) i

/-- Orthogonal complement characterization of `diagonalSubmodule m H`:
`y ∈ (diagonalSubmodule m H)ᗮ ↔ ∑ i : Fin m, y i = 0`. -/
theorem mem_orthogonal_diagonalSubmodule_iff {m : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {y : PiLp 2 (fun _ : Fin m ↦ H)} :
    y ∈ (diagonalSubmodule m H)ᗮ ↔ ∑ i : Fin m, y i = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hy
    let v : H := ∑ i : Fin m, y i
    let x : PiLp 2 (fun _ : Fin m ↦ H) := WithLp.toLp 2 (fun _ ↦ v)
    have hx : x ∈ diagonalSubmodule m H := by
      rw [mem_diagonalSubmodule_iff]
      intro _ _
      rfl
    have h0 := hy x hx
    rw [PiLp.inner_apply] at h0
    have hsum : (∑ i : Fin m, ⟪x i, y i⟫_ℝ) = ⟪v, v⟫_ℝ := by
      change (∑ i : Fin m, ⟪v, y i⟫_ℝ) = ⟪v, ∑ i : Fin m, y i⟫_ℝ
      rw [← inner_sum]
    rw [hsum, inner_self_eq_zero] at h0
    exact h0
  · intro hsum x hx
    rw [mem_diagonalSubmodule_iff] at hx
    by_cases hm : m = 0
    · subst hm
      simp [PiLp.inner_apply]
    · have : NeZero m := ⟨hm⟩
      rw [PiLp.inner_apply]
      calc
        ∑ i : Fin m, ⟪x i, y i⟫_ℝ = ∑ i : Fin m, ⟪x 0, y i⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hx i 0]
        _ = ⟪x 0, ∑ i : Fin m, y i⟫_ℝ := (inner_sum Finset.univ (fun i ↦ y i) (x 0)).symm
        _ = 0 := by rw [hsum, inner_zero_right]

/-- Coordinate formula for the averaging projection of `circularShiftCLM m H`:
`avgProj (circularShiftCLM m H) m x i = (m : ℝ)⁻¹ • ∑ j : Fin m, x j`. -/
theorem avgProj_circularShiftCLM_apply (m : ℕ) [NeZero m] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : PiLp 2 (fun _ : Fin m ↦ H)) (i : Fin m) :
    avgProj (circularShiftCLM m H) m x i = (m : ℝ)⁻¹ • ∑ j : Fin m, x j := by
  rw [avgProj_apply, PiLp.smul_apply]
  congr 1
  change (∑ k ∈ Finset.range m, (circularShiftCLM m H ^ k) x).ofLp i = ∑ j : Fin m, x j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hsum :
      (∑ k ∈ Finset.range m, ((circularShiftCLM m H ^ k) x).ofLp i) =
        ∑ k : Fin m, x (i - k) := by
    calc
      ∑ k ∈ Finset.range m, ((circularShiftCLM m H ^ k) x).ofLp i
          = ∑ k ∈ Finset.range m, x (i - (k : Fin m)) :=
        Finset.sum_congr rfl fun k _ ↦ pow_circularShiftCLM_apply m H k x i
      _ = ∑ k : Fin m, x (i - k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ x (i - (k : Fin m))) m]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change x (i - ((k.val : ℕ) : Fin m)) = x (i - k)
        rw [Fin.cast_val_eq_self]
  rw [hsum]
  exact Fintype.sum_equiv (Equiv.subLeft i) (fun k ↦ x (i - k)) (fun j ↦ x j) fun _ ↦ rfl

end CircularShift

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Concrete nontrivial witness on `EuclideanSpace ℝ (Fin 3)` (`m = 3`) using
`circularShiftCLM 3 ℝ`: verifying order `3` isometry, non-self-adjointness, nontrivial
`fixSubmodule` and `(fixSubmodule R)ᗮ`, non-zero `skewDispOp R 3`, exact two-sided inverse
`((1/2)•1 + T)⁻¹ = 1 - R + 2 P`, inverse decomposition via `convexNormalCone`, and
`(1/2)`-strong monotonicity of `(1 - R)⁻¹`. -/
theorem exists_finiteOrder_isometry_monotone_witness_finThree :
    ∃ R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      Isometry R ∧ R ^ 3 = 1 ∧ ‖R‖ = 1 ∧ R.adjoint = R ^ 2 ∧ R.adjoint ≠ R ∧
        fixSubmodule R ≠ ⊥ ∧ (fixSubmodule R)ᗮ ≠ ⊥ ∧ skewDispOp R 3 ≠ 0 ∧
        ((1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) +
          skewDispOp R 3) * (1 - R + (2 : ℝ) • avgProj R 3) = 1 ∧
        opInv (ofFun ((1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) - R)) =
          opAdd (ofFun ((1 / 2 : ℝ) •
            (1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) + skewDispOp R 3))
            (VariationalAnalysis.convexNormalCone (((fixSubmodule R)ᗮ : Submodule ℝ
              (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3)))) ∧
        IsSetStronglyMonotone (1 / 2 : ℝ)
          (opInv (ofFun ((1 : EuclideanSpace ℝ (Fin 3) →L[ℝ]
            EuclideanSpace ℝ (Fin 3)) - R))) := by
  let R : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := circularShiftCLM 3 ℝ
  have hR : Isometry R := isometry_circularShiftCLM 3 ℝ
  have hpow : R ^ 3 = 1 := pow_circularShiftCLM_eq_one 3 ℝ
  have hm : (1 : ℕ) ≤ 3 := by decide
  have hadj : R.adjoint = R ^ 2 :=
    ContinuousLinearMap.adjoint_eq_pow_sub_one_of_isometry hR hm hpow
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hadj_ne : R.adjoint ≠ R := fun heq ↦ by
    have h0 : (R.adjoint e0) 2 = (R e0) 2 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) (DFunLike.congr_fun heq e0)
    have hL : (R.adjoint e0) 2 = 1 := by
      rw [adjoint_circularShiftCLM_apply]
      simp [e0]
    have hR0 : (R e0) 2 = 0 := by simp [R, e0]
    linarith
  have hfix_ne : fixSubmodule R ≠ ⊥ := fun hbot ↦ by
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    have hu : u ∈ fixSubmodule R := by
      rw [fixSubmodule_circularShiftCLM_eq_diagonalSubmodule, mem_diagonalSubmodule_iff]
      intro _ _
      rfl
    rw [hbot, Submodule.mem_bot] at hu
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hu
    simp [u] at h0
  have horth_ne : (fixSubmodule R)ᗮ ≠ ⊥ := fun hbot ↦ by
    let w : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else if i = 1 then -1 else 0)
    have hw : w ∈ (fixSubmodule R)ᗮ := by
      rw [fixSubmodule_circularShiftCLM_eq_diagonalSubmodule,
        mem_orthogonal_diagonalSubmodule_iff, Fin.sum_univ_three]
      change (1 : ℝ) + (-1 : ℝ) + (0 : ℝ) = 0
      ring
    rw [hbot, Submodule.mem_bot] at hw
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hw
    simp [w] at h0
  have hskew_ne : skewDispOp R 3 ≠ 0 := fun hzero ↦ by
    have h1 := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      (T e0) 1) hzero
    rw [zero_apply] at h1
    have heval : (skewDispOp R 3 e0) 1 = (1 / 6 : ℝ) := by
      rw [skewDispOp_apply, PiLp.smul_apply]
      change (2 * (3 : ℝ))⁻¹ *
        (∑ k ∈ Finset.Ico (1 : ℕ) 3, ((3 : ℝ) - 2 * (k : ℝ)) • (R ^ k) e0).ofLp 1 = 1 / 6
      rw [WithLp.ofLp_sum, Finset.sum_apply,
        show Finset.Ico (1 : ℕ) 3 = {1, 2} from by decide, Finset.sum_pair (by decide)]
      simp only [PiLp.smul_apply, smul_eq_mul]
      change (2 * (3 : ℝ))⁻¹ *
        (((3 : ℝ) - 2 * ((1 : ℕ) : ℝ)) * (circularShiftCLM 3 ℝ ^ 1) e0 1 +
         ((3 : ℝ) - 2 * ((2 : ℕ) : ℝ)) * (circularShiftCLM 3 ℝ ^ 2) e0 1) = 1 / 6
      rw [pow_one, pow_two, mul_apply_eq_comp, circularShiftCLM_apply,
        circularShiftCLM_apply, circularShiftCLM_apply]
      simp [e0]
      norm_num
    rw [heval] at h1
    norm_num at h1
  exact ⟨R, hR, hpow, ContinuousLinearMap.opNorm_eq_one_of_isometry hR, hadj, hadj_ne,
    hfix_ne, horth_ne, hskew_ne, half_id_add_skewDispOp_mul_inv hm hpow,
    opInv_one_sub_eq_opAdd_convexNormalCone hR hm hpow,
    isSetStronglyMonotone_opInv_one_sub hR⟩

/-- Sharpness counterexample on `ℝ`: scaling an order-2 linear isometry `R = 1` by `2` yields
`S = 2 • R`, which fails `Isometry`, breaks monotonicity of `1 - S`, and breaks the finite-order
inverse decomposition for `opInv (ofFun (1 - S))`. -/
theorem exists_nonisometric_scaling_counterexample_real :
    ∃ (R S : ℝ →L[ℝ] ℝ),
      Isometry R ∧ R ^ 2 = 1 ∧ S = (2 : ℝ) • R ∧ ¬ Isometry S ∧
        ¬ (∀ x : ℝ, 0 ≤ ⟪x, ((1 : ℝ →L[ℝ] ℝ) - S) x⟫_ℝ) ∧
        ¬ IsSetMonotone (ofFun ((1 : ℝ →L[ℝ] ℝ) - S)) ∧
        opInv (ofFun ((1 : ℝ →L[ℝ] ℝ) - S)) ≠
          opAdd (ofFun ((1 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) + skewDispOp S 2))
            (VariationalAnalysis.convexNormalCone
              (((fixSubmodule S)ᗮ : Submodule ℝ ℝ) : Set ℝ)) := by
  let R : ℝ →L[ℝ] ℝ := 1
  let S : ℝ →L[ℝ] ℝ := (2 : ℝ) • R
  have hR : Isometry R := isometry_id
  have hpow : R ^ 2 = 1 := one_pow 2
  have hnot_isom : ¬ Isometry S := fun hS ↦ by
    have h1 := hS.dist_eq 1 0
    simp [S, R, dist_zero_right] at h1
  have hnot_quad : ¬ (∀ x : ℝ, 0 ≤ ⟪x, ((1 : ℝ →L[ℝ] ℝ) - S) x⟫_ℝ) := fun hq ↦ by
    have h1 := hq 1
    simp [S, R] at h1
  have hnot_mono : ¬ IsSetMonotone (ofFun ((1 : ℝ →L[ℝ] ℝ) - S)) := fun hm ↦ by
    rw [isSetMonotone_ofFun_iff, isMonotoneOperator_iff] at hm
    have h10 := hm 1 0
    simp [S, R] at h10
  have hnot_opInv :
      opInv (ofFun ((1 : ℝ →L[ℝ] ℝ) - S)) ≠
        opAdd (ofFun ((1 / 2 : ℝ) • (1 : ℝ →L[ℝ] ℝ) + skewDispOp S 2))
          (VariationalAnalysis.convexNormalCone
            (((fixSubmodule S)ᗮ : Submodule ℝ ℝ) : Set ℝ)) := by
    intro heq
    have hmemL : (-1 : ℝ) ∈ opInv (ofFun ((1 : ℝ →L[ℝ] ℝ) - S)) (1 : ℝ) := by
      rw [mem_opInv_iff, mem_ofFun_iff]
      simp [S, R]
      norm_num
    rw [heq, mem_opAdd_iff] at hmemL
    rcases hmemL with ⟨u, hu, v, hv, huv⟩
    rw [mem_ofFun_iff] at hu
    have hfix : fixSubmodule S = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      rw [mem_fixSubmodule_iff] at hz
      simp only [S, R, smul_apply, one_apply_eq_self, smul_eq_mul] at hz
      linarith
    have horth : ((fixSubmodule S)ᗮ : Set ℝ) = Set.univ := by
      rw [hfix, Submodule.bot_orthogonal_eq_top, Submodule.top_coe]
    rw [horth, VariationalAnalysis.convexNormalCone_univ] at hv
    have hv0 : v = 0 := hv
    have hT0 : skewDispOp S 2 = 0 := by
      ext
      rw [skewDispOp_apply]
      simp
    rw [hu, add_apply, hT0, zero_apply, add_zero, smul_apply, one_apply_eq_self, smul_eq_mul,
      hv0, add_zero] at huv
    norm_num at huv
  exact ⟨R, S, hR, hpow, rfl, hnot_isom, hnot_quad, hnot_mono, hnot_opInv⟩

/-- Sharpness counterexample on `EuclideanSpace ℝ (Fin 2)`: a non-isometric linear involution
`T` (`T ^ 2 = 1`) fails `Isometry`, breaks monotonicity of `1 - T`, and violates
`ran(1 - T) = fix(T)ᗮ`. -/
theorem exists_nonisometric_involution_counterexample_finTwo :
    ∃ T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      T ^ 2 = 1 ∧ ¬ Isometry T ∧
        ¬ IsSetMonotone (ofFun ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2)) - T)) ∧
        (LinearMap.range ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
          T).toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) ≠
          ((fixSubmodule T)ᗮ : Set (EuclideanSpace ℝ (Fin 2))) := by
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then x 0 + 2 * x 1 else -x 1)
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp; ring }
  have hT_apply : ∀ (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      T x i = if i = 0 then x 0 + 2 * x 1 else -x 1 := fun _ _ ↦ rfl
  have hpow : T ^ 2 = 1 := by
    ext x i
    fin_cases i <;> simp [pow_two, hT_apply]
  have hnot_isom : ¬ Isometry T := fun hT ↦ by
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have hnorm : ‖T e1‖ = ‖e1‖ := by simpa [dist_zero_right] using hT.dist_eq e1 0
    have hsq : ‖T e1‖ ^ 2 = ‖e1‖ ^ 2 := congrArg (fun r : ℝ ↦ r ^ 2) hnorm
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two] at hsq
    simp [hT_apply, e1] at hsq
  have hnot_mono :
      ¬ IsSetMonotone (ofFun ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)) - T)) := fun hm ↦ by
    rw [isSetMonotone_ofFun_iff, isMonotoneOperator_iff] at hm
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    have h0 := hm u 0
    rw [sub_zero, map_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Fin.sum_univ_two] at h0
    simp [u, hT_apply] at h0
    norm_num at h0
  have hne_range :
      (LinearMap.range ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
        T).toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) ≠
        ((fixSubmodule T)ᗮ : Set (EuclideanSpace ℝ (Fin 2))) := fun heq ↦ by
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have he1_ran : ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) - T) e1 ∈
        (LinearMap.range ((1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) -
          T).toLinearMap : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨e1, rfl⟩
    rw [heq, SetLike.mem_coe, Submodule.mem_orthogonal] at he1_ran
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have he0_fix : e0 ∈ fixSubmodule T := by
      rw [mem_fixSubmodule_iff]
      ext i
      fin_cases i <;> simp [hT_apply, e0]
    have h0 := he1_ran e0 he0_fix
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at h0
    simp [e0, e1, hT_apply] at h0
  exact ⟨T, hpow, hnot_isom, hnot_mono, hne_range⟩

end Witnesses

end MonotoneOperator
