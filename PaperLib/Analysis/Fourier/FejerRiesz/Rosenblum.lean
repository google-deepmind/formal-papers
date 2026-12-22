module

public import PaperLib.Analysis.Fourier.FejerRiesz.BlockCholesky
public import PaperLib.Analysis.Fourier.FejerRiesz.LaurentToeplitz

import PaperLib.Analysis.InnerProductSpace.EnergyCompletion
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

/-!
# Rosenblum's Operator Fejér–Riesz Spectral Factorization Theorem

This module proves **Rosenblum's Operator Fejér–Riesz Theorem** (Lowdenslager 1963, Rosenblum 1968,
Dritschel 2004; ) on **arbitrary** complete complex Hilbert
spaces `H` (without finite-dimensionality or separability assumptions):

Given `n: ℕ` and an operator-valued Laurent polynomial `p: (H →L[ℂ] H)[T;T⁻¹]` supported in
`[-n, n]` (`∀ k: ℤ, n < |k| → p.coeff k = 0`) that is pointwise positive on the unit circle
(`∀ z: ℂ, ‖z‖ = 1 → 0 ≤ PaperLib.LaurentPolynomial.unitCircleEval p z`, equivalently
`0 ≤ PaperLib.LaurentPolynomial.toeplitzSeqOp p` on `lp (fun _: ℕ ↦ H) 2`), there exist an
analytic operator polynomial `q: (H →L[ℂ] H)[X]` of degree at most `n` and a closed subspace
`G: Submodule ℂ H` such that:

1. `PaperLib.LaurentPolynomial.IsOuterOpPolynomial q G`: `G` is closed, `range (q.coeff k) ≤ G`
   for all `k: ℕ`, and
   `(PaperLib.LaurentPolynomial.toeplitzSeqOp q.toLaurent).range.topologicalClosure = lpSubspace G`;
2. `star q.toLaurent * q.toLaurent = p` in `(H →L[ℂ] H)[T;T⁻¹]` (hence
   `(unitCircleEval q.toLaurent z)† ∘L unitCircleEval q.toLaurent z = unitCircleEval p z` for all
   `‖z‖ = 1` and `(toeplitzSeqOp q.toLaurent)† ∘L toeplitzSeqOp q.toLaurent = toeplitzSeqOp p`).

The proof realizes the Toeplitz energy space via
`ContinuousLinearMap.EnergySpace (toeplitzSeqOp p)`, lifts the unilateral shift to a pure isometry
by Brown–Halmos invariance and `ContinuousLinearMap.factorThru`, applies the Wold decomposition
(`PaperLib.ContinuousLinearMap.woldEquiv`), and embeds the wandering subspace isometrically into `H`
via `ContinuousLinearMap.polarFactor`.

## Main declarations

* `PaperLib.LaurentPolynomial.lpSubspace`, `PaperLib.LaurentPolynomial.isClosed_lpSubspace`,
  `PaperLib.LaurentPolynomial.instCompleteSpaceLpSubspace`,
  `PaperLib.LaurentPolynomial.instHasOrthogonalProjectionLpSubspace`,
  `PaperLib.LaurentPolynomial.starProjection_lpSubspace_apply`: coordinatewise subspace
  `{ξ ∈ ℓ²(ℕ, H) | ∀ m, ξ m ∈ G}` and its coordinatewise orthogonal projection.
* `PaperLib.LaurentPolynomial.IsOuterOpPolynomial`,
  `PaperLib.LaurentPolynomial.IsOuterOpPolynomial.starProjection_closure_range_toeplitzSeqOp_apply`:
  operator-valued polynomial outerness predicate and range-projection formula.
* `PaperLib.LaurentPolynomial.exists_outer_operator_fejerRiesz_of_toeplitzSeqOp_nonneg`,
  `PaperLib.LaurentPolynomial.exists_outer_operator_fejerRiesz`,
  `PaperLib.LaurentPolynomial.adjoint_unitCircleEval_comp_self_of_star_mul_eq`,
  `PaperLib.LaurentPolynomial.adjoint_toeplitzSeqOp_comp_self_of_star_mul_eq`,
  `PaperLib.LaurentPolynomial.exists_outer_operator_fejerRiesz_full`: Rosenblum's operator
  Fejér–Riesz theorem and its unit-circle and Toeplitz Gram corollaries.
* `PaperLib.LaurentPolynomial.exists_proper_subspace_outer_fejerRiesz_fin_two`: singular rank-one
  witness on `EuclideanSpace ℂ (Fin 2)` forcing a proper nonzero target subspace `⊥ < G < ⊤`.
* `PaperLib.ContinuousLinearMap.wanderingSubspace_vecBilateralShift_eq_bot`,
  `PaperLib.ContinuousLinearMap.iInf_range_pow_vecBilateralShift_eq_top`,
  `PaperLib.ContinuousLinearMap.not_isPureIsometry_vecBilateralShift`: Wold pure-isometry sharpness
  for the bilateral right shift `PaperLib.lp.vecBilateralShift H` on `lp (fun _: ℤ ↦ H) 2`.

## References

* Yurii Savchuk, Konrad Schmüdgen, *A noncommutative version of the Fejér-Riesz theorem*,
  arXiv:0908.3805 (2009) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open scoped PaperLib.AddGroupStarAlgebra ENNReal InnerProduct InnerProductSpace
  LaurentPolynomial Polynomial

universe u

namespace PaperLib.LaurentPolynomial

open _root_.LaurentPolynomial
open PaperLib.ContinuousLinearMap

/-! ### 1. Coordinatewise Subspace `lpSubspace G` and Coordinatewise Orthogonal Projection -/

section LpSubspace

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinatewise submodule `{ξ : lp (fun _ : ℕ ↦ H) 2 | ∀ m : ℕ, ξ m ∈ G}` of `ℓ²(ℕ, H)`
associated to a submodule `G : Submodule ℂ H`. -/
def lpSubspace (G : Submodule ℂ H) : Submodule ℂ (lp (fun _ : ℕ ↦ H) 2) where
  carrier := {ξ | ∀ m : ℕ, ξ m ∈ G}
  zero_mem' _ := G.zero_mem
  add_mem' h₁ h₂ m := G.add_mem (h₁ m) (h₂ m)
  smul_mem' c _ h m := G.smul_mem c (h m)

theorem lpSubspace_def (G : Submodule ℂ H) :
    (lpSubspace G : Set (lp (fun _ : ℕ ↦ H) 2)) = {ξ | ∀ m : ℕ, ξ m ∈ G} :=
  (rfl)

@[grind =]
theorem mem_lpSubspace_iff {G : Submodule ℂ H} {ξ : lp (fun _ : ℕ ↦ H) 2} :
    ξ ∈ lpSubspace G ↔ ∀ m : ℕ, ξ m ∈ G :=
  (Iff.rfl)

@[simp]
theorem lpSubspace_bot : lpSubspace (⊥ : Submodule ℂ H) = ⊥ := by
  ext ξ
  rw [mem_lpSubspace_iff, Submodule.mem_bot, lp.ext_iff]
  exact ⟨fun h ↦ funext h, fun h m ↦ by simpa using congrFun h m⟩

@[simp]
theorem lpSubspace_top : lpSubspace (⊤ : Submodule ℂ H) = ⊤ := by
  ext ξ
  simp [mem_lpSubspace_iff]

/-- Coordinate insertion `lp.single 2 m v` lies in `lpSubspace G` whenever `v ∈ G`. -/
theorem single_mem_lpSubspace {G : Submodule ℂ H} (m : ℕ) {v : H} (hv : v ∈ G) :
    lp.single 2 m v ∈ lpSubspace G := by
  intro k
  rw [lp.coeFn_single]
  by_cases hkm : k = m
  · subst hkm; simpa using hv
  · simp [Pi.single_eq_of_ne hkm]

/-- Whenever `G` is closed in `H`, `lpSubspace G` is closed in `lp (fun _ : ℕ ↦ H) 2`. -/
theorem isClosed_lpSubspace {G : Submodule ℂ H} (hG : IsClosed (G : Set H)) :
    IsClosed (lpSubspace G : Set (lp (fun _ : ℕ ↦ H) 2)) := by
  have heq : (lpSubspace G : Set (lp (fun _ : ℕ ↦ H) 2)) =
      ⋂ m : ℕ, (lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 m) ⁻¹' (G : Set H) := by
    ext ξ; simp [mem_lpSubspace_iff]
  rw [heq]
  exact isClosed_iInter fun m ↦ hG.preimage (lp.evalCLM ℂ (fun _ : ℕ ↦ H) 2 m).continuous

/-- When `H` and `↥G` are complete, `↥(lpSubspace G)` is complete. -/
instance instCompleteSpaceLpSubspace [CompleteSpace H] (G : Submodule ℂ H) [CompleteSpace ↥G] :
    CompleteSpace ↥(lpSubspace G) :=
  (isClosed_lpSubspace (completeSpace_coe_iff_isComplete.mp ‹_›).isClosed).completeSpace_coe

/-- Whenever `G` admits an orthogonal projection in `H`, `lpSubspace G` admits an orthogonal
projection in `lp (fun _ : ℕ ↦ H) 2`. -/
instance instHasOrthogonalProjectionLpSubspace (G : Submodule ℂ H) [G.HasOrthogonalProjection] :
    (lpSubspace G).HasOrthogonalProjection where
  exists_orthogonal ξ := by
    let P_lp : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
      lp.mapCLM 2 (fun _ : ℕ ↦ G.starProjection) zero_le_one fun _ ↦ G.starProjection_norm_le
    have hmem : P_lp ξ ∈ lpSubspace G := fun m ↦ by
      simp [P_lp, Submodule.starProjection_apply_mem]
    refine ⟨P_lp ξ, hmem, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro η hη
    rw [lp.inner_eq_tsum]
    have hzero (m : ℕ) : ⟪η m, (ξ - P_lp ξ) m⟫_ℂ = 0 := by
      rw [FunLike.coe_sub, Pi.sub_apply, show P_lp ξ m = G.starProjection (ξ m) by simp [P_lp],
        ← inner_conj_symm, G.starProjection_inner_eq_zero (ξ m) (η m) (hη m), map_zero]
    simp_rw [hzero]
    exact tsum_zero

/-- Coordinatewise evaluation of `(lpSubspace G).starProjection`:
`((lpSubspace G).starProjection ξ) m = G.starProjection (ξ m)`. -/
@[simp, grind =]
theorem starProjection_lpSubspace_apply (G : Submodule ℂ H) [G.HasOrthogonalProjection]
    (ξ : lp (fun _ : ℕ ↦ H) 2) (m : ℕ) :
    (lpSubspace G).starProjection ξ m = G.starProjection (ξ m) := by
  let P_lp : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
    lp.mapCLM 2 (fun _ : ℕ ↦ G.starProjection) zero_le_one fun _ ↦ G.starProjection_norm_le
  have hmem : P_lp ξ ∈ lpSubspace G := fun k ↦ by
    simp [P_lp, Submodule.starProjection_apply_mem]
  have heq : (lpSubspace G).starProjection ξ = P_lp ξ := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun η hη ↦ ?_
    rw [lp.inner_eq_tsum]
    have hzero (k : ℕ) : ⟪(ξ - P_lp ξ) k, η k⟫_ℂ = 0 := by
      rw [FunLike.coe_sub, Pi.sub_apply, show P_lp ξ k = G.starProjection (ξ k) by simp [P_lp]]
      exact G.starProjection_inner_eq_zero (ξ k) (η k) (hη k)
    simp_rw [hzero]
    exact tsum_zero
  rw [heq]
  simp [P_lp]

end LpSubspace

/-! ### 2. Outer Operator Polynomials -/

section OuterOpPolynomial

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An analytic operator polynomial `q : (H →L[ℂ] H)[X]` is **outer** with target subspace
`G : Submodule ℂ H` if `G` is closed in `H`, every coefficient `q.coeff k` has range contained in
`G`, and the closure of the range of `toeplitzSeqOp q.toLaurent` equals `lpSubspace G`. -/
def IsOuterOpPolynomial (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H) : Prop :=
  IsClosed (G : Set H) ∧
    (∀ k : ℕ, LinearMap.range (q.coeff k).toLinearMap ≤ G) ∧
    (toeplitzSeqOp q.toLaurent).range.topologicalClosure = lpSubspace G

theorem isOuterOpPolynomial_def (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H) :
    IsOuterOpPolynomial q G =
      (IsClosed (G : Set H) ∧
        (∀ k : ℕ, LinearMap.range (q.coeff k).toLinearMap ≤ G) ∧
        (toeplitzSeqOp q.toLaurent).range.topologicalClosure = lpSubspace G) :=
  (rfl)

@[grind =]
theorem isOuterOpPolynomial_iff {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H} :
    IsOuterOpPolynomial q G ↔
      IsClosed (G : Set H) ∧
        (∀ k : ℕ, LinearMap.range (q.coeff k).toLinearMap ≤ G) ∧
        (toeplitzSeqOp q.toLaurent).range.topologicalClosure = lpSubspace G :=
  (Iff.rfl)

/-- Under `IsOuterOpPolynomial q G`, the target subspace `G` is closed in `H`. -/
theorem IsOuterOpPolynomial.isClosed {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H}
    (hq : IsOuterOpPolynomial q G) : IsClosed (G : Set H) :=
  hq.1

/-- Under `IsOuterOpPolynomial q G`, `↥G` is a complete Hilbert space. -/
theorem IsOuterOpPolynomial.completeSpace {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H}
    (hq : IsOuterOpPolynomial q G) : CompleteSpace ↥G :=
  hq.isClosed.completeSpace_coe

/-- Under `IsOuterOpPolynomial q G`, every coefficient `q.coeff k` maps into `G`. -/
theorem IsOuterOpPolynomial.range_coeff_le {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H}
    (hq : IsOuterOpPolynomial q G) (k : ℕ) :
    LinearMap.range (q.coeff k).toLinearMap ≤ G :=
  hq.2.1 k

/-- Under `IsOuterOpPolynomial q G`,
`closure (range (toeplitzSeqOp q.toLaurent)) = lpSubspace G`. -/
theorem IsOuterOpPolynomial.topologicalClosure_range_toeplitzSeqOp
    {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H} (hq : IsOuterOpPolynomial q G) :
    (toeplitzSeqOp q.toLaurent).range.topologicalClosure = lpSubspace G :=
  hq.2.2

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {S₁ S₂ : Submodule ℂ E} [h₁ : S₁.HasOrthogonalProjection] [h₂ : S₂.HasOrthogonalProjection]
    (h : S₁ = S₂) : S₁.starProjection = S₂.starProjection := by
  subst h; congr

/-- For an outer operator polynomial `q` with target subspace `G`, the orthogonal projection onto
`closure (range (toeplitzSeqOp q.toLaurent))` acts coordinatewise as `G.starProjection`. -/
theorem IsOuterOpPolynomial.starProjection_closure_range_toeplitzSeqOp_apply
    {q : (H →L[ℂ] H)[X]} {G : Submodule ℂ H} (hq : IsOuterOpPolynomial q G)
    [G.HasOrthogonalProjection] (ξ : lp (fun _ : ℕ ↦ H) 2) (m : ℕ) :
    (toeplitzSeqOp q.toLaurent).range.topologicalClosure.starProjection ξ m =
      G.starProjection (ξ m) := by
  rw [starProjection_congr hq.topologicalClosure_range_toeplitzSeqOp,
    starProjection_lpSubspace_apply]

end OuterOpPolynomial

/-! ### 3. Abstract Energy-Model Pure Shift Isometry and Polar Wandering Embedding -/

section RosenblumHelpers

private lemma coeff_toLaurent_natCast {R : Type*} [Semiring R] (q : R[X]) (k : ℕ) :
    q.toLaurent.coeff (k : ℤ) = q.coeff k := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, h₁, h₂,
      Polynomial.coeff_add]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    simp [Nat.cast_inj]

private lemma coeff_toLaurent_of_neg {R : Type*} [Semiring R] (q : R[X]) {d : ℤ} (hd : d < 0) :
    q.toLaurent.coeff d = 0 := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, FunLike.coe_add, Pi.add_apply, h₁, h₂, add_zero]
  | monomial m a =>
    rw [Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

section InnerProductHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma ext_lp_of_inner_single
    {A B : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2}
    (h : ∀ (i j : ℕ) (v w : H),
      ⟪lp.single 2 i v, A (lp.single 2 j w)⟫_ℂ =
        ⟪lp.single 2 i v, B (lp.single 2 j w)⟫_ℂ) : A = B := by
  have hsingle (j : ℕ) (w : H) : A (lp.single 2 j w) = B (lp.single 2 j w) := by
    ext i
    refine ext_inner_left ℂ fun v ↦ ?_
    simpa only [lp.inner_single_left] using h i j v w
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have hhasSum := lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  exact (hhasSum.mapL A).unique ((hhasSum.mapL B).congr_fun fun j ↦ hsingle j (ξ j))

private def lpLiftIsometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖) :
    lp (fun _ : ℕ ↦ W) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
  lp.mapCLM 2 (fun _ : ℕ ↦ Φ) zero_le_one fun _ ↦
    Φ.opNorm_le_bound zero_le_one fun w ↦ by rw [one_mul, hΦ w]

@[simp]
private lemma lpLiftIsometry_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖) (w : lp (fun _ : ℕ ↦ W) 2) (k : ℕ) :
    lpLiftIsometry Φ hΦ w k = Φ (w k) := by
  simp [lpLiftIsometry]

private lemma norm_lpLiftIsometry_apply {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖) (w : lp (fun _ : ℕ ↦ W) 2) :
    ‖lpLiftIsometry Φ hΦ w‖ = ‖w‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.hasSum_norm hp (lpLiftIsometry Φ hΦ w)
  have h2 := lp.hasSum_norm hp w
  have heq : (fun k : ℕ ↦ ‖lpLiftIsometry Φ hΦ w k‖ ^ (2 : ℝ≥0∞).toReal) =
      fun k : ℕ ↦ ‖w k‖ ^ (2 : ℝ≥0∞).toReal := by
    funext k; rw [lpLiftIsometry_apply, hΦ]
  rw [heq] at h1
  exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp.ne').mp (h1.unique h2)

private lemma inner_lpLiftIsometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖) (w₁ w₂ : lp (fun _ : ℕ ↦ W) 2) :
    ⟪lpLiftIsometry Φ hΦ w₁, lpLiftIsometry Φ hΦ w₂⟫_ℂ = ⟪w₁, w₂⟫_ℂ := by
  let LI : lp (fun _ : ℕ ↦ W) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ ↦ H) 2 :=
    { toLinearMap := (lpLiftIsometry Φ hΦ).toLinearMap
      norm_map' := norm_lpLiftIsometry_apply Φ hΦ }
  exact LI.inner_map_map w₁ w₂

private lemma lpLiftIsometry_lpRightShift {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖)
    (w : lp (fun _ : ℕ ↦ W) 2) :
    lpLiftIsometry Φ hΦ (InnerProductSpace.lpRightShift ℂ W w) =
      InnerProductSpace.lpRightShift ℂ H (lpLiftIsometry Φ hΦ w) := by
  ext (_ | k) <;> simp

private lemma eq_zero_of_forall_inner_apply_single_eq_zero
    {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {E : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] M} (hE_dense : DenseRange E)
    {u : M} (hu : ∀ (r : ℕ) (v : H), ⟪E (lp.single 2 r v), u⟫_ℂ = 0) : u = 0 := by
  have hEξ (ξ : lp (fun _ : ℕ ↦ H) 2) : ⟪u, E ξ⟫_ℂ = 0 := by
    let φ : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] ℂ := (innerSL ℂ u).comp E
    have hsum := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).mapL φ
    have hzero : (fun r : ℕ ↦ φ (lp.single 2 r (ξ r))) = 0 := by
      funext r
      change ⟪u, E (lp.single 2 r (ξ r))⟫_ℂ = 0
      rw [← inner_conj_symm, hu r (ξ r), map_zero]
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero
  have heq : (fun w : M ↦ ⟪u, w⟫_ℂ) = 0 :=
    hE_dense.equalizer (continuous_const.inner continuous_id) continuous_const (funext hEξ)
  exact inner_self_eq_zero.mp (congrFun heq u)

end InnerProductHelpers

section CompleteHelpers

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma adjoint_lpRightShift_comp_toeplitzSeqOp_comp (p : (H →L[ℂ] H)[T;T⁻¹]) :
    (InnerProductSpace.lpRightShift ℂ H)† ∘L toeplitzSeqOp p ∘L
      InnerProductSpace.lpRightShift ℂ H = toeplitzSeqOp p := by
  refine ext_lp_of_inner_single fun i j v w ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.lpRightShift_single,
    InnerProductSpace.lpRightShift_single, inner_single_toeplitzSeqOp_single,
    inner_single_toeplitzSeqOp_single]
  have hij : ((i + 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) = (i : ℤ) - (j : ℤ) := by omega
  rw [hij]

private lemma range_lpLiftIsometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖) :
    LinearMap.range (lpLiftIsometry Φ hΦ).toLinearMap =
      lpSubspace (LinearMap.range Φ.toLinearMap) := by
  have hiso : Isometry Φ := AddMonoidHomClass.isometry_of_norm Φ hΦ
  have hΦadj : Φ† ∘L Φ = 1 := (ContinuousLinearMap.isometry_iff_adjoint_comp_self Φ).mp hiso
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩ m
    exact ⟨w m, lpLiftIsometry_apply Φ hΦ w m⟩
  · intro η hη
    let Ψ : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ W) 2 :=
      lp.mapCLM 2 (fun _ : ℕ ↦ Φ†) (norm_nonneg (Φ†)) fun _ ↦ le_rfl
    refine ⟨Ψ η, ?_⟩
    ext m
    rcases hη m with ⟨wm, hwm⟩
    rw [ContinuousLinearMap.coe_coe] at hwm
    change Φ ((Φ†) (η m)) = η m
    have hwm' : (Φ†) (Φ wm) = wm := DFunLike.congr_fun hΦadj wm
    rw [← hwm, hwm']

private lemma topologicalClosure_range_lpLiftIsometry_comp
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (Φ : W →L[ℂ] H) (hΦ : ∀ w : W, ‖Φ w‖ = ‖w‖)
    (Ψ : M ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ W) 2)
    (E : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] M) (hE_dense : DenseRange E) :
    (lpLiftIsometry Φ hΦ ∘L (Ψ : M →L[ℂ] lp (fun _ : ℕ ↦ W) 2) ∘L E).range.topologicalClosure =
      lpSubspace (LinearMap.range Φ.toLinearMap) := by
  let LΦ := lpLiftIsometry Φ hΦ
  let ΨL : M →L[ℂ] lp (fun _ : ℕ ↦ W) 2 := Ψ
  let Q := LΦ ∘L ΨL ∘L E
  have hG_closed : IsClosed ((LinearMap.range Φ.toLinearMap : Submodule ℂ H) : Set H) :=
    (AddMonoidHomClass.isometry_of_norm Φ hΦ).isClosedEmbedding.isClosed_range
  refine le_antisymm ?_ ?_
  · refine Submodule.topologicalClosure_minimal _ ?_ (isClosed_lpSubspace hG_closed)
    rintro _ ⟨ξ, rfl⟩
    rw [← range_lpLiftIsometry Φ hΦ]
    exact ⟨ΨL (E ξ), rfl⟩
  · intro η hη
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    rw [← range_lpLiftIsometry Φ hΦ] at hη
    rcases hη with ⟨w, rfl⟩
    let u := Ψ.symm w
    have hu_mem : u ∈ closure (Set.range E) := hE_dense u
    have hmap : (LΦ ∘L ΨL) u ∈ closure ((LΦ ∘L ΨL) '' Set.range E) :=
      image_closure_subset_closure_image (LΦ ∘L ΨL).continuous ⟨u, hu_mem, rfl⟩
    have hu_eq : (LΦ ∘L ΨL) u = LΦ w := by simp [ΨL, u]
    change LΦ w ∈ closure (Q.range : Set (lp (fun _ : ℕ ↦ H) 2))
    rw [← hu_eq]
    refine closure_mono ?_ hmap
    rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact ⟨ξ, rfl⟩

private lemma isPureIsometry_factorThru_lpRightShift (n : ℕ) {p : (H →L[ℂ] H)[T;T⁻¹]}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (E : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] M) (hE_dense : DenseRange E)
    (hE_inner : ∀ ξ η : lp (fun _ : ℕ ↦ H) 2, ⟪E ξ, E η⟫_ℂ = ⟪ξ, toeplitzSeqOp p η⟫_ℂ) :
    let S := InnerProductSpace.lpRightShift ℂ H
    let V : M →L[ℂ] M := (E ∘L S).factorThru E
    (∀ ξ : lp (fun _ : ℕ ↦ H) 2, V (E ξ) = E (S ξ)) ∧
      (∀ {r : ℕ}, n < r → ∀ v : H, ((V†) ^ r) (E (lp.single 2 0 v)) = 0) ∧
      IsPureIsometry V := by
  intro S V
  have hES_norm (ξ : lp (fun _ : ℕ ↦ H) 2) : ‖(E ∘L S) ξ‖ = ‖E ξ‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), ContinuousLinearMap.comp_apply, hE_inner, hE_inner]
    congr 1
    calc ⟪S ξ, toeplitzSeqOp p (S ξ)⟫_ℂ
        = ⟪ξ, (S† ∘L toeplitzSeqOp p ∘L S) ξ⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ξ, toeplitzSeqOp p ξ⟫_ℂ := by rw [adjoint_lpRightShift_comp_toeplitzSeqOp_comp]
  have hVE (ξ : lp (fun _ : ℕ ↦ H) 2) : V (E ξ) = E (S ξ) :=
    ContinuousLinearMap.factorThru_apply_apply ⟨1, fun x ↦ by rw [one_mul, hES_norm x]⟩ ξ
  have hVE_pow (r : ℕ) (ξ : lp (fun _ : ℕ ↦ H) 2) : (V ^ r) (E ξ) = E ((S ^ r) ξ) := by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ', mul_apply_eq_comp, ih, hVE, pow_succ', mul_apply_eq_comp]
  have hV_iso : Isometry V := AddMonoidHomClass.isometry_of_norm V
    (ContinuousLinearMap.norm_factorThru_apply_of_denseRange hES_norm hE_dense)
  have hV_pow_iso (r : ℕ) : Isometry (V ^ r) := by
    induction r with
    | zero => rw [pow_zero]; exact isometry_id
    | succ k ih => rw [pow_succ, ContinuousLinearMap.mul_def]; exact ih.comp hV_iso
  have hadj_vanish {r : ℕ} (hr : n < r) (v : H) :
      ((V†) ^ r) (E (lp.single 2 0 v)) = 0 := by
    refine eq_zero_of_forall_inner_apply_single_eq_zero hE_dense fun m h ↦ ?_
    have hadj_pow : (V†) ^ r = (V ^ r)† := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← star_pow, ContinuousLinearMap.star_eq_adjoint]
    rw [hadj_pow, ContinuousLinearMap.adjoint_inner_right, hVE_pow,
      InnerProductSpace.lpRightShift_pow_single, hE_inner, inner_single_toeplitzSeqOp_single]
    have hgt : (n : ℤ) < |(((m + r : ℕ) : ℤ) - (0 : ℕ))| := by
      rw [Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (by omega : n < m + r)
    rw [hsupp _ hgt, zero_apply, inner_zero_right]
  refine ⟨hVE, @hadj_vanish, hV_iso, ?_⟩
  rw [eq_bot_iff]; intro u hu; rw [Submodule.mem_bot]
  refine eq_zero_of_forall_inner_apply_single_eq_zero hE_dense fun m v ↦ ?_
  rcases (Submodule.mem_iInf _).mp hu (m + (n + 1)) with ⟨g, rfl⟩
  have hsingle : E (lp.single 2 m v) = (V ^ m) (E (lp.single 2 0 v)) := by
    rw [hVE_pow, InnerProductSpace.lpRightShift_pow_single, zero_add]
  let LIm : M →ₗᵢ[ℂ] M :=
    { toLinearMap := (V ^ m).toLinearMap
      norm_map' := (hV_pow_iso m).norm_map_of_map_zero (map_zero _) }
  change ⟪E (lp.single 2 m v), (V ^ (m + (n + 1))) g⟫_ℂ = 0
  rw [hsingle, pow_add, mul_apply_eq_comp]
  change ⟪LIm (E (lp.single 2 0 v)), LIm ((V ^ (n + 1)) g)⟫_ℂ = 0
  have hadj_pow : (V ^ (n + 1))† = (V†) ^ (n + 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, ContinuousLinearMap.star_eq_adjoint]
  rw [LIm.inner_map_map, ← ContinuousLinearMap.adjoint_inner_left, hadj_pow,
    hadj_vanish (Nat.lt_succ_self n) v, inner_zero_left]

/-- Core operator-theoretic Rosenblum engine operating on any complete complex Hilbert space `M`
equipped with a dense-range energy map `E : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] M` satisfying
`⟪E ξ, E η⟫_ℂ = ⟪ξ, toeplitzSeqOp p η⟫_ℂ`. Keeping `M` abstract avoids unfolding `CFC.sqrt` or
`Subtype` instances during Wold and polar-decomposition manipulations. -/
private theorem exists_outer_of_energy_model (n : ℕ) {p : (H →L[ℂ] H)[T;T⁻¹]}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    {M : Type u} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]
    (E : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] M) (hE_dense : DenseRange E)
    (hE_inner : ∀ ξ η : lp (fun _ : ℕ ↦ H) 2, ⟪E ξ, E η⟫_ℂ = ⟪ξ, toeplitzSeqOp p η⟫_ℂ) :
    ∃ (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H),
      q.natDegree ≤ n ∧ IsOuterOpPolynomial q G ∧ star q.toLaurent * q.toLaurent = p := by
  let S := InnerProductSpace.lpRightShift ℂ H
  let V : M →L[ℂ] M := (E ∘L S).factorThru E
  obtain ⟨hVE, hadj_vanish, hV_pure⟩ :=
    isPureIsometry_factorThru_lpRightShift n hsupp E hE_dense hE_inner
  let j₀ : H →L[ℂ] M := E ∘L lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ H) 2 0
  let W := wanderingSubspace V
  let Y : ℕ → H →L[ℂ] ↥W := fun k ↦ W.orthogonalProjectionOnto ∘L ((V†) ^ k) ∘L j₀
  have hY_gt {k : ℕ} (hk : n < k) : Y k = 0 := by
    ext v
    simp only [Y, j₀, ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      zero_apply]
    rw [hadj_vanish hk v, map_zero]
  have hinj : Function.Injective ((Y 0)†) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    change (w : M) = 0
    refine eq_zero_of_forall_inner_apply_single_eq_zero hE_dense fun r v ↦ ?_
    rcases r with _ | m
    · have hproj : ⟪Y 0 v, w⟫_ℂ = ⟪E (lp.single 2 0 v), (w : M)⟫_ℂ := by
        simp only [Y, j₀, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
          ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply]
        exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w _
      have hY : ⟪Y 0 v, w⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hw, inner_zero_right]
      exact hproj.symm.trans hY
    · have hshift : lp.single (E := fun _ : ℕ ↦ H) 2 (m + 1) v = S (lp.single 2 m v) :=
        (InnerProductSpace.lpRightShift_single m v).symm
      rw [hshift, ← hVE]
      exact mem_wanderingSubspace_iff.mp w.property _
  let Φ : ↥W →L[ℂ] H := ((Y 0)†).polarFactor
  have hΦ_norm (w : ↥W) : ‖Φ w‖ = ‖w‖ :=
    ((Y 0)†).norm_polarFactor_apply_of_injective hinj w
  have hΦ_iso : Isometry Φ := AddMonoidHomClass.isometry_of_norm Φ hΦ_norm
  let G : Submodule ℂ H := LinearMap.range Φ.toLinearMap
  have hG_closed : IsClosed (G : Set H) := hΦ_iso.isClosedEmbedding.isClosed_range
  let y : ℕ → H →L[ℂ] H := fun k ↦ Φ ∘L Y k
  let q : (H →L[ℂ] H)[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (y k) * Polynomial.X ^ k
  have hq_deg : q.natDegree ≤ n := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le n, fun k hk ↦ (Polynomial.natDegree_C_mul_X_pow_le (y k) k).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
  have hq_coeff (k : ℕ) : q.coeff k = y k := by
    have hsum_coeff : q.coeff k =
        ∑ i ∈ Finset.range (n + 1), (Polynomial.C (y i) * Polynomial.X ^ i).coeff k :=
      map_sum (AddMonoidHom.mk' (fun f : (H →L[ℂ] H)[X] ↦ f.coeff k)
        (fun f g ↦ Polynomial.coeff_add f g k)) _ _
    rw [hsum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hk : k ≤ n
    · have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      rw [Finset.sum_ite_eq (Finset.range (n + 1)) k y, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    · have hnot : k ∉ Finset.range (n + 1) := by rw [Finset.mem_range]; omega
      rw [Finset.sum_ite_eq (Finset.range (n + 1)) k y, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      simp [y, hY_gt (not_le.mp hk)]
  let LΦ := lpLiftIsometry Φ hΦ_norm
  let Ψ : M →L[ℂ] lp (fun _ : ℕ ↦ ↥W) 2 := woldEquiv hV_pure
  let Q : lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2 := LΦ ∘L Ψ ∘L E
  have hQ_gram : Q† ∘L Q = toeplitzSeqOp p := by
    ext η : 1
    refine ext_inner_left ℂ fun ξ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    simp only [Q, Ψ, ContinuousLinearMap.comp_apply]
    change ⟪LΦ (woldEquiv hV_pure (E ξ)),
        LΦ (woldEquiv hV_pure (E η))⟫_ℂ = ⟪ξ, toeplitzSeqOp p η⟫_ℂ
    rw [inner_lpLiftIsometry, LinearIsometryEquiv.inner_map_map, hE_inner]
  have hQ_comm_apply (ξ : lp (fun _ : ℕ ↦ H) 2) : Q (S ξ) = S (Q ξ) := by
    ext m
    simp only [Q, Ψ, ContinuousLinearMap.comp_apply]
    change (LΦ (woldEquiv hV_pure (E (S ξ)))) m =
      (S (LΦ (woldEquiv hV_pure (E ξ)))) m
    rw [← hVE, woldEquiv_map_eq_lpRightShift, lpLiftIsometry_lpRightShift]
  have hQ_comm_pow (j : ℕ) (ξ : lp (fun _ : ℕ ↦ H) 2) : Q ((S ^ j) ξ) = (S ^ j) (Q ξ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hQ_comm_apply, ih]
  have hQ_single_zero (v : H) (i : ℕ) : Q (lp.single 2 0 v) i = q.coeff i v := by
    rw [hq_coeff]
    simp only [Q, LΦ, Ψ, y, Y, j₀, ContinuousLinearMap.comp_apply, lpLiftIsometry_apply,
      lp.singleContinuousLinearMap_apply]
    congr 1
  have hQ_eq_toeplitz : Q = toeplitzSeqOp q.toLaurent := by
    refine ext_lp_of_inner_single fun i j v w ↦ ?_
    have hshift : lp.single (E := fun _ : ℕ ↦ H) 2 j w = (S ^ j) (lp.single 2 0 w) := by
      rw [InnerProductSpace.lpRightShift_pow_single, zero_add]
    have hQj : Q (lp.single 2 j w) = (S ^ j) (Q (lp.single 2 0 w)) := by
      rw [hshift, hQ_comm_pow]
    rw [hQj, lp.inner_single_left, inner_single_toeplitzSeqOp_single]
    rcases lt_or_ge i j with hij | hji
    · rw [InnerProductSpace.lpRightShift_pow_apply_of_lt _ hij,
        coeff_toLaurent_of_neg q (by omega : (i : ℤ) - (j : ℤ) < 0), zero_apply]
    · have hij_eq : i = (i - j) + j := (Nat.sub_add_cancel hji).symm
      have hint_eq : (i : ℤ) - (j : ℤ) = ((i - j : ℕ) : ℤ) := by omega
      conv_lhs => rw [hij_eq, InnerProductSpace.lpRightShift_pow_apply_add, hQ_single_zero]
      rw [hint_eq, coeff_toLaurent_natCast]
  have hQ_range_closure : Q.range.topologicalClosure = lpSubspace G :=
    topologicalClosure_range_lpLiftIsometry_comp Φ hΦ_norm
      (woldEquiv hV_pure) E hE_dense
  have houter : IsOuterOpPolynomial q G := by
    refine ⟨hG_closed, fun k ↦ ?_, ?_⟩
    · rw [hq_coeff]; rintro _ ⟨v, rfl⟩; exact ⟨Y k v, rfl⟩
    · rwa [← hQ_eq_toeplitz]
  have hfac : star q.toLaurent * q.toLaurent = p := by
    apply toeplitzSeqOp_injective
    rw [← toeplitzSeqOp_toLaurent_star_comp_self, ← adjoint_toeplitzSeqOp, ← hQ_eq_toeplitz,
      hQ_gram]
  exact ⟨q, G, hq_deg, houter, hfac⟩

end CompleteHelpers

end RosenblumHelpers

/-! ### 4. Rosenblum's Operator Fejér–Riesz Theorem -/

section RosenblumTheorem

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Rosenblum's Operator Fejér–Riesz Theorem (Toeplitz positivity form,
 ).**
If `p: (H →L[ℂ] H)[T;T⁻¹]` is supported in `[-n, n]` and satisfies `0 ≤ toeplitzSeqOp p` on
`lp (fun _: ℕ ↦ H) 2`, then there exist an operator polynomial `q: (H →L[ℂ] H)[X]` with
`q.natDegree ≤ n` and a closed subspace `G: Submodule ℂ H` such that `IsOuterOpPolynomial q G`
and `star q.toLaurent * q.toLaurent = p`. -/
theorem exists_outer_operator_fejerRiesz_of_toeplitzSeqOp_nonneg (n : ℕ)
    {p : (H →L[ℂ] H)[T;T⁻¹]} (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    (hT : 0 ≤ toeplitzSeqOp p) :
    ∃ (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H),
      q.natDegree ≤ n ∧ IsOuterOpPolynomial q G ∧ star q.toLaurent * q.toLaurent = p :=
  exists_outer_of_energy_model n hsupp
    (ContinuousLinearMap.energyEmbedding (toeplitzSeqOp p))
    (ContinuousLinearMap.denseRange_energyEmbedding (toeplitzSeqOp p))
    (ContinuousLinearMap.inner_energyEmbedding hT)

/-- **Rosenblum's Operator Fejér–Riesz Theorem.**
For any complete complex Hilbert space `H`, degree bound `n: ℕ`, and operator-valued Laurent
polynomial `p: (H →L[ℂ] H)[T;T⁻¹]` supported in `[-n, n]` with `0 ≤ unitCircleEval p z` for all
`z: ℂ` on the unit circle (`‖z‖ = 1`), there exist `q: (H →L[ℂ] H)[X]` with `q.natDegree ≤ n`
and a closed subspace `G: Submodule ℂ H` such that `IsOuterOpPolynomial q G` and
`star q.toLaurent * q.toLaurent = p`. -/
theorem exists_outer_operator_fejerRiesz (n : ℕ) {p : (H →L[ℂ] H)[T;T⁻¹]}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z) :
    ∃ (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H),
      q.natDegree ≤ n ∧ IsOuterOpPolynomial q G ∧ star q.toLaurent * q.toLaurent = p :=
  exists_outer_operator_fejerRiesz_of_toeplitzSeqOp_nonneg n hsupp
    ((toeplitzSeqOp_nonneg_iff p).mpr hpos)

/-- Pointwise unit-circle Gram factorization `(q(z))† ∘L q(z) = p(z)` for `‖z‖ = 1` deduced from
`star q.toLaurent * q.toLaurent = p`. -/
theorem adjoint_unitCircleEval_comp_self_of_star_mul_eq {q : (H →L[ℂ] H)[X]}
    {p : (H →L[ℂ] H)[T;T⁻¹]} (hfac : star q.toLaurent * q.toLaurent = p)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (unitCircleEval q.toLaurent z)† ∘L unitCircleEval q.toLaurent z = unitCircleEval p z := by
  rw [← hfac, unitCircleEval_star_mul_self hz, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.mul_def]

/-- Toeplitz operator Gram factorization `(T_q)† ∘L T_q = T_p` on `lp (fun _ : ℕ ↦ H) 2` deduced
from `star q.toLaurent * q.toLaurent = p`. -/
theorem adjoint_toeplitzSeqOp_comp_self_of_star_mul_eq {q : (H →L[ℂ] H)[X]}
    {p : (H →L[ℂ] H)[T;T⁻¹]} (hfac : star q.toLaurent * q.toLaurent = p) :
    (toeplitzSeqOp q.toLaurent)† ∘L toeplitzSeqOp q.toLaurent = toeplitzSeqOp p := by
  rw [adjoint_toeplitzSeqOp, toeplitzSeqOp_toLaurent_star_comp_self, hfac]

/-- Full statement of Rosenblum's Operator Fejér–Riesz Theorem combining the algebraic Laurent
factorization, degree bound, outerness, pointwise unit-circle Gram identity, and Toeplitz Gram
identity. -/
theorem exists_outer_operator_fejerRiesz_full (n : ℕ) {p : (H →L[ℂ] H)[T;T⁻¹]}
    (hsupp : ∀ k : ℤ, (n : ℤ) < |k| → p.coeff k = 0)
    (hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z) :
    ∃ (q : (H →L[ℂ] H)[X]) (G : Submodule ℂ H),
      q.natDegree ≤ n ∧ IsOuterOpPolynomial q G ∧ star q.toLaurent * q.toLaurent = p ∧
      (∀ z : ℂ, ‖z‖ = 1 →
        (unitCircleEval q.toLaurent z)† ∘L unitCircleEval q.toLaurent z = unitCircleEval p z) ∧
      (toeplitzSeqOp q.toLaurent)† ∘L toeplitzSeqOp q.toLaurent = toeplitzSeqOp p := by
  obtain ⟨q, G, hdeg, houter, hfac⟩ := exists_outer_operator_fejerRiesz n hsupp hpos
  exact ⟨q, G, hdeg, houter, hfac,
    fun _ hz ↦ adjoint_unitCircleEval_comp_self_of_star_mul_eq hfac hz,
    adjoint_toeplitzSeqOp_comp_self_of_star_mul_eq hfac⟩

end RosenblumTheorem

/-! ### 5. Singular Rank-One Benchmark Witness on `EuclideanSpace ℂ (Fin 2)` -/

section Witness

/-- **Singular rank-one witness on `EuclideanSpace ℂ (Fin 2)`**: the constant Laurent symbol
`p = C P₁` (where `P₁` is the rank-one orthogonal projection onto `e₀ = (1, 0)`) is positive on the
unit circle, admits an outer factorization `(q, G)` with proper nonzero target subspace
`⊥ < G < ⊤`, and **every** degree-`0` outer factorization `(q, G)` of `p` satisfies `G ≠ ⊥` and
`G ≠ ⊤` (showing that `G = ⊤` is impossible for singular operator symbols). -/
theorem exists_proper_subspace_outer_fejerRiesz_fin_two :
    ∃ p : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))[T;T⁻¹],
      (∀ k : ℤ, (0 : ℕ) < |k| → p.coeff k = 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z) ∧
      (∃ (q : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))[X])
          (G : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
        q.natDegree ≤ 0 ∧ IsOuterOpPolynomial q G ∧ star q.toLaurent * q.toLaurent = p ∧
          G ≠ ⊥ ∧ G ≠ ⊤) ∧
      (∀ (q : (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))[X])
          (G : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
        q.natDegree ≤ 0 → IsOuterOpPolynomial q G → star q.toLaurent * q.toLaurent = p →
          G ≠ ⊥ ∧ G ≠ ⊤) := by
  let E2 := EuclideanSpace ℂ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single 0 1
  let e₁ : E2 := EuclideanSpace.single 1 1
  let P₁ : E2 →L[ℂ] E2 := InnerProductSpace.rankOne ℂ e₀ e₀
  let p : (E2 →L[ℂ] E2)[T;T⁻¹] := C P₁
  have he₀_norm : ⟪e₀, e₀⟫_ℂ = 1 := by
    change ⟪EuclideanSpace.single 0 (1 : ℂ), e₀⟫_ℂ = 1
    rw [EuclideanSpace.inner_single_left]
    simp [e₀]
  have he₀e₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    change ⟪EuclideanSpace.single 0 (1 : ℂ), e₁⟫_ℂ = 0
    rw [EuclideanSpace.inner_single_left]
    simp [e₁]
  have hP₁_pos : 0 ≤ P₁ :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (InnerProductSpace.isPositive_rankOne_self e₀)
  have hP₁_e₀ : P₁ e₀ = e₀ := by rw [InnerProductSpace.rankOne_apply, he₀_norm, one_smul]
  have hP₁_e₁ : P₁ e₁ = 0 := by rw [InnerProductSpace.rankOne_apply, he₀e₁, zero_smul]
  have hp_supp : ∀ k : ℤ, (0 : ℕ) < |k| → p.coeff k = 0 := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ by simp [h] at hk
    simp [p, C_apply, hk0]
  have hp_pos : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ unitCircleEval p z := fun z _ ↦ by
    simpa [p] using hP₁_pos
  have hproper : ∀ (q : (E2 →L[ℂ] E2)[X]) (G : Submodule ℂ E2),
      q.natDegree ≤ 0 → IsOuterOpPolynomial q G → star q.toLaurent * q.toLaurent = p →
        G ≠ ⊥ ∧ G ≠ ⊤ := by
    intro q G hdeg houter hfac
    have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.eq_zero_of_le_zero hdeg)
    set Q₀ : E2 →L[ℂ] E2 := q.coeff 0
    have hQ₀_gram : Q₀† ∘L Q₀ = P₁ := by
      have h0 := congrArg (fun r : (E2 →L[ℂ] E2)[T;T⁻¹] ↦ r.coeff 0) hfac
      rw [hq_eq, Polynomial.toLaurent_C, star_C, ← map_mul, C_apply, C_apply] at h0
      simpa [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using h0
    refine ⟨?_, ?_⟩
    · intro hbot
      have hrange0 : ∀ v : E2, Q₀ v = 0 := fun v ↦ by
        have hmem : Q₀ v ∈ G := houter.range_coeff_le 0 ⟨v, rfl⟩
        rwa [hbot, Submodule.mem_bot] at hmem
      have hP₁e₀_zero : P₁ e₀ = 0 := by rw [← hQ₀_gram]; simp [hrange0]
      rw [hP₁_e₀] at hP₁e₀_zero
      have h10 : (1 : ℂ) = 0 := by simpa [e₀] using congrArg (fun v : E2 ↦ v 0) hP₁e₀_zero
      exact one_ne_zero h10
    · intro htop
      have hQ₀e₁ : Q₀ e₁ = 0 := by
        have hsq : ‖Q₀ e₁‖ ^ 2 = 0 := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.comp_apply, hQ₀_gram, hP₁_e₁, inner_zero_right, map_zero]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hcoord0 (ξ : lp (fun _ : ℕ ↦ E2) 2) :
          (toeplitzSeqOp q.toLaurent ξ) 0 = Q₀ (ξ 0) := by
        have hT_eq : toeplitzSeqOp q.toLaurent = toeplitzSeqOp (C Q₀) := by
          rw [hq_eq, Polynomial.toLaurent_C]
        rw [hT_eq]
        refine ext_inner_left ℂ fun v ↦ ?_
        have hsum := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ).mapL
          ((innerSL ℂ (lp.single (E := fun _ : ℕ ↦ E2) 2 0 v)).comp (toeplitzSeqOp (C Q₀)))
        have hterm (j : ℕ) :
            ⟪lp.single 2 0 v, toeplitzSeqOp (C Q₀) (lp.single 2 j (ξ j))⟫_ℂ =
              if j = 0 then ⟪v, Q₀ (ξ 0)⟫_ℂ else 0 := by
          rw [inner_single_toeplitzSeqOp_single, C_apply]
          rcases j with _ | m
          · simp
          · have hne : ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, zero_apply, inner_zero_right,
              ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
        have hlhs : ⟪lp.single 2 0 v, toeplitzSeqOp (C Q₀) ξ⟫_ℂ = ⟪v, Q₀ (ξ 0)⟫_ℂ := by
          have hcongr : (fun j : ℕ ↦
              ((innerSL ℂ (lp.single (E := fun _ : ℕ ↦ E2) 2 0 v)).comp (toeplitzSeqOp (C Q₀)))
                (lp.single 2 j (ξ j))) =
              fun j : ℕ ↦ if j = 0 then ⟪v, Q₀ (ξ 0)⟫_ℂ else 0 := funext hterm
          rw [hcongr] at hsum
          exact hsum.unique (hasSum_ite_eq 0 ⟪v, Q₀ (ξ 0)⟫_ℂ)
        simpa only [lp.inner_single_left] using hlhs
      let K₀ : Submodule ℂ (lp (fun _ : ℕ ↦ E2) 2) :=
        (LinearMap.range Q₀.toLinearMap).comap (lp.evalCLM ℂ (fun _ : ℕ ↦ E2) 2 0).toLinearMap
      have hK₀_closed : IsClosed (K₀ : Set (lp (fun _ : ℕ ↦ E2) 2)) :=
        (LinearMap.range Q₀.toLinearMap).isClosed_of_finiteDimensional.preimage
          (lp.evalCLM ℂ (fun _ : ℕ ↦ E2) 2 0).continuous
      have hle_K₀ : lpSubspace G ≤ K₀ := by
        rw [← houter.topologicalClosure_range_toeplitzSeqOp]
        refine Submodule.topologicalClosure_minimal _ ?_ hK₀_closed
        rintro _ ⟨ξ, rfl⟩
        change (toeplitzSeqOp q.toLaurent ξ) 0 ∈ LinearMap.range Q₀.toLinearMap
        rw [hcoord0]
        exact ⟨ξ 0, rfl⟩
      have hsurj : Function.Surjective Q₀.toLinearMap := by
        intro y
        have hy_mem : lp.single 2 0 y ∈ lpSubspace G := by
          rw [htop, lpSubspace_top]; exact Submodule.mem_top
        simpa [K₀] using hle_K₀ hy_mem
      have hinj_Q₀ : Function.Injective Q₀.toLinearMap :=
        LinearMap.injective_iff_surjective.mpr hsurj
      have he₁_zero : e₁ = 0 := hinj_Q₀ (by simpa using hQ₀e₁)
      have h10 : (1 : ℂ) = 0 := by simpa [e₁] using congrArg (fun v : E2 ↦ v 1) he₁_zero
      exact one_ne_zero h10
  obtain ⟨q, G, hdeg, houter, hfac⟩ := exists_outer_operator_fejerRiesz 0 hp_supp hp_pos
  exact ⟨p, hp_supp, hp_pos,
    ⟨q, G, hdeg, houter, hfac, hproper q G hdeg houter hfac⟩, hproper⟩

end Witness

end PaperLib.LaurentPolynomial

/-! ### 6. Bilateral-Shift Sharpness for Wold Pure Isometries -/

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap

section BilateralShiftWoldSharpness

/-- For any complex inner product space `H`, the wandering subspace of the bilateral right shift
`(PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap` on
`lp (fun _ : ℤ ↦ H) 2` is trivial (`⊥`). -/
theorem wanderingSubspace_vecBilateralShift_eq_bot (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    wanderingSubspace
      (PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap = ⊥ := by
  rw [eq_bot_iff]
  intro ξ hξ
  rw [Submodule.mem_bot]
  have h0 := (mem_wanderingSubspace_iff.mp hξ) ((PaperLib.lp.vecBilateralShift H).symm ξ)
  change ⟪PaperLib.lp.vecBilateralShift H ((PaperLib.lp.vecBilateralShift H).symm ξ), ξ⟫_ℂ = 0 at h0
  rw [LinearIsometryEquiv.apply_symm_apply] at h0
  exact inner_self_eq_zero.mp h0

/-- For any complex inner product space `H`, the intersection of the ranges of all powers of the
bilateral right shift `(PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap` on
`lp (fun _ : ℤ ↦ H) 2` is the entire space `⊤`. -/
theorem iInf_range_pow_vecBilateralShift_eq_top (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (⨅ k : ℕ, LinearMap.range
      ((((PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap) ^
        k).toLinearMap)) = ⊤ := by
  set U : lp (fun _ : ℤ ↦ H) 2 →L[ℂ] lp (fun _ : ℤ ↦ H) 2 :=
    (PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap
  have hsurj : ∀ k : ℕ, Function.Surjective (U ^ k) := by
    intro k
    induction k with
    | zero =>
      intro ξ
      exact ⟨ξ, by simp⟩
    | succ k ih =>
      intro ξ
      obtain ⟨η, rfl⟩ := ih ξ
      refine ⟨(PaperLib.lp.vecBilateralShift H).symm η, ?_⟩
      rw [pow_succ, mul_apply_eq_comp]
      change (U ^ k) (PaperLib.lp.vecBilateralShift H
        ((PaperLib.lp.vecBilateralShift H).symm η)) = (U ^ k) η
      rw [LinearIsometryEquiv.apply_symm_apply]
  rw [eq_top_iff]
  intro ξ _
  rw [Submodule.mem_iInf]
  intro k
  exact hsurj k ξ

/-- **Bilateral-shift sharpness witness.**
On any nontrivial complex inner product space `H`, the bilateral right shift
`(PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap` on
`lp (fun _: ℤ ↦ H) 2` is not a pure isometry. -/
theorem not_isPureIsometry_vecBilateralShift (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] :
    ¬ IsPureIsometry
      (PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hmem :
      _root_.lp.single 2 (0 : ℤ) v ∈
        (⨅ k : ℕ, LinearMap.range
          ((((PaperLib.lp.vecBilateralShift H).toLinearIsometry.toContinuousLinearMap) ^
            k).toLinearMap)) := by
    rw [iInf_range_pow_vecBilateralShift_eq_top H]
    exact Submodule.mem_top
  rw [h.iInf_range_pow_eq_bot, Submodule.mem_bot] at hmem
  exact hv (by simpa using congrArg (fun ξ : lp (fun _ : ℤ ↦ H) 2 ↦ ξ 0) hmem)

end BilateralShiftWoldSharpness

end PaperLib.ContinuousLinearMap

end
