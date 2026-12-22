module

public import PaperLib.Analysis.InnerProductSpace.ScalableFrame.Basic

import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Scalable Frames: Farkas Duality, 2D Quadrant Criterion, and Minimal Carathéodory Bounds

Matrix dimensions of self-adjoint operators over `ℝ` and `ℂ`, rank-one positive-cone Farkas
duality (Kutyniok--Okoudjou--Philipp--Tuley), the 2D real double-cone and open-quadrant
characterizations, minimal scalable frames (`FiniteFrame.IsMinimalScalable`), rank-one linear
independence and uniqueness of minimal scalings, Carathéodory support bounds over `ℝ` and `ℂ`,
and exact-dimension orthogonal-basis equivalence.

## Main declarations & source correspondence

* `thm:scalable-frame-duality-farkas` & `thm:scalable-frame-duality-two-dim`:
  `FiniteFrame.finrank_selfAdjoint_matrix_le`, `FiniteFrame.finrank_selfAdjoint_matrix_real`,
  `FiniteFrame.finrank_selfAdjoint_matrix_complex`,
  `FiniteFrame.isScalable_iff_not_exists_isSymmetric_trace_lt_zero`,
  `FiniteFrame.isScalable_iff_not_exists_isSelfAdjoint_trace_lt_zero`,
  `FiniteFrame.isScalable_iff_not_exists_isSymmetric_trace_eq_zero_pos`,
  `FiniteFrame.isScalable_iff_not_exists_orthonormalBasis_abs_inner_lt`,
  `FiniteFrame.isScalable_iff_not_exists_unit_orthogonal_abs_inner_lt`,
  `FiniteFrame.isScalable_iff_not_exists_orthonormalBasis_openQuadrant`.
* `def:scalable-frame-duality-minimal` & `thm:scalable-frame-duality-caratheodory`:
  `FiniteFrame.IsMinimalScalable`, `FiniteFrame.isMinimalScalable_def`,
  `FiniteFrame.isMinimalScalable_iff`, `FiniteFrame.IsMinimalScalable.isScalable`,
  `FiniteFrame.IsMinimalScalable.isStrictScaling`,
  `FiniteFrame.IsMinimalScalable.isStrictlyScalable`, `FiniteFrame.IsMinimalScalable.ne_zero`,
  `FiniteFrame.isMinimalScalable_iff_forall_scaling_pos`,
  `FiniteFrame.isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne`,
  `FiniteFrame.IsMinimalScalable.unique_nonneg_scaling`,
  `FiniteFrame.IsMinimalScalable.card_le_finrank_sq`,
  `FiniteFrame.IsMinimalScalable.card_le_finrank_real`,
  `FiniteFrame.IsMinimalScalable.card_le_finrank_complex`,
  `FiniteFrame.IsScalable.exists_isMinimalScalable_subfamily`,
  `FiniteFrame.IsScalable.exists_scaling_card_support_le`,
  `FiniteFrame.IsScalable.exists_scaling_card_support_le_real`,
  `FiniteFrame.IsScalable.exists_scaling_card_support_le_complex`,
  `FiniteFrame.IsScalable.finrank_le_card`, `FiniteFrame.isScalable_iff_orthogonal_basis`,
  `FiniteFrame.isScalable_iff_isMinimalScalable_of_card_eq_finrank`.

## References

* Peter G. Casazza, Laura De Carli, Tin T. Tran, *Piecewise scalable frames*, arXiv:2203.12678
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Module (finrank)
open scoped InnerProductSpace InnerProduct Matrix

namespace FiniteFrame

/-! ### Self-Adjoint Matrix Dimensions and Rank-One Farkas Duality -/

section FarkasDuality

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

private lemma two_mul_card_strictUpper_add (n : ℕ) :
    2 * Fintype.card { p : Fin n × Fin n // p.1 < p.2 } + n = n * n := by
  let sLt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  let sEq : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 = p.2
  let sGt : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
  have hcard_lt : sLt.card = Fintype.card { p : Fin n × Fin n // p.1 < p.2 } :=
    (Fintype.card_of_subtype sLt fun _ ↦ by simp [sLt]).symm
  have hcard_gt : sGt.card = sLt.card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have hcard_eq : sEq.card = n := by
    conv_rhs => rw [← Fintype.card_fin n]
    refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun p hp q hq h ↦
        Prod.ext h (by rw [← (Finset.mem_filter.mp hp).2, ← (Finset.mem_filter.mp hq).2, h]))
      (fun i _ ↦ ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
  have hunion : sLt ∪ (sEq ∪ sGt) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sLt, sEq,
      sGt]
    exact lt_trichotomy p.1 p.2
  have hdisj1 : Disjoint sLt (sEq ∪ sGt) := Finset.disjoint_left.mpr fun p hp h ↦ by
    have hlt := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hlt.ne (Finset.mem_filter.mp h1).2
    · exact lt_asymm hlt (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint sEq sGt := Finset.disjoint_left.mpr fun p hp h ↦ by
    exact (Finset.mem_filter.mp hp).2.symm.not_lt (Finset.mem_filter.mp h).2
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard_lt, hcard_gt, hcard_lt, hcard_eq]
    at htot
  omega

private lemma card_strictUpper (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n * (n - 1) / 2 := by
  have h := two_mul_card_strictUpper_add n
  cases n with
  | zero => simp at h ⊢
  | succ k =>
    have hk : 2 * Fintype.card { p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2 } = (k + 1) * k := by
      nlinarith
    rw [Nat.succ_sub_one, ← hk]
    omega

private def selfAdjointMatrixToCoords (n : ℕ) :
    selfAdjoint (Matrix (Fin n) (Fin n) 𝕜) →ₗ[ℝ]
      ((Fin n → ℝ) × ({ p : Fin n × Fin n // p.1 < p.2 } → 𝕜)) where
  toFun A := (fun i ↦ RCLike.re (A.val i i), fun p ↦ A.val p.val.1 p.val.2)
  map_add' A B := by ext <;> simp
  map_smul' r A := by
    ext
    · simp [RCLike.real_smul_eq_coe_mul]
    · simp [RCLike.real_smul_eq_coe_mul]

private lemma injective_selfAdjointMatrixToCoords (n : ℕ) :
    Function.Injective (selfAdjointMatrixToCoords (𝕜 := 𝕜) n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro A hA
  ext i j
  have hdiag : ∀ k, RCLike.re (A.val k k) = 0 := fun k ↦ congrFun (congrArg Prod.fst hA) k
  have hup : ∀ p : { p : Fin n × Fin n // p.1 < p.2 }, A.val p.val.1 p.val.2 = 0 := fun p ↦
    congrFun (congrArg Prod.snd hA) p
  have hsa : A.valᴴ = A.val := A.property
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hup ⟨(i, j), hij⟩
  · have hconj : star (A.val i i) = A.val i i := by
      have h := congrFun (congrFun hsa i) i
      simpa only [Matrix.conjTranspose_apply] using h
    have him : RCLike.im (A.val i i) = 0 := RCLike.conj_eq_iff_im.mp hconj
    rw [← RCLike.re_add_im (A.val i i), hdiag i, him]
    simp
  · have h := congrFun (congrFun hsa i) j
    rw [Matrix.conjTranspose_apply, hup ⟨(j, i), hij⟩, star_zero] at h
    exact h.symm

private lemma finrank_coords_target (n : ℕ) :
    finrank ℝ ((Fin n → ℝ) × ({ p : Fin n × Fin n // p.1 < p.2 } → 𝕜)) =
      n + n * (n - 1) / 2 * finrank ℝ 𝕜 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, Finset.sum_const, Finset.card_univ, card_strictUpper n, smul_eq_mul]

/-- Dimension upper bound `finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) ≤ n ^ 2`. -/
theorem finrank_selfAdjoint_matrix_le (n : ℕ) :
    finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) ≤ n ^ 2 := by
  have hle := (LinearMap.finrank_le_finrank_of_injective
    (injective_selfAdjointMatrixToCoords (𝕜 := 𝕜) n)).trans_eq (finrank_coords_target (𝕜 := 𝕜) n)
  have hk : finrank ℝ 𝕜 ≤ 2 := RCLike.finrank_le_two 𝕜
  have h2 := two_mul_card_strictUpper_add n
  rw [card_strictUpper n] at h2
  have hmul : n * (n - 1) / 2 * finrank ℝ 𝕜 ≤ n * (n - 1) / 2 * 2 := Nat.mul_le_mul_left _ hk
  have hsq : n + n * (n - 1) / 2 * 2 = n ^ 2 := by nlinarith
  omega

private lemma surjective_selfAdjointMatrixToCoords (n : ℕ) :
    Function.Surjective (selfAdjointMatrixToCoords (𝕜 := 𝕜) n) := by
  rintro ⟨d, u⟩
  let M : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦
    if h1 : i < j then u ⟨(i, j), h1⟩
    else if h2 : j < i then star (u ⟨(j, i), h2⟩)
    else (d i : 𝕜)
  have hM : M ∈ selfAdjoint (Matrix (Fin n) (Fin n) 𝕜) := by
    rw [selfAdjoint.mem_iff]
    ext i j
    rw [Matrix.star_apply]
    simp only [M, Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, not_lt_of_gt hij]
    · simp [RCLike.star_def]
    · simp [hij, not_lt_of_gt hij]
  refine ⟨⟨M, hM⟩, Prod.ext (funext fun i ↦ ?_) (funext fun p ↦ ?_)⟩
  · simp [selfAdjointMatrixToCoords, M]
  · simp [selfAdjointMatrixToCoords, M, p.property]

/-- Exact real dimension `finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) = n * (n + 1) / 2`.
-/
theorem finrank_selfAdjoint_matrix_real (n : ℕ) :
    finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℝ)) = n * (n + 1) / 2 := by
  have heq := (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _
    ⟨injective_selfAdjointMatrixToCoords (𝕜 := ℝ) n,
      surjective_selfAdjointMatrixToCoords (𝕜 := ℝ) n⟩)).trans (finrank_coords_target (𝕜 := ℝ) n)
  rw [Module.finrank_self, mul_one] at heq
  have h2 := two_mul_card_strictUpper_add n
  rw [card_strictUpper n] at h2
  have hmul2 : 2 * (n + n * (n - 1) / 2) = n * (n + 1) := by
    have hmul_id : n * n + n = n * (n + 1) := by ring
    omega
  rw [heq, ← hmul2, Nat.mul_div_right _ two_pos]

/-- Exact real dimension `finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2`. -/
theorem finrank_selfAdjoint_matrix_complex (n : ℕ) :
    finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) ℂ)) = n ^ 2 := by
  have heq := (LinearEquiv.finrank_eq (LinearEquiv.ofBijective _
    ⟨injective_selfAdjointMatrixToCoords (𝕜 := ℂ) n,
      surjective_selfAdjointMatrixToCoords (𝕜 := ℂ) n⟩)).trans (finrank_coords_target (𝕜 := ℂ) n)
  have hfc : finrank ℝ ℂ = 2 := by
    rw [LinearEquiv.finrank_eq Complex.equivRealProdCLM.toLinearEquiv, Module.finrank_prod,
      Module.finrank_self]
  rw [hfc] at heq
  have h2 := two_mul_card_strictUpper_add n
  rw [card_strictUpper n] at h2
  have hsq : n + n * (n - 1) / 2 * 2 = n ^ 2 := by nlinarith
  exact heq.trans hsq

private def hsDualMap (n : ℕ) :
    selfAdjoint (Matrix (Fin n) (Fin n) 𝕜) →ₗ[ℝ]
      Module.Dual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) where
  toFun Y :=
    { toFun := fun A ↦ RCLike.re (Matrix.trace (A.val * Y.val))
      map_add' := fun A B ↦ by simp [Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r A ↦ by
        simp [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul] }
  map_add' Y Z := by ext A; simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r Y := by
    ext A
    simp [Matrix.trace_smul, RCLike.real_smul_eq_coe_mul]

private lemma bijective_hsDualMap (n : ℕ) :
    Function.Bijective (hsDualMap (𝕜 := 𝕜) n) := by
  have hinj : Function.Injective (hsDualMap (𝕜 := 𝕜) n) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro Y hY
    have htr : RCLike.re (Matrix.trace (Y.val * Y.val)) = 0 :=
      congrArg (fun f : Module.Dual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) ↦ f Y) hY
    have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖Y.val i j‖ ^ 2 = 0 := by
      rw [← htr]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hconj : Y.val j i = star (Y.val i j) := by
        have h := congrFun (congrFun Y.property j) i
        rw [Matrix.star_apply] at h
        exact h.symm
      rw [hconj, RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have h0 : ∀ i j : Fin n, Y.val i j = 0 := fun i j ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum i (Finset.mem_univ i)
      have hij := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j
        (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    ext i j
    exact h0 i j
  have : Module.Finite ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) :=
    Module.Finite.of_injective (selfAdjointMatrixToCoords (𝕜 := 𝕜) n)
      (injective_selfAdjointMatrixToCoords (𝕜 := 𝕜) n)
  have hdual : finrank ℝ (Module.Dual ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜))) =
      finrank ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) :=
    LinearEquiv.finrank_eq (Module.Basis.ofVectorSpace ℝ _).toDualEquiv.symm
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdual.symm).mp hinj⟩

private lemma trace_comp_sum_rankOne {ι : Type*} [Fintype ι] [FiniteDimensional 𝕜 E]
    (Y : E →ₗ[𝕜] E) {w : ι → ℝ} {Φ : ι → E}
    (hsum : ∑ i : ι, (w i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1) :
    RCLike.re (LinearMap.trace 𝕜 E Y) = ∑ i : ι, w i * RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜 := by
  have h1 : (∑ i : ι, (w i : 𝕜) • (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap) =
      LinearMap.id := by
    simp_rw [← ContinuousLinearMap.toLinearMap_smul]
    rw [← ContinuousLinearMap.toLinearMap_sum, hsum, ContinuousLinearMap.toLinearMap_one]
    rfl
  have hcomp_sum :
      Y ∘ₗ (∑ i : ι, (w i : 𝕜) • (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap) =
        ∑ i : ι, (w i : 𝕜) • (Y ∘ₗ (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap) := by
    ext x
    simp [map_sum, map_smul]
  have heq : LinearMap.trace 𝕜 E Y =
      ∑ i : ι, (w i : 𝕜) *
        LinearMap.trace 𝕜 E (Y ∘ₗ (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap) := by
    conv_lhs => rw [← LinearMap.comp_id Y, ← h1, hcomp_sum]
    simp only [map_sum, LinearMap.map_smul, smul_eq_mul]
  have hre := congrArg RCLike.re heq
  rw [map_sum] at hre
  refine hre.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hcomp : Y ∘ₗ (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap =
      (InnerProductSpace.rankOne 𝕜 (Y (Φ i)) (Φ i)).toLinearMap := by
    ext x; simp
  rw [hcomp, InnerProductSpace.trace_rankOne, RCLike.re_ofReal_mul]

/-- **Rank-one positive-cone Farkas duality (Kutyniok--Okoudjou--Philipp--Tuley).** In finite
dimension, `Φ : ι → E` is scalable over `𝕜` if and only if there is no symmetric operator
`Y : E →ₗ[𝕜] E` with `0 ≤ RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜` for all `i` and
`RCLike.re (LinearMap.trace 𝕜 E Y) < 0`. -/
theorem isScalable_iff_not_exists_isSymmetric_trace_lt_zero [FiniteDimensional 𝕜 E]
    [Fintype ι] {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ¬ ∃ Y : E →ₗ[𝕜] E, Y.IsSymmetric ∧
        (∀ i, 0 ≤ RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜) ∧
        RCLike.re (LinearMap.trace 𝕜 E Y) < 0 := by
  classical
  constructor
  · rintro h ⟨Y, _, hY_nonneg, hY_tr⟩
    obtain ⟨w, hw, hsum⟩ := isScalable_iff_exists_nonneg_sum_smul_rankOne.mp h
    have hnonneg : 0 ≤ RCLike.re (LinearMap.trace 𝕜 E Y) := by
      rw [trace_comp_sum_rankOne Y hsum]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hY_nonneg i)
    linarith
  · intro hnot
    by_contra hnot_sc
    let b := stdOrthonormalBasis 𝕜 E
    let n := finrank 𝕜 E
    let equiv : (E →ₗ[𝕜] E) ≃⋆ₐ[𝕜] Matrix (Fin n) (Fin n) 𝕜 :=
      LinearMap.toMatrixOrthonormal b
    let Tmat (i : ι) : selfAdjoint (Matrix (Fin n) (Fin n) 𝕜) :=
      ⟨equiv (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap, by
        rw [selfAdjoint.mem_iff, ← map_star]
        congr 1
        have := FiniteDimensional.completeSpace 𝕜 E
        rw [LinearMap.star_eq_adjoint]
        exact (InnerProductSpace.isSymmetric_rankOne_self (Φ i)).adjoint_eq⟩
    let C : PointedCone ℝ (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) :=
      PointedCone.hull ℝ (Set.range Tmat)
    have hone_not_mem : (1 : selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)) ∉ C := by
      intro hmem
      obtain ⟨w, hwsum⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmem
      apply hnot_sc
      rw [isScalable_iff_exists_nonneg_sum_smul_rankOne]
      refine ⟨fun i ↦ (w i : ℝ), fun i ↦ (w i).val_nonneg, ?_⟩
      have h1 := congrArg
        (AddSubmonoid.subtype (selfAdjoint (Matrix (Fin n) (Fin n) 𝕜)).toAddSubmonoid) hwsum
      rw [map_sum] at h1
      change (∑ i : ι, (w i : ℝ) • (Tmat i).val) = (1 : Matrix (Fin n) (Fin n) 𝕜) at h1
      have h1' : (∑ i : ι, ((w i : ℝ) : 𝕜) • (Tmat i).val) = (1 : Matrix (Fin n) (Fin n) 𝕜) := by
        convert h1 using 2
        exact algebraMap_smul 𝕜 (w _ : ℝ) (Tmat _).val
      have heq_mat : equiv (∑ i : ι, ((w i : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap) = equiv 1 := by
        simpa only [map_sum, map_smul, Tmat, map_one] using h1'
      apply ContinuousLinearMap.coe_injective
      simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_one] using equiv.injective heq_mat
    have hCfg : C.FG := Submodule.fg_span (Set.finite_range Tmat)
    obtain ⟨f, hfC, hf1⟩ := hCfg.exists_cone_dual_nonneg_and_lt_zero hone_not_mem
    obtain ⟨Ymat, rfl⟩ := (bijective_hsDualMap (𝕜 := 𝕜) n).2 f
    let Y : E →ₗ[𝕜] E := equiv.symm Ymat.val
    have hYsym : Y.IsSymmetric := by
      have := FiniteDimensional.completeSpace 𝕜 E
      have hadj : LinearMap.adjoint Y = Y := by
        have h1 : equiv Y = Ymat.val := equiv.apply_symm_apply Ymat.val
        have hY2 : Ymat.valᴴ = Ymat.val := Ymat.property
        have hadj_mat := LinearMap.toMatrix_adjoint b b Y
        change equiv (LinearMap.adjoint Y) = (equiv Y)ᴴ at hadj_mat
        exact equiv.injective (hadj_mat.trans (by rw [h1, hY2, ← h1]; rfl))
      intro x y
      rw [← LinearMap.adjoint_inner_right Y x y, hadj]
    have hY_nonneg : ∀ i, 0 ≤ RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜 := fun i ↦ by
      have hfi := hfC (Tmat i) (PointedCone.subset_hull ⟨i, rfl⟩)
      have hpair : RCLike.re (Matrix.trace ((Tmat i).val * Ymat.val)) =
          RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜 := by
        have heq : (Tmat i).val * Ymat.val =
            equiv ((InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap * Y) := by
          rw [map_mul]; congr 1; exact (equiv.apply_symm_apply Ymat.val).symm
        rw [heq]
        have htr_eq : Matrix.trace
            (equiv ((InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap * Y)) =
            LinearMap.trace 𝕜 E ((InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap * Y) := by
          rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis]; rfl
        rw [htr_eq, LinearMap.trace_mul_comm]
        have hcomp : Y ∘ₗ (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap =
            (InnerProductSpace.rankOne 𝕜 (Y (Φ i)) (Φ i)).toLinearMap := by
          ext x; simp
        change RCLike.re (LinearMap.trace 𝕜 E
          (Y ∘ₗ (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap)) = _
        rw [hcomp, InnerProductSpace.trace_rankOne]
      simpa only [hsDualMap, LinearMap.coe_mk, AddHom.coe_mk] using hpair ▸ hfi
    have hY_tr : RCLike.re (LinearMap.trace 𝕜 E Y) < 0 := by
      have htr_eq : LinearMap.trace 𝕜 E Y = Matrix.trace Ymat.val := by
        rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis]
        change Matrix.trace (equiv Y) = Matrix.trace Ymat.val
        rw [equiv.apply_symm_apply]
      rw [htr_eq]
      change RCLike.re (Matrix.trace ((1 : Matrix (Fin n) (Fin n) 𝕜) * Ymat.val)) < 0 at hf1
      rwa [Matrix.one_mul] at hf1
    exact hnot ⟨Y, hYsym, hY_nonneg, hY_tr⟩

/-- Self-adjoint bounded operator form of the rank-one Farkas duality theorem. -/
theorem isScalable_iff_not_exists_isSelfAdjoint_trace_lt_zero [FiniteDimensional 𝕜 E]
    [CompleteSpace E] [Fintype ι] {Φ : ι → E} :
    IsScalable 𝕜 Φ ↔
      ¬ ∃ Y : E →L[𝕜] E, IsSelfAdjoint Y ∧
        (∀ i, 0 ≤ RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜) ∧
        RCLike.re (LinearMap.trace 𝕜 E Y.toLinearMap) < 0 := by
  rw [isScalable_iff_not_exists_isSymmetric_trace_lt_zero]
  refine not_congr ⟨fun ⟨Y, hYsym, h1, h2⟩ ↦ ?_, fun ⟨Y, hYsa, h1, h2⟩ ↦
    ⟨Y.toLinearMap, hYsa.isSymmetric, h1, h2⟩⟩
  exact ⟨⟨Y, hYsym.continuous⟩, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr hYsym,
    h1, h2⟩

/-- **KOPT traceless strict-positivity criterion.** For a nowhere-zero finite family `Φ : ι → E`
in a positive-dimensional finite-dimensional space (`0 < finrank 𝕜 E`), `Φ` is scalable if and
only if there is no symmetric operator `Y : E →ₗ[𝕜] E` with `RCLike.re (LinearMap.trace 𝕜 E Y) = 0`
and `0 < RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜` for all `i`. -/
theorem isScalable_iff_not_exists_isSymmetric_trace_eq_zero_pos [FiniteDimensional 𝕜 E]
    [Fintype ι] (hd : 0 < finrank 𝕜 E) {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsScalable 𝕜 Φ ↔
      ¬ ∃ Y : E →ₗ[𝕜] E, Y.IsSymmetric ∧
        RCLike.re (LinearMap.trace 𝕜 E Y) = 0 ∧
        ∀ i, 0 < RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜 := by
  constructor
  · rintro h ⟨Y, _, hY_tr, hY_pos⟩
    obtain ⟨w, hw, hsum⟩ := isScalable_iff_exists_nonneg_sum_smul_rankOne.mp h
    have htr : ∑ i : ι, w i * RCLike.re ⟪Φ i, Y (Φ i)⟫_𝕜 = 0 := by
      rw [← trace_comp_sum_rankOne Y hsum, hY_tr]
    have hw0 : ∀ i, w i = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hw j) (hY_pos j).le).mp htr i (Finset.mem_univ i)
      exact (mul_eq_zero.mp hi).resolve_right (hY_pos i).ne'
    have h10 : (1 : E →L[𝕜] E) = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hw0 i]
    have hnt : Nontrivial E := Module.nontrivial_of_finrank_pos hd
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    exact hv (DFunLike.congr_fun h10 v)
  · intro hnot
    rw [isScalable_iff_not_exists_isSymmetric_trace_lt_zero]
    rintro ⟨Y, hYsym, hY_nonneg, hY_tr⟩
    set d : ℝ := (finrank 𝕜 E : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr hd
    let c : ℝ := (-RCLike.re (LinearMap.trace 𝕜 E Y)) / d
    have hc_pos : 0 < c := div_pos (neg_pos.mpr hY_tr) hd_pos
    let Z : E →ₗ[𝕜] E := Y + (c : 𝕜) • LinearMap.id
    have hZsym : Z.IsSymmetric := hYsym.add (LinearMap.IsSymmetric.id.smul (RCLike.conj_ofReal c))
    have hZtr : RCLike.re (LinearMap.trace 𝕜 E Z) = 0 := by
      simp only [Z, map_add, LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul,
        RCLike.re_ofReal_mul, RCLike.natCast_re, c]
      field_simp [hd_pos.ne']
      ring
    have hZpos : ∀ i, 0 < RCLike.re ⟪Φ i, Z (Φ i)⟫_𝕜 := fun i ↦ by
      simp only [Z, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_add_right,
        inner_smul_right, inner_self_eq_norm_sq_to_K, map_add, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_mul, RCLike.ofReal_re]
      have hnorm : 0 < ‖Φ i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hΦ i))
      linarith [hY_nonneg i, mul_pos hc_pos hnorm]
    exact hnot ⟨Z, hZsym, hZtr, hZpos⟩

end FarkasDuality

section RealCone

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **2D geometric characterization (Kutyniok--Okoudjou--Philipp--Tuley, orthonormal-basis
form).** In a 2-dimensional real inner product space, a nowhere-zero finite family `Φ : ι → E` is
scalable if and only if there is no orthonormal basis `(b 0, b 1)` of `E` confining every `Φ i` to
the open double-cone `|⟪Φ i, b 1⟫_ℝ| < |⟪Φ i, b 0⟫_ℝ|`. -/
theorem isScalable_iff_not_exists_orthonormalBasis_abs_inner_lt
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2) {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsScalable ℝ Φ ↔
      ¬ ∃ b : OrthonormalBasis (Fin 2) ℝ E, ∀ i, |⟪Φ i, b 1⟫_ℝ| < |⟪Φ i, b 0⟫_ℝ| := by
  have hd : 0 < finrank ℝ E := by omega
  rcases isEmpty_or_nonempty ι with hE | ⟨⟨i₀⟩⟩
  · constructor
    · intro h ⟨_, _⟩
      obtain ⟨c, _, hp⟩ := h
      have h0 : ‖(stdOrthonormalBasis ℝ E) ⟨0, hd⟩‖ ^ 2 = 0 := by
        have hx := isParseval_iff.mp hp ((stdOrthonormalBasis ℝ E) ⟨0, hd⟩)
        simpa [Finset.sum_empty] using hx.symm
      rw [(stdOrthonormalBasis ℝ E).orthonormal.norm_eq_one _, one_pow] at h0
      exact one_ne_zero h0
    · intro hnot
      exfalso
      apply hnot
      exact ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hdim), fun i ↦ (hE.false i).elim⟩
  · rw [isScalable_iff_not_exists_isSymmetric_trace_eq_zero_pos hd hΦ]
    refine not_congr ⟨fun ⟨Y, hYsym, hYtr, hYpos⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · have := FiniteDimensional.completeSpace ℝ E
      let b0 := hYsym.eigenvectorBasis hdim
      let μ := hYsym.eigenvalues hdim
      have hsum_eig : μ 0 + μ 1 = 0 := by
        have h := hYsym.trace_eq_sum_eigenvalues hdim
        rw [Fin.sum_univ_two] at h
        rw [RCLike.re_to_real] at hYtr
        exact h.symm.trans hYtr
      let σ : Fin 2 ≃ Fin 2 := if μ 0 ≤ μ 1 then Equiv.swap 0 1 else Equiv.refl (Fin 2)
      let b := b0.reindex σ
      have hb_eig : ∀ j : Fin 2, Y (b j) = μ (σ.symm j) • b j := fun j ↦ by
        rw [show b j = b0 (σ.symm j) from OrthonormalBasis.coe_reindex b0 σ ▸ rfl]
        exact hYsym.apply_eigenvectorBasis hdim (σ.symm j)
      have hle : μ (σ.symm 1) ≤ μ (σ.symm 0) := by
        by_cases hμ : μ 0 ≤ μ 1
        · simp [σ, hμ]
        · simpa [σ, hμ] using (not_le.mp hμ).le
      have hsum_perm : μ (σ.symm 0) + μ (σ.symm 1) = 0 := by
        by_cases hμ : μ 0 ≤ μ 1
        · simp only [σ, hμ, ↓reduceIte, Equiv.symm_swap, Equiv.swap_apply_left,
            Equiv.swap_apply_right]
          linarith
        · simp [σ, hμ, hsum_eig]
      have hquad : ∀ i : ι,
          ⟪Φ i, Y (Φ i)⟫_ℝ =
            μ (σ.symm 0) * ⟪Φ i, b 0⟫_ℝ ^ 2 + μ (σ.symm 1) * ⟪Φ i, b 1⟫_ℝ ^ 2 := fun i ↦ by
        have hrepr := b.sum_repr' (Φ i)
        rw [Fin.sum_univ_two] at hrepr
        have hYphi : Y (Φ i) =
            (⟪Φ i, b 0⟫_ℝ * μ (σ.symm 0)) • b 0 +
              (⟪Φ i, b 1⟫_ℝ * μ (σ.symm 1)) • b 1 := by
          conv_lhs => rw [← hrepr]
          simp only [map_add, map_smul, hb_eig, smul_smul, real_inner_comm (Φ i)]
        rw [hYphi, inner_add_right, inner_smul_right, inner_smul_right]
        ring
      have h0_pos : 0 < μ (σ.symm 0) := by
        by_contra hle0
        push Not at hle0
        have h0eq : μ (σ.symm 0) = 0 := by linarith
        have h1eq : μ (σ.symm 1) = 0 := by linarith
        have hval := hquad i₀
        rw [h0eq, h1eq, zero_mul, zero_mul, add_zero] at hval
        exact (hYpos i₀).ne' (by simp [hval])
      refine ⟨b, fun i ↦ ?_⟩
      have hpos_i : 0 < μ (σ.symm 0) * (⟪Φ i, b 0⟫_ℝ ^ 2 - ⟪Φ i, b 1⟫_ℝ ^ 2) := by
        have h1 : μ (σ.symm 1) = -μ (σ.symm 0) := by linarith
        have h2 := hquad i
        rw [h1] at h2
        have h3 := hYpos i
        rw [RCLike.re_to_real, h2] at h3
        linarith
      have hsq_lt : ⟪Φ i, b 1⟫_ℝ ^ 2 < ⟪Φ i, b 0⟫_ℝ ^ 2 := by
        have hdiff : 0 < ⟪Φ i, b 0⟫_ℝ ^ 2 - ⟪Φ i, b 1⟫_ℝ ^ 2 :=
          (mul_pos_iff_of_pos_left h0_pos).mp hpos_i
        linarith
      rw [← sq_abs (⟪Φ i, b 1⟫_ℝ), ← sq_abs (⟪Φ i, b 0⟫_ℝ)] at hsq_lt
      exact (sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _)).mp hsq_lt
    · let Y : E →ₗ[ℝ] E :=
        (InnerProductSpace.rankOne ℝ (b 0) (b 0) -
          InnerProductSpace.rankOne ℝ (b 1) (b 1)).toLinearMap
      refine ⟨Y, (InnerProductSpace.isSymmetric_rankOne_self (b 0)).sub
        (InnerProductSpace.isSymmetric_rankOne_self (b 1)), ?_, fun i ↦ ?_⟩
      · simp only [Y, ContinuousLinearMap.toLinearMap_sub, map_sub]
        rw [InnerProductSpace.trace_rankOne, InnerProductSpace.trace_rankOne,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          b.orthonormal.norm_eq_one 0, b.orthonormal.norm_eq_one 1, sub_self]
      · simp only [Y, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply]
        change 0 < RCLike.re ⟪Φ i, (InnerProductSpace.rankOne ℝ (b 0) (b 0)) (Φ i) -
          (InnerProductSpace.rankOne ℝ (b 1) (b 1)) (Φ i)⟫_ℝ
        simp only [InnerProductSpace.rankOne_apply, inner_sub_right, inner_smul_right,
          RCLike.re_to_real]
        have h0 : ⟪b 0, Φ i⟫_ℝ = ⟪Φ i, b 0⟫_ℝ := real_inner_comm (Φ i) (b 0)
        have h1 : ⟪b 1, Φ i⟫_ℝ = ⟪Φ i, b 1⟫_ℝ := real_inner_comm (Φ i) (b 1)
        have hsq : |⟪Φ i, b 1⟫_ℝ| ^ 2 < |⟪Φ i, b 0⟫_ℝ| ^ 2 :=
          pow_lt_pow_left₀ (hb i) (abs_nonneg _) two_ne_zero
        simp only [sq_abs] at hsq
        rw [h0, h1]
        nlinarith

private lemma orthonormalBasis_of_pair
    (hdim : finrank ℝ E = 2) {u v : E}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin 2) ℝ E, b 0 = u ∧ b 1 = v := by
  let f : Fin 2 → E := ![u, v]
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
    fin_cases i <;> fin_cases j <;> simp [f, hu, hv, huv, hvu]
  have hcard : Fintype.card (Fin 2) = finrank ℝ E := by simp [hdim]
  let bas : Module.Basis (Fin 2) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent hcard
  let b : OrthonormalBasis (Fin 2) ℝ E := bas.toOrthonormalBasis (by
    convert hf_orth using 1
    ext i
    simp [bas, coe_basisOfLinearIndependentOfCardEqFinrank])
  exact ⟨b, by simp [b, bas, coe_basisOfLinearIndependentOfCardEqFinrank, f],
    by simp [b, bas, coe_basisOfLinearIndependentOfCardEqFinrank, f]⟩

/-- **2D geometric characterization (orthogonal unit pair form).** In a 2-dimensional real inner
product space, a nowhere-zero finite family `Φ : ι → E` is scalable if and only if there is no
orthonormal pair `(u, v)` confining every `Φ i` to `|⟪Φ i, v⟫_ℝ| < |⟪Φ i, u⟫_ℝ|`. -/
theorem isScalable_iff_not_exists_unit_orthogonal_abs_inner_lt
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2) {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsScalable ℝ Φ ↔
      ¬ ∃ u v : E, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℝ = 0 ∧
        ∀ i, |⟪Φ i, v⟫_ℝ| < |⟪Φ i, u⟫_ℝ| := by
  rw [isScalable_iff_not_exists_orthonormalBasis_abs_inner_lt hdim hΦ]
  refine not_congr ⟨fun ⟨b, hb⟩ ↦ ⟨b 0, b 1, b.orthonormal.norm_eq_one 0,
    b.orthonormal.norm_eq_one 1, b.orthonormal.inner_eq_zero (by decide), hb⟩,
    fun ⟨u, v, hu, hv, huv, hlt⟩ ↦ ?_⟩
  obtain ⟨b, hb0, hb1⟩ := orthonormalBasis_of_pair hdim hu hv huv
  exact ⟨b, fun i ↦ by rw [hb0, hb1]; exact hlt i⟩

private lemma orthonormalBasis_rotated45 (hdim : finrank ℝ E = 2)
    (b : OrthonormalBasis (Fin 2) ℝ E) :
    ∃ b' : OrthonormalBasis (Fin 2) ℝ E,
      b' 0 = (Real.sqrt 2)⁻¹ • (b 0 + b 1) ∧ b' 1 = (Real.sqrt 2)⁻¹ • (b 0 - b 1) := by
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  have hr2 : r ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt two_pos.le, one_div]
  let u : E := r • (b 0 + b 1)
  let v : E := r • (b 0 - b 1)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, hr2, norm_add_sq_real,
        b.orthonormal.inner_eq_zero (by decide), b.orthonormal.norm_eq_one 0,
        b.orthonormal.norm_eq_one 1]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg u) two_ne_zero).mp hsq
  have hv : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mul_pow, hr2, norm_sub_sq_real,
        b.orthonormal.inner_eq_zero (by decide), b.orthonormal.norm_eq_one 0,
        b.orthonormal.norm_eq_one 1]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).mp hsq
  have huv : ⟪u, v⟫_ℝ = 0 := by
    simp only [u, v, inner_smul_left, inner_smul_right, inner_add_left, inner_sub_right,
      b.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
      b.orthonormal.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0),
      real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one]
    ring
  exact orthonormalBasis_of_pair hdim hu hv huv

/-- **2D open-quadrant characterization.** A nowhere-zero finite family `Φ : ι → E` in a
2-dimensional real inner product space is scalable if and only if no choice of signs
`ε : ι → ℝ` (`ε i = 1 ∨ ε i = -1`) places every `ε i • Φ i` inside the open first quadrant of
an orthonormal basis of `E`. -/
theorem isScalable_iff_not_exists_orthonormalBasis_openQuadrant
    [FiniteDimensional ℝ E] (hdim : finrank ℝ E = 2) {Φ : ι → E} (hΦ : ∀ i, Φ i ≠ 0) :
    IsScalable ℝ Φ ↔
      ¬ ∃ (b : OrthonormalBasis (Fin 2) ℝ E) (ε : ι → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ∀ i, 0 < ⟪ε i • Φ i, b 0⟫_ℝ ∧ 0 < ⟪ε i • Φ i, b 1⟫_ℝ := by
  rw [isScalable_iff_not_exists_orthonormalBasis_abs_inner_lt hdim hΦ]
  have hr_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr two_pos)
  refine not_congr ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨b, ε, hε, hpos⟩ ↦ ?_⟩
  · obtain ⟨b', hb0', hb1'⟩ := orthonormalBasis_rotated45 hdim b
    let ε : ι → ℝ := fun i ↦ if 0 ≤ ⟪Φ i, b 0⟫_ℝ then 1 else -1
    refine ⟨b', ε, fun i ↦ by dsimp [ε]; split_ifs <;> simp, fun i ↦ ?_⟩
    have hlt := hb i
    have h0_pos : 0 < ⟪ε i • Φ i, b 0⟫_ℝ := by
      dsimp [ε]
      split_ifs with h0
      · rw [one_smul]
        exact lt_of_le_of_ne h0 fun heq ↦ by
          rw [← heq, abs_zero] at hlt
          exact (abs_nonneg _).not_gt hlt
      · rw [neg_one_smul, inner_neg_left]
        linarith
    have h1_lt : |⟪ε i • Φ i, b 1⟫_ℝ| < ⟪ε i • Φ i, b 0⟫_ℝ := by
      have habs : |⟪ε i • Φ i, b 1⟫_ℝ| = |⟪Φ i, b 1⟫_ℝ| := by
        dsimp [ε]; split_ifs <;> simp
      have habs0 : ⟪ε i • Φ i, b 0⟫_ℝ = |⟪Φ i, b 0⟫_ℝ| := by
        dsimp [ε]; split_ifs with h0
        · simp [abs_of_nonneg h0]
        · simp [abs_of_neg (not_le.mp h0)]
      rw [habs, habs0]
      exact hlt
    have hneg := neg_lt_of_abs_lt h1_lt
    have hpos_le := lt_of_abs_lt h1_lt
    rw [hb0', hb1']
    simp only [inner_smul_right, inner_add_right, inner_sub_right]
    exact ⟨mul_pos hr_pos (by linarith), mul_pos hr_pos (by linarith)⟩
  · obtain ⟨b', hb0', hb1'⟩ := orthonormalBasis_rotated45 hdim b
    refine ⟨b', fun i ↦ ?_⟩
    rw [hb0', hb1']
    have habs_v : |⟪Φ i, (Real.sqrt 2)⁻¹ • (b 0 - b 1)⟫_ℝ| =
        |⟪ε i • Φ i, (Real.sqrt 2)⁻¹ • (b 0 - b 1)⟫_ℝ| := by
      rcases hε i with h | h <;> simp [h]
    have habs_u : |⟪Φ i, (Real.sqrt 2)⁻¹ • (b 0 + b 1)⟫_ℝ| =
        |⟪ε i • Φ i, (Real.sqrt 2)⁻¹ • (b 0 + b 1)⟫_ℝ| := by
      rcases hε i with h | h <;> simp [h]
    rw [habs_v, habs_u]
    simp only [inner_smul_right, inner_add_right, inner_sub_right, abs_mul, abs_of_pos hr_pos]
    refine mul_lt_mul_of_pos_left ?_ hr_pos
    have h0 := (hpos i).1
    have h1 := (hpos i).2
    rw [abs_of_pos (add_pos h0 h1)]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

end RealCone

/-! ### Minimal Scalable Frames and Carathéodory Bounds -/

section MinimalScalable

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

variable (𝕜) in
/-- A finite family `Φ : ι → E` is **minimally scalable** over `𝕜` if it is scalable over `𝕜`
and has no proper scalable subfamily `fun i : s ↦ Φ i` (`s : Finset ι`, `s ≠ Finset.univ`). -/
def IsMinimalScalable (Φ : ι → E) : Prop :=
  IsScalable 𝕜 Φ ∧ ∀ s : Finset ι, IsScalable 𝕜 (fun i : s ↦ Φ i) → s = Finset.univ

variable (𝕜) in
/-- Definitional equation for `FiniteFrame.IsMinimalScalable`. -/
theorem isMinimalScalable_def (Φ : ι → E) :
    IsMinimalScalable 𝕜 Φ =
      (IsScalable 𝕜 Φ ∧ ∀ s : Finset ι, IsScalable 𝕜 (fun i : s ↦ Φ i) → s = Finset.univ) := rfl

/-- Characterization of `FiniteFrame.IsMinimalScalable`. -/
@[simp, grind =]
theorem isMinimalScalable_iff {Φ : ι → E} :
    IsMinimalScalable 𝕜 Φ ↔
      IsScalable 𝕜 Φ ∧ ∀ s : Finset ι, IsScalable 𝕜 (fun i : s ↦ Φ i) → s = Finset.univ := Iff.rfl

/-- Every minimally scalable family is scalable. -/
theorem IsMinimalScalable.isScalable {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ) :
    IsScalable 𝕜 Φ := h.1

/-- Every nonnegative scaling of a minimally scalable family has strictly positive entries. -/
theorem IsMinimalScalable.isStrictScaling {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) (i : ι) :
    0 < c i := by
  classical
  refine lt_of_le_of_ne (hc i) fun h0 ↦ ?_
  let s : Finset ι := Finset.univ.erase i
  have hs : IsScalable 𝕜 (fun j : s ↦ Φ j.val) := by
    refine ⟨fun j ↦ c j.val, fun j ↦ hc j.val, fun x ↦ ?_⟩
    have hx := isParseval_iff.mp hp x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← h0] at hx
    simp only [RCLike.ofReal_zero, zero_smul, inner_zero_left, norm_zero, zero_pow two_ne_zero,
      zero_add] at hx
    rwa [← Finset.sum_coe_sort s fun j ↦ ‖⟪(c j : 𝕜) • Φ j, x⟫_𝕜‖ ^ 2] at hx
  have heq := h.2 s hs
  have hmem : i ∈ Finset.univ := Finset.mem_univ i
  rw [← heq] at hmem
  exact Finset.notMem_erase i Finset.univ hmem

/-- Every minimally scalable family is strictly scalable. -/
theorem IsMinimalScalable.isStrictlyScalable {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ) :
    IsStrictlyScalable 𝕜 Φ := by
  obtain ⟨c, hc, hp⟩ := h.isScalable
  exact ⟨c, h.isStrictScaling hc hp, hp⟩

/-- Every vector of a minimally scalable family is nonzero. -/
theorem IsMinimalScalable.ne_zero {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ) (i : ι) : Φ i ≠ 0 := by
  classical
  intro h0
  obtain ⟨c, hc, hp⟩ := h.isScalable
  let c' : ι → ℝ := Function.update c i 0
  have hc' : ∀ j, 0 ≤ c' j := fun j ↦ by
    by_cases hj : j = i
    · simp [c', hj]
    · simp [c', hj, hc j]
  have hp' : IsParseval 𝕜 (fun j ↦ (c' j : 𝕜) • Φ j) := fun x ↦ by
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp [c', h0]
    · simp [c', hj]
  have hpos := h.isStrictScaling hc' hp' i
  simp [c'] at hpos

/-- Equivalence between `IsMinimalScalable` and having every nonnegative scaling strictly
positive. -/
theorem isMinimalScalable_iff_forall_scaling_pos {Φ : ι → E} :
    IsMinimalScalable 𝕜 Φ ↔
      IsScalable 𝕜 Φ ∧ ∀ c : ι → ℝ, (∀ i, 0 ≤ c i) →
        IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) → ∀ i, 0 < c i := by
  refine ⟨fun h ↦ ⟨h.1, fun c hc hp i ↦ h.isStrictScaling hc hp i⟩, fun ⟨hsc, hpos⟩ ↦ ?_⟩
  classical
  refine ⟨hsc, fun s hs ↦ ?_⟩
  obtain ⟨cs, hcs, hps⟩ := hs
  let c : ι → ℝ := fun i ↦ if hi : i ∈ s then cs ⟨i, hi⟩ else 0
  have hc : ∀ i, 0 ≤ c i := fun i ↦ by
    dsimp only [c]; split_ifs with hi
    · exact hcs ⟨i, hi⟩
    · exact le_rfl
  have hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := fun x ↦ by
    rw [← isParseval_iff.mp hps x]
    have hsum : ∑ i : ι, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 =
        ∑ i ∈ s, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_).symm
      simp [c, hi]
    rw [hsum, ← Finset.sum_coe_sort s fun i ↦ ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, i.property]
  have hall := hpos c hc hp
  ext i
  simp only [Finset.mem_univ, iff_true]
  by_contra hi
  have h0 : c i = 0 := by simp [c, hi]
  exact (hall i).ne' h0

omit [Fintype ι] in
private lemma exists_pos_sub_scaling_drop [Finite ι] {w α : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hsupp : ∀ i, w i = 0 → α i = 0) (hα_pos : ∃ i, 0 < α i) :
    ∃ t > 0, (∀ i, 0 ≤ w i - t * α i) ∧ ∃ i₀, 0 < α i₀ ∧ w i₀ - t * α i₀ = 0 := by
  classical
  have := Fintype.ofFinite ι
  let P : Finset ι := Finset.univ.filter fun i ↦ 0 < α i
  have hP : P.Nonempty := by
    obtain ⟨i, hi⟩ := hα_pos
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let q : ι → ℝ := fun i ↦ w i / α i
  obtain ⟨i₀, hi₀, hmin⟩ := P.exists_min_image q hP
  let t : ℝ := q i₀
  have hi₀_pos : 0 < α i₀ := (Finset.mem_filter.mp hi₀).2
  have hwi₀_pos : 0 < w i₀ := lt_of_le_of_ne (hw i₀) fun h0 ↦
    hi₀_pos.ne' (hsupp i₀ h0.symm)
  have ht_pos : 0 < t := div_pos hwi₀_pos hi₀_pos
  refine ⟨t, ht_pos, fun i ↦ ?_, i₀, hi₀_pos, ?_⟩
  · by_cases hi : 0 < α i
    · have hmem : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have hle : t ≤ w i / α i := hmin i hmem
      linarith [(le_div_iff₀ hi).mp hle]
    · push Not at hi
      have hmul : t * α i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hi
      linarith [hw i]
  · simp [t, q, hi₀_pos.ne']

private lemma sum_rankOne_eq_one_of_isParseval_smul
    {c : ι → ℝ} {Φ : ι → E} (hp : IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i)) :
    ∑ i : ι, ((c i : 𝕜) ^ 2) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 := by
  simp_rw [← RCLike.ofReal_pow]
  exact (sum_rankOne_eq_one_iff_sum_norm_inner_sq (fun i ↦ c i ^ 2) Φ).mpr fun x ↦ by
    rw [← isParseval_iff.mp hp x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

/-- **Characterization of minimal scalable frames via strict scalability and `ℝ`-linear
independence of rank-one operators.** -/
theorem isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne {Φ : ι → E} :
    IsMinimalScalable 𝕜 Φ ↔
      IsStrictlyScalable 𝕜 Φ ∧
        ∀ α : ι → ℝ, ∑ i : ι, (α i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 0 → α = 0 := by
  constructor
  · intro hmin
    have hstrict := hmin.isStrictlyScalable
    refine ⟨hstrict, fun α hsum ↦ ?_⟩
    obtain ⟨c, hc_pos, hp⟩ := hstrict
    have hsum1 := sum_rankOne_eq_one_of_isParseval_smul hp
    by_contra hne
    have hne' : ∃ i, α i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hne'
    let β : ι → ℝ := fun i ↦ if 0 < α j₀ then α i else -α i
    have hβ_sum : ∑ i : ι, (β i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 0 := by
      by_cases h : 0 < α j₀
      · simp [β, h, hsum]
      · simp only [β, h, ↓reduceIte, RCLike.ofReal_neg, neg_smul, Finset.sum_neg_distrib, hsum,
          neg_zero]
    have hβ_pos : ∃ i, 0 < β i := ⟨j₀, by
      dsimp [β]; split_ifs with h
      · exact h
      · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hj₀)⟩
    obtain ⟨t, _, hnonneg, i₀, _, hi₀⟩ := exists_pos_sub_scaling_drop
      (w := fun i ↦ c i ^ 2) (fun i ↦ sq_nonneg (c i))
      (fun i h0 ↦ False.elim ((sq_pos_of_pos (hc_pos i)).ne' h0)) hβ_pos
    let w' : ι → ℝ := fun i ↦ c i ^ 2 - t * β i
    have hsum' : ∑ i : ι, (w' i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 1 := by
      have hsplit : ∑ i : ι, (w' i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) =
          (∑ i : ι, ((c i : 𝕜) ^ 2) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)) -
            (t : 𝕜) • ∑ i : ι, (β i : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) := by
        simp only [w', RCLike.ofReal_sub, RCLike.ofReal_mul, RCLike.ofReal_pow, sub_smul,
          Finset.sum_sub_distrib, smul_smul, Finset.smul_sum]
      rw [hsplit, hsum1, hβ_sum, smul_zero, sub_zero]
    let c' : ι → ℝ := fun i ↦ Real.sqrt (w' i)
    have hc' : ∀ i, 0 ≤ c' i := fun i ↦ Real.sqrt_nonneg _
    have hp' : IsParseval 𝕜 (fun i ↦ (c' i : 𝕜) • Φ i) := fun x ↦ by
      have hquad := (sum_rankOne_eq_one_iff_sum_norm_inner_sq w' Φ).mp hsum' x
      rw [← hquad]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_left, RCLike.conj_ofReal, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs,
        Real.sq_sqrt (hnonneg i)]
    have hpos_i₀ := hmin.isStrictScaling hc' hp' i₀
    have h0_i₀ : c' i₀ = 0 := by simp [c', w', hi₀]
    exact hpos_i₀.ne' h0_i₀
  · rintro ⟨⟨c, hc, hp⟩, hli⟩
    rw [isMinimalScalable_iff_forall_scaling_pos]
    refine ⟨⟨c, fun i ↦ (hc i).le, hp⟩, fun c' hc' hp' i ↦ ?_⟩
    have hsum1 := sum_rankOne_eq_one_of_isParseval_smul hp
    have hsum2 := sum_rankOne_eq_one_of_isParseval_smul hp'
    have hdiff : ∑ j : ι, ((c j ^ 2 - c' j ^ 2 : ℝ) : 𝕜) •
        InnerProductSpace.rankOne 𝕜 (Φ j) (Φ j) = 0 := by
      simp only [RCLike.ofReal_sub, RCLike.ofReal_pow, sub_smul, Finset.sum_sub_distrib]
      rw [hsum1, hsum2, sub_self]
    have hcoeff : c i ^ 2 - c' i ^ 2 = 0 := congrFun (hli (fun j ↦ c j ^ 2 - c' j ^ 2) hdiff) i
    have hsq : c' i ^ 2 = c i ^ 2 := by linarith
    have heq : c' i = c i := (pow_left_inj₀ (hc' i) (hc i).le two_ne_zero).mp hsq
    rw [heq]
    exact hc i

/-- A minimally scalable frame has a unique nonnegative scaling vector `c : ι → ℝ`. -/
theorem IsMinimalScalable.unique_nonneg_scaling {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ)
    {c₁ c₂ : ι → ℝ} (hc₁ : ∀ i, 0 ≤ c₁ i) (hp₁ : IsParseval 𝕜 (fun i ↦ (c₁ i : 𝕜) • Φ i))
    (hc₂ : ∀ i, 0 ≤ c₂ i) (hp₂ : IsParseval 𝕜 (fun i ↦ (c₂ i : 𝕜) • Φ i)) : c₁ = c₂ := by
  have hli := (isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne.mp h).2
  have hdiff : ∑ i : ι, ((c₁ i ^ 2 - c₂ i ^ 2 : ℝ) : 𝕜) •
      InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i) = 0 := by
    simp only [RCLike.ofReal_sub, RCLike.ofReal_pow, sub_smul, Finset.sum_sub_distrib]
    rw [sum_rankOne_eq_one_of_isParseval_smul hp₁, sum_rankOne_eq_one_of_isParseval_smul hp₂,
      sub_self]
  ext i
  have hcoeff : c₁ i ^ 2 - c₂ i ^ 2 = 0 := congrFun (hli (fun j ↦ c₁ j ^ 2 - c₂ j ^ 2) hdiff) i
  have hsq : c₁ i ^ 2 = c₂ i ^ 2 := by linarith
  exact (pow_left_inj₀ (hc₁ i) (hc₂ i) two_ne_zero).mp hsq

private lemma IsMinimalScalable.card_le_finrank_selfAdjoint [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (h : IsMinimalScalable 𝕜 Φ) :
    Fintype.card ι ≤
      finrank ℝ (selfAdjoint (Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜)) := by
  have hli := (isMinimalScalable_iff_isStrictlyScalable_and_linearIndependent_rankOne.mp h).2
  let b := stdOrthonormalBasis 𝕜 E
  let equiv : (E →ₗ[𝕜] E) ≃⋆ₐ[𝕜] Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜 :=
    LinearMap.toMatrixOrthonormal b
  let Tmat (i : ι) : selfAdjoint (Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜) :=
    ⟨equiv (InnerProductSpace.rankOne 𝕜 (Φ i) (Φ i)).toLinearMap, by
      rw [selfAdjoint.mem_iff, ← map_star]
      congr 1
      have := FiniteDimensional.completeSpace 𝕜 E
      rw [LinearMap.star_eq_adjoint]
      exact (InnerProductSpace.isSymmetric_rankOne_self (Φ i)).adjoint_eq⟩
  have hli_mat : LinearIndependent ℝ Tmat := by
    rw [Fintype.linearIndependent_iff]
    intro α hsum i
    have hsum_op : ∑ j : ι, (α j : 𝕜) • InnerProductSpace.rankOne 𝕜 (Φ j) (Φ j) = 0 := by
      have hval := congrArg (AddSubmonoid.subtype
        (selfAdjoint (Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜)).toAddSubmonoid) hsum
      rw [map_sum] at hval
      change (∑ j : ι, α j • (Tmat j).val) = (0 : Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜)
        at hval
      have hval' : (∑ j : ι, (α j : 𝕜) • (Tmat j).val) =
          (0 : Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜) := by
        convert hval using 2
        exact algebraMap_smul 𝕜 (α _) (Tmat _).val
      have heq_mat : equiv (∑ j : ι, (α j : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (Φ j) (Φ j)).toLinearMap) = equiv 0 := by
        simpa only [map_sum, map_smul, Tmat, map_zero] using hval'
      apply ContinuousLinearMap.coe_injective
      simpa only [ContinuousLinearMap.toLinearMap_sum, ContinuousLinearMap.toLinearMap_smul,
        ContinuousLinearMap.toLinearMap_zero] using equiv.injective heq_mat
    exact congrFun (hli α hsum_op) i
  have : Module.Finite ℝ (selfAdjoint (Matrix (Fin (finrank 𝕜 E)) (Fin (finrank 𝕜 E)) 𝕜)) :=
    Module.Finite.of_injective (selfAdjointMatrixToCoords (𝕜 := 𝕜) (finrank 𝕜 E))
      (injective_selfAdjointMatrixToCoords (𝕜 := 𝕜) (finrank 𝕜 E))
  exact hli_mat.fintype_card_le_finrank

/-- **General Carathéodory cardinality bound for minimal scalable frames.** Any minimally
scalable frame in finite dimension satisfies `Fintype.card ι ≤ finrank 𝕜 E ^ 2`. -/
theorem IsMinimalScalable.card_le_finrank_sq [FiniteDimensional 𝕜 E] {Φ : ι → E}
    (h : IsMinimalScalable 𝕜 Φ) :
    Fintype.card ι ≤ finrank 𝕜 E ^ 2 :=
  h.card_le_finrank_selfAdjoint.trans (finrank_selfAdjoint_matrix_le (finrank 𝕜 E))

end MinimalScalable

section MinimalScalableRealComplex

variable {E ι : Type*} [Fintype ι]

/-- **Sharp real Carathéodory cardinality bound.** Any minimally scalable real frame satisfies
`Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) / 2`. -/
theorem IsMinimalScalable.card_le_finrank_real
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : ι → E} (h : IsMinimalScalable ℝ Φ) :
    Fintype.card ι ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 :=
  h.card_le_finrank_selfAdjoint.trans_eq (finrank_selfAdjoint_matrix_real (finrank ℝ E))

/-- **Sharp complex Carathéodory cardinality bound.** Any minimally scalable complex frame
satisfies `Fintype.card ι ≤ finrank ℂ E ^ 2`. -/
theorem IsMinimalScalable.card_le_finrank_complex
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Φ : ι → E} (h : IsMinimalScalable ℂ Φ) :
    Fintype.card ι ≤ finrank ℂ E ^ 2 :=
  h.card_le_finrank_selfAdjoint.trans_eq (finrank_selfAdjoint_matrix_complex (finrank ℂ E))

end MinimalScalableRealComplex

section MinimalScalableContinuation

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- **Existence of a minimal scalable subfamily.** Every scalable finite family contains a
minimally scalable subfamily `fun i : s ↦ Φ i`. -/
theorem IsScalable.exists_isMinimalScalable_subfamily {Φ : ι → E} (h : IsScalable 𝕜 Φ) :
    ∃ s : Finset ι, IsMinimalScalable 𝕜 (fun i : s ↦ Φ i) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ s : Finset ι, s.card = m ∧ IsScalable 𝕜 (fun i : s ↦ Φ i)
  have hex : ∃ m, P m := ⟨Fintype.card ι, Finset.univ, Finset.card_univ, by
    let σ : Finset.univ ≃ ι := Equiv.subtypeUnivEquiv Finset.mem_univ
    have hcomp : (fun i : Finset.univ ↦ Φ i.val) = Φ ∘ σ := rfl
    rwa [hcomp, isScalable_comp_equiv_iff]⟩
  let m₀ := Nat.find hex
  obtain ⟨s₀, hs₀_card, hs₀_sc⟩ := Nat.find_spec hex
  refine ⟨s₀, hs₀_sc, fun t ht ↦ ?_⟩
  let f : s₀ ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let s₁ : Finset ι := t.map f
  have hex_y : ∀ y : s₁, ∃ a ∈ t, f a = y.val := fun y ↦ Finset.mem_map.mp y.property
  have hex_x : ∀ x : t, ∃ a ∈ t, f a = f x.val := fun x ↦
    Finset.mem_map.mp (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)
  let σ : t ≃ s₁ :=
    { toFun := fun x ↦ ⟨f x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
      invFun := fun y ↦ ⟨(hex_y y).choose, (hex_y y).choose_spec.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact (hex_x x).choose_spec.2
      right_inv := fun y ↦ by
        apply Subtype.ext
        exact (hex_y y).choose_spec.2 }
  have hs₁_sc : IsScalable 𝕜 (fun i : s₁ ↦ Φ i) :=
    (isScalable_comp_equiv_iff σ (fun i : s₁ ↦ Φ i.val)).mp ht
  have hm_le : m₀ ≤ s₁.card := Nat.find_min' hex ⟨s₁, rfl, hs₁_sc⟩
  have hs₁_card : s₁.card = t.card := Finset.card_map _
  have ht_le_univ : t.card ≤ (Finset.univ : Finset s₀).card := t.card_le_univ
  have huniv_card : (Finset.univ : Finset s₀).card = s₀.card := by simp
  have ht_eq_card : t.card = (Finset.univ : Finset s₀).card := by omega
  exact Finset.eq_univ_of_card t ht_eq_card

/-- **Carathéodory sparse-scaling existence (general `RCLike`).** Any finite-dimensional
scalable family admits a nonnegative scaling supported on at most `finrank 𝕜 E ^ 2` indices. -/
theorem IsScalable.exists_scaling_card_support_le [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (h : IsScalable 𝕜 Φ) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) ∧
      (Finset.univ.filter fun i ↦ c i ≠ 0).card ≤ finrank 𝕜 E ^ 2 := by
  classical
  obtain ⟨s, hs⟩ := h.exists_isMinimalScalable_subfamily
  obtain ⟨cs, hcs, hps⟩ := hs.isScalable
  let c : ι → ℝ := fun i ↦ if hi : i ∈ s then cs ⟨i, hi⟩ else 0
  refine ⟨c, fun i ↦ ?_, fun x ↦ ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simp [c, hi, hcs]
    · simp [c, hi]
  · rw [← isParseval_iff.mp hps x]
    have hsum : ∑ i : ι, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 =
        ∑ i ∈ s, ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [c, hi]).symm
    rw [hsum, ← Finset.sum_coe_sort s fun i ↦ ‖⟪(c i : 𝕜) • Φ i, x⟫_𝕜‖ ^ 2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, i.property]
  · have hsub : (Finset.univ.filter fun i ↦ c i ≠ 0) ⊆ s := by
      intro i hi
      by_contra hns
      have hc0 : c i = 0 := by simp [c, hns]
      exact (Finset.mem_filter.mp hi).2 hc0
    exact (Finset.card_le_card hsub).trans (by simpa [Fintype.card_coe] using hs.card_le_finrank_sq)

end MinimalScalableContinuation

section SparseRealComplex

variable {E ι : Type*} [Fintype ι]

/-- **Sharp real Carathéodory sparse-scaling existence.** Any finite-dimensional real scalable
family admits a nonnegative scaling supported on at most `finrank ℝ E * (finrank ℝ E + 1) / 2`
indices. -/
theorem IsScalable.exists_scaling_card_support_le_real
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Φ : ι → E} (h : IsScalable ℝ Φ) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval ℝ (fun i ↦ c i • Φ i) ∧
      (Finset.univ.filter fun i ↦ c i ≠ 0).card ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 := by
  classical
  obtain ⟨s, hs⟩ := h.exists_isMinimalScalable_subfamily
  obtain ⟨cs, hcs, hps⟩ := hs.isScalable
  let c : ι → ℝ := fun i ↦ if hi : i ∈ s then cs ⟨i, hi⟩ else 0
  refine ⟨c, fun i ↦ ?_, fun x ↦ ?_, ?_⟩
  · by_cases hi : i ∈ s
    · simp [c, hi, hcs]
    · simp [c, hi]
  · rw [← isParseval_iff.mp hps x]
    have hsum : ∑ i : ι, ‖⟪(c i) • Φ i, x⟫_ℝ‖ ^ 2 = ∑ i ∈ s, ‖⟪(c i) • Φ i, x⟫_ℝ‖ ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ by simp [c, hi]).symm
    rw [hsum, ← Finset.sum_coe_sort s fun i ↦ ‖⟪(c i) • Φ i, x⟫_ℝ‖ ^ 2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [c, i.property]
  · have hsub : (Finset.univ.filter fun i ↦ c i ≠ 0) ⊆ s := by
      intro i hi
      by_contra hns
      have hc0 : c i = 0 := by simp [c, hns]
      exact (Finset.mem_filter.mp hi).2 hc0
    exact (Finset.card_le_card hsub).trans (by
      simpa [Fintype.card_coe] using hs.card_le_finrank_real)

/-- **Sharp complex Carathéodory sparse-scaling existence.** Any finite-dimensional complex
scalable family admits a nonnegative scaling supported on at most `finrank ℂ E ^ 2` indices. -/
theorem IsScalable.exists_scaling_card_support_le_complex
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Φ : ι → E} (h : IsScalable ℂ Φ) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ IsParseval ℂ (fun i ↦ (c i : ℂ) • Φ i) ∧
      (Finset.univ.filter fun i ↦ c i ≠ 0).card ≤ finrank ℂ E ^ 2 :=
  h.exists_scaling_card_support_le

end SparseRealComplex

section MinimalScalableEnd

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- Every scalable finite family satisfies `finrank 𝕜 E ≤ Fintype.card ι`. -/
theorem IsScalable.finrank_le_card {Φ : ι → E} (h : IsScalable 𝕜 Φ) :
    finrank 𝕜 E ≤ Fintype.card ι := by
  obtain ⟨c, _, hp⟩ := h
  have hinj : Function.Injective hp.analysisIsometry := hp.analysisIsometry.injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [finrank_euclideanSpace] using hle

/-- **Exact-dimension orthogonality characterization.** When `Fintype.card ι = finrank 𝕜 E`, a
family `Φ : ι → E` is scalable if and only if its vectors are all nonzero and pairwise
orthogonal. -/
theorem isScalable_iff_orthogonal_basis [FiniteDimensional 𝕜 E]
    {Φ : ι → E} (hcard : Fintype.card ι = finrank 𝕜 E) :
    IsScalable 𝕜 Φ ↔ (∀ i, Φ i ≠ 0) ∧ Pairwise (fun i j ↦ ⟪Φ i, Φ j⟫_𝕜 = 0) := by
  classical
  constructor
  · rintro ⟨c, hc, hp⟩
    let U : E →ₗᵢ[𝕜] EuclideanSpace 𝕜 ι := hp.analysisIsometry
    have hfr : finrank 𝕜 E = finrank 𝕜 (EuclideanSpace 𝕜 ι) := by
      rw [finrank_euclideanSpace, hcard]
    have hbij : Function.Bijective U.toLinearMap :=
      ⟨U.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp U.injective⟩
    let Ue : E ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
      { toLinearEquiv := LinearEquiv.ofBijective U.toLinearMap hbij
        norm_map' := U.norm_map }
    have hvec : ∀ i : ι, (c i : 𝕜) • Φ i = Ue.symm (EuclideanSpace.single i (1 : 𝕜)) := by
      intro i
      refine ext_inner_right 𝕜 fun x ↦ ?_
      have hUx : Ue x i = ⟪(c i : 𝕜) • Φ i, x⟫_𝕜 := analysisIsometry_apply hp x i
      calc ⟪(c i : 𝕜) • Φ i, x⟫_𝕜
          = Ue x i := hUx.symm
        _ = ⟪EuclideanSpace.single i (1 : 𝕜), Ue x⟫_𝕜 := by
          rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        _ = ⟪Ue.symm (EuclideanSpace.single i (1 : 𝕜)), x⟫_𝕜 := by
          rw [← Ue.inner_map_map, Ue.apply_symm_apply]
    have horth : Orthonormal 𝕜 (fun i ↦ (c i : 𝕜) • Φ i) := by
      have hsing := (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := ι)).comp_linearIsometry
        Ue.symm.toLinearIsometry
      convert hsing using 1
      ext i
      exact hvec i
    have hci_pos : ∀ i, 0 < c i := fun i ↦ by
      by_contra hle
      have hc0 : c i = 0 := le_antisymm (not_lt.mp hle) (hc i)
      have hn := horth.norm_eq_one i
      simp [hc0] at hn
    refine ⟨fun i hi ↦ ?_, fun i j hij ↦ ?_⟩
    · have hn := horth.norm_eq_one i
      simp [hi] at hn
    · have h0 := horth.inner_eq_zero hij
      rw [inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at h0
      have hci_ne : (c i : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hci_pos i).ne'
      have hcj_ne : (c j : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (hci_pos j).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hci_ne)).resolve_left hcj_ne
  · rintro ⟨hne, horth⟩
    rcases isEmpty_or_nonempty ι with hE | _
    · refine ⟨fun i ↦ (hE.false i).elim, fun i ↦ (hE.false i).elim, fun x ↦ ?_⟩
      have hfr0 : finrank 𝕜 E = 0 := by rw [← hcard, Fintype.card_eq_zero]
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hfr0
      rw [Subsingleton.elim x 0]
      simp
    · let u : ι → E := fun i ↦ ((‖Φ i‖⁻¹ : ℝ) : 𝕜) • Φ i
      have hu_orth : Orthonormal 𝕜 u := by
        rw [orthonormal_iff_ite]
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, u, inner_self_eq_norm_sq_to_K, norm_smul, RCLike.norm_ofReal,
            abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hne i))),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne i)), one_pow, RCLike.ofReal_one]
        · simp only [hij, ↓reduceIte, u, inner_smul_left, inner_smul_right, horth hij, mul_zero]
      let bas : Module.Basis ι 𝕜 E :=
        basisOfLinearIndependentOfCardEqFinrank hu_orth.linearIndependent hcard
      let b : OrthonormalBasis ι 𝕜 E := bas.toOrthonormalBasis (by
        convert hu_orth using 1
        ext i
        simp [bas])
      have hb_eq : (⇑b : ι → E) = u := by ext i; simp [b, bas]
      refine ⟨fun i ↦ ‖Φ i‖⁻¹, fun i ↦ inv_nonneg.mpr (norm_nonneg _), ?_⟩
      change IsParseval 𝕜 u
      rw [← hb_eq]
      exact isParseval_orthonormalBasis b

/-- When `Fintype.card ι = finrank 𝕜 E`, a family is scalable if and only if it is minimally
scalable. -/
theorem isScalable_iff_isMinimalScalable_of_card_eq_finrank
    {Φ : ι → E} (hcard : Fintype.card ι = finrank 𝕜 E) :
    IsScalable 𝕜 Φ ↔ IsMinimalScalable 𝕜 Φ := by
  refine ⟨fun h ↦ ⟨h, fun s hs ↦ ?_⟩, IsMinimalScalable.isScalable⟩
  have hle := hs.finrank_le_card
  rw [Fintype.card_coe, ← hcard] at hle
  exact Finset.eq_univ_of_card s (le_antisymm s.card_le_univ (by simpa using hle))

end MinimalScalableEnd

end FiniteFrame
