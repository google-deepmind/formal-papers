module

public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic

import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Basis-Diagonal Operators, Compact-Type Spectra, and Norm-Equality Witnesses

This module develops basis-diagonal operators on complete complex Hilbert spaces and a norm-equality
non-normal witness:

1. **Basis-diagonal operators**: `PaperLib.ContinuousLinearMap.IsDiagonalOnBasis b T d` for an
   orthonormal `HilbertBasis b`, adjoint diagonalization, normality
   (`PaperLib.ContinuousLinearMap.isDiagonalOnBasis_isStarNormal`), complex symmetry
   (`PaperLib.ContinuousLinearMap.isDiagonalOnBasis_isComplexSymmetric`), diagonal norm bound
   `PaperLib.ContinuousLinearMap.norm_diag_le_opNorm`, and exact spectral characterization
   `spectrum ℂ T = insert 0 (Set.range d)` when `d n → 0`
   (`PaperLib.ContinuousLinearMap.spectrum_eq_insert_zero_of_isDiagonalOnBasis_tendsto_zero`).
2. **Norm-equality non-normal witness**:
   `PaperLib.ContinuousLinearMap.exists_norm_adjoint_eq_not_isStarNormal`, exhibiting the unilateral
   backward shift on `ℓ²(ℕ, ℂ)` as an operator satisfying `‖T‖ = ‖T.adjoint‖` that is not normal.

## Main definitions

- `PaperLib.ContinuousLinearMap.IsDiagonalOnBasis`

## Main results

- `PaperLib.ContinuousLinearMap.isDiagonalOnBasis_iff`,
  `PaperLib.ContinuousLinearMap.norm_diag_le_opNorm`,
  `PaperLib.ContinuousLinearMap.isDiagonalOnBasis_adjoint`,
  `PaperLib.ContinuousLinearMap.isDiagonalOnBasis_isStarNormal`,
  `PaperLib.ContinuousLinearMap.isDiagonalOnBasis_isComplexSymmetric`,
  `PaperLib.ContinuousLinearMap.spectrum_eq_insert_zero_of_isDiagonalOnBasis_tendsto_zero`.
- `PaperLib.ContinuousLinearMap.exists_norm_adjoint_eq_not_isStarNormal`.

## References

- S. R. Garcia and M. Putinar, *Complex symmetric operators and applications*,
  Trans. Amer. Math. Soc. 358 (2006), no. 3, 1285–1315, DOI: `10.1090/s0002-9947-05-03742-6`.
- T. M. Gilbreath and W. R. Wogen, *Remarks on the Structure of Complex Symmetric Operators*,
  Integral Equations Operator Theory 59 (2007), no. 4, 585–590, DOI: `10.1007/s00020-007-1528-7`.
- K. Guo and S. Zhu, *A canonical decomposition of complex symmetric operators*,
  J. Operator Theory 72 (2014), no. 2, 529–547, DOI: `10.7900/jot.2013aug15.2007`.
- S. R. Garcia, J. Mashreghi, and W. T. Ross, *Introduction to Model Spaces and their Operators*,
  Cambridge University Press (2016), DOI: `10.1017/cbo9781316258231`.
- J. B. Conway, *A Course in Functional Analysis*,
  Springer (1985), DOI: `10.1007/978-1-4757-3828-5`.
* Aakriti Sharma, *Complex symmetric generalized product type operators on weighted Bergman
  spaces*, arXiv:2606.25633 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ContinuousLinearMap

open _root_.ContinuousLinearMap _root_.InnerProductSpace
open PaperLib.InnerProductSpace
open scoped ENNReal InnerProductSpace lp

/-! ### Diagonal Operators with Respect to an Orthonormal Hilbert Basis -/

section DiagonalBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A bounded linear operator `T : H →L[ℂ] H` is *diagonal* with respect to an orthonormal
`HilbertBasis` `b : HilbertBasis ι ℂ H` with diagonal family `d : ι → ℂ` if `T (b i) = d i • b i`
for every `i : ι`. -/
@[expose] def IsDiagonalOnBasis {ι : Type*} (b : HilbertBasis ι ℂ H) (T : H →L[ℂ] H)
    (d : ι → ℂ) : Prop :=
  ∀ i : ι, T (b i) = d i • b i

/-- Pointwise characterization of `PaperLib.ContinuousLinearMap.IsDiagonalOnBasis`. -/
@[grind =]
theorem isDiagonalOnBasis_iff {ι : Type*} {b : HilbertBasis ι ℂ H} {T : H →L[ℂ] H}
    {d : ι → ℂ} :
    IsDiagonalOnBasis b T d ↔ ∀ i : ι, T (b i) = d i • b i := by rfl

private lemma ext_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) {A B : H →L[ℂ] H}
    (h : ∀ i : ι, A (b i) = B (b i)) : A = B := by
  ext x
  have hA : HasSum (fun i ↦ b.repr x i • A (b i)) (A x) := by
    simpa only [map_smul] using A.hasSum (b.hasSum_repr x)
  have hB : HasSum (fun i ↦ b.repr x i • B (b i)) (B x) := by
    simpa only [map_smul] using B.hasSum (b.hasSum_repr x)
  simp_rw [h] at hA
  exact hA.unique hB

/-- Every diagonal entry `d i` of a basis-diagonal operator `T` satisfies `‖d i‖ ≤ ‖T‖`. -/
theorem norm_diag_le_opNorm {ι : Type*} {b : HilbertBasis ι ℂ H} {T : H →L[ℂ] H}
    {d : ι → ℂ} (hT : IsDiagonalOnBasis b T d) (i : ι) :
    ‖d i‖ ≤ ‖T‖ := by
  have hle := T.le_opNorm (b i)
  rw [hT i, norm_smul, b.orthonormal.1 i, mul_one, mul_one] at hle
  exact hle

end DiagonalBasic

section DiagonalHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T` is diagonal with respect to `b` with eigenvalues `d`, then `T.adjoint` is diagonal with
respect to `b` with conjugated eigenvalues `fun i ↦ star (d i)`. -/
theorem isDiagonalOnBasis_adjoint {ι : Type*} {b : HilbertBasis ι ℂ H} {T : H →L[ℂ] H}
    {d : ι → ℂ} (hT : IsDiagonalOnBasis b T d) :
    IsDiagonalOnBasis b T.adjoint (fun i ↦ star (d i)) := by
  classical
  intro i
  apply b.repr.injective
  ext j
  rw [b.repr_apply_apply, b.repr_apply_apply, _root_.ContinuousLinearMap.adjoint_inner_right,
    hT j, inner_smul_left, inner_smul_right, starRingEnd_apply]
  rcases eq_or_ne j i with rfl | hji
  · rfl
  · simp [orthonormal_iff_ite.mp b.orthonormal j i, hji]

/-- Every operator diagonal with respect to an orthonormal `HilbertBasis` is normal. -/
theorem isDiagonalOnBasis_isStarNormal {ι : Type*} {b : HilbertBasis ι ℂ H} {T : H →L[ℂ] H}
    {d : ι → ℂ} (hT : IsDiagonalOnBasis b T d) :
    IsStarNormal T := by
  rw [isStarNormal_iff, Commute, SemiconjBy, _root_.ContinuousLinearMap.star_eq_adjoint]
  refine ext_hilbertBasis b fun i ↦ ?_
  have hadj := isDiagonalOnBasis_adjoint hT i
  change T.adjoint (T (b i)) = T (T.adjoint (b i))
  rw [hT i, hadj, map_smul, map_smul, hadj, hT i, smul_smul, smul_smul, mul_comm]

/-- Every operator diagonal with respect to an orthonormal `HilbertBasis` is complex symmetric. -/
theorem isDiagonalOnBasis_isComplexSymmetric {ι : Type*} {b : HilbertBasis ι ℂ H}
    {T : H →L[ℂ] H} {d : ι → ℂ} (hT : IsDiagonalOnBasis b T d) :
    IsComplexSymmetric T := by
  classical
  let C : H ≃ₗᵢ⋆[ℂ] H := conjConjugation b.repr.symm (l2CoordConj ι)
  have hC : IsConjugation C := (isConjugation_l2CoordConj ι).conjConjugation
  refine ⟨C, hC, ?_⟩
  have heq : T = conjOp C T.adjoint := by
    refine ext_hilbertBasis b fun i ↦ ?_
    have hCi : C (b i) = b i := by
      change b.repr.symm (l2CoordConj ι (b.repr (b i))) = b i
      rw [b.repr_self, l2CoordConj_single, map_one, b.repr_symm_single]
    have hadj := isDiagonalOnBasis_adjoint hT i
    rw [conjOp_apply, hCi, hadj, map_smulₛₗ, hCi, starRingEnd_apply, star_star, hT i]
  exact isCSymmetric_iff.mpr (DFunLike.congr_fun heq)

/-- If `T : H →L[ℂ] H` is diagonal with respect to an orthonormal `HilbertBasis` `b` indexed by
`ℕ` with diagonal sequence `d n → 0`, then `spectrum ℂ T = insert 0 (Set.range d)`. -/
theorem spectrum_eq_insert_zero_of_isDiagonalOnBasis_tendsto_zero
    {b : HilbertBasis ℕ ℂ H} {T : H →L[ℂ] H} {d : ℕ → ℂ}
    (hT : IsDiagonalOnBasis b T d) (hd : Filter.Tendsto d Filter.atTop (nhds 0)) :
    spectrum ℂ T = insert 0 (Set.range d) := by
  ext μ
  rw [spectrum.mem_iff]
  simp only [Set.mem_insert_iff, Set.mem_range]
  constructor
  · intro hnotunit
    by_contra! hne
    rcases hne with ⟨hμ0, hμd⟩
    have hμd' : ∀ n : ℕ, μ - d n ≠ 0 := fun n h ↦ hμd n (sub_eq_zero.mp h).symm
    let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) μ - T
    have hA_repr : ∀ (x : H) (n : ℕ), b.repr (A x) n = (μ - d n) * b.repr x n := by
      intro x n
      rw [b.repr_apply_apply, sub_apply, _root_.ContinuousLinearMap.algebraMap_apply,
        inner_sub_right, inner_smul_right, ← _root_.ContinuousLinearMap.adjoint_inner_left,
        isDiagonalOnBasis_adjoint hT n, inner_smul_left, starRingEnd_apply, star_star,
        b.repr_apply_apply x n, sub_mul]
    have hinj : Function.Injective A := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      apply b.repr.injective
      ext n
      have hn := hA_repr x n
      rw [hx, map_zero] at hn
      change (0 : ℂ) = (μ - d n) * b.repr x n at hn
      rw [map_zero]
      exact (mul_eq_zero.mp hn.symm).resolve_left (hμd' n)
    have hsurj : Function.Surjective A := by
      intro y
      have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hd) (‖μ‖ / 2) (half_pos hμ_pos)
      let f : ℕ → ℂ := fun n ↦ (μ - d n)⁻¹ * b.repr y n
      have hy_sum : Summable (fun n : ℕ ↦ ‖b.repr y n‖ ^ (2 : ℝ)) :=
        (lp.memℓp (b.repr y)).summable (p := 2) (by norm_num)
      have hf_shift : Summable (fun n : ℕ ↦ ‖f (n + N)‖ ^ (2 : ℝ)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
          ((hy_sum.comp_injective (add_left_injective N)).mul_left ((2 / ‖μ‖) ^ 2))
        have hdn : ‖d (n + N)‖ < ‖μ‖ / 2 := by
          simpa [Real.dist_eq] using hN (n + N) (Nat.le_add_left N n)
        have hsub : ‖μ‖ / 2 ≤ ‖μ - d (n + N)‖ := by
          have htri := norm_sub_norm_le μ (d (n + N))
          linarith
        have hinv : ‖(μ - d (n + N))⁻¹‖ ≤ 2 / ‖μ‖ := by
          have h := one_div_le_one_div_of_le (half_pos hμ_pos) hsub
          rw [one_div, one_div_div] at h
          rwa [norm_inv]
        have hfn : ‖f (n + N)‖ ≤ (2 / ‖μ‖) * ‖b.repr y (n + N)‖ := by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        calc ‖f (n + N)‖ ^ (2 : ℝ) = ‖f (n + N)‖ ^ 2 := Real.rpow_two _
          _ ≤ ((2 / ‖μ‖) * ‖b.repr y (n + N)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hfn 2
          _ = (2 / ‖μ‖) ^ 2 * ‖b.repr y (n + N)‖ ^ (2 : ℝ) := by
            rw [mul_pow, Real.rpow_two]
      have hf_sum : Summable (fun n : ℕ ↦ ‖f n‖ ^ (2 : ℝ)) :=
        (summable_nat_add_iff N).mp hf_shift
      let y_pre : ℓ²(ℕ, ℂ) := ⟨f, memℓp_gen hf_sum⟩
      let x : H := b.repr.symm y_pre
      refine ⟨x, b.repr.injective ?_⟩
      ext n
      rw [hA_repr x n]
      have hx_n : b.repr x n = f n :=
        congrArg (fun v : ℓ²(ℕ, ℂ) ↦ v n) (b.repr.apply_symm_apply y_pre)
      rw [hx_n]
      dsimp [f]
      rw [← mul_assoc, mul_inv_cancel₀ (hμd' n), one_mul]
    exact hnotunit (_root_.ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩)
  · rintro (rfl | ⟨n, rfl⟩)
    · intro hunit
      have hTunit : IsUnit T := by
        have hneg : -(algebraMap ℂ (H →L[ℂ] H) 0 - T) = T := by simp
        rw [← hneg]
        exact hunit.neg
      obtain ⟨u, hu⟩ := hTunit
      let S : H →L[ℂ] H := u.inv
      have hST : ∀ x : H, S (T x) = x := fun x ↦ by
        have h := DFunLike.congr_fun u.inv_val x
        rw [hu] at h
        exact h
      have hbound : ∀ n : ℕ, 1 ≤ ‖d n‖ * ‖S‖ := fun n ↦ by
        have h1 : ‖b n‖ = 1 := b.orthonormal.1 n
        have h2 : b n = d n • S (b n) := by
          calc b n = S (T (b n)) := (hST (b n)).symm
            _ = S (d n • b n) := by rw [hT n]
            _ = d n • S (b n) := map_smul S (d n) (b n)
        have h3 : ‖d n • S (b n)‖ ≤ ‖d n‖ * ‖S‖ := by
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          simpa [h1] using S.le_opNorm (b n)
        linarith [congrArg norm h2]
      have htend :
          Filter.Tendsto (fun n : ℕ ↦ ‖d n‖ * ‖S‖) Filter.atTop (nhds 0) := by
        simpa using hd.norm.mul_const ‖S‖
      have hle0 : (1 : ℝ) ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
      linarith
    · intro hunit
      have hinj := (_root_.ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
      have hzero : (algebraMap ℂ (H →L[ℂ] H) (d n) - T) (b n) = 0 := by
        simp [_root_.ContinuousLinearMap.algebraMap_apply, hT n]
      have hbn0 : b n = 0 := hinj (by simpa using hzero)
      have hnorm : ‖b n‖ = 1 := b.orthonormal.1 n
      rw [hbn0, norm_zero] at hnorm
      exact zero_ne_one hnorm

end DiagonalHilbert

/-! ### Norm-Equality Non-Normal Witness -/

/-- On `ℓ²(ℕ, ℂ)`, there exists a bounded linear operator `T` satisfying `‖T‖ = ‖T.adjoint‖`
that is not normal (`¬ IsStarNormal T`), witnessed by the unilateral backward shift. -/
theorem exists_norm_adjoint_eq_not_isStarNormal :
    ∃ T : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ), ‖T‖ = ‖T.adjoint‖ ∧ ¬ IsStarNormal T := by
  have hsq_le : ∀ (x : ℓ²(ℕ, ℂ)) (s : Finset ℕ),
      ∑ n ∈ s, ‖x (n + 1)‖ ^ (2 : ℝ) ≤ ‖x‖ ^ (2 : ℝ) := by
    intro x s
    have hx_sum : Summable (fun m : ℕ ↦ ‖x m‖ ^ (2 : ℝ)) :=
      (lp.memℓp x).summable (p := 2) (by norm_num)
    have himg : ∑ n ∈ s, ‖x (n + 1)‖ ^ (2 : ℝ) =
        ∑ m ∈ s.image Nat.succ, ‖x m‖ ^ (2 : ℝ) :=
      (Finset.sum_image (f := fun m : ℕ ↦ ‖x m‖ ^ (2 : ℝ))
        (fun a _ b _ hab ↦ Nat.succ.inj hab)).symm
    have htsum : ‖x‖ ^ (2 : ℝ) = ∑' m : ℕ, ‖x m‖ ^ (2 : ℝ) := by
      simpa using lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
    rw [himg, htsum]
    exact Summable.sum_le_tsum (s.image Nat.succ) (fun _ _ ↦ by positivity) hx_sum
  have hmem : ∀ x : ℓ²(ℕ, ℂ), Memℓp (fun n : ℕ ↦ x (n + 1)) 2 :=
    fun x ↦ memℓp_gen' (C := ‖x‖ ^ (2 : ℝ)) (hsq_le x)
  let B₀ : ℓ²(ℕ, ℂ) →ₗ[ℂ] ℓ²(ℕ, ℂ) :=
    { toFun := fun x ↦ ⟨fun n ↦ x (n + 1), hmem x⟩
      map_add' := fun x y ↦ by ext n; rfl
      map_smul' := fun c x ↦ by ext n; rfl }
  let B : ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ) :=
    B₀.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le (p := 2) (by norm_num) (norm_nonneg x) (hsq_le x)
  have hB : ∀ (x : ℓ²(ℕ, ℂ)) (n : ℕ), B x n = x (n + 1) := fun _ _ ↦ rfl
  refine ⟨B, (_root_.ContinuousLinearMap.adjoint.norm_map B).symm, fun hN ↦ ?_⟩
  let e₀ : ℓ²(ℕ, ℂ) := lp.single 2 0 (1 : ℂ)
  let e₁ : ℓ²(ℕ, ℂ) := lp.single 2 1 (1 : ℂ)
  have hBe₀ : B e₀ = 0 := by
    ext n
    rw [hB]
    change e₀ (n + 1) = (0 : ℂ)
    simp [e₀, lp.single_apply]
  have hBe₁ : B e₁ = e₀ := by
    ext n
    rw [hB]
    change e₁ (n + 1) = e₀ n
    simp only [e₀, e₁, lp.single_apply]
    rcases n with _ | n <;> simp
  have hadj0 : B.adjoint e₀ = 0 := by
    rw [← norm_eq_zero, ← _root_.ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hN e₀,
      hBe₀, norm_zero]
  have hinner : ⟪e₁, B.adjoint e₀⟫_ℂ = 1 := by
    rw [_root_.ContinuousLinearMap.adjoint_inner_right, hBe₁]
    simp [e₀]
  rw [hadj0, inner_zero_right] at hinner
  exact zero_ne_one hinner

end PaperLib.ContinuousLinearMap
