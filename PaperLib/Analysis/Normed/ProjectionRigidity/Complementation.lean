module

public import PaperLib.Analysis.Normed.ProjectionRigidity.FiniteMeanErgodic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Algebra.Ring.Idempotent.Pair
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange

import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Norm-One Idempotents, Dual/Hilbert Projections, and Kato Intertwiners

This module complements `PaperLib.Analysis.Normed.ProjectionRigidity.FiniteMeanErgodic` and
`PaperLib.Analysis.Normed.ProjectionRigidity.OperatorRigidity` with structural results on
`1`-complemented subspaces, power-bounded ergodic splittings, and Kato intertwiners:

1. **Norm-one idempotent characterization of `1`-complementation**: building on
   `Submodule.IsOneComplemented` and `Submodule.IsOneComplemented.isClosed` from
   `PaperLib.Analysis.BallCovering.BasisConstants`, `M` is `1`-complemented iff `M = ⊥` or `M`
   is the range of a norm-`1` idempotent projection
   (`PaperLib.Submodule.isOneComplemented_iff_eq_bot_or_exists_norm_eq_one`).
2. **Rank-one dual / Birkhoff–James and Hilbert orthogonal projections**: characterization of
   rank-one norm-one projections onto `span 𝕜 {u}` (`‖u‖ = 1`) via dual functionals
   (`PaperLib.ContinuousLinearMap.isIdempotentElem_range_span_singleton_norm_eq_one_iff`),
   Birkhoff–James orthogonality (`PaperLib.ContinuousLinearMap.norm_eq_one_iff_birkhoffJames`), and
   `1`-complementation in inner product spaces via `Submodule.orthogonalProjectionOnto`
   (`PaperLib.Submodule.isOneComplemented_orthogonalProjection`,
   `PaperLib.Submodule.isOneComplemented_of_finiteDimensional_inner`,
   `PaperLib.Submodule.isOneComplemented_of_isClosed_inner`).
3. **Finite-dimensional basis bounds**: uniform coordinate and operator-norm bounds relative to any
   finite basis (`PaperLib.Module.Basis.exists_norm_repr_le_and_opNorm_le`).
4. **Power-bounded finite-dimensional mean ergodic theorem**: uniform Cesàro bounds, convergence to
   the ergodic projection onto `ker (T - 1)` along `range (1 - T)`, direct-sum splitting, `O(1/N)`
   rate, divergence under unbounded Cesàro norms, and concrete witnesses.
5. **Kato's intertwiner for nearby idempotents**: building on `TauCeti.intertwiner` from
   `TauCeti.Algebra.Ring.Idempotent.Pair`, Banach-space Neumann invertibility when `‖P - Q‖ < 1`,
   explicit Neumann-series inverse and conjugation formulas, range/kernel topological equivalences
   bridging to `TauCeti`'s `ContinuousLinearMap.IsIdempotentElem.rangeEquiv`, rank invariance, and
   witness.

## Main declarations

- `PaperLib.Submodule.isOneComplemented_iff_eq_bot_or_exists_norm_eq_one`
- `PaperLib.ContinuousLinearMap.isIdempotentElem_range_span_singleton_norm_eq_one_iff`,
  `PaperLib.ContinuousLinearMap.norm_eq_one_iff_birkhoffJames`
- `PaperLib.Submodule.isOneComplemented_orthogonalProjection`,
  `PaperLib.Submodule.isOneComplemented_of_finiteDimensional_inner`,
  `PaperLib.Submodule.isOneComplemented_of_isClosed_inner`
- `PaperLib.Module.Basis.exists_norm_repr_le_and_opNorm_le`
- `PaperLib.ContinuousLinearMap.norm_cesaroMean_le_of_norm_pow_le`,
  `PaperLib.ContinuousLinearMap.tendsto_cesaroMean_of_norm_pow_le`,
  `PaperLib.ContinuousLinearMap.isCompl_ker_sub_one_range_one_sub_of_norm_pow_le`,
  `PaperLib.ContinuousLinearMap.exists_norm_cesaroMean_sub_le_div_of_norm_pow_le`,
  `PaperLib.ContinuousLinearMap.not_tendsto_cesaroMean_of_not_bddAbove`,
  `PaperLib.ContinuousLinearMap.tendsto_cesaroMean_shear_fin_two`,
  `PaperLib.ContinuousLinearMap.not_tendsto_cesaroMean_two_smul_one`
- `PaperLib.ContinuousLinearMap.summable_pow_two_mul_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.isUnit_one_sub_sq_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.ringInverse_one_sub_sq_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.isUnit_katoIntertwiner_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.ringInverse_katoIntertwiner_eq_mul`,
  `PaperLib.ContinuousLinearMap.mul_ringInverse_katoIntertwiner_eq`,
  `PaperLib.ContinuousLinearMap.katoIntertwiner_conj_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.katoIntertwinerRangeEquiv`,
  `PaperLib.ContinuousLinearMap.coe_katoIntertwinerRangeEquiv_apply`,
  `PaperLib.ContinuousLinearMap.coe_katoIntertwinerRangeEquiv_symm_apply`,
  `PaperLib.ContinuousLinearMap.katoIntertwinerKerEquiv`,
  `PaperLib.ContinuousLinearMap.coe_katoIntertwinerKerEquiv_apply`,
  `PaperLib.ContinuousLinearMap.coe_katoIntertwinerKerEquiv_symm_apply`,
  `PaperLib.ContinuousLinearMap.finrank_range_eq_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.rank_range_eq_of_norm_sub_lt_one`,
  `PaperLib.ContinuousLinearMap.katoIntertwiner_witness_fin_two`

## References

* Anik Chakraborty, Varinder Kumar, *Fredholm Theory on Twisted Hilbert Scales: A
  Frame-Theoretic Approach to Half-Integer Fourier Modes*, arXiv:2601.10753 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Module Set Topology
open scoped Ring

namespace PaperLib

namespace Submodule

section OneComplementedClosed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A subspace `M` of a normed `𝕜`-vector space `X` is `1`-complemented if and only if either
`M = ⊥` or there exists an idempotent continuous linear endomorphism `P : X →L[𝕜] X` with range
`M` and exact operator norm `‖P‖ = 1`. -/
theorem isOneComplemented_iff_eq_bot_or_exists_norm_eq_one {M : Submodule 𝕜 X} :
    M.IsOneComplemented ↔
      M = ⊥ ∨
        ∃ P : X →L[𝕜] X, IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = M ∧ ‖P‖ = 1 := by
  constructor
  · intro hM
    rcases eq_or_ne M ⊥ with rfl | hM_ne
    · exact Or.inl rfl
    · right
      obtain ⟨P, hP_idem, hP_range, hP_le⟩ := isOneComplemented_iff_exists_isIdempotentElem.1 hM
      obtain ⟨y, hyM, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hPy : P y = y := by
        obtain ⟨z, hz⟩ := (hP_range.symm ▸ hyM : y ∈ LinearMap.range P.toLinearMap)
        rw [← hz]
        exact congrArg (fun f : X →L[𝕜] X ↦ f z) hP_idem.eq
      have h1_le : 1 ≤ ‖P‖ := by
        have hle : ‖y‖ ≤ ‖P‖ * ‖y‖ := by
          calc ‖y‖ = ‖P y‖ := congrArg norm hPy.symm
            _ ≤ ‖P‖ * ‖y‖ := P.le_opNorm y
        exact (le_mul_iff_one_le_left hy_pos).1 hle
      exact ⟨P, hP_idem, hP_range, le_antisymm hP_le h1_le⟩
  · rintro (rfl | ⟨P, hP_idem, hP_range, hP_norm⟩)
    · exact _root_.Submodule.isOneComplemented_bot
    · exact isOneComplemented_iff_exists_isIdempotentElem.2
        ⟨P, hP_idem, hP_range, hP_norm.le⟩

end OneComplementedClosed

section InnerProduct

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]

/-- In an inner product space over `𝕜 ∈ {ℝ, ℂ}`, every subspace `M` admitting an orthogonal
projection (in particular, every complete subspace) is `1`-complemented via
`Submodule.orthogonalProjectionOnto`. -/
theorem isOneComplemented_orthogonalProjection (M : Submodule 𝕜 X)
    [M.HasOrthogonalProjection] : M.IsOneComplemented :=
  _root_.Submodule.isOneComplemented_iff.2 ⟨M.orthogonalProjectionOnto,
    M.orthogonalProjectionOnto_mem_subspace_eq_self, M.orthogonalProjectionOnto_norm_le⟩

/-- In an inner product space over `𝕜 ∈ {ℝ, ℂ}`, every finite-dimensional subspace `M` is
`1`-complemented via `Submodule.orthogonalProjectionOnto`. -/
theorem isOneComplemented_of_finiteDimensional_inner (M : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 M] : M.IsOneComplemented := by
  have : CompleteSpace M := FiniteDimensional.completeSpace 𝕜 M
  exact isOneComplemented_orthogonalProjection M

/-- In a Hilbert space over `𝕜 ∈ {ℝ, ℂ}`, every closed subspace `M` is `1`-complemented via
`Submodule.orthogonalProjectionOnto`. -/
theorem isOneComplemented_of_isClosed_inner [CompleteSpace X] {M : Submodule 𝕜 X}
    (hM : IsClosed (M : Set X)) : M.IsOneComplemented := by
  have : CompleteSpace M := hM.completeSpace_coe
  exact isOneComplemented_orthogonalProjection M

end InnerProduct

end Submodule

namespace ContinuousLinearMap

section RankOneDual

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Dual functional characterization of rank-one norm-one projections.** For a unit vector
`u : X` (`‖u‖ = 1`), an operator `P : X →L[𝕜] X` is a norm-one idempotent projection onto
`Submodule.span 𝕜 {u}` if and only if `P = f.smulRight u` for a continuous linear functional
`f : StrongDual 𝕜 X` satisfying `f u = 1` and `‖f‖ = 1`. -/
theorem isIdempotentElem_range_span_singleton_norm_eq_one_iff {P : X →L[𝕜] X} {u : X}
    (hu : ‖u‖ = 1) :
    (IsIdempotentElem P ∧ LinearMap.range P.toLinearMap = Submodule.span 𝕜 {u} ∧ ‖P‖ = 1) ↔
      ∃ f : StrongDual 𝕜 X, P = f.smulRight u ∧ f u = 1 ∧ ‖f‖ = 1 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  constructor
  · rintro ⟨hP_idem, hP_range, hP_norm⟩
    let e := LinearEquiv.toSpanNonzeroSingleton 𝕜 X u hu_ne
    let P_cod : X →ₗ[𝕜] Submodule.span 𝕜 ({u} : Set X) :=
      P.toLinearMap.codRestrict (Submodule.span 𝕜 {u}) fun x ↦
        hP_range ▸ LinearMap.mem_range_self P.toLinearMap x
    let f_lin : X →ₗ[𝕜] 𝕜 := e.symm.toLinearMap.comp P_cod
    have hf_smul : ∀ x : X, f_lin x • u = P x := fun x ↦
      LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 X u hu_ne (P_cod x)
    let f : StrongDual 𝕜 X := f_lin.mkContinuous 1 fun x ↦ by
      rw [one_mul]
      have hnorm : ‖f_lin x‖ = ‖P x‖ := by
        calc ‖f_lin x‖ = ‖f_lin x‖ * ‖u‖ := by rw [hu, mul_one]
          _ = ‖f_lin x • u‖ := (norm_smul _ _).symm
          _ = ‖P x‖ := congrArg norm (hf_smul x)
      rw [hnorm]
      exact (P.le_opNorm x).trans_eq (by rw [hP_norm, one_mul])
    have hP_eq : P = f.smulRight u := by
      ext x
      exact (hf_smul x).symm
    have hPu : P u = u := by
      obtain ⟨z, hz⟩ :=
        (hP_range.symm ▸ Submodule.mem_span_singleton_self u : u ∈ LinearMap.range P.toLinearMap)
      rw [← hz]
      exact congrArg (fun g : X →L[𝕜] X ↦ g z) hP_idem.eq
    have hfu : f u = 1 := by
      apply smul_left_injective 𝕜 hu_ne
      calc f u • u = P u := hf_smul u
        _ = u := hPu
        _ = (1 : 𝕜) • u := (one_smul 𝕜 u).symm
    have hf_norm : ‖f‖ = 1 := by
      have hnormP : ‖P‖ = ‖f‖ * ‖u‖ := by
        rw [hP_eq, f.norm_smulRight_apply u]
      rw [hP_norm, hu, mul_one] at hnormP
      exact hnormP.symm
    exact ⟨f, hP_eq, hfu, hf_norm⟩
  · rintro ⟨f, rfl, hfu, hfnorm⟩
    refine ⟨?_, ?_, ?_⟩
    · ext x
      change f (f x • u) • u = f x • u
      rw [map_smul, smul_eq_mul, hfu, mul_one]
    · have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hfu
      exact ContinuousLinearMap.range_smulRight_apply hf_ne u
    · rw [f.norm_smulRight_apply u, hfnorm, hu, mul_one]

/-- **Birkhoff–James orthogonality characterization of norm-one dual functionals.** Let
`f : StrongDual 𝕜 X` satisfy `f u = 1` at a unit vector `u : X` (`‖u‖ = 1`). Then `‖f‖ = 1` if
and only if `u` is Birkhoff–James orthogonal to `LinearMap.ker f.toLinearMap`, i.e.,
`‖u‖ ≤ ‖u + c • y‖` for every `y ∈ LinearMap.ker f.toLinearMap` and `c : 𝕜`. -/
theorem norm_eq_one_iff_birkhoffJames {f : StrongDual 𝕜 X} {u : X} (hu : ‖u‖ = 1)
    (hfu : f u = 1) :
    ‖f‖ = 1 ↔ ∀ y ∈ LinearMap.ker f.toLinearMap, ∀ c : 𝕜, ‖u‖ ≤ ‖u + c • y‖ := by
  constructor
  · intro hfnorm y hy c
    rw [LinearMap.mem_ker] at hy
    have hfy : f y = 0 := hy
    calc ‖u‖ = 1 := hu
      _ = ‖(1 : 𝕜)‖ := norm_one.symm
      _ = ‖f (u + c • y)‖ := by rw [map_add, map_smul, hfu, hfy, smul_zero, add_zero]
      _ ≤ ‖f‖ * ‖u + c • y‖ := f.le_opNorm _
      _ = ‖u + c • y‖ := by rw [hfnorm, one_mul]
  · intro hbj
    have h1_le : 1 ≤ ‖f‖ := by
      have hle : (1 : ℝ) ≤ ‖f‖ * ‖u‖ := by
        calc (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
          _ = ‖f u‖ := congrArg norm hfu.symm
          _ ≤ ‖f‖ * ‖u‖ := f.le_opNorm u
      rwa [hu, mul_one] at hle
    refine le_antisymm ?_ h1_le
    refine _root_.ContinuousLinearMap.opNorm_le_bound f zero_le_one fun x ↦ ?_
    rw [one_mul]
    by_cases hfx : f x = 0
    · simp [hfx]
    · let y : X := x - f x • u
      have hy_ker : y ∈ LinearMap.ker f.toLinearMap := by
        rw [LinearMap.mem_ker]
        change f (x - f x • u) = 0
        rw [map_sub, map_smul, smul_eq_mul, hfu, mul_one, sub_self]
      have hle := hbj y hy_ker (f x)⁻¹
      have hcomb : u + (f x)⁻¹ • y = (f x)⁻¹ • x := by
        dsimp [y]
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hfx, one_smul, add_sub_cancel]
      rw [hu, hcomb, norm_smul, norm_inv] at hle
      have hfx_pos : 0 < ‖f x‖ := norm_pos_iff.2 hfx
      have hmul := mul_le_mul_of_nonneg_left hle hfx_pos.le
      rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hfx_pos.ne', one_mul] at hmul

end RankOneDual

end ContinuousLinearMap

namespace Module.Basis

section FiniteDimBasisBounds

/-- **Finite-dimensional algebraic basis coordinate and operator-norm bound.** Given a finite
algebraic basis `b : Module.Basis ι 𝕜 X` of a normed space `X` over a complete nontrivially normed
field `𝕜`, there exists a constant `C > 0` depending only on `b` such that every vector `x : X`
satisfies `‖b.repr x i‖ ≤ C * ‖x‖` for all `i : ι`, and every `𝕜`-linear map `L : X →ₗ[𝕜] Y`
into a seminormed `𝕜`-vector space `Y` satisfies `‖L.toContinuousLinearMap‖ ≤ C * ∑ i, ‖L (b i)‖`.
-/
theorem exists_norm_repr_le_and_opNorm_le {𝕜 X Y ι : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [FiniteDimensional 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [Fintype ι] (b : Module.Basis ι 𝕜 X) :
    ∃ C > (0 : ℝ),
      (∀ (x : X) (i : ι), ‖b.repr x i‖ ≤ C * ‖x‖) ∧
      ∀ (L : X →ₗ[𝕜] Y), ‖L.toContinuousLinearMap‖ ≤ C * ∑ i : ι, ‖L (b i)‖ := by
  let φ : X →L[𝕜] ι → 𝕜 := b.equivFunL.toContinuousLinearMap
  let C : ℝ := max ‖φ‖ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcoord : ∀ (x : X) (i : ι), ‖b.repr x i‖ ≤ C * ‖x‖ := by
    intro x i
    have hrepr : b.repr x i = φ x i := (congrFun (b.equivFun_apply x) i).symm
    rw [hrepr]
    calc ‖φ x i‖ ≤ ‖φ x‖ := norm_le_pi_norm (φ x) i
      _ ≤ ‖φ‖ * ‖x‖ := φ.le_opNorm x
      _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  refine ⟨C, hC_pos, hcoord, fun L ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  calc ‖L.toContinuousLinearMap x‖ = ‖L x‖ := rfl
    _ = ‖L (∑ i : ι, b.repr x i • b i)‖ := by rw [b.sum_repr x]
    _ = ‖∑ i : ι, b.repr x i • L (b i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i : ι, ‖b.repr x i • L (b i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖b.repr x i‖ * ‖L (b i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i : ι, (C * ‖x‖) * ‖L (b i)‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (hcoord x i) (norm_nonneg _)
    _ = (C * ∑ i : ι, ‖L (b i)‖) * ‖x‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

end FiniteDimBasisBounds

end Module.Basis

namespace ContinuousLinearMap

section PowerBoundedErgodic

variable {𝕜 E : Type*} [RCLike 𝕜]

private theorem mul_cesaroMean_sub_cesaroMean [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) (N : ℕ) :
    T * cesaroMean 𝕜 T N - cesaroMean 𝕜 T N = (N : 𝕜)⁻¹ • (T ^ N - 1) := by
  rw [cesaroMean_def, mul_smul_comm, ← smul_sub, Finset.mul_sum]
  congr 1
  have hsum : ∑ j ∈ Finset.range N, T * T ^ j - ∑ j ∈ Finset.range N, T ^ j =
      ∑ j ∈ Finset.range N, (T ^ (j + 1) - T ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
  rw [hsum, Finset.sum_range_sub (fun j ↦ T ^ j) N, pow_zero]

private theorem cesaroMean_mul_sub_cesaroMean [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) (N : ℕ) :
    cesaroMean 𝕜 T N * T - cesaroMean 𝕜 T N = (N : 𝕜)⁻¹ • (T ^ N - 1) := by
  rw [cesaroMean_def, smul_mul_assoc, ← smul_sub, Finset.sum_mul]
  congr 1
  have hsum : ∑ j ∈ Finset.range N, T ^ j * T - ∑ j ∈ Finset.range N, T ^ j =
      ∑ j ∈ Finset.range N, (T ^ (j + 1) - T ^ j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
  rw [hsum, Finset.sum_range_sub (fun j ↦ T ^ j) N, pow_zero]

private theorem tendsto_inv_nat_smul_pow_sub_one [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) {M : ℝ} (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ • (T ^ N - 1)) atTop (𝓝 0) := by
  have hbd : Tendsto (fun N : ℕ ↦ (M + 1) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (fun N ↦ ?_) hbd
  rw [norm_smul, norm_inv, RCLike.norm_natCast]
  have hpow : ‖T ^ N - 1‖ ≤ M + 1 :=
    (norm_sub_le _ _).trans (add_le_add (hT N) _root_.ContinuousLinearMap.norm_id_le)
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hpow (Nat.cast_nonneg N)

private theorem cesaroMean_apply_of_fix [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} {y : E} (hy : T y = y) {N : ℕ} (hN : 1 ≤ N) :
    cesaroMean 𝕜 T N y = y := by
  have hN0 : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hN)
  have hpow : ∀ j : ℕ, (T ^ j) y = y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hy]
  rw [cesaroMean_apply]
  simp_rw [hpow, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜,
    smul_smul, inv_mul_cancel₀ hN0, one_smul]

private theorem cesaroMean_sub_apply_of_one_sub [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T P : E →L[𝕜] E) (hTP : T * P = P) {N : ℕ} (hN : 1 ≤ N) (x w : E)
    (hw : (1 - T) w = x - P x) :
    (cesaroMean 𝕜 T N - P) x = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w) := by
  have hPx_fix : T (P x) = P x := by
    change (T * P) x = P x
    rw [hTP]
  have hmean_fix := cesaroMean_apply_of_fix hPx_fix hN
  have hsplit : x = P x + (x - P x) := (add_sub_cancel _ _).symm
  rw [sub_apply]
  conv_lhs =>
    lhs
    rw [hsplit, map_add, hmean_fix, ← hw]
  rw [add_sub_cancel_left]
  rw [sub_apply, one_apply_eq_self, map_sub]
  change (cesaroMean 𝕜 T N - cesaroMean 𝕜 T N * T) w = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w)
  rw [← neg_sub (cesaroMean 𝕜 T N * T) (cesaroMean 𝕜 T N), cesaroMean_mul_sub_cesaroMean,
    neg_apply]

/-- Every Cesàro average `cesaroMean 𝕜 T N` of a power-bounded operator `T` satisfying
`∀ k, ‖T ^ k‖ ≤ M` has operator norm at most `M`. -/
theorem norm_cesaroMean_le_of_norm_pow_le [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    (T : E →L[𝕜] E) {M : ℝ} (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ M) (N : ℕ) :
    ‖cesaroMean 𝕜 T N‖ ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [cesaroMean_zero] using (norm_nonneg (T ^ 0)).trans (hT 0)
  · rw [cesaroMean_def, norm_smul, norm_inv, RCLike.norm_natCast]
    have hsum : ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ N * M := by
      calc ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ ∑ j ∈ Finset.range N, ‖T ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range N, M := Finset.sum_le_sum fun j _ ↦ hT j
        _ = N * M := by simp
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    calc (N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, T ^ j‖ ≤ (N : ℝ)⁻¹ * (N * M) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN_pos.le)
      _ = M := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- **Power-bounded finite-dimensional mean ergodic theorem.** For any power-bounded continuous
linear endomorphism `T : E →L[𝕜] E` (`∀ k, ‖T ^ k‖ ≤ M`) on a finite-dimensional normed space `E`
over `𝕜 ∈ {ℝ, ℂ}`, the Cesàro averages `cesaroMean 𝕜 T N` converge in operator norm as `N → ∞` to
an idempotent projection `P : E →L[𝕜] E` of norm `‖P‖ ≤ M` satisfying
`LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap`,
`LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap`, `T * P = P`, and
`P * T = P`. -/
theorem tendsto_cesaroMean_of_norm_pow_le [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) {M : ℝ} (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    ∃ P : E →L[𝕜] E,
      IsIdempotentElem P ∧
      ‖P‖ ≤ M ∧
      LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap ∧
      LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap ∧
      T * P = P ∧
      P * T = P ∧
      Tendsto (cesaroMean 𝕜 T) atTop (𝓝 P) := by
  have : ProperSpace (E →L[𝕜] E) := FiniteDimensional.proper_rclike 𝕜 (E →L[𝕜] E)
  have hmem : ∀ N : ℕ, cesaroMean 𝕜 T (N + 1) ∈ Metric.closedBall (0 : E →L[𝕜] E) M := fun N ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_cesaroMean_le_of_norm_pow_le T hT (N + 1)
  obtain ⟨P, hP_ball, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (0 : E →L[𝕜] E) M).tendsto_subseq hmem
  have hP_norm : ‖P‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hP_ball
  have hdiff_zero := tendsto_inv_nat_smul_pow_sub_one T hT
  have hTP : T * P = P := by
    have hlim1 : Tendsto (fun k ↦ T * cesaroMean 𝕜 T (φ k + 1) - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 (T * P - P)) :=
      ((continuous_const.mul continuous_id).sub continuous_id).continuousAt.tendsto.comp hφ_tend
    have hlim2 : Tendsto (fun k ↦ T * cesaroMean 𝕜 T (φ k + 1) - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 0) := by
      simp_rw [mul_cesaroMean_sub_cesaroMean]
      exact hdiff_zero.comp (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)
  have hPT : P * T = P := by
    have hlim1 : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * T - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 (P * T - P)) :=
      ((continuous_id.mul continuous_const).sub continuous_id).continuousAt.tendsto.comp hφ_tend
    have hlim2 : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * T - cesaroMean 𝕜 T (φ k + 1))
        atTop (𝓝 0) := by
      simp_rw [cesaroMean_mul_sub_cesaroMean]
      exact hdiff_zero.comp (tendsto_add_atTop_nat 1 |>.comp hφ_mono.tendsto_atTop)
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim1 hlim2)
  have hpowP : ∀ j : ℕ, T ^ j * P = P := fun j ↦ by
    induction j with
    | zero => rw [pow_zero, one_mul]
    | succ j ih => rw [pow_succ', mul_assoc, ih, hTP]
  have hmeanP : ∀ N : ℕ, cesaroMean 𝕜 T (N + 1) * P = P := fun N ↦ by
    have hN0 : ((N + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero N)
    rw [cesaroMean_def, smul_mul_assoc, Finset.sum_mul]
    simp_rw [hpowP, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul 𝕜,
      smul_smul, inv_mul_cancel₀ hN0, one_smul]
  have hP_idem : IsIdempotentElem P := by
    have hlim : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * P) atTop (𝓝 (P * P)) :=
      (continuous_id.mul continuous_const).continuousAt.tendsto.comp hφ_tend
    have hconst : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) * P) atTop (𝓝 P) := by
      simp_rw [hmeanP]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hconst
  have hrange : LinearMap.range P.toLinearMap = LinearMap.ker (T - 1).toLinearMap := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      change (T - 1) (P y) = 0
      rw [sub_apply, one_apply_eq_self]
      change (T * P) y - P y = 0
      rw [hTP, sub_self]
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change (T - 1) x = 0 at hx
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at hx
      have hlimx : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) x) atTop (𝓝 (P x)) :=
        (_root_.ContinuousLinearMap.apply 𝕜 E x).continuous.continuousAt.tendsto.comp hφ_tend
      have hconstx : Tendsto (fun k ↦ cesaroMean 𝕜 T (φ k + 1) x) atTop (𝓝 x) := by
        simp_rw [cesaroMean_apply_of_fix hx (Nat.succ_pos _)]
        exact tendsto_const_nhds
      exact ⟨x, tendsto_nhds_unique hlimx hconstx⟩
  have hker : LinearMap.ker P.toLinearMap = LinearMap.range (1 - T).toLinearMap := by
    have hle : LinearMap.range (1 - T).toLinearMap ≤ LinearMap.ker P.toLinearMap := by
      rintro _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker]
      change P ((1 - T) w) = 0
      rw [sub_apply, one_apply_eq_self, map_sub]
      change P w - (P * T) w = 0
      rw [hPT, sub_self]
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hker_eq : LinearMap.ker (1 - T).toLinearMap = LinearMap.ker (T - 1).toLinearMap := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change (1 - T) x = 0 ↔ (T - 1) x = 0
      rw [sub_apply, sub_apply, one_apply_eq_self, sub_eq_zero, sub_eq_zero, eq_comm]
    have h1 := LinearMap.finrank_range_add_finrank_ker (1 - T).toLinearMap
    have h2 := LinearMap.finrank_range_add_finrank_ker P.toLinearMap
    rw [hker_eq, ← hrange] at h1
    omega
  have htend_pt : ∀ x : E, Tendsto (fun N ↦ cesaroMean 𝕜 T N x) atTop (𝓝 (P x)) := by
    intro x
    have hx_sub_mem : x - P x ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (congrArg (fun f : E →L[𝕜] E ↦ f x) hP_idem.eq).symm
    obtain ⟨w, hw⟩ := hker ▸ hx_sub_mem
    have h0 : Tendsto (fun N : ℕ ↦ -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w)) atTop (𝓝 0) := by
      simpa using
        ((_root_.ContinuousLinearMap.apply 𝕜 E w).continuous.tendsto 0).comp hdiff_zero |>.neg
    have hev : ∀ᶠ N in atTop, cesaroMean 𝕜 T N x - P x = -(((N : 𝕜)⁻¹ • (T ^ N - 1)) w) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact cesaroMean_sub_apply_of_one_sub T P hTP hN x w hw
    exact tendsto_sub_nhds_zero_iff.1 (h0.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨P, hP_idem, hP_norm, hrange, hker, hTP, hPT,
    _root_.ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 htend_pt⟩

/-- **Ergodic direct-sum decomposition for power-bounded operators.** In a finite-dimensional
normed space `E` over `𝕜 ∈ {ℝ, ℂ}`, every power-bounded operator `T : E →L[𝕜] E` satisfies
`IsCompl (LinearMap.ker (T - 1).toLinearMap) (LinearMap.range (1 - T).toLinearMap)`. -/
theorem isCompl_ker_sub_one_range_one_sub_of_norm_pow_le [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) {M : ℝ}
    (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    IsCompl (LinearMap.ker (T - 1).toLinearMap) (LinearMap.range (1 - T).toLinearMap) := by
  obtain ⟨P, hP_idem, -, hrange, hker, -, -, -⟩ := tendsto_cesaroMean_of_norm_pow_le T hT
  rw [← hrange, ← hker]
  exact LinearMap.IsIdempotentElem.isCompl
    (_root_.ContinuousLinearMap.IsIdempotentElem.toLinearMap hP_idem)

/-- **Rate `O(1 / N)` of operator-norm Cesàro convergence for power-bounded operators.** Under the
hypotheses of `PaperLib.ContinuousLinearMap.tendsto_cesaroMean_of_norm_pow_le`, the Cesàro averages
converge to `P` at rate `‖cesaroMean 𝕜 T N - P‖ ≤ C / N` for all `N ≥ 1`. -/
theorem exists_norm_cesaroMean_sub_le_div_of_norm_pow_le [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] (T : E →L[𝕜] E) {M : ℝ}
    (hT : ∀ k : ℕ, ‖T ^ k‖ ≤ M) :
    ∃ (P : E →L[𝕜] E) (C : ℝ),
      0 ≤ C ∧
      Tendsto (cesaroMean 𝕜 T) atTop (𝓝 P) ∧
      ∀ N : ℕ, 1 ≤ N → ‖cesaroMean 𝕜 T N - P‖ ≤ C / N := by
  have hM : 0 ≤ M := (norm_nonneg (T ^ 0)).trans (hT 0)
  obtain ⟨P, hP_idem, -, -, hker, hTP, -, htend⟩ := tendsto_cesaroMean_of_norm_pow_le T hT
  let b := Module.finBasis 𝕜 E
  obtain ⟨C₀, hC₀_pos, -, hop⟩ :=
    PaperLib.Module.Basis.exists_norm_repr_le_and_opNorm_le b (Y := E)
  have hy_exists : ∀ i : Fin (Module.finrank 𝕜 E), ∃ y : E, (1 - T) y = b i - P (b i) := fun i ↦ by
    have hmem : b i - P (b i) ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe, map_sub, sub_eq_zero]
      exact (congrArg (fun f : E →L[𝕜] E ↦ f (b i)) hP_idem.eq).symm
    rw [hker] at hmem
    exact hmem
  choose y hy using hy_exists
  refine ⟨P, C₀ * (M + 1) * ∑ i, ‖y i‖, by positivity, htend, fun N hN ↦ ?_⟩
  have hop_N : ‖cesaroMean 𝕜 T N - P‖ ≤ C₀ * ∑ i, ‖(cesaroMean 𝕜 T N - P) (b i)‖ := by
    have hcoe : (cesaroMean 𝕜 T N - P).toLinearMap.toContinuousLinearMap = cesaroMean 𝕜 T N - P :=
      _root_.ContinuousLinearMap.ext fun _ ↦ rfl
    exact hcoe ▸ hop (cesaroMean 𝕜 T N - P).toLinearMap
  have hbi : ∀ i : Fin (Module.finrank 𝕜 E),
      ‖(cesaroMean 𝕜 T N - P) (b i)‖ ≤ (M + 1) * ‖y i‖ / N := fun i ↦ by
    rw [cesaroMean_sub_apply_of_one_sub T P hTP hN (b i) (y i) (hy i),
      norm_neg, smul_apply, norm_smul, norm_inv, RCLike.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    calc ‖(T ^ N - 1) (y i)‖ ≤ ‖T ^ N - 1‖ * ‖y i‖ := (T ^ N - 1).le_opNorm (y i)
      _ ≤ (‖T ^ N‖ + ‖(1 : E →L[𝕜] E)‖) * ‖y i‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (M + 1) * ‖y i‖ := by
          gcongr
          · exact hT N
          · exact _root_.ContinuousLinearMap.norm_id_le
  refine hop_N.trans ?_
  calc C₀ * ∑ i, ‖(cesaroMean 𝕜 T N - P) (b i)‖
      ≤ C₀ * ∑ i, (M + 1) * ‖y i‖ / N := by
          gcongr with i
          exact hbi _
    _ = C₀ * (M + 1) * (∑ i, ‖y i‖) / N := by
          rw [← Finset.sum_div, ← Finset.mul_sum, ← mul_div_assoc, ← mul_assoc]

/-- **Divergence of Cesàro averages with unbounded norms.** If the operator norms
`‖cesaroMean 𝕜 T N‖` are not bounded above, then `cesaroMean 𝕜 T` cannot converge in operator
norm. -/
theorem not_tendsto_cesaroMean_of_not_bddAbove [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {T : E →L[𝕜] E} (hunb : ¬ BddAbove (Set.range fun N : ℕ ↦ ‖cesaroMean 𝕜 T N‖)) :
    ¬ ∃ P : E →L[𝕜] E, Tendsto (cesaroMean 𝕜 T) atTop (𝓝 P) := by
  rintro ⟨P, hP⟩
  apply hunb
  have hnorm : Tendsto (fun N : ℕ ↦ ‖cesaroMean 𝕜 T N‖) atTop (𝓝 ‖P‖) := hP.norm
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hnorm.eventually (Metric.ball_mem_nhds ‖P‖ zero_lt_one))
  let S : Finset ℝ := (Finset.range (N₀ + 1)).image fun N ↦ ‖cesaroMean 𝕜 T N‖
  have hS_ne : S.Nonempty :=
    ⟨‖cesaroMean 𝕜 T 0‖, Finset.mem_image_of_mem _ (Finset.mem_range.2 (Nat.succ_pos N₀))⟩
  refine ⟨max (‖P‖ + 1) (S.max' hS_ne), ?_⟩
  rintro _ ⟨N, rfl⟩
  by_cases hN : N₀ ≤ N
  · refine le_trans ?_ (le_max_left _ _)
    have hball := Metric.mem_ball.1 (hN₀ N hN)
    rw [Real.dist_eq] at hball
    linarith [(abs_lt.1 hball).2]
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_max' S _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))

private theorem abs_add_mul_le_fin_two (a b : ℝ) (x : Fin 2 → ℝ) :
    |a * x 0 + b * x 1| ≤ (|a| + |b|) * ‖x‖ := by
  calc |a * x 0 + b * x 1| ≤ |a * x 0| + |b * x 1| := abs_add_le _ _
    _ = |a| * |x 0| + |b| * |x 1| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖x‖ + |b| * ‖x‖ := by
        gcongr
        · exact norm_le_pi_norm x 0
        · exact norm_le_pi_norm x 1
    _ = (|a| + |b|) * ‖x‖ := by ring

/-- **Positive non-contraction power-bounded witness.** On `Fin 2 → ℝ`, the operator
`T (x₀, x₁) = (x₀ + 2 * x₁, 0)` satisfies `1 < ‖T‖`, is power-bounded with `‖T ^ k‖ ≤ 3`, and
has `cesaroMean ℝ T` converging in operator norm to `T`. -/
theorem tendsto_cesaroMean_shear_fin_two :
    let T_lin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x ↦ ![x 0 + 2 * x 1, 0]
        map_add' := fun x y ↦ funext fun i ↦ by
          fin_cases i
          · simp; ring
          · simp
        map_smul' := fun r x ↦ funext fun i ↦ by
          fin_cases i
          · simp; ring
          · simp }
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      T_lin.mkContinuous 3 fun x ↦ by
        rw [pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        fin_cases i
        · change |x 0 + 2 * x 1| ≤ 3 * ‖x‖
          rw [← one_mul (x 0)]
          exact (abs_add_mul_le_fin_two 1 2 x).trans_eq (by norm_num)
        · change |(0 : ℝ)| ≤ 3 * ‖x‖
          simp [norm_nonneg]
    1 < ‖T‖ ∧ (∀ k : ℕ, ‖T ^ k‖ ≤ 3) ∧ IsIdempotentElem T ∧
      Tendsto (cesaroMean ℝ T) atTop (𝓝 T) := by
  intro T_lin T
  have hT_apply (x : Fin 2 → ℝ) : T x = ![x 0 + 2 * x 1, 0] := rfl
  have hT_gt : 1 < ‖T‖ := by
    have h11 : ‖(![1, 1] : Fin 2 → ℝ)‖ = 1 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm (![1, 1] : Fin 2 → ℝ) 0
    have hT11 : 3 ≤ ‖T ![1, 1]‖ := by
      rw [hT_apply]
      calc (3 : ℝ) = |1 + 2 * 1| := by norm_num
        _ = ‖(![1 + 2 * 1, 0] : Fin 2 → ℝ) 0‖ := rfl
        _ ≤ ‖(![1 + 2 * 1, 0] : Fin 2 → ℝ)‖ := norm_le_pi_norm _ 0
    have hle : 3 ≤ ‖T‖ := by
      calc (3 : ℝ) ≤ ‖T ![1, 1]‖ := hT11
        _ ≤ ‖T‖ * ‖(![1, 1] : Fin 2 → ℝ)‖ := T.le_opNorm _
        _ = ‖T‖ := by rw [h11, mul_one]
    linarith
  have hT_idem : IsIdempotentElem T := by
    ext x i
    change T (T x) i = T x i
    rw [hT_apply, hT_apply]
    fin_cases i <;> simp
  have hT_pow : ∀ k : ℕ, 1 ≤ k → T ^ k = T := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [pow_succ, ih (Nat.pos_of_ne_zero hk0), hT_idem.eq]
  have hT_bd : ∀ k : ℕ, ‖T ^ k‖ ≤ 3 := fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [pow_zero]
      exact _root_.ContinuousLinearMap.norm_id_le.trans (by norm_num)
    · rw [hT_pow k (Nat.pos_of_ne_zero hk0)]
      exact LinearMap.mkContinuous_norm_le _ (by norm_num) _
  have hT_tend : Tendsto (cesaroMean ℝ T) atTop (𝓝 T) := by
    have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), T ^ j = 1 + (N : ℝ) • T := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hT_pow (N + 1) (Nat.succ_pos N), Nat.cast_add,
          Nat.cast_one, add_smul, one_smul, add_assoc]
    have h0 : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ • (1 - T)) atTop (𝓝 0) := by
      simpa using h0.smul_const (1 - T)
    have hev : ∀ᶠ N in atTop, cesaroMean ℝ T N - T = (N : ℝ)⁻¹ • (1 - T) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hN)
      have hcoeff : (k.succ : ℝ)⁻¹ * (k : ℝ) - 1 = -(k.succ : ℝ)⁻¹ := by
        rw [Nat.cast_succ]
        field_simp
        ring
      rw [cesaroMean_def, hsum k, smul_add, smul_sub, smul_smul, sub_eq_add_neg, add_assoc,
        ← neg_one_smul ℝ T, ← add_smul, ← sub_eq_add_neg, hcoeff, neg_smul, ← sub_eq_add_neg]
    rw [← tendsto_sub_nhds_zero_iff]
    exact hdiff.congr' (hev.mono fun _ h ↦ h.symm)
  exact ⟨hT_gt, hT_bd, hT_idem, hT_tend⟩

private theorem pow_two_ge_sq_div_four (N : ℕ) : (N : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ N := by
  have hnat : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 2) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n 3 with hn | hn
      · interval_cases n <;> norm_num
      · have h1 : (n - 1) ^ 2 ≤ 2 ^ ((n - 1) + 2) := ih (n - 1) (by omega)
        have h2 : n = (n - 1) + 1 := by omega
        have hstep : ((n - 1) + 1) ^ 2 ≤ 2 * (n - 1) ^ 2 := by
          nlinarith [show 3 ≤ n - 1 by omega]
        calc n ^ 2 = ((n - 1) + 1) ^ 2 := by rw [← h2]
          _ ≤ 2 * (n - 1) ^ 2 := hstep
          _ ≤ 2 * 2 ^ ((n - 1) + 2) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (n + 2) := by
              rw [mul_comm 2 _, ← pow_succ, show (n - 1) + 2 + 1 = n + 2 by omega]
  have h := hnat N
  have hr : ((N ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (N + 2) : ℕ) : ℝ) := Nat.cast_le.2 h
  push_cast at hr
  rwa [pow_add, mul_comm ((2 : ℝ) ^ N) _, show (2 : ℝ) ^ 2 = 4 by norm_num] at hr

/-- **Divergence witness for `T = 2 • 1` on any nontrivial normed space.** Over `𝕜 ∈ {ℝ, ℂ}` and
any `[Nontrivial E]`, `cesaroMean 𝕜 ((2 : 𝕜) • (1 : E →L[𝕜] E)) N` has norm `((2 : ℝ) ^ N - 1) / N`
for `N ≥ 1`, which tends to `+∞`, so the Cesàro averages are unbounded and fail to converge in
operator norm. -/
theorem not_tendsto_cesaroMean_two_smul_one [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Nontrivial E] :
    (∀ N : ℕ, 1 ≤ N →
      ‖cesaroMean 𝕜 ((2 : 𝕜) • (1 : E →L[𝕜] E)) N‖ = ((2 : ℝ) ^ N - 1) / N) ∧
    Tendsto (fun N : ℕ ↦ ‖cesaroMean 𝕜 ((2 : 𝕜) • (1 : E →L[𝕜] E)) N‖) atTop atTop ∧
    ¬ BddAbove (Set.range fun N : ℕ ↦ ‖cesaroMean 𝕜 ((2 : 𝕜) • (1 : E →L[𝕜] E)) N‖) ∧
    ¬ ∃ P : E →L[𝕜] E, Tendsto (cesaroMean 𝕜 ((2 : 𝕜) • (1 : E →L[𝕜] E))) atTop (𝓝 P) := by
  let T : E →L[𝕜] E := (2 : 𝕜) • (1 : E →L[𝕜] E)
  have hT_pow : ∀ j : ℕ, T ^ j = ((2 : 𝕜) ^ j) • (1 : E →L[𝕜] E) := by
    intro j
    induction j with
    | zero => simp [T]
    | succ j ih =>
      rw [pow_succ, ih, smul_mul_smul_comm, mul_one, ← pow_succ]
  have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N, (2 : 𝕜) ^ j = (2 : 𝕜) ^ N - 1 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hces : ∀ N : ℕ, cesaroMean 𝕜 T N = ((N : 𝕜)⁻¹ * ((2 : 𝕜) ^ N - 1)) • (1 : E →L[𝕜] E) := by
    intro N
    rw [cesaroMean_def]
    simp_rw [hT_pow, ← Finset.sum_smul, hsum, smul_smul]
  have hnorm : ∀ N : ℕ, 1 ≤ N → ‖cesaroMean 𝕜 T N‖ = ((2 : ℝ) ^ N - 1) / N := by
    intro N hN
    rw [hces N, norm_smul, show (1 : E →L[𝕜] E) = ContinuousLinearMap.id 𝕜 E from rfl,
      _root_.ContinuousLinearMap.norm_id, mul_one, norm_mul, norm_inv, RCLike.norm_natCast]
    have hcast : ((2 : 𝕜) ^ N - 1) = (((2 : ℝ) ^ N - 1 : ℝ) : 𝕜) := by
      push_cast
      rfl
    have hnonneg : 0 ≤ (2 : ℝ) ^ N - 1 := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      linarith
    rw [hcast, RCLike.norm_of_nonneg hnonneg, inv_mul_eq_div]
  have htend : Tendsto (fun N : ℕ ↦ ‖cesaroMean 𝕜 T N‖) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun B ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (max B 0)
    refine ⟨max M 1 * 4 + 4, fun N hN ↦ ?_⟩
    have hN1 : 1 ≤ N := by omega
    rw [hnorm N hN1]
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN1
    have hpow := pow_two_ge_sq_div_four N
    have h1 : (N : ℝ) / 4 - 1 / N ≤ ((2 : ℝ) ^ N - 1) / N := by
      have h2 : (N : ℝ) ^ 2 / 4 ≤ (2 : ℝ) ^ N := by linarith
      calc (N : ℝ) / 4 - 1 / N = ((N : ℝ) ^ 2 / 4 - 1) / N := by field_simp
        _ ≤ ((2 : ℝ) ^ N - 1) / N := div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have h2 : B ≤ (N : ℝ) / 4 - 1 / N := by
      have h1N : 1 / (N : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hN1) hN_pos.le
      have hN4 : (M : ℝ) + 1 ≤ (N : ℝ) / 4 := by
        have hM_cast : (max M 1 * 4 + 4 : ℝ) ≤ N := by exact_mod_cast hN
        have hM_le : (M : ℝ) ≤ max M 1 := by exact_mod_cast le_max_left M 1
        linarith
      have hBM : B < (M : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM
      linarith
    exact h2.trans h1
  have hunb : ¬ BddAbove (Set.range fun N : ℕ ↦ ‖cesaroMean 𝕜 T N‖) := by
    rintro ⟨B, hB⟩
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 htend (B + 1)
    have hle : ‖cesaroMean 𝕜 T N‖ ≤ B := hB ⟨N, rfl⟩
    linarith [hN N le_rfl]
  exact ⟨hnorm, htend, hunb, not_tendsto_cesaroMean_of_not_bddAbove hunb⟩

end PowerBoundedErgodic

section KatoIntertwiner

section Banach

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private theorem norm_sq_sub_lt_one {P Q : X →L[𝕜] X} (hPQ : ‖P - Q‖ < 1) :
    ‖(P - Q) ^ 2‖ < 1 := by
  rw [sq]
  refine (norm_mul_le (P - Q) (P - Q)).trans_lt ?_
  nlinarith [norm_nonneg (P - Q)]

/-- **Summability of the even-power Neumann series.** When `‖P - Q‖ < 1` in a Banach space `X`,
the geometric series `∑' m : ℕ, (P - Q) ^ (2 * m)` is summable in `X →L[𝕜] X`. -/
theorem summable_pow_two_mul_of_norm_sub_lt_one {P Q : X →L[𝕜] X} (hPQ : ‖P - Q‖ < 1) :
    Summable (fun m : ℕ ↦ (P - Q) ^ (2 * m)) := by
  have hsq : ‖(P - Q) ^ 2‖ < 1 := norm_sq_sub_lt_one hPQ
  simpa only [← pow_mul] using summable_geometric_of_norm_lt_one hsq

/-- When `‖P - Q‖ < 1` in a Banach space `X`, `1 - (P - Q) ^ 2` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_one_sub_sq_of_norm_sub_lt_one {P Q : X →L[𝕜] X} (hPQ : ‖P - Q‖ < 1) :
    IsUnit (1 - (P - Q) ^ 2) :=
  isUnit_one_sub_of_norm_lt_one (norm_sq_sub_lt_one hPQ)

/-- Explicit Neumann-series formula for the inverse `(1 - (P - Q) ^ 2)⁻¹ʳ` when `‖P - Q‖ < 1`
in a Banach space `X`. -/
theorem ringInverse_one_sub_sq_of_norm_sub_lt_one {P Q : X →L[𝕜] X} (hPQ : ‖P - Q‖ < 1) :
    (1 - (P - Q) ^ 2)⁻¹ʳ = ∑' m : ℕ, (P - Q) ^ (2 * m) := by
  have hsq : ‖(P - Q) ^ 2‖ < 1 := norm_sq_sub_lt_one hPQ
  simpa only [← pow_mul] using (geom_series_eq_inverse ((P - Q) ^ 2) hsq).symm

/-- **Invertibility of Kato's intertwiner.** For idempotents `P, Q : X →L[𝕜] X` on a Banach
space `X` satisfying `‖P - Q‖ < 1`, `TauCeti.intertwiner P Q` is a unit in `X →L[𝕜] X`. -/
theorem isUnit_katoIntertwiner_of_norm_sub_lt_one {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    IsUnit (TauCeti.intertwiner P Q) := by
  have hu := isUnit_one_sub_sq_of_norm_sub_lt_one hPQ
  have hprodL : TauCeti.intertwiner Q P * TauCeti.intertwiner P Q = 1 - (P - Q) ^ 2 :=
    hp.intertwiner_swap_mul_intertwiner hq
  have hprodR : TauCeti.intertwiner P Q * TauCeti.intertwiner Q P = 1 - (P - Q) ^ 2 := by
    have hsq : (Q - P) ^ 2 = (P - Q) ^ 2 := by
      rw [← neg_sub P Q, sq, sq, neg_mul, mul_neg, neg_neg]
    simpa only [hsq] using hq.intertwiner_swap_mul_intertwiner hp
  let bL := (1 - (P - Q) ^ 2)⁻¹ʳ * TauCeti.intertwiner Q P
  let bR := TauCeti.intertwiner Q P * (1 - (P - Q) ^ 2)⁻¹ʳ
  have hL : bL * TauCeti.intertwiner P Q = 1 := by
    dsimp [bL]
    rw [mul_assoc, hprodL, Ring.inverse_mul_cancel _ hu]
  have hR : TauCeti.intertwiner P Q * bR = 1 := by
    dsimp [bR]
    rw [← mul_assoc, hprodR, Ring.mul_inverse_cancel _ hu]
  have hb : bL = bR := by
    calc bL = bL * (TauCeti.intertwiner P Q * bR) := by rw [hR, mul_one]
      _ = (bL * TauCeti.intertwiner P Q) * bR := (mul_assoc _ _ _).symm
      _ = bR := by rw [hL, one_mul]
  exact ⟨⟨TauCeti.intertwiner P Q, bR, hR, hb ▸ hL⟩, rfl⟩

/-- Explicit right-factorized Neumann-series formula for `(TauCeti.intertwiner P Q)⁻¹ʳ`. -/
theorem ringInverse_katoIntertwiner_eq_mul {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    (TauCeti.intertwiner P Q)⁻¹ʳ =
      TauCeti.intertwiner Q P * ∑' m : ℕ, (P - Q) ^ (2 * m) := by
  have hU := isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ
  have hmul_W : (1 - (P - Q) ^ 2) * ∑' m : ℕ, (P - Q) ^ (2 * m) = 1 := by
    rw [← ringInverse_one_sub_sq_of_norm_sub_lt_one hPQ]
    exact Ring.mul_inverse_cancel _ (isUnit_one_sub_sq_of_norm_sub_lt_one hPQ)
  have hprodR : TauCeti.intertwiner P Q * TauCeti.intertwiner Q P = 1 - (P - Q) ^ 2 := by
    have hsq : (Q - P) ^ 2 = (P - Q) ^ 2 := by
      rw [← neg_sub P Q, sq, sq, neg_mul, mul_neg, neg_neg]
    simpa only [hsq] using hq.intertwiner_swap_mul_intertwiner hp
  calc (TauCeti.intertwiner P Q)⁻¹ʳ
      = (TauCeti.intertwiner P Q)⁻¹ʳ * 1 := (mul_one _).symm
    _ = (TauCeti.intertwiner P Q)⁻¹ʳ *
          ((1 - (P - Q) ^ 2) * ∑' m : ℕ, (P - Q) ^ (2 * m)) := by
        rw [hmul_W]
    _ = ((TauCeti.intertwiner P Q)⁻¹ʳ * TauCeti.intertwiner P Q) *
          (TauCeti.intertwiner Q P * ∑' m : ℕ, (P - Q) ^ (2 * m)) := by
        rw [← hprodR]
        simp only [mul_assoc]
    _ = TauCeti.intertwiner Q P * ∑' m : ℕ, (P - Q) ^ (2 * m) := by
        rw [Ring.inverse_mul_cancel _ hU, one_mul]

/-- Explicit left-factorized Neumann-series formula for `(TauCeti.intertwiner P Q)⁻¹ʳ`. -/
theorem mul_ringInverse_katoIntertwiner_eq {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    (TauCeti.intertwiner P Q)⁻¹ʳ =
      (∑' m : ℕ, (P - Q) ^ (2 * m)) * TauCeti.intertwiner Q P := by
  have hU := isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ
  have hW_mul : (∑' m : ℕ, (P - Q) ^ (2 * m)) * (1 - (P - Q) ^ 2) = 1 := by
    rw [← ringInverse_one_sub_sq_of_norm_sub_lt_one hPQ]
    exact Ring.inverse_mul_cancel _ (isUnit_one_sub_sq_of_norm_sub_lt_one hPQ)
  have hprod : TauCeti.intertwiner Q P * TauCeti.intertwiner P Q = 1 - (P - Q) ^ 2 :=
    hp.intertwiner_swap_mul_intertwiner hq
  calc (TauCeti.intertwiner P Q)⁻¹ʳ
      = 1 * (TauCeti.intertwiner P Q)⁻¹ʳ := (one_mul _).symm
    _ = ((∑' m : ℕ, (P - Q) ^ (2 * m)) * (1 - (P - Q) ^ 2)) *
          (TauCeti.intertwiner P Q)⁻¹ʳ := by
        rw [hW_mul]
    _ = ((∑' m : ℕ, (P - Q) ^ (2 * m)) * TauCeti.intertwiner Q P) *
          (TauCeti.intertwiner P Q * (TauCeti.intertwiner P Q)⁻¹ʳ) := by
        rw [← hprod]
        simp only [mul_assoc]
    _ = (∑' m : ℕ, (P - Q) ^ (2 * m)) * TauCeti.intertwiner Q P := by
        rw [Ring.mul_inverse_cancel _ hU, mul_one]

/-- **Conjugation identity.** When `P, Q : X →L[𝕜] X` are idempotents on a Banach space `X` with
`‖P - Q‖ < 1`, Kato's intertwiner conjugates `P` to `Q`:
`TauCeti.intertwiner P Q * P * (TauCeti.intertwiner P Q)⁻¹ʳ = Q`. -/
theorem katoIntertwiner_conj_of_norm_sub_lt_one {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    TauCeti.intertwiner P Q * P * (TauCeti.intertwiner P Q)⁻¹ʳ = Q := by
  rw [hp.intertwiner_mul hq, mul_assoc,
    Ring.mul_inverse_cancel _ (isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ), mul_one]

/-- **Topological linear isomorphism of ranges of nearby idempotents.** For idempotents
`P, Q : X →L[𝕜] X` on a Banach space `X` with `‖P - Q‖ < 1`, `TauCeti.intertwiner P Q` restricts
to a continuous linear equivalence `P.range ≃L[𝕜] Q.range` via `TauCeti`'s
`ContinuousLinearMap.IsIdempotentElem.rangeEquiv`. -/
noncomputable def katoIntertwinerRangeEquiv {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    P.range ≃L[𝕜] Q.range :=
  _root_.ContinuousLinearMap.IsIdempotentElem.rangeEquiv hp hq
    (isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ)

/-- `katoIntertwinerRangeEquiv` applies `TauCeti.intertwiner P Q`. -/
@[simp]
theorem coe_katoIntertwinerRangeEquiv_apply {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) (w : P.range) :
    (katoIntertwinerRangeEquiv hp hq hPQ w : X) = TauCeti.intertwiner P Q w :=
  _root_.ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_apply hp hq
    (isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ) w

/-- The inverse of `katoIntertwinerRangeEquiv` applies `(TauCeti.intertwiner P Q)⁻¹ʳ`. -/
@[simp]
theorem coe_katoIntertwinerRangeEquiv_symm_apply {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) (w : Q.range) :
    ((katoIntertwinerRangeEquiv hp hq hPQ).symm w : X) = (TauCeti.intertwiner P Q)⁻¹ʳ w :=
  _root_.ContinuousLinearMap.IsIdempotentElem.coe_rangeEquiv_symm_apply hp hq
    (isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ) w

/-- **Topological linear isomorphism of kernels of nearby idempotents.** For idempotents
`P, Q : X →L[𝕜] X` on a Banach space `X` with `‖P - Q‖ < 1`, `TauCeti.intertwiner P Q` restricts
to a continuous linear equivalence `P.ker ≃L[𝕜] Q.ker`. -/
noncomputable def katoIntertwinerKerEquiv {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    P.ker ≃L[𝕜] Q.ker :=
  let hU := isUnit_katoIntertwiner_of_norm_sub_lt_one hp hq hPQ
  let hinv_inter : (TauCeti.intertwiner P Q)⁻¹ʳ * Q = P * (TauCeti.intertwiner P Q)⁻¹ʳ := by
    calc (TauCeti.intertwiner P Q)⁻¹ʳ * Q
        = ((TauCeti.intertwiner P Q)⁻¹ʳ * Q) *
            (TauCeti.intertwiner P Q * (TauCeti.intertwiner P Q)⁻¹ʳ) := by
          rw [Ring.mul_inverse_cancel _ hU, mul_one]
      _ = (TauCeti.intertwiner P Q)⁻¹ʳ *
            ((Q * TauCeti.intertwiner P Q) * (TauCeti.intertwiner P Q)⁻¹ʳ) := by
          rw [mul_assoc, ← mul_assoc Q]
      _ = (TauCeti.intertwiner P Q)⁻¹ʳ *
            ((TauCeti.intertwiner P Q * P) * (TauCeti.intertwiner P Q)⁻¹ʳ) := by
          rw [hp.intertwiner_mul hq]
      _ = ((TauCeti.intertwiner P Q)⁻¹ʳ * TauCeti.intertwiner P Q) *
            (P * (TauCeti.intertwiner P Q)⁻¹ʳ) := by
          simp only [mul_assoc]
      _ = P * (TauCeti.intertwiner P Q)⁻¹ʳ := by
          rw [Ring.inverse_mul_cancel _ hU, one_mul]
  ContinuousLinearEquiv.ofContinuousLinearMap
    ((TauCeti.intertwiner P Q ∘L P.ker.subtypeL).codRestrict Q.ker fun w ↦ by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
        _root_.ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
      have hw : P (w : X) = 0 := w.property
      have hinter := congrArg (fun f : X →L[𝕜] X ↦ f (w : X)) (hp.intertwiner_mul hq).symm
      change Q (TauCeti.intertwiner P Q (w : X)) = TauCeti.intertwiner P Q (P (w : X)) at hinter
      rw [hw, map_zero] at hinter
      exact hinter)
    (((TauCeti.intertwiner P Q)⁻¹ʳ ∘L Q.ker.subtypeL).codRestrict P.ker fun w ↦ by
      rw [LinearMap.mem_ker, _root_.ContinuousLinearMap.coe_coe,
        _root_.ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply]
      have hw : Q (w : X) = 0 := w.property
      have hinter := congrArg (fun f : X →L[𝕜] X ↦ f (w : X)) hinv_inter
      change (TauCeti.intertwiner P Q)⁻¹ʳ (Q (w : X)) =
        P ((TauCeti.intertwiner P Q)⁻¹ʳ (w : X)) at hinter
      rw [hw, map_zero] at hinter
      exact hinter.symm)
    (_root_.ContinuousLinearMap.ext fun w ↦ Subtype.ext (congrArg (fun f : X →L[𝕜] X ↦ f (w : X))
      (Ring.mul_inverse_cancel _ hU)))
    (_root_.ContinuousLinearMap.ext fun w ↦ Subtype.ext (congrArg (fun f : X →L[𝕜] X ↦ f (w : X))
      (Ring.inverse_mul_cancel _ hU)))

/-- `katoIntertwinerKerEquiv` applies `TauCeti.intertwiner P Q`. -/
@[simp]
theorem coe_katoIntertwinerKerEquiv_apply {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) (w : P.ker) :
    (katoIntertwinerKerEquiv hp hq hPQ w : X) = TauCeti.intertwiner P Q w :=
  (rfl)

/-- The inverse of `katoIntertwinerKerEquiv` applies `(TauCeti.intertwiner P Q)⁻¹ʳ`. -/
@[simp]
theorem coe_katoIntertwinerKerEquiv_symm_apply {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) (w : Q.ker) :
    ((katoIntertwinerKerEquiv hp hq hPQ).symm w : X) = (TauCeti.intertwiner P Q)⁻¹ʳ w :=
  (rfl)

/-- **Rank invariance for nearby idempotents (finrank).** If `P, Q : X →L[𝕜] X` are idempotents on
a Banach space `X` with `‖P - Q‖ < 1`, then `Module.finrank 𝕜 (LinearMap.range P.toLinearMap) =
Module.finrank 𝕜 (LinearMap.range Q.toLinearMap)`. -/
theorem finrank_range_eq_of_norm_sub_lt_one {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    Module.finrank 𝕜 (LinearMap.range P.toLinearMap) =
      Module.finrank 𝕜 (LinearMap.range Q.toLinearMap) :=
  (katoIntertwinerRangeEquiv hp hq hPQ).toLinearEquiv.finrank_eq

/-- **Rank invariance for nearby idempotents (cardinal rank).** If `P, Q : X →L[𝕜] X` are
idempotents on a Banach space `X` with `‖P - Q‖ < 1`, then
`Module.rank 𝕜 (LinearMap.range P.toLinearMap) = Module.rank 𝕜 (LinearMap.range Q.toLinearMap)`. -/
theorem rank_range_eq_of_norm_sub_lt_one {P Q : X →L[𝕜] X}
    (hp : IsIdempotentElem P) (hq : IsIdempotentElem Q) (hPQ : ‖P - Q‖ < 1) :
    Module.rank 𝕜 (LinearMap.range P.toLinearMap) =
      Module.rank 𝕜 (LinearMap.range Q.toLinearMap) :=
  (katoIntertwinerRangeEquiv hp hq hPQ).toLinearEquiv.rank_eq

end Banach

section KatoWitness

/-- **Concrete Kato intertwiner witness on `Fin 2 → ℝ`.** For the coordinate projection
`P (x₀, x₁) = (x₀, 0)` and tilted rank-`1` projection
`Q (x₀, x₁) = ((4/5) x₀ + (2/5) x₁, (2/5) x₀ + (1/5) x₁)`, we have `P ≠ Q`, `(P - Q) ^ 2 ≠ 0`,
`‖P - Q‖ < 1`, `IsUnit (TauCeti.intertwiner P Q)`, `P.range ≃L[ℝ] Q.range`, and equal range
dimension `1`. -/
theorem katoIntertwiner_witness_fin_two :
    let P_lin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x ↦ ![x 0, 0]
        map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> simp
        map_smul' := fun r x ↦ funext fun i ↦ by fin_cases i <;> simp }
    let Q_lin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x ↦ ![4 / 5 * x 0 + 2 / 5 * x 1, 2 / 5 * x 0 + 1 / 5 * x 1]
        map_add' := fun x y ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring }
    let P : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := P_lin.toContinuousLinearMap
    let Q : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := Q_lin.toContinuousLinearMap
    IsIdempotentElem P ∧ IsIdempotentElem Q ∧ P ≠ Q ∧ (P - Q) ^ 2 ≠ 0 ∧
      ‖P - Q‖ < 1 ∧ IsUnit (TauCeti.intertwiner P Q) ∧
      Module.finrank ℝ (LinearMap.range P.toLinearMap) = 1 ∧
      Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1 ∧
      Nonempty (P.range ≃L[ℝ] Q.range) := by
  intro P_lin Q_lin P Q
  have hP_idem : IsIdempotentElem P := by
    ext x i
    change P (P x) i = P x i
    fin_cases i <;> simp [P, P_lin]
  have hQ_idem : IsIdempotentElem Q := by
    ext x i
    change Q (Q x) i = Q x i
    fin_cases i <;> simp [Q, Q_lin] <;> ring
  have hPQ_ne : P ≠ Q := by
    intro h
    have h0 := congrFun (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) h) 1
    simp [P, Q, P_lin, Q_lin] at h0
    norm_num at h0
  have hsq_ne : (P - Q) ^ 2 ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg (fun f : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ f ![1, 0]) h) 0
    simp [sq, P, Q, P_lin, Q_lin] at h0
    norm_num at h0
  have hPQ_lt : ‖P - Q‖ < 1 := by
    have hle : ‖P - Q‖ ≤ 3 / 5 := by
      refine _root_.ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i
      · change |x 0 - (4 / 5 * x 0 + 2 / 5 * x 1)| ≤ 3 / 5 * ‖x‖
        have hrew : x 0 - (4 / 5 * x 0 + 2 / 5 * x 1) =
            (1 / 5 : ℝ) * x 0 + (-(2 / 5) : ℝ) * x 1 := by ring
        rw [hrew]
        exact (abs_add_mul_le_fin_two (1 / 5) (-(2 / 5)) x).trans_eq (by norm_num)
      · change |0 - (2 / 5 * x 0 + 1 / 5 * x 1)| ≤ 3 / 5 * ‖x‖
        have hrew : (0 : ℝ) - (2 / 5 * x 0 + 1 / 5 * x 1) =
            (-(2 / 5) : ℝ) * x 0 + (-(1 / 5) : ℝ) * x 1 := by ring
        rw [hrew]
        exact (abs_add_mul_le_fin_two (-(2 / 5)) (-(1 / 5)) x).trans_eq (by norm_num)
    linarith
  have hP_range :
      LinearMap.range P.toLinearMap = Submodule.span ℝ ({![1, 0]} : Set (Fin 2 → ℝ)) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [Submodule.mem_span_singleton]
      refine ⟨x 0, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [P, P_lin]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      refine ⟨![1, 0], funext fun i ↦ ?_⟩
      fin_cases i <;> simp [P, P_lin]
  have hP_dim : Module.finrank ℝ (LinearMap.range P.toLinearMap) = 1 := by
    rw [hP_range, finrank_span_singleton]
    intro h0
    have := congrFun h0 0
    norm_num at this
  have hQ_dim : Module.finrank ℝ (LinearMap.range Q.toLinearMap) = 1 :=
    (finrank_range_eq_of_norm_sub_lt_one hP_idem hQ_idem hPQ_lt).symm.trans hP_dim
  exact ⟨hP_idem, hQ_idem, hPQ_ne, hsq_ne, hPQ_lt,
    isUnit_katoIntertwiner_of_norm_sub_lt_one hP_idem hQ_idem hPQ_lt,
    hP_dim, hQ_dim, ⟨katoIntertwinerRangeEquiv hP_idem hQ_idem hPQ_lt⟩⟩

end KatoWitness

end KatoIntertwiner

end ContinuousLinearMap

end PaperLib
