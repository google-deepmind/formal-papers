module

public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Analysis.Spectral.HilbertScale
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Operator.Compact.Orthonormal

/-!
# Spectral Scales of Compact Positive Injective Self-Adjoint Operators

Given a compact, positive, injective, self-adjoint bounded operator `T : V →L[ℝ] V` on a real
Hilbert space `V`, this module establishes the canonical eigenbasis expansion, identifies the
positive square root `T.posSqrt` on eigenbases, develops the basis-independent fractional
spectral scale `V_T^s` (`ContinuousLinearMap.MemSpectralScale`,
`ContinuousLinearMap.spectralScaleNorm`), equates it with `HilbertBasis.MemHilbertScale` on any
positive eigenbasis, characterizes `V_T^1` and `V_T^2` as `Set.range T.posSqrt` and `Set.range T`,
and derives spectral cutoff approximation and step contraction bounds.

## Main declarations

* `ContinuousLinearMap.exists_hilbertBasis_pos_of_isCompact_isPositive_injective`: existence of
  an eigenbasis `(b, eigval)` with `0 < eigval i ≤ ‖T‖` and finite superlevel sets.
* `ContinuousLinearMap.posSqrt_apply_eigenvector`, `ContinuousLinearMap.repr_posSqrt`,
  `ContinuousLinearMap.hasSum_inner_self_of_hilbertBasis`,
  `ContinuousLinearMap.inner_apply_self_eq_tsum`, `ContinuousLinearMap.norm_posSqrt_sq_eq_tsum`:
  diagonalization of `T` and `T.posSqrt`.
* `ContinuousLinearMap.MemSpectralScale`, `ContinuousLinearMap.spectralScaleNorm`: canonical
  basis-independent fractional spectral scale `V_T^s` and norm `‖u‖_{V_T^s}`.
* `ContinuousLinearMap.memSpectralScale_iff_memHilbertScale`,
  `ContinuousLinearMap.memSpectralScale_iff_summable_rpow`,
  `ContinuousLinearMap.spectralScaleNorm_eq_hilbertScaleNorm`,
  `ContinuousLinearMap.spectralScaleNorm_sq_eq_tsum_rpow`: identification with `HilbertScale`.
* `ContinuousLinearMap.memSpectralScale_one_iff_mem_range_posSqrt`,
  `ContinuousLinearMap.spectralScaleNorm_one_posSqrt`,
  `ContinuousLinearMap.memSpectralScale_two_iff_mem_range`,
  `ContinuousLinearMap.spectralScaleNorm_two_apply`: range characterizations for `s = 1, 2`.
* `ContinuousLinearMap.exists_posSqrt_cutoff_of_memSpectralScale`: spectral cutoff approximation
  by `h = T.posSqrt v` for `0 ≤ s ≤ 1` and threshold `τ > 0`.
* `ContinuousLinearMap.norm_one_sub_smul_le_of_nonneg`,
  `ContinuousLinearMap.inner_one_sub_smul_nonneg`: step contraction and positivity of `1 - μ • T`.
* `ContinuousLinearMap.compactHarmonicDiagOp`,
  `ContinuousLinearMap.memSpectralScale_compactHarmonicDiagOp_basis`,
  `ContinuousLinearMap.not_memSpectralScale_two_harmonicInvLp`: concrete examples on
  `lp (fun _ : ℕ ↦ ℝ) 2`.

## References

* Michael Griebel, Peter Oswald, *Convergence analysis of online algorithms for vector-valued
  kernel regression*, arXiv:2309.07779 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal RealInnerProductSpace lp

namespace ContinuousLinearMap

section EigenbasisAndPosSqrt

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- **Eigenbasis of a compact, positive, injective, self-adjoint operator.** On a real Hilbert
space `V`, any compact injective operator `T ≥ 0` admits an orthonormal Hilbert basis `b`
consisting of eigenvectors of `T` with strictly positive eigenvalues `0 < eigval i ≤ ‖T‖` whose
superlevel sets `{i | δ ≤ eigval i}` are finite for every `δ > 0`. -/
theorem exists_hilbertBasis_pos_of_isCompact_isPositive_injective {T : V →L[ℝ] V}
    (hcomp : IsCompactOperator T) (hpos : 0 ≤ T) (hinj : Function.Injective T) :
    ∃ (ι : Set V) (b : HilbertBasis ι ℝ V) (eigval : ι → ℝ),
      ⇑b = ((↑) : ι → V) ∧
      (∀ i, 0 < eigval i) ∧
      (∀ i, eigval i ≤ ‖T‖) ∧
      (∀ i, T (b i) = eigval i • b i) ∧
      ∀ δ : ℝ, 0 < δ → {i : ι | δ ≤ eigval i}.Finite := by
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hpos
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp hTpos.isSelfAdjoint
  have hker : LinearMap.ker (T : V →ₗ[ℝ] V) = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨ι, b, nu, hb_coe, hne0, hev⟩ :=
    exists_hilbertBasis_forall_hasEigenvector_ne_zero hcomp hsymm hker
  have hTb : ∀ i : ι, T (b i) = nu i • b i := fun i ↦ by
    have hmem : T ↑i = nu i • ↑i := (hev i).apply_eq_smul
    simpa only [hb_coe] using hmem
  have hpos_nu : ∀ i : ι, 0 < nu i := fun i ↦ by
    have hnn : 0 ≤ nu i := by
      have h1 : 0 ≤ ⟪T (b i), b i⟫ := hTpos.re_inner_nonneg_left (b i)
      rwa [hTb i, inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow,
        mul_one] at h1
    exact lt_of_le_of_ne hnn (hne0 i).symm
  have hle_norm : ∀ i : ι, nu i ≤ ‖T‖ := fun i ↦ by
    have hn : ‖T (b i)‖ = nu i := by
      rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs,
        abs_of_pos (hpos_nu i)]
    calc nu i = ‖T (b i)‖ := hn.symm
      _ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm (b i)
      _ = ‖T‖ := by rw [b.orthonormal.1 i, mul_one]
  refine ⟨ι, b, nu, hb_coe, hpos_nu, hle_norm, hTb, fun δ hδ ↦ ?_⟩
  refine (hcomp.finite_setOf_le_norm_of_orthonormal b.orthonormal hTb hδ).subset fun i hi ↦ ?_
  simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (hpos_nu i)] using hi

private noncomputable def sqrtDiagOp {ι : Type*} (b : HilbertBasis ι ℝ V) {T : V →L[ℝ] V}
    {eigval : ι → ℝ} (heig : ∀ i, 0 ≤ eigval i) (hTb : ∀ i, T (b i) = eigval i • b i) :
    V →L[ℝ] V :=
  have hmem : Memℓp (fun i ↦ Real.sqrt (eigval i)) ∞ := by
    refine memℓp_infty ⟨Real.sqrt ‖T‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    change ‖Real.sqrt (eigval i)‖ ≤ Real.sqrt ‖T‖
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    have hn : ‖T (b i)‖ = eigval i := by
      rw [hTb i, norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs, abs_of_nonneg (heig i)]
    calc eigval i = ‖T (b i)‖ := hn.symm
      _ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm (b i)
      _ = ‖T‖ := by rw [b.orthonormal.1 i, mul_one]
  b.repr.symm.toLinearIsometry.toContinuousLinearMap ∘L
    lp.diagonalCLM (p := 2) ⟨fun i ↦ Real.sqrt (eigval i), hmem⟩ ∘L
    b.repr.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace V] in
private lemma sqrtDiagOp_apply_basis {ι : Type*} (b : HilbertBasis ι ℝ V) {T : V →L[ℝ] V}
    {eigval : ι → ℝ} (heig : ∀ i, 0 ≤ eigval i) (hTb : ∀ i, T (b i) = eigval i • b i) (i : ι) :
    sqrtDiagOp b heig hTb (b i) = Real.sqrt (eigval i) • b i := by
  classical
  simp only [sqrtDiagOp, comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, HilbertBasis.repr_self, lp.diagonalCLM_single,
    lp.coe_mk]
  rw [← smul_eq_mul (Real.sqrt (eigval i)) (1 : ℝ), lp.single_smul, map_smul,
    HilbertBasis.repr_symm_single]

private lemma sqrtDiagOp_eq_posSqrt {ι : Type*} (b : HilbertBasis ι ℝ V) {T : V →L[ℝ] V}
    (hpos : 0 ≤ T) {eigval : ι → ℝ} (heig : ∀ i, 0 ≤ eigval i)
    (hTb : ∀ i, T (b i) = eigval i • b i) :
    sqrtDiagOp b heig hTb = T.posSqrt := by
  set S := sqrtDiagOp b heig hTb
  have hSb : ∀ i, S (b i) = Real.sqrt (eigval i) • b i := sqrtDiagOp_apply_basis b heig hTb
  have hsum_inner : ∀ x y : V,
      HasSum (fun i ↦ Real.sqrt (eigval i) * b.repr x i * b.repr y i) ⟪y, S x⟫ := fun x y ↦ by
    have hx := S.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ Real.sqrt (eigval i)) hSb x
    exact ((innerSL ℝ y).hasSum hx).congr_fun fun i ↦ by
      simp only [innerSL_apply_apply, inner_smul_right, b.repr_apply_apply y i,
        real_inner_comm y (b i)]
      ring
  have hS_pos : 0 ≤ S := by
    rw [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_iff_isSymmetric]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪S x, y⟫ = ⟪x, S y⟫
      rw [real_inner_comm y (S x)]
      refine (hsum_inner x y).unique ?_
      simpa only [mul_assoc, mul_left_comm] using
        (hsum_inner y x).congr_fun fun i ↦ by ring
    · simp only [reApplyInnerSelf_apply, RCLike.re_to_real]
      rw [real_inner_comm, ← (hsum_inner x x).tsum_eq]
      refine tsum_nonneg fun i ↦ ?_
      have hsq : Real.sqrt (eigval i) * b.repr x i * b.repr x i =
          Real.sqrt (eigval i) * (b.repr x i) ^ 2 := by ring
      rw [hsq]
      exact mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
  have hSS : S ∘L S = T := by
    ext x
    have h1 := ((S ∘L S).hasSum (b.hasSum_repr x)).tsum_eq
    have h2 := (T.hasSum (b.hasSum_repr x)).tsum_eq
    rw [← h1, ← h2]
    refine tsum_congr fun i ↦ ?_
    rw [map_smul, map_smul]
    congr 1
    rw [comp_apply, hSb, map_smul, hSb, smul_smul, Real.mul_self_sqrt (heig i), hTb i]
  exact (eq_posSqrt_iff hpos).mpr ⟨hS_pos, hSS⟩

/-- Action of `T.posSqrt` on an eigenvector `b i` with eigenvalue `eigval i ≥ 0`. -/
theorem posSqrt_apply_eigenvector {T : V →L[ℝ] V} (hpos : 0 ≤ T) {ι : Type*}
    (b : HilbertBasis ι ℝ V) {eigval : ι → ℝ} (heig : ∀ i, 0 ≤ eigval i)
    (hTb : ∀ i, T (b i) = eigval i • b i) (i : ι) :
    T.posSqrt (b i) = Real.sqrt (eigval i) • b i := by
  rw [← sqrtDiagOp_eq_posSqrt b hpos heig hTb]
  exact sqrtDiagOp_apply_basis b heig hTb i

/-- Coordinate representation of `T.posSqrt x` in a diagonalizing Hilbert basis `b`. -/
theorem repr_posSqrt {T : V →L[ℝ] V} (hpos : 0 ≤ T) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (heig : ∀ i, 0 ≤ eigval i) (hTb : ∀ i, T (b i) = eigval i • b i)
    (x : V) (i : ι) :
    b.repr (T.posSqrt x) i = Real.sqrt (eigval i) * b.repr x i := by
  rw [b.repr_apply_apply, ← (isSelfAdjoint_posSqrt T).adjoint_eq, adjoint_inner_right,
    posSqrt_apply_eigenvector hpos b heig hTb i, inner_smul_left, RCLike.conj_to_real]
  congr 1
  exact (b.repr_apply_apply x i).symm

omit [CompleteSpace V] in
/-- Spectral series expansion of the quadratic form `⟪T x, x⟫` in an eigenvector Hilbert basis. -/
theorem hasSum_inner_self_of_hilbertBasis (T : V →L[ℝ] V) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (hTb : ∀ i, T (b i) = eigval i • b i) (x : V) :
    HasSum (fun i ↦ eigval i * (b.repr x i) ^ 2) ⟪T x, x⟫ := by
  have hx := T.hasSum_smul_repr_of_apply_eq_smul b eigval hTb x
  have h1 := (innerSL ℝ x).hasSum hx
  simp only [innerSL_apply_apply] at h1
  rw [real_inner_comm (T x) x] at h1
  refine h1.congr_fun fun i ↦ ?_
  simp only [inner_smul_right, b.repr_apply_apply x i, real_inner_comm x (b i)]
  ring

omit [CompleteSpace V] in
/-- Spectral series formula for the quadratic form `⟪T x, x⟫` in an eigenvector Hilbert basis. -/
theorem inner_apply_self_eq_tsum (T : V →L[ℝ] V) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (hTb : ∀ i, T (b i) = eigval i • b i) (x : V) :
    ⟪T x, x⟫ = ∑' i, eigval i * (b.repr x i) ^ 2 :=
  (hasSum_inner_self_of_hilbertBasis T b hTb x).tsum_eq.symm

/-- Spectral series formula for `‖T.posSqrt x‖ ^ 2` for `0 ≤ T` in an eigenvector basis. -/
theorem norm_posSqrt_sq_eq_tsum {T : V →L[ℝ] V} (hpos : 0 ≤ T) {ι : Type*}
    (b : HilbertBasis ι ℝ V) {eigval : ι → ℝ} (hTb : ∀ i, T (b i) = eigval i • b i) (x : V) :
    ‖T.posSqrt x‖ ^ 2 = ∑' i, eigval i * (b.repr x i) ^ 2 := by
  rw [norm_posSqrt_apply_sq hpos x, RCLike.re_to_real, inner_apply_self_eq_tsum T b hTb x]

end EigenbasisAndPosSqrt

section SpectralScaleDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Canonical basis-independent membership predicate for the fractional spectral scale `V_T^s` of
an operator `T : V →L[ℝ] V` at exponent `s : ℝ`: the eigenspace-projection energy series
`∑' μ > 0, μ ^ (-s) * ‖P_{ker(T - μ I)} u‖^2` converges. -/
def MemSpectralScale (T : V →L[ℝ] V) (s : ℝ) (u : V) : Prop :=
  Summable fun μ : {μ : ℝ // 0 < μ} ↦
    (μ.val) ^ (-s) *
      ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
        u‖ ^ 2

theorem memSpectralScale_def (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    T.MemSpectralScale s u ↔
      Summable fun μ : {μ : ℝ // 0 < μ} ↦
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2 :=
  Iff.rfl

/-- Canonical basis-independent fractional spectral scale norm `‖u‖_{V_T^s}` associated with an
operator `T : V →L[ℝ] V` and real exponent `s : ℝ`. -/
noncomputable def spectralScaleNorm (T : V →L[ℝ] V) (s : ℝ) (u : V) : ℝ :=
  Real.sqrt (∑' μ : {μ : ℝ // 0 < μ},
    (μ.val) ^ (-s) *
      ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection u‖ ^ 2)

theorem spectralScaleNorm_def (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    T.spectralScaleNorm s u =
      Real.sqrt (∑' μ : {μ : ℝ // 0 < μ},
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) := by
  rw [spectralScaleNorm]

/-- The spectral scale norm is always nonnegative. -/
theorem spectralScaleNorm_nonneg (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    0 ≤ T.spectralScaleNorm s u :=
  Real.sqrt_nonneg _

/-- Square of the spectral scale norm as the eigenspace projection series. -/
theorem spectralScaleNorm_sq (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    (T.spectralScaleNorm s u) ^ 2 =
      ∑' μ : {μ : ℝ // 0 < μ},
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun μ ↦ mul_nonneg (Real.rpow_nonneg μ.property.le _) (sq_nonneg _))

@[simp]
theorem spectralScaleNorm_zero (T : V →L[ℝ] V) (s : ℝ) :
    T.spectralScaleNorm s 0 = 0 := by
  simp [spectralScaleNorm]

@[simp]
theorem memSpectralScale_zero (T : V →L[ℝ] V) (s : ℝ) :
    T.MemSpectralScale s 0 := by
  simp [MemSpectralScale]

/-- Positive homogeneity of the spectral scale norm. -/
theorem spectralScaleNorm_smul (T : V →L[ℝ] V) (s a : ℝ) (u : V) :
    T.spectralScaleNorm s (a • u) = |a| * T.spectralScaleNorm s u := by
  rw [spectralScaleNorm, spectralScaleNorm]
  have hterm :
      (fun μ : {μ : ℝ // 0 < μ} ↦
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            (a • u)‖ ^ 2) =
      fun μ : {μ : ℝ // 0 < μ} ↦
        a ^ 2 * ((μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) := by
    ext μ
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hterm, tsum_mul_left, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

@[simp]
theorem spectralScaleNorm_neg (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    T.spectralScaleNorm s (-u) = T.spectralScaleNorm s u := by
  simpa using T.spectralScaleNorm_smul s (-1) u

/-- Closure of `MemSpectralScale` under scalar multiplication. -/
theorem memSpectralScale_smul (T : V →L[ℝ] V) (s a : ℝ) {u : V}
    (hu : T.MemSpectralScale s u) : T.MemSpectralScale s (a • u) := by
  have hterm :
      (fun μ : {μ : ℝ // 0 < μ} ↦
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            (a • u)‖ ^ 2) =
      fun μ : {μ : ℝ // 0 < μ} ↦
        a ^ 2 * ((μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) := by
    ext μ
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [MemSpectralScale, hterm]
  exact hu.mul_left (a ^ 2)

/-- Closure of `MemSpectralScale` under negation. -/
theorem memSpectralScale_neg (T : V →L[ℝ] V) (s : ℝ) {u : V}
    (hu : T.MemSpectralScale s u) : T.MemSpectralScale s (-u) := by
  simpa using T.memSpectralScale_smul s (-1) hu

@[simp]
theorem memSpectralScale_neg_iff (T : V →L[ℝ] V) (s : ℝ) (u : V) :
    T.MemSpectralScale s (-u) ↔ T.MemSpectralScale s u :=
  ⟨fun h ↦ by simpa using T.memSpectralScale_neg s h, T.memSpectralScale_neg s⟩

/-- Closure of `MemSpectralScale` under vector addition. -/
theorem memSpectralScale_add (T : V →L[ℝ] V) (s : ℝ) {u v : V}
    (hu : T.MemSpectralScale s u) (hv : T.MemSpectralScale s v) :
    T.MemSpectralScale s (u + v) := by
  refine Summable.of_nonneg_of_le (fun μ ↦ ?_) (fun μ ↦ ?_)
    ((hu.mul_left 2).add (hv.mul_left 2))
  · exact mul_nonneg (Real.rpow_nonneg μ.property.le _) (sq_nonneg _)
  · set P := (Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
    have hnorm : ‖P (u + v)‖ ^ 2 ≤ 2 * ‖P u‖ ^ 2 + 2 * ‖P v‖ ^ 2 := by
      rw [map_add]
      have htri : ‖P u + P v‖ ≤ ‖P u‖ + ‖P v‖ := norm_add_le _ _
      nlinarith [sq_nonneg (‖P u‖ - ‖P v‖), norm_nonneg (P u + P v), norm_nonneg (P u),
        norm_nonneg (P v)]
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg μ.property.le (-s))
    linarith

/-- Closure of `MemSpectralScale` under subtraction. -/
theorem memSpectralScale_sub (T : V →L[ℝ] V) (s : ℝ) {u v : V}
    (hu : T.MemSpectralScale s u) (hv : T.MemSpectralScale s v) :
    T.MemSpectralScale s (u - v) := by
  rw [sub_eq_add_neg]
  exact T.memSpectralScale_add s hu (T.memSpectralScale_neg s hv)

end SpectralScaleDef

section BasisInvariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private lemma inv_rpow_two_mul_half {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (r⁻¹) ^ (2 * (s / 2)) = r ^ (-s) := by
  rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  congr 1
  ring

private lemma eigenspace_projection_norm_sq {T : V →L[ℝ] V}
    (hsymm : (T : V →ₗ[ℝ] V).IsSymmetric) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (hTb : ∀ i, T (b i) = eigval i • b i) (μ : ℝ) (u : V) :
    HasSum (fun i : {i : ι // eigval i = μ} ↦ (b.repr u i.val) ^ 2)
      (‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ).topologicalClosure.starProjection
        u‖ ^ 2) := by
  let E := Module.End.eigenspace (T : V →ₗ[ℝ] V) μ
  have hEclosed : E.topologicalClosure = E :=
    SetLike.coe_injective (by
      rw [Submodule.topologicalClosure_coe, (isClosed_eigenspace T μ).closure_eq])
  let P := E.topologicalClosure.starProjection
  have hPu_mem : P u ∈ E := by
    rw [← hEclosed]
    exact E.topologicalClosure.starProjection_apply_mem u
  have hrepr : ∀ i : ι, b.repr (P u) i = if eigval i = μ then b.repr u i else 0 := by
    intro i
    by_cases hi : eigval i = μ
    · rw [ite_eq_left hi]
      have hbi : b i ∈ E.topologicalClosure := by
        rw [hEclosed, Module.End.mem_eigenspace_iff]
        change T (b i) = μ • b i
        rw [hTb i, hi]
      rw [b.repr_apply_apply, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hbi, b.repr_apply_apply]
    · rw [ite_eq_right hi, b.repr_apply_apply]
      have hTPu : T (P u) = μ • P u := (Module.End.mem_eigenspace_iff.mp hPu_mem)
      have h1 : μ * ⟪b i, P u⟫ = eigval i * ⟪b i, P u⟫ := by
        have hinner : ⟪b i, T (P u)⟫ = ⟪T (b i), P u⟫ := (hsymm (b i) (P u)).symm
        calc μ * ⟪b i, P u⟫ = ⟪b i, μ • P u⟫ := (inner_smul_right _ _ _).symm
          _ = ⟪b i, T (P u)⟫ := by rw [hTPu]
          _ = ⟪T (b i), P u⟫ := hinner
          _ = ⟪eigval i • b i, P u⟫ := by rw [hTb i]
          _ = eigval i * ⟪b i, P u⟫ := by simp [inner_smul_left]
      have hsub : (μ - eigval i) * ⟪b i, P u⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hi))
  let coord : ι → ℝ := fun i ↦ b.repr u i
  let gterm : ι → ℝ := fun i ↦ if eigval i = μ then (coord i) ^ 2 else 0
  have hparseval : HasSum gterm (‖P u‖ ^ 2) := by
    have hp := b.hasSum_norm_inner_sq (P u)
    refine hp.congr_fun fun i ↦ ?_
    rw [← b.repr_apply_apply, hrepr i, Real.norm_eq_abs, sq_abs]
    dsimp only [gterm]
    split_ifs <;> simp [coord]
  have hsub : HasSum (fun i : {i : ι // eigval i = μ} ↦ gterm i.val) (‖P u‖ ^ 2) := by
    refine (hasSum_subtype_iff_of_support_subset (f := gterm)
      (s := {i : ι | eigval i = μ}) ?_).mpr ?_
    · intro i hi
      by_contra hni
      have hni' : eigval i ≠ μ := hni
      simp only [Function.mem_support, ne_eq, gterm, ite_eq_right hni', not_true_eq_false] at hi
    · exact hparseval
  exact hsub.congr_fun fun i ↦ by
    dsimp only [gterm, coord]
    exact (ite_eq_left i.property).symm

/-- **Basis identification for `MemSpectralScale`.** For any positive eigenvector Hilbert basis
`(b, eigval)` of a symmetric operator `T : V →L[ℝ] V`, `T.MemSpectralScale s u` coincides with
`b.MemHilbertScale (fun i ↦ (eigval i)⁻¹) (s / 2) u`. -/
theorem memSpectralScale_iff_memHilbertScale {T : V →L[ℝ] V}
    (hT_symm : (T : V →ₗ[ℝ] V).IsSymmetric) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (heig : ∀ i, 0 < eigval i) (hTb : ∀ i, T (b i) = eigval i • b i)
    (s : ℝ) (u : V) :
    T.MemSpectralScale s u ↔ b.MemHilbertScale (fun i ↦ (eigval i)⁻¹) (s / 2) u := by
  let fib : ι → {μ : ℝ // 0 < μ} := fun i ↦ ⟨eigval i, heig i⟩
  let f : ι → ℝ := fun i ↦ (eigval i) ^ (-s) * (b.repr u i) ^ 2
  let g : (Σ μ : {μ : ℝ // 0 < μ}, {i : ι // fib i = μ}) → ℝ := fun p ↦ f p.2.val
  have hf_eq : b.MemHilbertScale (fun i ↦ (eigval i)⁻¹) (s / 2) u ↔ Summable f := by
    rw [b.memHilbertScale_def]
    exact summable_congr fun i ↦ by rw [inv_rpow_two_mul_half (heig i) s]
  have heq_sigma : Summable f ↔ Summable g :=
    (Equiv.sigmaFiberEquiv fib).summable_iff.symm
  have hfib_hasSum : ∀ μ : {μ : ℝ // 0 < μ},
      HasSum (fun j : {i : ι // fib i = μ} ↦ f j.val)
        ((μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) := by
    intro μ
    let eSub : {i : ι // fib i = μ} ≃ {i : ι // eigval i = μ.val} :=
      { toFun := fun j ↦ ⟨j.val, congrArg Subtype.val j.property⟩
        invFun := fun j ↦ ⟨j.val, Subtype.ext j.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 := (eigenspace_projection_norm_sq hT_symm b hTb μ.val u).mul_left ((μ.val) ^ (-s))
    exact (eSub.hasSum_iff.mpr h1).congr_fun fun j ↦ by
      have hj : eigval j.val = μ.val := congrArg Subtype.val j.property
      simp only [f, eSub, Equiv.coe_fn_mk, Function.comp_apply, hj]
  have hsigma_iff : Summable g ↔ T.MemSpectralScale s u := by
    rw [memSpectralScale_def]
    have hnn : ∀ p : (Σ μ : {μ : ℝ // 0 < μ}, {i : ι // fib i = μ}), 0 ≤ g p := fun p ↦
      mul_nonneg (Real.rpow_nonneg (heig p.2.val).le _) (sq_nonneg _)
    rw [summable_sigma_of_nonneg hnn]
    constructor
    · rintro ⟨h1, h2⟩
      exact h2.congr fun μ ↦ (hfib_hasSum μ).tsum_eq
    · intro h
      refine ⟨fun μ ↦ (hfib_hasSum μ).summable, h.congr fun μ ↦ (hfib_hasSum μ).tsum_eq.symm⟩
  exact (hf_eq.trans heq_sigma |>.trans hsigma_iff).symm

/-- Series summability characterization of `MemSpectralScale` on any positive eigenbasis. -/
theorem memSpectralScale_iff_summable_rpow {T : V →L[ℝ] V}
    (hT_symm : (T : V →ₗ[ℝ] V).IsSymmetric) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (heig : ∀ i, 0 < eigval i) (hTb : ∀ i, T (b i) = eigval i • b i)
    (s : ℝ) (u : V) :
    T.MemSpectralScale s u ↔ Summable fun i ↦ (eigval i) ^ (-s) * (b.repr u i) ^ 2 := by
  rw [memSpectralScale_iff_memHilbertScale hT_symm b heig hTb s u, b.memHilbertScale_def]
  exact summable_congr fun i ↦ by rw [inv_rpow_two_mul_half (heig i) s]

/-- **Basis identification for `spectralScaleNorm`.** On any positive eigenbasis `(b, eigval)`
of a symmetric operator `T`, `T.spectralScaleNorm s u` equals
`b.hilbertScaleNorm (fun i ↦ (eigval i)⁻¹) (s / 2) u`. -/
theorem spectralScaleNorm_eq_hilbertScaleNorm {T : V →L[ℝ] V}
    (hT_symm : (T : V →ₗ[ℝ] V).IsSymmetric) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (heig : ∀ i, 0 < eigval i) (hTb : ∀ i, T (b i) = eigval i • b i)
    (s : ℝ) (u : V) :
    T.spectralScaleNorm s u = b.hilbertScaleNorm (fun i ↦ (eigval i)⁻¹) (s / 2) u := by
  rw [spectralScaleNorm_def, b.hilbertScaleNorm_def]
  congr 1
  let fib : ι → {μ : ℝ // 0 < μ} := fun i ↦ ⟨eigval i, heig i⟩
  let f : ι → ℝ := fun i ↦ (eigval i) ^ (-s) * (b.repr u i) ^ 2
  have htsum_eq : ∑' i : ι, (eigval i)⁻¹ ^ (2 * (s / 2)) * (b.repr u i) ^ 2 = ∑' i : ι, f i :=
    tsum_congr fun i ↦ by rw [inv_rpow_two_mul_half (heig i) s]
  rw [htsum_eq]
  by_cases hu : T.MemSpectralScale s u
  · have hsf : Summable f :=
      (memSpectralScale_iff_summable_rpow hT_symm b heig hTb s u).mp hu
    have hsg : Summable (fun p : (Σ μ : {μ : ℝ // 0 < μ}, {i : ι // fib i = μ}) ↦ f p.2.val) :=
      (Equiv.sigmaFiberEquiv fib).summable_iff.mpr hsf
    have htsum_sig :
        (∑' p : (Σ μ : {μ : ℝ // 0 < μ}, {i : ι // fib i = μ}), f p.2.val) = ∑' i : ι, f i :=
      (Equiv.sigmaFiberEquiv fib).tsum_eq f
    rw [← htsum_sig, hsg.tsum_sigma]
    refine tsum_congr fun μ ↦ ?_
    let eSub : {i : ι // fib i = μ} ≃ {i : ι // eigval i = μ.val} :=
      { toFun := fun j ↦ ⟨j.val, congrArg Subtype.val j.property⟩
        invFun := fun j ↦ ⟨j.val, Subtype.ext j.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have h1 := (eigenspace_projection_norm_sq hT_symm b hTb μ.val u).mul_left ((μ.val) ^ (-s))
    have h2 : HasSum (fun j : {i : ι // fib i = μ} ↦ f j.val)
        ((μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) :=
      (eSub.hasSum_iff.mpr h1).congr_fun fun j ↦ by
        have hj : eigval j.val = μ.val := congrArg Subtype.val j.property
        simp only [f, eSub, Equiv.coe_fn_mk, Function.comp_apply, hj]
    exact h2.tsum_eq.symm
  · have hns_i : ¬ Summable f :=
      mt (memSpectralScale_iff_summable_rpow hT_symm b heig hTb s u).mpr hu
    have hns_μ : ¬ Summable (fun μ : {μ : ℝ // 0 < μ} ↦
        (μ.val) ^ (-s) *
          ‖(Module.End.eigenspace (T : V →ₗ[ℝ] V) μ.val).topologicalClosure.starProjection
            u‖ ^ 2) :=
      mt (memSpectralScale_def T s u).mpr hu
    rw [tsum_eq_zero_of_not_summable hns_μ, tsum_eq_zero_of_not_summable hns_i]

/-- Squared `spectralScaleNorm` expressed as a weighted basis coordinate sum. -/
theorem spectralScaleNorm_sq_eq_tsum_rpow {T : V →L[ℝ] V}
    (hT_symm : (T : V →ₗ[ℝ] V).IsSymmetric) {ι : Type*} (b : HilbertBasis ι ℝ V)
    {eigval : ι → ℝ} (heig : ∀ i, 0 < eigval i) (hTb : ∀ i, T (b i) = eigval i • b i)
    (s : ℝ) (u : V) :
    (T.spectralScaleNorm s u) ^ 2 = ∑' i, (eigval i) ^ (-s) * (b.repr u i) ^ 2 := by
  rw [spectralScaleNorm_eq_hilbertScaleNorm hT_symm b heig hTb s u,
    b.hilbertScaleNorm_sq (fun i ↦ inv_nonneg.mpr (heig i).le) (s / 2) u]
  exact tsum_congr fun i ↦ by rw [inv_rpow_two_mul_half (heig i) s]

end BasisInvariance

section ScaleProperties

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Every vector belongs to the order-zero spectral scale `V_T^0` when `T` is compact, positive,
and injective. -/
theorem memSpectralScale_zero_exp {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (u : V) :
    T.MemSpectralScale 0 u := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [memSpectralScale_iff_memHilbertScale hsymm b heig hTb 0 u, zero_div]
  exact b.memHilbertScale_zero_exp _ u

/-- At exponent `s = 0`, the spectral scale norm equals the ambient Hilbert space norm `‖u‖`. -/
theorem spectralScaleNorm_zero_exp {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (u : V) :
    T.spectralScaleNorm 0 u = ‖u‖ := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [spectralScaleNorm_eq_hilbertScaleNorm hsymm b heig hTb 0 u, zero_div]
  exact b.hilbertScaleNorm_zero_exp _ u

/-- Monotonicity of `MemSpectralScale` in the exponent `p ≤ q` for compact injective `T ≥ 0`. -/
theorem memSpectralScale_mono {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) {Λ p q : ℝ} (hΛ0 : 0 < Λ)
    (hΛ : ‖T‖ ≤ Λ) (hpq : p ≤ q) {u : V} (hu : T.MemSpectralScale q u) :
    T.MemSpectralScale p u := by
  obtain ⟨_, b, eigval, _, heig, hle, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [memSpectralScale_iff_memHilbertScale hsymm b heig hTb] at hu ⊢
  refine hu.mono (c := Λ⁻¹) (inv_pos.mpr hΛ0) (fun i ↦ inv_anti₀ (heig i) ((hle i).trans hΛ))
    (by linarith)

/-- Continuous scale embedding norm bound `‖u‖_{V_T^p} ≤ Λ ^ ((q - p) / 2) * ‖u‖_{V_T^q}` for
`p ≤ q` when `‖T‖ ≤ Λ` (`0 < Λ`). -/
theorem spectralScaleNorm_le_of_le {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) {Λ p q : ℝ} (hΛ0 : 0 < Λ)
    (hΛ : ‖T‖ ≤ Λ) (hpq : p ≤ q) {u : V} (hu : T.MemSpectralScale q u) :
    T.spectralScaleNorm p u ≤ Λ ^ ((q - p) / 2) * T.spectralScaleNorm q u := by
  obtain ⟨_, b, eigval, _, heig, hle, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [memSpectralScale_iff_memHilbertScale hsymm b heig hTb] at hu
  rw [spectralScaleNorm_eq_hilbertScaleNorm hsymm b heig hTb p u,
    spectralScaleNorm_eq_hilbertScaleNorm hsymm b heig hTb q u]
  have h1 := b.hilbertScaleNorm_le_mul_of_le (c := Λ⁻¹) (p := p / 2) (inv_pos.mpr hΛ0)
    (fun i ↦ inv_anti₀ (heig i) ((hle i).trans hΛ)) (by linarith) hu
  have hexp : (Λ⁻¹) ^ (p / 2 - q / 2) = Λ ^ ((q - p) / 2) := by
    rw [Real.inv_rpow hΛ0.le, ← Real.rpow_neg hΛ0.le]
    congr 1
    ring
  rwa [hexp] at h1

/-- Every vector of the form `T.posSqrt v` belongs to `V_T^1` with `‖T.posSqrt v‖_{V_T^1} = ‖v‖`. -/
theorem memSpectralScale_one_posSqrt {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (v : V) :
    T.MemSpectralScale 1 (T.posSqrt v) := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [memSpectralScale_iff_summable_rpow hsymm b heig hTb 1]
  refine (b.summable_norm_inner_sq v).congr fun i ↦ ?_
  rw [repr_posSqrt hpos b (fun j ↦ (heig j).le) hTb v i, ← b.repr_apply_apply,
    Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (heig i).le, ← mul_assoc,
    Real.rpow_neg (heig i).le, Real.rpow_one, inv_mul_cancel₀ (heig i).ne', one_mul]

/-- Exact norm identity `‖T.posSqrt v‖_{V_T^1} = ‖v‖`. -/
theorem spectralScaleNorm_one_posSqrt {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (v : V) :
    T.spectralScaleNorm 1 (T.posSqrt v) = ‖v‖ := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  have hsq : (T.spectralScaleNorm 1 (T.posSqrt v)) ^ 2 = ‖v‖ ^ 2 := by
    rw [spectralScaleNorm_sq_eq_tsum_rpow hsymm b heig hTb 1, ← b.tsum_norm_inner_sq v]
    refine tsum_congr fun i ↦ ?_
    rw [repr_posSqrt hpos b (fun j ↦ (heig j).le) hTb v i, ← b.repr_apply_apply,
      Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (heig i).le, ← mul_assoc,
      Real.rpow_neg (heig i).le, Real.rpow_one, inv_mul_cancel₀ (heig i).ne', one_mul]
  nlinarith [T.spectralScaleNorm_nonneg 1 (T.posSqrt v), norm_nonneg v]

/-- Characterization `V_T^1 = Set.range T.posSqrt` for compact injective `T ≥ 0`. -/
theorem memSpectralScale_one_iff_mem_range_posSqrt {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (h : V) :
    T.MemSpectralScale 1 h ↔ h ∈ Set.range T.posSqrt := by
  constructor
  · intro hh
    obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
      exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
    have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
      isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
    have hs := (memSpectralScale_iff_summable_rpow hsymm b heig hTb 1 h).mp hh
    have hmem : Memℓp (fun i ↦ (Real.sqrt (eigval i))⁻¹ * b.repr h i) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine hs.congr fun i ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
        inv_pow, Real.sq_sqrt (heig i).le, Real.rpow_neg (heig i).le, Real.rpow_one]
    let v : V := b.repr.symm ⟨fun i ↦ (Real.sqrt (eigval i))⁻¹ * b.repr h i, hmem⟩
    refine ⟨v, b.repr.injective ?_⟩
    ext i
    rw [repr_posSqrt hpos b (fun j ↦ (heig j).le) hTb v i]
    have hv : b.repr v i = (Real.sqrt (eigval i))⁻¹ * b.repr h i :=
      congrArg (fun f : lp (fun _ ↦ ℝ) 2 ↦ f i) (b.repr.apply_symm_apply _)
    rw [hv, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig i)).ne', one_mul]
  · rintro ⟨v, rfl⟩
    exact memSpectralScale_one_posSqrt hcomp hpos hinj v

/-- Every vector of the form `T v` belongs to `V_T^2` with `‖T v‖_{V_T^2} = ‖v‖`. -/
theorem memSpectralScale_two_apply {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (v : V) :
    T.MemSpectralScale 2 (T v) := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [memSpectralScale_iff_summable_rpow hsymm b heig hTb 2]
  refine (b.summable_norm_inner_sq v).congr fun i ↦ ?_
  have hrep : b.repr (T v) i = eigval i * b.repr v i := by
    have hinner : ⟪b i, T v⟫ = ⟪T (b i), v⟫ := (hsymm (b i) v).symm
    rw [b.repr_apply_apply, hinner, hTb i, inner_smul_left, RCLike.conj_to_real,
      ← b.repr_apply_apply]
  rw [hrep, ← b.repr_apply_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_assoc,
    Real.rpow_neg (heig i).le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 (heig i).ne'),
    one_mul]

/-- Exact norm identity `‖T v‖_{V_T^2} = ‖v‖`. -/
theorem spectralScaleNorm_two_apply {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (v : V) :
    T.spectralScaleNorm 2 (T v) = ‖v‖ := by
  obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  have hsq : (T.spectralScaleNorm 2 (T v)) ^ 2 = ‖v‖ ^ 2 := by
    rw [spectralScaleNorm_sq_eq_tsum_rpow hsymm b heig hTb 2, ← b.tsum_norm_inner_sq v]
    refine tsum_congr fun i ↦ ?_
    have hrep : b.repr (T v) i = eigval i * b.repr v i := by
      have hinner : ⟪b i, T v⟫ = ⟪T (b i), v⟫ := (hsymm (b i) v).symm
      rw [b.repr_apply_apply, hinner, hTb i, inner_smul_left, RCLike.conj_to_real,
        ← b.repr_apply_apply]
    rw [hrep, ← b.repr_apply_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← mul_assoc,
      Real.rpow_neg (heig i).le, Real.rpow_two, inv_mul_cancel₀ (pow_ne_zero 2 (heig i).ne'),
      one_mul]
  nlinarith [T.spectralScaleNorm_nonneg 2 (T v), norm_nonneg v]

/-- Characterization `V_T^2 = Set.range T` for compact injective `T ≥ 0`. -/
theorem memSpectralScale_two_iff_mem_range {T : V →L[ℝ] V} (hcomp : IsCompactOperator T)
    (hpos : 0 ≤ T) (hinj : Function.Injective T) (g : V) :
    T.MemSpectralScale 2 g ↔ g ∈ Set.range T := by
  constructor
  · intro hg
    obtain ⟨_, b, eigval, _, heig, _, hTb, _⟩ :=
      exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
    have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
      isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
    have hs := (memSpectralScale_iff_summable_rpow hsymm b heig hTb 2 g).mp hg
    have hmem : Memℓp (fun i ↦ (eigval i)⁻¹ * b.repr g i) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine hs.congr fun i ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
        inv_pow, Real.rpow_neg (heig i).le, Real.rpow_two]
    let v : V := b.repr.symm ⟨fun i ↦ (eigval i)⁻¹ * b.repr g i, hmem⟩
    refine ⟨v, b.repr.injective ?_⟩
    ext i
    have hrep : b.repr (T v) i = eigval i * b.repr v i := by
      have hinner : ⟪b i, T v⟫ = ⟪T (b i), v⟫ := (hsymm (b i) v).symm
      rw [b.repr_apply_apply, hinner, hTb i, inner_smul_left, RCLike.conj_to_real,
        ← b.repr_apply_apply]
    have hv : b.repr v i = (eigval i)⁻¹ * b.repr g i :=
      congrArg (fun f : lp (fun _ ↦ ℝ) 2 ↦ f i) (b.repr.apply_symm_apply _)
    rw [hrep, hv, ← mul_assoc, mul_inv_cancel₀ (heig i).ne', one_mul]
  · rintro ⟨v, rfl⟩
    exact memSpectralScale_two_apply hcomp hpos hinj v

/-- Failure of `g ∈ Set.range T` implies divergence of `∑' i, (eigval i) ^ (-2) * (b.repr g i)^2`
along any positive eigenbasis `(b, eigval)`. -/
theorem not_summable_inv_sq_repr_of_not_mem_range {T : V →L[ℝ] V}
    (hcomp : IsCompactOperator T) (hpos : 0 ≤ T) (hinj : Function.Injective T) {ι : Type*}
    (b : HilbertBasis ι ℝ V) {eigval : ι → ℝ} (heig : ∀ i, 0 < eigval i)
    (hTb : ∀ i, T (b i) = eigval i • b i) {g : V} (hg : g ∉ Set.range T) :
    ¬ Summable fun i ↦ (eigval i) ^ (-2 : ℝ) * (b.repr g i) ^ 2 := by
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  rw [← memSpectralScale_iff_summable_rpow hsymm b heig hTb 2 g,
    memSpectralScale_two_iff_mem_range hcomp hpos hinj g]
  exact hg

/-- **Spectral cutoff approximation in `V_T^s`.** For a compact injective operator `T ≥ 0`,
`0 ≤ s ≤ 1`, `u ∈ V_T^s`, and threshold `τ > 0`, the high-frequency truncation `h = T.posSqrt v`
onto eigenvalues `λ ≥ τ` satisfies both `‖v‖^2 ≤ τ ^ (-(1 - s)) * ‖u‖_{V_T^s}^2` and
`‖u - T.posSqrt v‖^2 ≤ τ ^ s * ‖u‖_{V_T^s}^2`. -/
theorem exists_posSqrt_cutoff_of_memSpectralScale {T : V →L[ℝ] V}
    (hcomp : IsCompactOperator T) (hpos : 0 ≤ T) (hinj : Function.Injective T)
    {s τ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hτ : 0 < τ) {u : V} (hu : T.MemSpectralScale s u) :
    ∃ v : V,
      ‖v‖ ^ 2 ≤ τ ^ (-(1 - s)) * (T.spectralScaleNorm s u) ^ 2 ∧
        ‖u - T.posSqrt v‖ ^ 2 ≤ τ ^ s * (T.spectralScaleNorm s u) ^ 2 := by
  classical
  obtain ⟨ι, b, eigval, _, heig, _, hTb, hfin⟩ :=
    exists_hilbertBasis_pos_of_isCompact_isPositive_injective hcomp hpos hinj
  have hsymm : (T : V →ₗ[ℝ] V).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp (nonneg_iff_isPositive.mp hpos).isSelfAdjoint
  have hus : Summable fun i ↦ (eigval i) ^ (-s) * (b.repr u i) ^ 2 :=
    (memSpectralScale_iff_summable_rpow hsymm b heig hTb s u).mp hu
  have hnorm_sq : (T.spectralScaleNorm s u) ^ 2 = ∑' i, (eigval i) ^ (-s) * (b.repr u i) ^ 2 :=
    spectralScaleNorm_sq_eq_tsum_rpow hsymm b heig hTb s u
  let S : Finset ι := (hfin τ hτ).toFinset
  let v : V := ∑ i ∈ S, ((Real.sqrt (eigval i))⁻¹ * b.repr u i) • b i
  have hv_repr : ∀ j : ι,
      b.repr v j = if j ∈ S then (Real.sqrt (eigval j))⁻¹ * b.repr u j else 0 := fun j ↦ by
    rw [b.repr_apply_apply]
    dsimp only [v]
    rw [inner_sum]
    have hterm : ∀ i ∈ S, ⟪b j, ((Real.sqrt (eigval i))⁻¹ * b.repr u i) • b i⟫ =
        if i = j then (Real.sqrt (eigval j))⁻¹ * b.repr u j else 0 := fun i _ ↦ by
      rw [inner_smul_right]
      by_cases hij : i = j
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one,
          ite_eq_left rfl]
      · rw [b.orthonormal.inner_eq_zero (Ne.symm hij), mul_zero, ite_eq_right hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  refine ⟨v, ?_, ?_⟩
  · have hv_norm : ‖v‖ ^ 2 = ∑ i ∈ S, (eigval i)⁻¹ * (b.repr u i) ^ 2 := by
      have hv_sum : HasSum (fun j : ι ↦ (b.repr v j) ^ 2) (‖v‖ ^ 2) := by
        simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
          b.hasSum_norm_inner_sq v
      rw [← hv_sum.tsum_eq]
      have htsum_fin : ∑' j : ι, (b.repr v j) ^ 2 = ∑ i ∈ S, (b.repr v i) ^ 2 :=
        tsum_eq_sum fun j hj ↦ by rw [hv_repr j, ite_eq_right hj, zero_pow two_ne_zero]
      rw [htsum_fin]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hv_repr i, ite_eq_left hi, mul_pow, inv_pow, Real.sq_sqrt (heig i).le]
    rw [hv_norm, hnorm_sq]
    have hsum_le : ∑ i ∈ S, (eigval i)⁻¹ * (b.repr u i) ^ 2 ≤
        ∑ i ∈ S, τ ^ (-(1 - s)) * ((eigval i) ^ (-s) * (b.repr u i) ^ 2) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hge : τ ≤ eigval i := (hfin τ hτ).mem_toFinset.mp hi
      have hpow : (eigval i)⁻¹ ≤ τ ^ (-(1 - s)) * (eigval i) ^ (-s) := by
        have h1s : (eigval i)⁻¹ = (eigval i) ^ (-(1 - s)) * (eigval i) ^ (-s) := by
          rw [← Real.rpow_add (heig i), show -(1 - s) + -s = (-1 : ℝ) by ring,
            Real.rpow_neg_one]
        rw [h1s]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hτ hge (by linarith))
          (Real.rpow_nonneg (heig i).le _)
      calc (eigval i)⁻¹ * (b.repr u i) ^ 2
          ≤ (τ ^ (-(1 - s)) * (eigval i) ^ (-s)) * (b.repr u i) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = τ ^ (-(1 - s)) * ((eigval i) ^ (-s) * (b.repr u i) ^ 2) := by ring
    refine hsum_le.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hτ.le _)
    exact hus.sum_le_tsum S fun i _ ↦
      mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _)
  · let h : V := T.posSqrt v
    have hh_repr : ∀ i, b.repr h i = if i ∈ S then b.repr u i else 0 := fun i ↦ by
      dsimp only [h]
      rw [repr_posSqrt hpos b (fun j ↦ (heig j).le) hTb v i, hv_repr i]
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi, ← mul_assoc,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (heig i)).ne', one_mul, ite_eq_left hi]
      · rw [ite_eq_right hi, mul_zero, ite_eq_right hi]
    have hnorm_diff : ‖u - h‖ ^ 2 = ∑' i, (b.repr (u - h) i) ^ 2 := by
      rw [← b.tsum_norm_inner_sq (u - h)]
      exact tsum_congr fun i ↦ by rw [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_diff, hnorm_sq, ← tsum_mul_left]
    have hsum_diff : Summable fun i ↦ (b.repr (u - h) i) ^ 2 := by
      simpa only [← b.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        b.summable_norm_inner_sq (u - h)
    refine hsum_diff.tsum_le_tsum (fun i ↦ ?_) (hus.mul_left _)
    rw [map_sub, FunLike.coe_sub, Pi.sub_apply, hh_repr i]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi, sub_self, zero_pow two_ne_zero]
      exact mul_nonneg (Real.rpow_nonneg hτ.le _)
        (mul_nonneg (Real.rpow_nonneg (heig i).le _) (sq_nonneg _))
    · rw [ite_eq_right hi, sub_zero]
      have hlt : eigval i ≤ τ := by
        by_contra hnot
        have hmem : i ∈ {i : ι | τ ≤ eigval i} := by
          rw [Set.mem_ofPred_eq]
          exact (lt_of_not_ge hnot).le
        exact hi ((hfin τ hτ).mem_toFinset.mpr hmem)
      have hpow : 1 ≤ τ ^ s * (eigval i) ^ (-s) := by
        have hle1 : (eigval i) ^ s ≤ τ ^ s := Real.rpow_le_rpow (heig i).le hlt hs0
        have hpos_eig : 0 < (eigval i) ^ (-s) := Real.rpow_pos_of_pos (heig i) (-s)
        calc (1 : ℝ) = (eigval i) ^ s * (eigval i) ^ (-s) := by
              rw [← Real.rpow_add (heig i), add_neg_cancel, Real.rpow_zero]
          _ ≤ τ ^ s * (eigval i) ^ (-s) := mul_le_mul_of_nonneg_right hle1 hpos_eig.le
      calc (b.repr u i) ^ 2 = 1 * (b.repr u i) ^ 2 := (one_mul _).symm
        _ ≤ (τ ^ s * (eigval i) ^ (-s)) * (b.repr u i) ^ 2 :=
            mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
        _ = τ ^ s * ((eigval i) ^ (-s) * (b.repr u i) ^ 2) := by ring

end ScaleProperties

section StepContraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Step contraction for `1 - μ • T`: if `0 ≤ T`, `⟪T x, x⟫ ≤ Λ * ‖x‖^2`, `0 ≤ μ`, and
`μ * Λ ≤ 2`, then `‖(1 - μ • T) x‖ ≤ ‖x‖`. -/
theorem norm_one_sub_smul_le_of_nonneg {T : V →L[ℝ] V} (hpos : 0 ≤ T) {Λ μ : ℝ}
    (hΛ : ∀ y : V, ⟪T y, y⟫ ≤ Λ * ‖y‖ ^ 2) (hμ0 : 0 ≤ μ) (hμΛ : μ * Λ ≤ 2) (x : V) :
    ‖(1 - μ • T) x‖ ≤ ‖x‖ := by
  have hTpos : T.IsPositive := nonneg_iff_isPositive.mp hpos
  have hTx : ‖T x‖ ^ 2 ≤ Λ * ⟪T x, x⟫ := by
    simpa only [RCLike.re_to_real] using hTpos.norm_apply_sq_le_mul_re_inner hΛ x
  have hsq : ‖(1 - μ • T) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hexp : ‖(1 - μ • T) x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * μ * ⟪T x, x⟫ + μ ^ 2 * ‖T x‖ ^ 2 := by
      have hsub : (1 - μ • T) x = x - μ • T x := by
        rw [sub_apply, one_apply_eq_self, smul_apply]
      rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (T x) x, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hμ0, mul_pow]
      ring
    have hnn_T : 0 ≤ ⟪T x, x⟫ := hTpos.re_inner_nonneg_left x
    have hmul : μ ^ 2 * ‖T x‖ ^ 2 ≤ μ ^ 2 * (Λ * ⟪T x, x⟫) :=
      mul_le_mul_of_nonneg_left hTx (sq_nonneg μ)
    have hcoeff : 0 ≤ μ * (2 - μ * Λ) * ⟪T x, x⟫ :=
      mul_nonneg (mul_nonneg hμ0 (sub_nonneg.mpr hμΛ)) hnn_T
    linarith
  nlinarith [norm_nonneg ((1 - μ • T) x), norm_nonneg x]

/-- Step positivity for `1 - μ • T`: if `⟪T x, x⟫ ≤ Λ * ‖x‖^2`, `0 ≤ μ`, and `μ * Λ ≤ 1`,
then `0 ≤ ⟪(1 - μ • T) x, x⟫`. -/
theorem inner_one_sub_smul_nonneg {T : V →L[ℝ] V} {Λ μ : ℝ}
    (hΛ : ∀ y : V, ⟪T y, y⟫ ≤ Λ * ‖y‖ ^ 2) (hμ0 : 0 ≤ μ) (hμΛ : μ * Λ ≤ 1) (x : V) :
    0 ≤ ⟪(1 - μ • T) x, x⟫ := by
  have hexp : ⟪(1 - μ • T) x, x⟫ = ‖x‖ ^ 2 - μ * ⟪T x, x⟫ := by
    have hsub : (1 - μ • T) x = x - μ • T x := by
      rw [sub_apply, one_apply_eq_self, smul_apply]
    rw [hsub, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have h1 : μ * ⟪T x, x⟫ ≤ (μ * Λ) * ‖x‖ ^ 2 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΛ x) hμ0
  have h2 : (μ * Λ) * ‖x‖ ^ 2 ≤ 1 * ‖x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hμΛ (sq_nonneg _)
  linarith

end StepContraction

section Examples

/-- The harmonic diagonal operator `x ↦ (n ↦ x n / (n + 1))` on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def compactHarmonicDiagOp :
    lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.diagonalCLM (p := 2)
    ⟨fun n ↦ ((n : ℝ) + 1)⁻¹, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩⟩

@[simp, grind =]
theorem compactHarmonicDiagOp_apply (x : lp (fun _ : ℕ ↦ ℝ) 2) (n : ℕ) :
    compactHarmonicDiagOp x n = ((n : ℝ) + 1)⁻¹ * x n := by
  rw [compactHarmonicDiagOp, lp.diagonalCLM_apply, lp.coe_mk]

private lemma compactHarmonicDiagOp_stdL2Basis (k : ℕ) :
    compactHarmonicDiagOp (HilbertBasis.stdL2Basis k) =
      ((k : ℝ) + 1)⁻¹ • HilbertBasis.stdL2Basis k := by
  ext n
  rw [compactHarmonicDiagOp_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n = k
  · subst hn
    rfl
  · have hz : (HilbertBasis.stdL2Basis k) n = 0 := by
      rw [← HilbertBasis.stdL2Basis_repr_apply, HilbertBasis.repr_self, lp.single_apply,
        Pi.single_eq_of_ne hn]
    simp [hz]

/-- `compactHarmonicDiagOp` is compact on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompactOperator_compactHarmonicDiagOp :
    IsCompactOperator compactHarmonicDiagOp := by
  rw [compactHarmonicDiagOp]
  refine lp.isCompactOperator_diagonalCLM (p := 2) _ ?_
  rw [Nat.cofinite_eq_atTop]
  have hnorm : (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
    funext n
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), one_div]
  change Tendsto (fun n : ℕ ↦ ‖((n : ℝ) + 1)⁻¹‖) atTop (𝓝 0)
  rw [hnorm]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- `compactHarmonicDiagOp` is nonnegative in the Loewner order (`0 ≤ compactHarmonicDiagOp`). -/
theorem isPositive_compactHarmonicDiagOp : 0 ≤ compactHarmonicDiagOp := by
  rw [nonneg_iff_isPositive, isPositive_def', isSelfAdjoint_iff_isSymmetric]
  have hinner_eq : ∀ x y : lp (fun _ : ℕ ↦ ℝ) 2,
      HasSum (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * x n * y n) ⟪compactHarmonicDiagOp x, y⟫ :=
    fun x y ↦ (lp.hasSum_inner (compactHarmonicDiagOp x) y).congr_fun fun n ↦ by
      rw [compactHarmonicDiagOp_apply, RCLike.inner_apply, conj_trivial]
      ring
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪compactHarmonicDiagOp x, y⟫ = ⟪x, compactHarmonicDiagOp y⟫
    refine (hinner_eq x y).unique ?_
    rw [real_inner_comm]
    exact (hinner_eq y x).congr_fun fun n ↦ by ring
  · simp only [reApplyInnerSelf_apply, RCLike.re_to_real]
    rw [← (hinner_eq x x).tsum_eq]
    refine tsum_nonneg fun n ↦ ?_
    have hsq : ((n : ℝ) + 1)⁻¹ * x n * x n = ((n : ℝ) + 1)⁻¹ * (x n) ^ 2 := by ring
    rw [hsq]
    positivity

/-- `compactHarmonicDiagOp` is injective on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem injective_compactHarmonicDiagOp : Function.Injective compactHarmonicDiagOp := by
  intro x y hxy
  ext n
  have hn := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f n) hxy
  simp only [compactHarmonicDiagOp_apply] at hn
  have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  exact mul_left_cancel₀ hpos hn

/-- Every standard basis vector `e_n` belongs to `V_{compactHarmonicDiagOp}^s` for every real
exponent `s : ℝ`. -/
theorem memSpectralScale_compactHarmonicDiagOp_basis (s : ℝ) (n : ℕ) :
    compactHarmonicDiagOp.MemSpectralScale s (lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1) := by
  have hsymm : (compactHarmonicDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp
      (nonneg_iff_isPositive.mp isPositive_compactHarmonicDiagOp).isSelfAdjoint
  rw [memSpectralScale_iff_memHilbertScale hsymm HilbertBasis.stdL2Basis (fun k ↦ by positivity)
    compactHarmonicDiagOp_stdL2Basis s]
  have hstd : lp.single (E := fun _ : ℕ ↦ ℝ) 2 n 1 = HilbertBasis.stdL2Basis n := by
    apply HilbertBasis.stdL2Basis.repr.injective
    rw [HilbertBasis.repr_self]
    ext k
    rw [HilbertBasis.stdL2Basis_repr_apply]
  rw [hstd]
  exact HilbertBasis.stdL2Basis.memHilbertScale_basis _ _ n

/-- `HilbertBasis.harmonicInvLp = (1 / (n + 1))_{n ∈ ℕ}` lies in `lp (fun _ : ℕ ↦ ℝ) 2` yet does
not belong to `V_{compactHarmonicDiagOp}^2` (equivalently, it lies outside
`Set.range compactHarmonicDiagOp`). -/
theorem not_memSpectralScale_two_harmonicInvLp :
    ¬ compactHarmonicDiagOp.MemSpectralScale 2 HilbertBasis.harmonicInvLp := by
  have hsymm : (compactHarmonicDiagOp : lp (fun _ : ℕ ↦ ℝ) 2 →ₗ[ℝ]
      lp (fun _ : ℕ ↦ ℝ) 2).IsSymmetric :=
    isSelfAdjoint_iff_isSymmetric.mp
      (nonneg_iff_isPositive.mp isPositive_compactHarmonicDiagOp).isSelfAdjoint
  rw [memSpectralScale_iff_summable_rpow hsymm HilbertBasis.stdL2Basis (fun k ↦ by positivity)
    compactHarmonicDiagOp_stdL2Basis 2]
  have hterm :
      (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ (-2 : ℝ) *
        (HilbertBasis.stdL2Basis.repr HilbertBasis.harmonicInvLp k) ^ 2) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [HilbertBasis.stdL2Basis_repr_apply, HilbertBasis.harmonicInvLp_apply,
      Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv, Real.rpow_two, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 hpos.ne')]
  rw [hterm]
  intro hsum
  have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero
  norm_num at h1

end Examples

end ContinuousLinearMap
