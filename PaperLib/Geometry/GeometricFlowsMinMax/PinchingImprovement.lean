module

public import PaperLib.Geometry.GeometricFlowsMinMax.TensorMaximum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# 3D Ricci Flow Curvature Evolution and Hamilton's Pinching Improvement (Theorem 10.1)

1. **Universe-polymorphic `(0, 2)`-tensor norm-squared calculus** (`mvfderiv_bilinTensorInner`,
   `laplaceBeltrami_bilinTensorNormSq`) and 3D traceless Ricci identities.
2. **Exact 3D Ricci flow evolution PDEs** for `|Ric|²` and `|Ric - (R/3)g|² = |Ric|² - R²/3`.
3. **3D spectral reaction bounds** (`ricci_reaction_3d_bounds`, Hamilton 1982 Lemma 10.7).
4. **Hamilton 1982, Theorem 10.1 (`IsSmoothRicciFlowOn.ricci_pinching_improvement_on_Ico`)**:
   along a smooth 3D Ricci flow on `[0, T_max)` with `R(0) ≥ R₀ > 0` and `Ric(0) ≥ ε_p R g`,
   there exist `δ ∈ (0, 1/8)` and `C₀ > 0` depending only on `g 0` (independent of `T_max`)
   such that `|Ric(g t) - (R(g t) / 3) g(t)|² ≤ C₀ * R(g t) ^ (2 - δ)` on `[0, T_max) × M`.
-/

public noncomputable section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module
  Set TauCeti Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Universe-Polymorphic `(0, 2)`-Tensor Norm-Squared Calculus & 3D Traceless Ricci -/

section BilinNormAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem bilinTensorInner_symm {x : M}
    (T S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M T S = bilinTensorInner I M S T := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorInner_eq_sum I M b, bilinTensorInner_eq_sum I M b]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

theorem bilinTensorInner_add_left {x : M}
    (T₁ T₂ S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M (T₁ + T₂) S =
      bilinTensorInner I M T₁ S + bilinTensorInner I M T₂ S := by
  simp only [bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I x)),
    add_apply, add_mul, Finset.sum_add_distrib]

theorem bilinTensorInner_sub_left {x : M}
    (T₁ T₂ S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M (T₁ - T₂) S =
      bilinTensorInner I M T₁ S - bilinTensorInner I M T₂ S := by
  simp only [bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I x)),
    sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem bilinTensorInner_smul_left {x : M} (c : ℝ)
    (T S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M (c • T) S = c * bilinTensorInner I M T S := by
  simp only [bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I x)),
    smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem bilinTensorInner_sum_left {ι : Type*} (s : Finset ι) {x : M}
    (T : ι → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M (∑ i ∈ s, T i) S = ∑ i ∈ s, bilinTensorInner I M (T i) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I x))]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, bilinTensorInner_add_left, ih, Finset.sum_insert hi]

theorem bilinTensorInner_sq_le {x : M}
    (T S : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    bilinTensorInner I M T S ^ 2 ≤ bilinTensorNormSq I M T * bilinTensorNormSq I M S := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [bilinTensorNormSq_def, bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b T S,
    bilinTensorInner_eq_sum I M b T T, bilinTensorInner_eq_sum I M b S S,
    ← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
  simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
    (fun p ↦ T (b p.1) (b p.2)) (fun p ↦ S (b p.1) (b p.2))

private def frameOrthonormalBasis {x : M} {u : Fin (finrank ℝ E) → TangentSpace I x}
    (hu : Orthonormal ℝ u) : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
  OrthonormalBasis.mk hu (hu.linearIndependent.span_eq_top_of_card_eq_finrank'
    (by rw [Fintype.card_fin, finrank_tangentSpace])).ge

private theorem frameOrthonormalBasis_apply {x : M} {u : Fin (finrank ℝ E) → TangentSpace I x}
    (hu : Orthonormal ℝ u) (i : Fin (finrank ℝ E)) : frameOrthonormalBasis hu i = u i := by
  simp [frameOrthonormalBasis, OrthonormalBasis.coe_mk]

end BilinNormAlgebra

section BilinNormCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Smoothness of `y ↦ ⟪T y, S y⟫` for smooth `(0, 2)`-tensor fields `T, S`. -/
theorem contMDiffAt_bilinTensorInner
    {T S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hT : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (bilinTensorSection I M T) x)
    (hS : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (bilinTensorSection I M S) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ bilinTensorInner I M (T y) (S y)) x := by
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hev : (fun y ↦ bilinTensorInner I M (T y) (S y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, T y (u i y) (u j y) * S y (u i y) (u j y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [bilinTensorInner_eq_sum I M (frameOrthonormalBasis (hu_ortho y hy))]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [frameOrthonormalBasis_apply]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  refine contMDiffAt_finsetSum fun i _ ↦ contMDiffAt_finsetSum fun j _ ↦ ?_
  have hui := hu_frame.contMDiffAt hU hxU i; have huj := hu_frame.contMDiffAt hU hxU j
  exact (contMDiffAt_totalSpace_iff.mp ((hT.clm_bundle_apply hui).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) huj)).2.mul
    (contMDiffAt_totalSpace_iff.mp ((hS.clm_bundle_apply hui).clm_bundle_apply
      (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) huj)).2

theorem contMDiff_bilinTensorInner
    {T S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : CMDiff ∞ (bilinTensorSection I M T)) (hS : CMDiff ∞ (bilinTensorSection I M S)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ bilinTensorInner I M (T y) (S y)) :=
  fun x ↦ contMDiffAt_bilinTensorInner (hT x) (hS x)

theorem contMDiff_bilinTensorNormSq
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : CMDiff ∞ (bilinTensorSection I M T)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ bilinTensorNormSq I M (T y)) := by
  rw [show (fun y ↦ bilinTensorNormSq I M (T y)) = fun y ↦ bilinTensorInner I M (T y) (T y) from
    funext fun y ↦ bilinTensorNormSq_def I M (T y)]
  exact contMDiff_bilinTensorInner hT hT

/-- **Metric compatibility of `bilinTensorConn` with `bilinTensorInner`**:
`d⟪T, S⟫(v) = ⟪∇_v T, S⟫ + ⟪T, ∇_v S⟫`. -/
theorem mvfderiv_bilinTensorInner
    {T S : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hT : MDiffAt (bilinTensorSection I M T) x) (hS : MDiffAt (bilinTensorSection I M S) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ bilinTensorInner I M (T y) (S y)) x v =
      bilinTensorInner I M (bilinTensorConn I M T x v) (S x) +
        bilinTensorInner I M (T x) (bilinTensorConn I M S x v) := by
  obtain ⟨U, hU, hxU, u, hu_frame, hu_ortho⟩ :=
    TauCeti.exists_isLocalFrameOn_orthonormal (I := I) (F := E) (V := TangentSpace I) (n := ∞) x
  have hu_at (i : Fin (finrank ℝ E)) : MDiffAt (T% (u i)) x :=
    (hu_frame.contMDiffAt hU hxU i).mdifferentiableAt (by simp)
  let bx := frameOrthonormalBasis (hu_ortho x hxU)
  have hbx (i : Fin (finrank ℝ E)) : bx i = u i x := frameOrthonormalBasis_apply _ i
  have hev : (fun y ↦ bilinTensorInner I M (T y) (S y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
        T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    rw [bilinTensorInner_eq_sum I M (frameOrthonormalBasis (hu_ortho y hy)),
      Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp only [frameOrthonormalBasis_apply]
  have hTij (i j : Fin (finrank ℝ E)) : MDiffAt (fun y ↦ T y (u i y) (u j y)) x := by
    have h := hT.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (hu_at i) (hu_at j)
    rw [mdifferentiableAt_totalSpace_iff] at h; exact h.2
  have hSij (i j : Fin (finrank ℝ E)) : MDiffAt (fun y ↦ S y (u i y) (u j y)) x := by
    have h := hS.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ)
      (hu_at i) (hu_at j)
    rw [mdifferentiableAt_totalSpace_iff] at h; exact h.2
  have hsum_d :
      mvfderiv I (fun y ↦ ∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
        T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) x v =
      ∑ i, ∑ j, (mvfderiv I (fun y ↦ T y (u i y) (u j y)) x v * S x (u i x) (u j x) +
        T x (u i x) (u j x) * mvfderiv I (fun y ↦ S y (u i y) (u j y)) x v) := by
    have hH : HasMFDerivAt I 𝓘(ℝ)
        (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          fun y ↦ T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) x
        (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          mvfderiv I (fun y ↦ T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) x) :=
      HasMFDerivAt.sum fun p _ ↦ ((hTij p.1 p.2).mul (hSij p.1 p.2)).hasMFDerivAt
    have hfn : (fun y ↦ ∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) =
        ∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          fun y ↦ T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y) := by ext y; simp
    have hH' : mvfderiv I (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          fun y ↦ T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) x v =
        (∑ p : Fin (finrank ℝ E) × Fin (finrank ℝ E),
          mvfderiv I (fun y ↦ T y (u p.1 y) (u p.2 y) * S y (u p.1 y) (u p.2 y)) x) v :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v) hH.mfderiv
    rw [hfn, hH', _root_.sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
      (mvfderiv_fun_mul (hTij i j) (hSij i j))
    simp only [add_apply, smul_apply, smul_eq_mul] at hm; linarith
  have hskew (i k : Fin (finrank ℝ E)) :
      inner ℝ (bx k) (leviCivitaConnection I M (u i) x v) +
        inner ℝ (bx i) (leviCivitaConnection I M (u k) x v) = 0 := by
    have hconst : (fun y ↦ inner ℝ (u i y) (u k y)) =ᶠ[𝓝 x]
        fun _ ↦ if i = k then (1 : ℝ) else 0 := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact orthonormal_iff_ite.mp (hu_ortho y hy) i k
    have h := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq
      (extend E v) (hu_at i) (hu_at k)
    rw [hconst.mvfderiv_eq, mvfderiv_const] at h
    have h0 : inner ℝ (leviCivitaConnection I M (u i) x v) (u k x) +
        inner ℝ (u i x) (leviCivitaConnection I M (u k) x v) = 0 := by
      simpa [extend_apply_self] using h.symm
    rw [hbx k, hbx i, real_inner_comm _ (u k x)]; exact h0
  have hskew_cancel (A : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ) :
      ∑ i, ∑ k, inner ℝ (bx k) (leviCivitaConnection I M (u i) x v) *
        (A k i + A i k) = 0 := by
    let c : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ :=
      fun i k ↦ inner ℝ (bx k) (leviCivitaConnection I M (u i) x v)
    calc ∑ i, ∑ k, c i k * (A k i + A i k)
        = (∑ i, ∑ k, c i k * A k i) + (∑ i, ∑ k, c i k * A i k) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = (∑ i, ∑ k, c i k * A k i) + (∑ i, ∑ k, c k i * A k i) := by
          congr 1; exact Finset.sum_comm
      _ = ∑ i, ∑ k, (c i k + c k i) * A k i := by
          simp_rw [← Finset.sum_add_distrib, ← add_mul]
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          dsimp [c]; rw [hskew i k, zero_mul]
  have hleft_cancel :
      ∑ i, ∑ j, (T x (leviCivitaConnection I M (u i) x v) (u j x) * S x (u i x) (u j x) +
        T x (u i x) (u j x) * S x (leviCivitaConnection I M (u i) x v) (u j x)) = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hexp (i : Fin (finrank ℝ E)) :
        T x (leviCivitaConnection I M (u i) x v) (u j x) * S x (u i x) (u j x) +
          T x (u i x) (u j x) * S x (leviCivitaConnection I M (u i) x v) (u j x) =
        ∑ k, inner ℝ (bx k) (leviCivitaConnection I M (u i) x v) *
          (T x (u k x) (u j x) * S x (u i x) (u j x) +
            T x (u i x) (u j x) * S x (u k x) (u j x)) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u i) x v)]
      simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, hbx]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]; exact hskew_cancel fun a c ↦ T x (u a x) (u j x) * S x (u c x) (u j x)
  have hright_cancel :
      ∑ i, ∑ j, (T x (u i x) (leviCivitaConnection I M (u j) x v) * S x (u i x) (u j x) +
        T x (u i x) (u j x) * S x (u i x) (leviCivitaConnection I M (u j) x v)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hexp (j : Fin (finrank ℝ E)) :
        T x (u i x) (leviCivitaConnection I M (u j) x v) * S x (u i x) (u j x) +
          T x (u i x) (u j x) * S x (u i x) (leviCivitaConnection I M (u j) x v) =
        ∑ k, inner ℝ (bx k) (leviCivitaConnection I M (u j) x v) *
          (T x (u i x) (u k x) * S x (u i x) (u j x) +
            T x (u i x) (u j x) * S x (u i x) (u k x)) := by
      conv_lhs => rw [← bx.sum_repr' (leviCivitaConnection I M (u j) x v)]
      simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, hbx]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hexp]; exact hskew_cancel fun a c ↦ T x (u i x) (u a x) * S x (u i x) (u c x)
  rw [hev.mvfderiv_eq, hsum_d, bilinTensorInner_eq_sum I M bx, bilinTensorInner_eq_sum I M bx,
    ← Finset.sum_add_distrib]
  have hterm (i j : Fin (finrank ℝ E)) :
      mvfderiv I (fun y ↦ T y (u i y) (u j y)) x v * S x (u i x) (u j x) +
        T x (u i x) (u j x) * mvfderiv I (fun y ↦ S y (u i y) (u j y)) x v =
      (bilinTensorConn I M T x v (bx i) (bx j) * S x (bx i) (bx j) +
        T x (bx i) (bx j) * bilinTensorConn I M S x v (bx i) (bx j)) +
      (T x (leviCivitaConnection I M (u i) x v) (u j x) * S x (u i x) (u j x) +
        T x (u i x) (u j x) * S x (leviCivitaConnection I M (u i) x v) (u j x)) +
      (T x (u i x) (leviCivitaConnection I M (u j) x v) * S x (u i x) (u j x) +
        T x (u i x) (u j x) * S x (u i x) (leviCivitaConnection I M (u j) x v)) := by
    rw [hbx i, hbx j, bilinTensorConn_apply I M hT (hu_at i) (hu_at j) v,
      bilinTensorConn_apply I M hS (hu_at i) (hu_at j) v]; ring
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib] at hleft_cancel hright_cancel ⊢
  linarith

variable [T2Space M]

/-- **Universe-polymorphic Bochner/Weitzenböck norm-squared Laplacian** for smooth `(0, 2)`-tensor
fields `T`: `Δ(|T|²) = 2 ⟪Δ T, T⟫ + 2 ∑_k |∇_{b_k} T|²`. -/
theorem laplaceBeltrami_bilinTensorNormSq {ι : Type*} [Fintype ι]
    {T : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hT : CMDiff ∞ (bilinTensorSection I M T)) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (T y)) x =
      2 * bilinTensorInner I M (bilinTensorLaplacian I M T x) (T x) +
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M T x (b k)) := by
  let f : M → ℝ := fun y ↦ bilinTensorInner I M (T y) (T y)
  have hf : ContMDiff I 𝓘(ℝ) 2 f := (contMDiff_bilinTensorInner hT hT).of_le (m := 2) (by simp)
  rw [show (fun y ↦ bilinTensorNormSq I M (T y)) = f from
      funext fun y ↦ bilinTensorNormSq_def I M (T y),
    laplaceBeltrami_eq_sum_hessian I f x b, bilinTensorLaplacian_eq_sum I M T x b,
    bilinTensorInner_sum_left, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨Y, hY, hYx⟩ := exists_contMDiff_section_eq I E ∞ (b k)
  have hYT : CMDiff ∞ (bilinTensorSection I M (fun y ↦ bilinTensorConn I M T y (Y y))) :=
    (bilinTensorConn I M).contMDiff_apply hY hT
  have hfd : (fun y ↦ mvfderiv I f y (Y y)) =
      (2 : ℝ) • fun y ↦ bilinTensorInner I M (bilinTensorConn I M T y (Y y)) (T y) := by
    funext y; simp only [Pi.smul_apply, smul_eq_mul, f]
    rw [mvfderiv_bilinTensorInner (hT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (Y y), bilinTensorInner_symm (T y)]; ring
  rw [← hYx, hessian_apply_eq_mvfderiv_sub x (hf x) Y Y (hY.mdifferentiableAt (by simp)), hfd,
    mvfderiv_const_smul_field, smul_apply, smul_eq_mul,
    mvfderiv_bilinTensorInner (hYT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (Y x)]
  dsimp only [f]
  rw [mvfderiv_bilinTensorInner (hT.mdifferentiableAt (by simp))
      (hT.mdifferentiableAt (by simp)) (leviCivitaConnection I M Y x (Y x)),
    bilinTensorInner_symm (T x) (bilinTensorConn I M T x _),
    CovariantDerivative.secondCovariantDerivative_apply _ _ hT x hY,
    bilinTensorInner_sub_left, bilinTensorNormSq_def]
  ring

/-! ### 2. 3D Traceless Ricci Identities and Contracted Bianchi Lower Bound -/

/-- `bilinTensorConn` of `ricciTensorCLM` agrees with `derivRicciTensor`. -/
theorem bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor (x : M) (v u w : TangentSpace I x) :
    bilinTensorConn I M (ricciTensorCLM I M) x v u w =
      (leviCivitaConnection I M).derivRicciTensor x u w v := by
  let Y := extend E u
  let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have h1 := bilinTensorConn_apply I M ((contMDiff_ricciTensorCLM I M).mdifferentiableAt (by simp))
    hY hZ v
  have h2 := (leviCivitaConnection I M).derivRicciTensor_apply hY hZ v
  simp only [Y, Z, extend_apply_self, ricciTensorCLM_apply] at h1 h2
  rw [h1, h2]

variable (I M) in
/-- Traceless Ricci `(0, 2)`-tensor in dimension 3: `Ric° = Ric - (Scal / 3) g`. -/
def tracelessRicciCLM (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  let gSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
  ricciTensorCLM I M x - ((leviCivitaConnection I M).scalarCurvature x / 3) • gSL

theorem tracelessRicciCLM_apply (x : M) (u w : TangentSpace I x) :
    tracelessRicciCLM I M x u w =
      (leviCivitaConnection I M).ricciTensor x u w -
        ((leviCivitaConnection I M).scalarCurvature x / 3) * inner ℝ u w := by
  dsimp only [tracelessRicciCLM]
  simp only [sub_apply, smul_apply, smul_eq_mul, ricciTensorCLM_apply]; rfl

theorem contMDiff_tracelessRicciCLM : CMDiff ∞ (bilinTensorSection I M (tracelessRicciCLM I M)) :=
  ((contMDiff_ricciTensorCLM I M).sub_section
    (((leviCivitaConnection I M).contMDiff_scalarCurvature.div_const 3).smul_section
      (contMDiff_innerSL (I := I) (M := M)))).congr fun _ ↦ rfl

theorem bilinTensorNormSq_tracelessRicci (hdim : finrank ℝ E = 3) (x : M) :
    bilinTensorNormSq I M (tracelessRicciCLM I M x) =
      bilinTensorNormSq I M (ricciTensorCLM I M x) -
        (leviCivitaConnection I M).scalarCurvature x ^ 2 / 3 := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let gSL : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := innerSL ℝ
  have hcard : (Fintype.card (Fin (finrank ℝ (TangentSpace I x))) : ℝ) = 3 := by
    rw [Fintype.card_fin, finrank_tangentSpace, hdim]; norm_num
  have hinner_g : bilinTensorInner I M (ricciTensorCLM I M x) gSL =
      (leviCivitaConnection I M).scalarCurvature x := by
    rw [bilinTensorInner_eq_sum I M b, (leviCivitaConnection I M).scalarCurvature_eq_sum x b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdiag (j : Fin (finrank ℝ (TangentSpace I x))) :
        ricciTensorCLM I M x (b i) (b j) * gSL (b i) (b j) =
        if i = j then (leviCivitaConnection I M).ricciTensor x (b i) (b i) else 0 := by
      rw [ricciTensorCLM_apply]; change _ * inner ℝ (b i) (b j) = _
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero]
    simp only [hdiag, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hgnorm : bilinTensorNormSq I M gSL = 3 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
    have hrow (i : Fin (finrank ℝ (TangentSpace I x))) :
        ∑ j, gSL (b i) (b j) * gSL (b i) (b j) = 1 := by
      have h1 (j : Fin (finrank ℝ (TangentSpace I x))) :
          gSL (b i) (b j) * gSL (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
        change inner ℝ (b i) (b j) * inner ℝ (b i) (b j) = _
        rw [orthonormal_iff_ite.mp b.orthonormal i j]; split_ifs <;> norm_num
      simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have heq : tracelessRicciCLM I M x =
      ricciTensorCLM I M x - ((leviCivitaConnection I M).scalarCurvature x / 3) • gSL := rfl
  have hsub_r (A B C : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      bilinTensorInner I M A (B - C) = bilinTensorInner I M A B - bilinTensorInner I M A C := by
    rw [bilinTensorInner_symm, bilinTensorInner_sub_left, bilinTensorInner_symm,
      bilinTensorInner_symm C]
  have hsmul_r (c : ℝ) (A B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
      bilinTensorInner I M A (c • B) = c * bilinTensorInner I M A B := by
    rw [bilinTensorInner_symm, bilinTensorInner_smul_left, bilinTensorInner_symm]
  rw [heq, bilinTensorNormSq_def, bilinTensorInner_sub_left, hsub_r, hsub_r,
    bilinTensorInner_smul_left, hsmul_r, hsmul_r, bilinTensorInner_smul_left,
    bilinTensorInner_symm gSL, ← bilinTensorNormSq_def, ← bilinTensorNormSq_def,
    hinner_g, hgnorm]
  ring

/-- When `g` matches an installed `RiemannianBundle` in dimension 3, `|Ric_g|² - R_g² / 3`
equals `bilinTensorNormSq I M (tracelessRicciCLM I M x)`. -/
theorem metricRicciNormSq_sub_scalarSq_div_three_eq
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (hg : ∀ y (v w : TangentSpace I y), g.inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) (x : M) :
    metricRicciNormSq g x - metricScalarCurvature g x ^ 2 / 3 =
      bilinTensorNormSq I M (tracelessRicciCLM I M x) := by
  rw [metricRicciNormSq_eq_bilinTensorNormSq g hg x,
    metricScalarCurvature_eq_scalarCurvature g hg x, bilinTensorNormSq_tracelessRicci hdim x]

/-- Covariant derivative of `tracelessRicciCLM`: `∇_v Ric° = ∇_v Ric - (dR(v) / 3) g`. -/
theorem bilinTensorConn_tracelessRicci (x : M) (v u w : TangentSpace I x) :
    bilinTensorConn I M (tracelessRicciCLM I M) x v u w =
      bilinTensorConn I M (ricciTensorCLM I M) x v u w -
        (mvfderiv I (leviCivitaConnection I M).scalarCurvature x v / 3) * inner ℝ u w := by
  let Y := extend E u
  let Z := extend E w
  have hY : MDiffAt (T% Y) x := mdifferentiableAt_extend I E u
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  have h1 := bilinTensorConn_apply I M
    ((contMDiff_tracelessRicciCLM (I := I) (M := M) x).mdifferentiableAt (by simp)) hY hZ v
  have h2 := bilinTensorConn_apply I M
    ((contMDiff_ricciTensorCLM I M x).mdifferentiableAt (by simp)) hY hZ v
  have hmc := (isMetricCompatible_leviCivitaConnection I).mvfderiv_inner_eq (extend E v) hY hZ
  have hmd_ric : MDiffAt (fun y ↦ (leviCivitaConnection I M).ricciTensor y (Y y) (Z y)) x :=
    (leviCivitaConnection I M).mdifferentiableAt_ricciTensor_apply hY hZ
  have hmd_R3 : MDiffAt (fun y ↦ (leviCivitaConnection I M).scalarCurvature y / 3) x :=
    (((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).div_const
      3).mdifferentiableAt (by simp)
  have hmd_in : MDiffAt (fun y ↦ inner ℝ (Y y) (Z y)) x :=
    MDifferentiableAt.inner_bundle (E := TangentSpace I) (F := E) hY hZ
  have hsub_d := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
    (mvfderiv_fun_sub hmd_ric (hmd_R3.mul hmd_in))
  have hmul_d := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L v)
    (mvfderiv_fun_mul hmd_R3 hmd_in)
  have hd_R3 : mvfderiv I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y / 3) x v =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x v / 3 := by
    have hfn : (fun y ↦ (leviCivitaConnection I M).scalarCurvature y / 3) =
        (1 / 3 : ℝ) • (leviCivitaConnection I M).scalarCurvature := by
      funext y; simp [div_eq_mul_inv, mul_comm]
    rw [hfn, mvfderiv_const_smul_field, smul_apply, smul_eq_mul]; ring
  simp only [Y, Z, extend_apply_self, tracelessRicciCLM_apply, ricciTensorCLM_apply,
    sub_apply, add_apply, smul_apply, smul_eq_mul, Pi.mul_apply] at h1 h2 hmc hsub_d hmul_d
  have hmul_fn :
      ((fun y ↦ (leviCivitaConnection I M).scalarCurvature y / 3) *
        fun y ↦ inner ℝ (FiberBundle.extend E u y) (FiberBundle.extend E w y)) =
      fun y ↦ (leviCivitaConnection I M).scalarCurvature y / 3 *
        inner ℝ (FiberBundle.extend E u y) (FiberBundle.extend E w y) := rfl
  rw [hmul_fn] at hsub_d
  rw [h1, h2, hsub_d, hmul_d, hmc, hd_R3]; ring

/-- Orthogonal decomposition of `|∇ Ric|²` in dimension 3:
`∑_k |∇_{b_k} Ric°|² = ∑_k |∇_{b_k} Ric|² - (1 / 3) |∇R|²`. -/
theorem sum_normSq_deriv_tracelessRicci {ι : Type*} [Fintype ι] (hdim : finrank ℝ E = 3) (x : M)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) x (b k)) =
      ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (ricciTensorCLM I M) x (b k)) -
        ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2 / 3 := by
  classical
  have hcard : (Fintype.card ι : ℝ) = 3 := by
    rw [← Module.finrank_eq_card_basis b.toBasis, finrank_tangentSpace, hdim]; norm_num
  have hgrad : ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2 =
      ∑ k, (mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b k)) ^ 2 := by
    rw [← b.sum_sq_inner_right]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm, inner_mgradient]
  rw [hgrad, Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b,
    bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b]
  have htr : ∑ i, bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b i) =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b k) := by
    rw [← (isMetricCompatible_leviCivitaConnection I
      ).sum_derivRicciTensor_self_eq_mvfderiv_scalarCurvature x b (b k)]
    exact Finset.sum_congr rfl fun i _ ↦
      bilinTensorConn_ricciTensorCLM_eq_derivRicciTensor x (b k) (b i) (b i)
  have hexp (i j : ι) :
      bilinTensorConn I M (tracelessRicciCLM I M) x (b k) (b i) (b j) *
        bilinTensorConn I M (tracelessRicciCLM I M) x (b k) (b i) (b j) =
      bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b j) *
        bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b j) -
      2 * (mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b k) / 3) *
        (bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b j) * inner ℝ (b i) (b j)) +
      (mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b k) / 3) ^ 2 *
        (inner ℝ (b i) (b j) * inner ℝ (b i) (b j)) := by
    rw [bilinTensorConn_tracelessRicci]; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross : ∑ i, ∑ j,
      bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b j) * inner ℝ (b i) (b j) =
      mvfderiv I (leviCivitaConnection I M).scalarCurvature x (b k) := by
    rw [← htr]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd (j : ι) : bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b j) *
        inner ℝ (b i) (b j) =
        if i = j then bilinTensorConn I M (ricciTensorCLM I M) x (b k) (b i) (b i) else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal i j]; by_cases h : i = j <;> simp [h]
    simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsq : ∑ i : ι, ∑ j : ι, inner ℝ (b i) (b j) * inner ℝ (b i) (b j) = 3 := by
    have hr (i : ι) : ∑ j : ι, inner ℝ (b i) (b j) * inner ℝ (b i) (b j) = 1 := by
      have hd (j : ι) : inner ℝ (b i) (b j) * inner ℝ (b i) (b j) =
          if i = j then (1 : ℝ) else 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal i j]; split_ifs <;> norm_num
      simp only [hd, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  rw [hcross, hsq]; ring

/-- Gradient of `Z = |Ric°|²` in direction `v`: `dZ(v) = 2 ⟪∇_v Ric°, Ric°⟫`. -/
theorem mvfderiv_tracelessRicciNormSq (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y)) x v =
      2 * bilinTensorInner I M (bilinTensorConn I M (tracelessRicciCLM I M) x v)
        (tracelessRicciCLM I M x) := by
  have hm : MDiffAt (bilinTensorSection I M (tracelessRicciCLM I M)) x :=
    (contMDiff_tracelessRicciCLM (I := I) (M := M) x).mdifferentiableAt (by simp)
  rw [show (fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y)) =
      fun y ↦ bilinTensorInner I M (tracelessRicciCLM I M y) (tracelessRicciCLM I M y) from
    funext fun y ↦ bilinTensorNormSq_def I M _]
  rw [mvfderiv_bilinTensorInner hm hm v, bilinTensorInner_symm (tracelessRicciCLM I M x)]; ring

end BilinNormCalculus

/-! ### 3. 3D Ricci Flow Evolution PDEs for `|Ric|²` and `|Ric°|²` -/

section EvolutionPDEs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Trace of the cube of Ricci curvature `tr(Ric³) = ∑ Ric(e_i,e_j) Ric(e_j,e_k) Ric(e_k,e_i)`
with respect to an orthonormal basis `b`. -/
def ricciCubeTrace [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) : ℝ :=
  ∑ i, ∑ j, ∑ k,
    (leviCivitaConnection I M).ricciTensor x (b i) (b j) *
      (leviCivitaConnection I M).ricciTensor x (b j) (b k) *
      (leviCivitaConnection I M).ricciTensor x (b k) (b i)

/-- **Evolution of `|Ric|²` under 3D Ricci flow**:
`∂_t |Ric|² = Δ(|Ric|²) - 2 ∑_k |∇_{b_k} Ric|² + 10 R |Ric|² - 8 tr(Ric³) - 2 R³`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_metricRicciNormSq_dim_three {ι : Type*} [Fintype ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricRicciNormSq (g r) x)
      (laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x -
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (ricciTensorCLM I M) x (b k)) +
        10 * (leviCivitaConnection I M).scalarCurvature x *
          bilinTensorNormSq I M (ricciTensorCLM I M x) -
        8 * ricciCubeTrace (I := I) x b -
        2 * (leviCivitaConnection I M).scalarCurvature x ^ 3) t := by
  classical
  let G := fun r ↦ (g r).toNondegenerateMetric x
  let R := fun r ↦ metricRicciCLM (g r) x
  let A : ℝ → TangentSpace I x →L[ℝ] TangentSpace I x := fun r ↦ (G r).inverse.comp (R r)
  have hG_deriv : HasDerivAt G ((-2 : ℝ) • ricciTensorCLM I M x) t :=
    hasDerivAt_clm_apply₂.mpr fun a c ↦ by
      simpa only [smul_apply, smul_eq_mul, ricciTensorCLM_apply] using
        (hg.hasDerivAt_inner ht hgt x a c).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ (g r).toNondegenerateMetric_apply x a c)
  have hR_pt (v w : TangentSpace I x) :
      HasDerivAt (fun r ↦ R r v w)
        (bilinTensorLaplacian I M (ricciTensorCLM I M) x v w +
          3 * (leviCivitaConnection I M).scalarCurvature x *
            (leviCivitaConnection I M).ricciTensor x v w -
          6 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
            (leviCivitaConnection I M).ricciTensor x w (b j) +
          (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
            (leviCivitaConnection I M).scalarCurvature x ^ 2) * inner ℝ v w) t :=
    (hg.hasDerivAt_ricciTensor_dim_three hU ht hgt hdim x b v w).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ metricRicciCLM_eq_toNondegenerateMetric (g r) x v w)
  have hA_diff : DifferentiableAt ℝ A t :=
    (DifferentiableAt.clm_inverse_of_completeSpace hG_deriv.differentiableAt
      ((g t).toNondegenerateMetric.isStrong.isInvertible x)).clm_comp
      (differentiableAt_clm_apply₂.mpr fun v w ↦ (hR_pt v w).differentiableAt)
  have hAt_inner (v w : TangentSpace I x) :
      inner ℝ (A t v) w = (leviCivitaConnection I M).ricciTensor x v w := by
    have happ := congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w)
      (((g t).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (R t v))
    have h1 : inner ℝ (A t v) w = R t v w := by
      rw [← hgt x, ← (g t).toNondegenerateMetric_apply]; exact happ
    rw [h1]; dsimp only [R]; rw [metricRicciCLM_eq_ricciTensorCLM (g t) hgt, ricciTensorCLM_apply]
  have hAt_repr (v : TangentSpace I x) :
      A t v = ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) • b j := by
    conv_lhs => rw [← b.sum_repr' (A t v)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, hAt_inner]
  have hAt_symm (v w : TangentSpace I x) : inner ℝ (A t v) w = inner ℝ v (A t w) := by
    rw [hAt_inner, real_inner_comm, hAt_inner]
    exact IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x v w
  have hdA_inner (v w : TangentSpace I x) :
      inner ℝ (deriv A t v) w = deriv (fun r ↦ R r v w) t +
        2 * ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x (b j) w := by
    have hGA (r : ℝ) : G r (A r v) w = R r v w :=
      congrArg (fun L : TangentSpace I x →L[ℝ] ℝ ↦ L w)
        (((g r).toNondegenerateMetric.isStrong.isInvertible x).self_apply_inverse (R r v))
    have h1 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt t
      (hG_deriv.clm_apply (hA_diff.hasDerivAt.clm_apply (hasDerivAt_const t v)))
    have h1d : deriv (fun r ↦ G r (A r v) w) t =
        (-2 : ℝ) * (leviCivitaConnection I M).ricciTensor x (A t v) w +
          inner ℝ (deriv A t v) w := by
      have h' := h1.deriv
      simp only [Function.comp_def, ContinuousLinearMap.apply_apply, add_apply, smul_apply,
        smul_eq_mul, ricciTensorCLM_apply, map_zero, add_zero] at h'
      rwa [show G t (deriv A t v) w = inner ℝ (deriv A t v) w from by
        rw [← hgt x, ← (g t).toNondegenerateMetric_apply]] at h'
    have h2d : deriv (fun r ↦ G r (A r v) w) t = deriv (fun r ↦ R r v w) t :=
      ((hR_pt v w).congr_of_eventuallyEq (Eventually.of_forall hGA)).deriv.trans
        (hR_pt v w).deriv.symm
    have hRic_Av : (leviCivitaConnection I M).ricciTensor x (A t v) w =
        ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) *
          (leviCivitaConnection I M).ricciTensor x (b j) w := by
      rw [hAt_repr v, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have htr_eq (r : ℝ) : metricRicciNormSq (g r) x = ∑ i, inner ℝ (b i) (A r (A r (b i))) := by
    rw [metricRicciNormSq_eq_trace (g r) x, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
    rfl
  have hterm (i : ι) :
      HasDerivAt (fun r ↦ inner ℝ (b i) (A r (A r (b i))))
        (2 * inner ℝ (deriv A t (b i)) (A t (b i))) t := by
    have hAA : HasDerivAt (fun r ↦ A r (A r (b i)))
        (deriv A t (A t (b i)) + A t (deriv A t (b i))) t := by
      simpa only [map_zero, add_zero] using
        hA_diff.hasDerivAt.clm_apply (hA_diff.hasDerivAt.clm_apply (hasDerivAt_const t (b i)))
    refine ((innerSL ℝ (b i)).hasFDerivAt.comp_hasDerivAt t hAA).congr_deriv ?_
    simp only [innerSL_apply_apply, inner_add_right]
    have hsym_pt (u w : TangentSpace I x) :
        inner ℝ (deriv A t u) w = inner ℝ u (deriv A t w) := by
      have h1 := hdA_inner u w; have h2 := hdA_inner w u
      have hR_sym : deriv (fun r ↦ R r u w) t = deriv (fun r ↦ R r w u) t :=
        congrArg (fun f ↦ deriv f t) (funext fun r ↦ metricRicciCLM_symm (g r) x u w)
      have hS_sym :
          ∑ j, (leviCivitaConnection I M).ricciTensor x u (b j) *
              (leviCivitaConnection I M).ricciTensor x (b j) w =
          ∑ j, (leviCivitaConnection I M).ricciTensor x w (b j) *
              (leviCivitaConnection I M).ricciTensor x (b j) u :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
              (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
              x u (b j),
            IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
              (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
              x (b j) w, mul_comm]
      rw [real_inner_comm _ u]; linarith
    have hsym_d :
        inner ℝ (b i) (deriv A t (A t (b i))) = inner ℝ (deriv A t (b i)) (A t (b i)) := by
      rw [← hsym_pt (b i) (A t (b i))]
    rw [hsym_d, ← hAt_symm (b i), real_inner_comm (A t (b i))]; ring
  have hsum_d : HasDerivAt (fun r ↦ metricRicciNormSq (g r) x)
      (∑ i, 2 * inner ℝ (deriv A t (b i)) (A t (b i))) t :=
    (HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by dsimp only; rw [htr_eq r, Finset.sum_apply])
  refine hsum_d.congr_deriv ?_
  have hlap := laplaceBeltrami_bilinTensorNormSq (contMDiff_ricciTensorCLM I M) x b
  have hterm_eval (i : ι) :
      2 * inner ℝ (deriv A t (b i)) (A t (b i)) =
        2 * ∑ j, (bilinTensorLaplacian I M (ricciTensorCLM I M) x (b i) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
          3 * (leviCivitaConnection I M).scalarCurvature x *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2 -
          4 * (∑ k, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
              (leviCivitaConnection I M).ricciTensor x (b k) (b j)) *
            (leviCivitaConnection I M).ricciTensor x (b i) (b j) +
          (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
            (leviCivitaConnection I M).scalarCurvature x ^ 2) *
            inner ℝ (b i) (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j)) := by
    rw [hAt_repr (b i), inner_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, hdA_inner (b i) (b j), (hR_pt (b i) (b j)).deriv]
    have hsym_k : ∑ k, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
        (leviCivitaConnection I M).ricciTensor x (b j) (b k) =
        ∑ k, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
          (leviCivitaConnection I M).ricciTensor x (b k) (b j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
          (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
          x (b j) (b k)]
    rw [hsym_k]; ring
  simp_rw [hterm_eval, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i, ∑ j, bilinTensorLaplacian I M (ricciTensorCLM I M) x (b i) (b j) *
      (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
      bilinTensorInner I M (bilinTensorLaplacian I M (ricciTensorCLM I M) x)
        (ricciTensorCLM I M x) := by
    rw [bilinTensorInner_eq_sum I M b]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [ricciTensorCLM_apply]
  have h2 : ∑ i, ∑ j, 3 * (leviCivitaConnection I M).scalarCurvature x *
      (leviCivitaConnection I M).ricciTensor x (b i) (b j) ^ 2 =
      3 * (leviCivitaConnection I M).scalarCurvature x *
        bilinTensorNormSq I M (ricciTensorCLM I M x) := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M b, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        rw [ricciTensorCLM_apply, sq]
  have h3 : ∑ i, ∑ j, 4 * (∑ k, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
      (leviCivitaConnection I M).ricciTensor x (b k) (b j)) *
      (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
      4 * ricciCubeTrace (I := I) x b := by
    dsimp only [ricciCubeTrace]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    calc ∑ j, 4 * (∑ k, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
            (leviCivitaConnection I M).ricciTensor x (b k) (b j)) *
          (leviCivitaConnection I M).ricciTensor x (b i) (b j)
        = ∑ j, ∑ k, 4 * ((leviCivitaConnection I M).ricciTensor x (b i) (b k) *
            (leviCivitaConnection I M).ricciTensor x (b k) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b j) (b i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
            (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I)
            x (b i) (b j)]
          ring
      _ = ∑ k, ∑ j, 4 * ((leviCivitaConnection I M).ricciTensor x (b i) (b k) *
            (leviCivitaConnection I M).ricciTensor x (b k) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b j) (b i)) := Finset.sum_comm
      _ = ∑ k, 4 * ∑ j, (leviCivitaConnection I M).ricciTensor x (b i) (b k) *
            (leviCivitaConnection I M).ricciTensor x (b k) (b j) *
            (leviCivitaConnection I M).ricciTensor x (b j) (b i) :=
          Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum ..).symm
  have h4 : ∑ i, ∑ j, (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
      (leviCivitaConnection I M).scalarCurvature x ^ 2) *
      inner ℝ (b i) (b j) * (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
      (2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
        (leviCivitaConnection I M).scalarCurvature x ^ 2) *
        (leviCivitaConnection I M).scalarCurvature x := by
    set c : ℝ := 2 * bilinTensorNormSq I M (ricciTensorCLM I M x) -
      (leviCivitaConnection I M).scalarCurvature x ^ 2
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd (j : ι) : c * inner ℝ (b i) (b j) *
        (leviCivitaConnection I M).ricciTensor x (b i) (b j) =
        if i = j then c * (leviCivitaConnection I M).ricciTensor x (b i) (b i) else 0 := by
      rw [orthonormal_iff_ite.mp b.orthonormal i j]
      split_ifs with h
      · subst h; rw [mul_one]
      · rw [mul_zero, zero_mul]
    rw [Finset.sum_congr rfl fun j _ ↦ hd j]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [h1, h2, h3, h4]; linarith

/-- **Evolution of `Z = |Ric|² - R² / 3 = |Ric - (R / 3) g|²` under 3D Ricci flow**:
`∂_t Z = Δ Z - 2 ∑_k |∇_{b_k} Ric°|² + (26 / 3) R |Ric|² - 8 tr(Ric³) - 2 R³`. -/
theorem IsSmoothRicciFlowOn.hasDerivAt_tracelessRicciNormSq_dim_three {ι : Type*} [Fintype ι]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {U : Set ℝ} (hU : IsOpen U) (hg : IsSmoothRicciFlowOn g U)
    {t : ℝ} (ht : t ∈ U)
    (hgt : ∀ y (v w : TangentSpace I y), (g t).inner y v w = inner ℝ v w)
    (hdim : finrank ℝ E = 3) (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    HasDerivAt (fun r ↦ metricRicciNormSq (g r) x - metricScalarCurvature (g r) x ^ 2 / 3)
      (laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y)) x -
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) x (b k)) +
        (26 / 3 : ℝ) * (leviCivitaConnection I M).scalarCurvature x *
          bilinTensorNormSq I M (ricciTensorCLM I M x) -
        8 * ricciCubeTrace (I := I) x b -
        2 * (leviCivitaConnection I M).scalarCurvature x ^ 3) t := by
  have h1 := hg.hasDerivAt_metricRicciNormSq_dim_three hU ht hgt hdim x b
  have hR2 : HasDerivAt (fun r ↦ metricScalarCurvature (g r) x ^ 2 / 3)
      ((2 / 3 : ℝ) * (leviCivitaConnection I M).scalarCurvature x *
        (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
          2 * bilinTensorNormSq I M (ricciTensorCLM I M x))) t := by
    refine (((hg.hasDerivAt_scalarCurvature hU ht hgt x).pow 2).div_const (3 : ℝ)).congr_deriv ?_
    rw [metricScalarCurvature_eq_scalarCurvature (g t) hgt x]; ring
  refine (h1.sub hR2).congr_deriv ?_
  have hR_c2 : ContMDiff I 𝓘(ℝ) 2 (leviCivitaConnection I M).scalarCurvature :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  have hRic2_c2 : ContMDiff I 𝓘(ℝ) 2
      (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) :=
    (contMDiff_bilinTensorNormSq (contMDiff_ricciTensorCLM I M)).of_le (by simp)
  have hRsq_lap : laplaceBeltrami I
      (fun y ↦ (leviCivitaConnection I M).scalarCurvature y ^ 2 / 3) x =
      (2 / 3 : ℝ) * (leviCivitaConnection I M).scalarCurvature x *
        laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature x +
      (2 / 3 : ℝ) * ‖mgradient I (leviCivitaConnection I M).scalarCurvature x‖ ^ 2 := by
    rw [show (fun y ↦ (leviCivitaConnection I M).scalarCurvature y ^ 2 / 3) =
        (1 / 3 : ℝ) • ((leviCivitaConnection I M).scalarCurvature *
          (leviCivitaConnection I M).scalarCurvature) by
        funext y; simp [sq, div_eq_mul_inv, mul_comm],
      laplaceBeltrami_smul I _ (hR_c2.mul hR_c2), laplaceBeltrami_mul I hR_c2 hR_c2,
      real_inner_self_eq_norm_sq]
    ring
  have hZ_lap : laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y)) x =
      laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x -
        laplaceBeltrami I (fun y ↦ (leviCivitaConnection I M).scalarCurvature y ^ 2 / 3) x := by
    rw [show (fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y)) =
        (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) -
          (fun y ↦ (leviCivitaConnection I M).scalarCurvature y ^ 2 / 3) from
      funext fun y ↦ bilinTensorNormSq_tracelessRicci hdim y]
    exact laplaceBeltrami_sub I hRic2_c2 ((hR_c2.pow 2).div_const 3) x
  have hgrad_dec := sum_normSq_deriv_tracelessRicci hdim x b
  linarith

/-! ### 4. 3D Spectral Reaction Bounds (Hamilton 1982, Lemma 10.7) -/

/-- Pure algebraic heart of Hamilton Lemma 10.7 for `λ₁ ≥ λ₂ ≥ λ₃ ≥ 0`. -/
private theorem ricci_quartic_le_ordered {l1 l2 l3 ε_p : ℝ}
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (h3 : ε_p * (l1 + l2 + l3) ≤ l3) (hε : 0 ≤ ε_p)
    (hR : 0 ≤ l1 + l2 + l3) :
    let R := l1 + l2 + l3
    let S2 := l1 ^ 2 + l2 ^ 2 + l3 ^ 2
    let S3 := l1 ^ 3 + l2 ^ 3 + l3 ^ 3
    let Z := S2 - R ^ 2 / 3
    S2 ≤ R ^ 2 ∧ 0 ≤ Z ∧
      10 * R ^ 2 * S2 - 8 * R * S3 - 2 * R ^ 4 - 4 * S2 ^ 2 ≤ -6 * ε_p ^ 2 * R ^ 2 * Z := by
  dsimp only; set t := l3; set x := l2 - l3; set y := l1 - l2
  have ht : 0 ≤ t := le_trans (mul_nonneg hε hR) h3
  have hx : 0 ≤ x := sub_nonneg.mpr h23; have hy : 0 ≤ y := sub_nonneg.mpr h12
  have hl2 : l2 = t + x := by ring
  have hl1 : l1 = t + x + y := by ring
  have hZ_eq : (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3 =
      (2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2) := by rw [hl1, hl2]; ring
  have hZ_nn : 0 ≤ (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3 := by
    rw [hZ_eq]; positivity
  have hS2_le : l1 ^ 2 + l2 ^ 2 + l3 ^ 2 ≤ (l1 + l2 + l3) ^ 2 := by
    have : 0 ≤ 2 * (l1 * l2 + l2 * l3 + l3 * l1) := by
      have : 0 ≤ l1 := by linarith
      have : 0 ≤ l2 := by linarith
      positivity
    nlinarith
  have hQ_eq :
      10 * (l1 + l2 + l3) ^ 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) -
        8 * (l1 + l2 + l3) * (l1 ^ 3 + l2 ^ 3 + l3 ^ 3) -
        2 * (l1 + l2 + l3) ^ 4 - 4 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ^ 2 =
      -6 * t ^ 2 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + y ^ 2)) -
        8 * t * y ^ 2 * (2 * x + y) - 4 * y ^ 2 * (3 * x ^ 2 + 3 * x * y + y ^ 2) := by
    rw [hl1, hl2]; ring
  have hQ_le :
      10 * (l1 + l2 + l3) ^ 2 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) -
        8 * (l1 + l2 + l3) * (l1 ^ 3 + l2 ^ 3 + l3 ^ 3) -
        2 * (l1 + l2 + l3) ^ 4 - 4 * (l1 ^ 2 + l2 ^ 2 + l3 ^ 2) ^ 2 ≤
      -6 * t ^ 2 * ((l1 ^ 2 + l2 ^ 2 + l3 ^ 2) - (l1 + l2 + l3) ^ 2 / 3) := by
    rw [hQ_eq, hZ_eq]
    linarith [show (0 : ℝ) ≤ 8 * t * y ^ 2 * (2 * x + y) by positivity,
      show (0 : ℝ) ≤ 4 * y ^ 2 * (3 * x ^ 2 + 3 * x * y + y ^ 2) by positivity]
  have ht2 := pow_le_pow_left₀ (mul_nonneg hε hR) h3 2
  refine ⟨hS2_le, hZ_nn, ?_⟩; nlinarith [mul_le_mul_of_nonneg_right ht2 hZ_nn]

/-- **3D spectral reaction bounds (Hamilton 1982, Lemma 10.7)** at any point `x` where
`Ric ≥ ε_p R g` (`ε_p ≥ 0`, `R > 0`). -/
theorem ricci_reaction_3d_bounds [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (hdim : finrank ℝ E = 3) {ε_p : ℝ} (hε : 0 ≤ ε_p)
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (hR : 0 < (leviCivitaConnection I M).scalarCurvature x)
    (hpinch : ∀ v : TangentSpace I x,
      ε_p * (leviCivitaConnection I M).scalarCurvature x * inner ℝ v v ≤
        (leviCivitaConnection I M).ricciTensor x v v) :
    let R := (leviCivitaConnection I M).scalarCurvature x
    let S2 := bilinTensorNormSq I M (ricciTensorCLM I M x)
    let S3 := ricciCubeTrace (I := I) x b
    let Z := S2 - R ^ 2 / 3
    S2 ≤ R ^ 2 ∧ 0 ≤ Z ∧
      10 * R ^ 2 * S2 - 8 * R * S3 - 2 * R ^ 4 - 4 * S2 ^ 2 ≤ -6 * ε_p ^ 2 * R ^ 2 * Z ∧
      (26 / 3 : ℝ) * R * S2 - 8 * S3 - 2 * R ^ 3 ≤ 4 * R * Z := by
  classical
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun u ↦
        (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (ricciTensorCLM I M x u)
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp }
  have hA_inner (u v : TangentSpace I x) :
      inner ℝ (A u) v = (leviCivitaConnection I M).ricciTensor x u v := by
    change inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ricciTensorCLM I M x u)) v = _
    rw [InnerProductSpace.toDual_symm_apply, ricciTensorCLM_apply]
  have hA_symm : A.IsSymmetric := fun u v ↦ by
    rw [hA_inner, real_inner_comm, hA_inner]
    exact IsMetricCompatible.ricciTensor_comm (cov := leviCivitaConnection I M)
      (isMetricCompatible_leviCivitaConnection I) (torsion_leviCivitaConnection_eq_zero I) x u v
  have hfin3 : finrank ℝ (TangentSpace I x) = 3 := by rw [finrank_tangentSpace, hdim]
  let e := hA_symm.eigenvectorBasis hfin3
  let lam : Fin 3 → ℝ := hA_symm.eigenvalues hfin3
  have heig (i j : Fin 3) :
      (leviCivitaConnection I M).ricciTensor x (e i) (e j) = if i = j then lam i else 0 := by
    rw [← hA_inner, hA_symm.apply_eigenvectorBasis hfin3 i, real_inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal i j]
    change (lam i) * (if i = j then (1 : ℝ) else 0) = _
    split_ifs <;> ring
  have hR_eq : (leviCivitaConnection I M).scalarCurvature x = lam 0 + lam 1 + lam 2 := by
    rw [(leviCivitaConnection I M).scalarCurvature_eq_sum x e, Fin.sum_univ_three]
    simp only [heig, ↓reduceIte]
  have hS2_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M e]
    simp only [ricciTensorCLM_apply, Fin.sum_univ_three, heig, ↓reduceIte]; norm_num; ring
  have hS3_eq : ricciCubeTrace (I := I) x b = lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3 := by
    have htr_b : ricciCubeTrace (I := I) x b = LinearMap.trace ℝ (TangentSpace I x) (A ^ 3) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      simp only [ricciCubeTrace, Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hA_repr (v : TangentSpace I x) :
          A v = ∑ j, (leviCivitaConnection I M).ricciTensor x v (b j) • b j := by
        conv_lhs => rw [← b.sum_repr' (A v)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm, hA_inner]
      change _ = inner ℝ (b i) (A (A (A (b i))))
      rw [hA_repr (b i), map_sum, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, real_inner_smul_right, hA_repr (b j), map_sum, inner_sum,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, real_inner_smul_right, real_inner_comm, hA_inner]; ring
    have htr_e : LinearMap.trace ℝ (TangentSpace I x) (A ^ 3) =
        lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3 := by
      rw [LinearMap.trace_eq_matrix_trace ℝ e.toBasis]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
        OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply, e.repr_apply_apply,
        Fin.sum_univ_three]
      have hA3 (i : Fin 3) : (A ^ 3) (e i) = (lam i ^ 3) • e i := by
        change A (A (A (e i))) = _
        have h1 : A (e i) = lam i • e i := hA_symm.apply_eigenvectorBasis hfin3 i
        rw [h1, map_smul, map_smul, h1, map_smul, h1, smul_smul, smul_smul]; congr 1; ring
      simp only [hA3, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1,
        one_pow, mul_one]
    rw [htr_b, htr_e]
  have hlam_ge (i : Fin 3) : ε_p * (lam 0 + lam 1 + lam 2) ≤ lam i := by
    have h := hpinch (e i)
    simp only [hR_eq, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one,
      heig i i, ↓reduceIte] at h
    exact h
  have hperm : ∀ a c d : ℝ, ε_p * (a + c + d) ≤ a → ε_p * (a + c + d) ≤ c →
      ε_p * (a + c + d) ≤ d → 0 ≤ a + c + d →
      a ^ 2 + c ^ 2 + d ^ 2 ≤ (a + c + d) ^ 2 ∧
        0 ≤ a ^ 2 + c ^ 2 + d ^ 2 - (a + c + d) ^ 2 / 3 ∧
        10 * (a + c + d) ^ 2 * (a ^ 2 + c ^ 2 + d ^ 2) -
          8 * (a + c + d) * (a ^ 3 + c ^ 3 + d ^ 3) -
          2 * (a + c + d) ^ 4 - 4 * (a ^ 2 + c ^ 2 + d ^ 2) ^ 2 ≤
        -6 * ε_p ^ 2 * (a + c + d) ^ 2 * (a ^ 2 + c ^ 2 + d ^ 2 - (a + c + d) ^ 2 / 3) := by
    intro a c d ha hc hd hsum
    have hord (u v w : ℝ) (huv : u ≤ v) (hvw : v ≤ w) (hsum' : w + v + u = a + c + d)
        (hs2 : w ^ 2 + v ^ 2 + u ^ 2 = a ^ 2 + c ^ 2 + d ^ 2)
        (hs3 : w ^ 3 + v ^ 3 + u ^ 3 = a ^ 3 + c ^ 3 + d ^ 3)
        (hu : ε_p * (a + c + d) ≤ u) := by
      have h := ricci_quartic_le_ordered hvw huv (by rwa [hsum']) hε (by linarith)
      rwa [hsum', hs2, hs3] at h
    rcases le_total a c with hac | hca
    · rcases le_total c d with hcd | hdc
      · exact hord a c d hac hcd (by ring) (by ring) (by ring) ha
      · rcases le_total a d with had | hda
        · exact hord a d c had hdc (by ring) (by ring) (by ring) ha
        · exact hord d a c hda hac (by ring) (by ring) (by ring) hd
    · rcases le_total a d with had | hda
      · exact hord c a d hca had (by ring) (by ring) (by ring) hc
      · rcases le_total c d with hcd | hdc
        · exact hord c d a hcd hda (by ring) (by ring) (by ring) hc
        · exact hord d c a hdc hca (by ring) (by ring) (by ring) hd
  obtain ⟨hS2_le, hZ_nn, hQ_le⟩ :=
    hperm (lam 0) (lam 1) (lam 2) (hlam_ge 0) (hlam_ge 1) (hlam_ge 2) (by linarith)
  dsimp only; rw [hR_eq, hS2_eq, hS3_eq]; refine ⟨hS2_le, hZ_nn, hQ_le, ?_⟩
  set Rv := lam 0 + lam 1 + lam 2; set S2v := lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2
  set S3v := lam 0 ^ 3 + lam 1 ^ 3 + lam 2 ^ 3; set Zv := S2v - Rv ^ 2 / 3
  have hRv_pos : 0 < Rv := by rwa [← hR_eq]
  have hRPZ : Rv * ((26 / 3 : ℝ) * Rv * S2v - 8 * S3v - 2 * Rv ^ 3) - 4 * Zv * S2v =
      10 * Rv ^ 2 * S2v - 8 * Rv * S3v - 2 * Rv ^ 4 - 4 * S2v ^ 2 := by dsimp [Zv]; ring
  have h1 : Rv * ((26 / 3 : ℝ) * Rv * S2v - 8 * S3v - 2 * Rv ^ 3) ≤ 4 * Zv * S2v := by
    have : 0 ≤ 6 * ε_p ^ 2 * Rv ^ 2 * Zv := by positivity
    linarith
  have h2 : 4 * Zv * S2v ≤ 4 * Zv * Rv ^ 2 := by nlinarith
  nlinarith

/-! ### 5. Hamilton 1982, Theorem 10.1 (Pinching Improvement) -/

/-- Pointwise PDE differential inequality for Hamilton's test function `f = Z * R ^ (-γ)`
(`γ = 2 - δ`, `0 < δ ≤ 3 ε_p²`). -/
private theorem pinching_test_pde_le [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : finrank ℝ E = 3) {ε_p δ : ℝ} (hε0 : 0 < ε_p) (hδ_pos : 0 < δ)
    (hδ_lt : δ < 1) (hδ_le : δ ≤ 3 * ε_p ^ 2)
    (hR_pos : ∀ z : M, 0 < (leviCivitaConnection I M).scalarCurvature z)
    (y : M) (hpinch_y : ∀ v : TangentSpace I y,
      ε_p * (leviCivitaConnection I M).scalarCurvature y * inner ℝ v v ≤
        (leviCivitaConnection I M).ricciTensor y v v) :
    let γ : ℝ := 2 - δ
    let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
    let Zfn : M → ℝ := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
    let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
    let S2 := bilinTensorNormSq I M (ricciTensorCLM I M y)
    (laplaceBeltrami I Zfn y -
      2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
      (26 / 3 : ℝ) * Rfn y * S2 - 8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3) *
      Rfn y ^ (-γ) +
    Zfn y * ((-γ) * Rfn y ^ (-γ - 1) * (laplaceBeltrami I Rfn y + 2 * S2)) ≤
    laplaceBeltrami I (fun z ↦ Zfn z * Rfn z ^ (-γ)) y +
      inner ℝ (((2 * (γ - 1)) / Rfn y) • mgradient I Rfn y)
        (mgradient I (fun z ↦ Zfn z * Rfn z ^ (-γ)) y) := by
  dsimp only
  set γ : ℝ := 2 - δ
  let Rfn : M → ℝ := (leviCivitaConnection I M).scalarCurvature
  let Zfn : M → ℝ := fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)
  let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
  have hRy_pos : 0 < Rfn y := hR_pos y
  have hR_c2 : ContMDiff I 𝓘(ℝ) 2 Rfn :=
    ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
  have hZ_c2 : ContMDiff I 𝓘(ℝ) 2 Zfn :=
    (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).of_le (by simp)
  have hpow_c2 : ContDiffOn ℝ 2 (fun r : ℝ ↦ r ^ (-γ)) (Ioi 0) :=
    fun r hr ↦ (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hr)).contDiffWithinAt
  have hRpow_c2 : ContMDiff I 𝓘(ℝ) 2 (fun z ↦ Rfn z ^ (-γ)) :=
    fun z ↦ ((hpow_c2 (Rfn z) (hR_pos z)).contDiffAt
      (isOpen_Ioi.mem_nhds (hR_pos z))).contMDiffAt.comp z (hR_c2 z)
  have hderiv1 : deriv (fun r : ℝ ↦ r ^ (-γ)) (Rfn y) = (-γ) * Rfn y ^ (-γ - 1) :=
    Real.deriv_rpow_const (Rfn y) (-γ)
  have hderiv2 : deriv (deriv (fun r : ℝ ↦ r ^ (-γ))) (Rfn y) =
      (-γ) * (-γ - 1) * Rfn y ^ (-γ - 2) := by
    have hfn : deriv (fun r : ℝ ↦ r ^ (-γ)) = fun r : ℝ ↦ (-γ) * r ^ (-γ - 1) :=
      funext fun r ↦ Real.deriv_rpow_const r (-γ)
    rw [hfn, deriv_const_mul_field, Real.deriv_rpow_const,
      show (-γ - 1 - 1 : ℝ) = -γ - 2 by ring]
    ring
  have hlap_pow : laplaceBeltrami I (fun z ↦ Rfn z ^ (-γ)) y =
      (-γ) * Rfn y ^ (-γ - 1) * laplaceBeltrami I Rfn y +
        (-γ) * (-γ - 1) * Rfn y ^ (-γ - 2) * ‖mgradient I Rfn y‖ ^ 2 := by
    rw [show (fun z ↦ Rfn z ^ (-γ)) = (fun r : ℝ ↦ r ^ (-γ)) ∘ Rfn from rfl,
      laplaceBeltrami_comp I isOpen_Ioi hpow_c2 hR_c2 hR_pos y, hderiv1, hderiv2]
  have hgrad_pow : mgradient I (fun z ↦ Rfn z ^ (-γ)) y =
      ((-γ) * Rfn y ^ (-γ - 1)) • mgradient I Rfn y := by
    rw [show (fun z ↦ Rfn z ^ (-γ)) = (fun r : ℝ ↦ r ^ (-γ)) ∘ Rfn from rfl,
      mgradient_comp_deriv
        (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hRy_pos.ne')).differentiableAt
        (hR_c2.mdifferentiableAt (by simp)), hderiv1]
  have hgrad_f : mgradient I (fun z ↦ Zfn z * Rfn z ^ (-γ)) y =
      Rfn y ^ (-γ) • mgradient I Zfn y +
        (Zfn y * ((-γ) * Rfn y ^ (-γ - 1))) • mgradient I Rfn y := by
    change mgradient I (Zfn * fun z ↦ Rfn z ^ (-γ)) y = _
    rw [mgradient_mul (hZ_c2.mdifferentiable (by simp)) (hRpow_c2.mdifferentiable (by simp))]
    simp only [hgrad_pow, smul_smul]; abel
  have hlap_f : laplaceBeltrami I (fun z ↦ Zfn z * Rfn z ^ (-γ)) y =
      Zfn y * ((-γ) * Rfn y ^ (-γ - 1) * laplaceBeltrami I Rfn y +
        (-γ) * (-γ - 1) * Rfn y ^ (-γ - 2) * ‖mgradient I Rfn y‖ ^ 2) +
      2 * ((-γ) * Rfn y ^ (-γ - 1)) * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) +
      Rfn y ^ (-γ) * laplaceBeltrami I Zfn y := by
    change laplaceBeltrami I (Zfn * fun z ↦ Rfn z ^ (-γ)) y = _
    rw [laplaceBeltrami_mul I hZ_c2 hRpow_c2 y, hlap_pow, hgrad_pow, real_inner_smul_right]; ring
  have hrpow_m1 : Rfn y ^ (-γ) = Rfn y * Rfn y ^ (-γ - 1) := by
    rw [← Real.rpow_one_add' hRy_pos.le (by linarith)]; congr 1; ring
  have hrpow_m2 : Rfn y ^ (-γ - 1) = Rfn y * Rfn y ^ (-γ - 2) := by
    rw [← Real.rpow_one_add' hRy_pos.le (by linarith)]; congr 1; ring
  have hrpow_m2_full : Rfn y ^ (-γ) = Rfn y ^ 2 * Rfn y ^ (-γ - 2) := by
    rw [hrpow_m1, hrpow_m2]; ring
  have hdrift : inner ℝ (((2 * (γ - 1)) / Rfn y) • mgradient I Rfn y)
        (mgradient I (fun z ↦ Zfn z * Rfn z ^ (-γ)) y) =
      2 * (γ - 1) * Rfn y ^ (-γ - 1) * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) -
        2 * γ * (γ - 1) * Zfn y * Rfn y ^ (-γ - 2) * ‖mgradient I Rfn y‖ ^ 2 := by
    rw [hgrad_f, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm (mgradient I Rfn y) (mgradient I Zfn y), hrpow_m1, hrpow_m2]
    field_simp [hRy_pos.ne']; ring
  have hgrad_cs : 2 * Rfn y * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) ≤
      2 * Rfn y ^ 2 *
        ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
      2 * Zfn y * ‖mgradient I Rfn y‖ ^ 2 := by
    rw [← bv.sum_inner_mul_inner (mgradient I Zfn y) (mgradient I Rfn y),
      ← bv.sum_sq_inner_right (mgradient I Rfn y), Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdZ : inner ℝ (mgradient I Zfn y) (bv k) =
        2 * bilinTensorInner I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k))
          (tracelessRicciCLM I M y) := by
      rw [inner_mgradient]; exact mvfderiv_tracelessRicciNormSq y (bv k)
    have hcs := bilinTensorInner_sq_le
      (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) (tracelessRicciCLM I M y)
    rw [hdZ, real_inner_comm (mgradient I Rfn y) (bv k)]
    set a := bilinTensorInner I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k))
      (tracelessRicciCLM I M y)
    set c := inner ℝ (mgradient I Rfn y) (bv k)
    set N := bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k))
    have hN_nn : 0 ≤ N := bilinTensorNormSq_nonneg I M _
    have hZ_nn' : 0 ≤ Zfn y := bilinTensorNormSq_nonneg I M _
    have hsq : |a| ≤ Real.sqrt N * Real.sqrt (Zfn y) := by
      rw [← Real.sqrt_mul hN_nn, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
    have h1 : a * c ≤ Real.sqrt N * Real.sqrt (Zfn y) * |c| := le_trans (le_abs_self _)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hsq (abs_nonneg c))
    have h2 := sq_nonneg (Rfn y * Real.sqrt N - Real.sqrt (Zfn y) * |c|)
    have h3 : 2 * Rfn y * (Real.sqrt N * Real.sqrt (Zfn y) * |c|) ≤
        Rfn y ^ 2 * N + Zfn y * c ^ 2 := by
      nlinarith [Real.sq_sqrt hN_nn, Real.sq_sqrt hZ_nn', sq_abs c]
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Rfn y)]
  obtain ⟨hS2_le, _, hQ_le, _⟩ := ricci_reaction_3d_bounds hdim hε0.le y bv hRy_pos hpinch_y
  have hZ_eq : Zfn y = bilinTensorNormSq I M (ricciTensorCLM I M y) - Rfn y ^ 2 / 3 :=
    bilinTensorNormSq_tracelessRicci hdim y
  have hreact_le :
      Rfn y * ((26 / 3 : ℝ) * Rfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) -
        8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3) -
      2 * γ * Zfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) ≤ 0 := by
    have hdecomp :
        Rfn y * ((26 / 3 : ℝ) * Rfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) -
          8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3) -
        2 * γ * Zfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) =
        (10 * Rfn y ^ 2 * bilinTensorNormSq I M (ricciTensorCLM I M y) -
          8 * Rfn y * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 4 -
          4 * bilinTensorNormSq I M (ricciTensorCLM I M y) ^ 2) +
        2 * δ * Zfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) := by
      dsimp [γ]; rw [hZ_eq]; ring
    have hZ_nn' : 0 ≤ Zfn y := bilinTensorNormSq_nonneg I M _
    have h1 := mul_le_mul_of_nonneg_left hS2_le (by positivity : (0 : ℝ) ≤ 2 * δ * Zfn y)
    have h2 := mul_le_mul_of_nonneg_right hδ_le (mul_nonneg (sq_nonneg (Rfn y)) hZ_nn')
    rw [← hZ_eq] at hQ_le; linarith
  rw [hlap_f, hdrift]
  have hdiff_eq :
      ((laplaceBeltrami I Zfn y -
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
        (26 / 3 : ℝ) * Rfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) -
        8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3) * Rfn y ^ (-γ) +
        Zfn y * ((-γ) * Rfn y ^ (-γ - 1) *
          (laplaceBeltrami I Rfn y + 2 * bilinTensorNormSq I M (ricciTensorCLM I M y)))) -
      ((Zfn y * ((-γ) * Rfn y ^ (-γ - 1) * laplaceBeltrami I Rfn y +
          (-γ) * (-γ - 1) * Rfn y ^ (-γ - 2) * ‖mgradient I Rfn y‖ ^ 2) +
        2 * ((-γ) * Rfn y ^ (-γ - 1)) * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) +
        Rfn y ^ (-γ) * laplaceBeltrami I Zfn y) +
        (2 * (γ - 1) * Rfn y ^ (-γ - 1) * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) -
          2 * γ * (γ - 1) * Zfn y * Rfn y ^ (-γ - 2) * ‖mgradient I Rfn y‖ ^ 2)) =
      Rfn y ^ (-γ - 2) *
        (-2 * Rfn y ^ 2 *
          ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
        2 * Rfn y * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) -
        γ * (3 - γ) * Zfn y * ‖mgradient I Rfn y‖ ^ 2) +
      Rfn y ^ (-γ - 1) *
        (Rfn y * ((26 / 3 : ℝ) * Rfn y * bilinTensorNormSq I M (ricciTensorCLM I M y) -
          8 * ricciCubeTrace (I := I) y bv - 2 * Rfn y ^ 3) -
        2 * γ * Zfn y * bilinTensorNormSq I M (ricciTensorCLM I M y)) := by
    rw [hrpow_m2_full, hrpow_m2]; ring
  have hgrad_neg :
      -2 * Rfn y ^ 2 *
        ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
      2 * Rfn y * inner ℝ (mgradient I Zfn y) (mgradient I Rfn y) -
      γ * (3 - γ) * Zfn y * ‖mgradient I Rfn y‖ ^ 2 ≤ 0 := by
    have hcoeff : (γ - 1) * (γ - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by dsimp [γ]; linarith) (by dsimp [γ]; linarith)
    linarith [mul_nonpos_of_nonpos_of_nonneg hcoeff
      (mul_nonneg (bilinTensorNormSq_nonneg I M (tracelessRicciCLM I M y))
        (sq_nonneg ‖mgradient I Rfn y‖))]
  linarith [mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hRy_pos (-γ - 2)).le hgrad_neg,
    mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hRy_pos (-γ - 1)).le hreact_le]

variable [I.Boundaryless] [CompactSpace M]

/-- **Hamilton 1982, Theorem 10.1 (3D Pinching Improvement)**:
Along a smooth 3D Ricci flow `g` on `[0, T_max)` (`0 < T_max`) on a compact boundaryless
3-manifold with initial `R(0) ≥ R₀ > 0` and `Ric(0) ≥ ε_p R(0) g(0)` (`0 < ε_p ≤ 1/3`),
there exist `δ ∈ (0, 1/8)` and `C₀ > 0` depending **only** on `g 0` and `ε_p` (independent of
`T_max`) such that for all `t ∈ [0, T_max)` and `x : M`,
`|Ric(g t)|² - R(g t)² / 3 ≤ C₀ * R(g t) ^ (2 - δ)`. -/
theorem IsSmoothRicciFlowOn.ricci_pinching_improvement_on_Ico (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max R₀ ε_p : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hR₀ : 0 < R₀) (hε0 : 0 < ε_p) (hε3 : ε_p ≤ 1 / 3)
    (hR_init : ∀ x : M, R₀ ≤ metricScalarCurvature (g 0) x)
    (hpinch_init : ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v) :
    let δ : ℝ := min (1 / 16 : ℝ) (3 * ε_p ^ 2)
    ∃ C₀ : ℝ, 0 < C₀ ∧ δ ∈ Ioo (0 : ℝ) (1 / 8) ∧
      ∀ t ∈ Ico 0 T_max, ∀ x : M,
        metricRicciNormSq (g t) x - metricScalarCurvature (g t) x ^ 2 / 3 ≤
          C₀ * (metricScalarCurvature (g t) x) ^ (2 - δ) := by
  let δ : ℝ := min (1 / 16 : ℝ) (3 * ε_p ^ 2); let γ : ℝ := 2 - δ
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_lt : δ < 1 / 8 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le : δ ≤ 3 * ε_p ^ 2 := min_le_right _ _
  let Z : ℝ → M → ℝ := fun t x ↦
    metricRicciNormSq (g t) x - metricScalarCurvature (g t) x ^ 2 / 3
  let f : ℝ → M → ℝ := fun t x ↦ Z t x * (metricScalarCurvature (g t) x) ^ (-γ)
  have hR_pos_all : ∀ t ∈ Ico 0 T_max, ∀ x : M, R₀ ≤ metricScalarCurvature (g t) x :=
    fun t ht x ↦
      hg.scalarCurvature_ge_of_lower_bound_on_Ico ht.1 ht.2 hR_init t ⟨ht.1, le_rfl⟩ x
  have hpinch_all : ∀ t ∈ Ico 0 T_max, ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g t) x * (g t).inner x v v ≤ metricRicciCLM (g t) x v v :=
    fun t ht x v ↦ hg.ricci_pinching_preserved_on_Ico hdim ht.1 ht.2 hε0 hε3
      (fun y ↦ lt_of_lt_of_le hR₀ (hR_init y)) hpinch_init t ⟨ht.1, le_rfl⟩ x v
  have hf0_cont : Continuous (f 0) := by
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g 0).toRiemannianMetric⟩
    have hZ0 : Continuous (Z 0) := by
      rw [show Z 0 = fun x ↦ bilinTensorNormSq I M (tracelessRicciCLM I M x) from funext fun x ↦
        metricRicciNormSq_sub_scalarSq_div_three_eq (g 0) (fun _ _ _ ↦ rfl) hdim x]
      exact (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).continuous
    have hR0 : Continuous (fun x ↦ metricScalarCurvature (g 0) x) := by
      rw [show (fun x ↦ metricScalarCurvature (g 0) x) =
          (leviCivitaConnection I M).scalarCurvature from
        funext fun x ↦ metricScalarCurvature_eq_scalarCurvature (g 0) (fun _ _ _ ↦ rfl) x]
      exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).continuous
    exact hZ0.mul (hR0.rpow_const fun x ↦ Or.inl (lt_of_lt_of_le hR₀ (hR_init x)).ne')
  obtain ⟨C₀, hC₀_pos, hC₀_init⟩ :
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : M, f 0 x ≤ C₀ := by
    by_cases hne : Nonempty M
    · obtain ⟨x0⟩ := hne
      obtain ⟨xm, _, hxm⟩ :=
        isCompact_univ.exists_isMaxOn ⟨x0, mem_univ x0⟩ hf0_cont.continuousOn
      exact ⟨max (f 0 xm) 0 + 1, by linarith [le_max_right (f 0 xm) 0], fun x ↦
        le_trans (hxm (mem_univ x)) (le_trans (le_max_left _ _) (by linarith))⟩
    · exact ⟨1, one_pos, fun x ↦ (hne ⟨x⟩).elim⟩
  refine ⟨C₀, hC₀_pos, ⟨hδ_pos, hδ_lt⟩, fun b hb x ↦ ?_⟩
  have hle : f b x ≤ C₀ := by
    let hgU : IsSmoothRicciFlowOn g (Ioo 0 T_max) := hg.mono Ioo_subset_Ico_self
    have hsub : Icc (0 : ℝ) b ×ˢ (Set.univ : Set M) ⊆ Ico 0 T_max ×ˢ Set.univ :=
      prod_mono (Icc_subset_Ico_right hb.2) subset_rfl
    have hR_cont := (continuousOn_metricScalarCurvature_Ico hT hg.smooth).mono hsub
    have hZ_cont := ((continuousOn_metricRicciNormSq_Ico hT hg.smooth).mono hsub).sub
      ((hR_cont.pow 2).div_const 3)
    have hf_cont : ContinuousOn (fun q : ℝ × M ↦ f q.1 q.2) (Icc 0 b ×ˢ Set.univ) :=
      hZ_cont.mul (hR_cont.rpow_const fun q hq ↦ Or.inl
        (lt_of_lt_of_le hR₀ (hR_pos_all q.1 ⟨hq.1.1, lt_of_le_of_lt hq.1.2 hb.2⟩ q.2)).ne')
    let u_t : ℝ → M → ℝ := fun t y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      let bv := stdOrthonormalBasis ℝ (TangentSpace I y)
      let R := (leviCivitaConnection I M).scalarCurvature y
      let S2 := bilinTensorNormSq I M (ricciTensorCLM I M y)
      (laplaceBeltrami I (fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z)) y -
        2 * ∑ k, bilinTensorNormSq I M (bilinTensorConn I M (tracelessRicciCLM I M) y (bv k)) +
        (26 / 3 : ℝ) * R * S2 - 8 * ricciCubeTrace (I := I) y bv - 2 * R ^ 3) * R ^ (-γ) +
      bilinTensorNormSq I M (tracelessRicciCLM I M y) * ((-γ) * R ^ (-γ - 1) *
        (laplaceBeltrami I (leviCivitaConnection I M).scalarCurvature y + 2 * S2))
    let X : (t : ℝ) → (y : M) → TangentSpace I y := fun t y ↦
      let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      ((2 * (γ - 1)) / (leviCivitaConnection I M).scalarCurvature y) •
        mgradient I (leviCivitaConnection I M).scalarCurvature y
    have hbound := parabolic_upper_bound_of_le_laplaceBeltrami (g := g) hb.1
      (u := f) (u_t := u_t) (X := X) (φ := fun _ ↦ C₀) (φ' := fun _ ↦ 0)
      (F := fun _ _ ↦ 0) hf_cont (fun t ht ↦ ?_) (fun t ht y ↦ ?_) continuousOn_const
      (fun t _ ↦ hasDerivWithinAt_const t _ C₀) hC₀_init (fun _ _ ↦ le_rfl)
      (fun t ht y ↦ ?_) ⟨0, fun _ _ _ _ ↦ by simp⟩
    · exact hbound b ⟨hb.1, le_rfl⟩ x
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have hZ_sm : ContMDiff I 𝓘(ℝ) 2 (Z t) := by
        rw [show Z t = fun y ↦ bilinTensorNormSq I M (tracelessRicciCLM I M y) from
          funext fun y ↦
            metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim y]
        exact (contMDiff_bilinTensorNormSq contMDiff_tracelessRicciCLM).of_le (m := 2) (by simp)
      have hR_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ metricScalarCurvature (g t) y) := by
        rw [show (fun y ↦ metricScalarCurvature (g t) y) =
            (leviCivitaConnection I M).scalarCurvature from
          funext fun y ↦ metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
        exact ((leviCivitaConnection I M).contMDiff_scalarCurvature (n := ⊤)).of_le (by simp)
      refine hZ_sm.mul fun y ↦
        (Real.contDiffAt_rpow_const_of_ne (p := -γ) (n := (2 : ℕ∞))
          (lt_of_lt_of_le hR₀
            (hR_pos_all t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩ y)).ne').contMDiffAt.comp y
          (hR_sm y)
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have ht_oo : t ∈ Ioo 0 T_max := ⟨ht.1, lt_of_le_of_lt ht.2 hb.2⟩
      have hZt := hgU.hasDerivAt_tracelessRicciNormSq_dim_three isOpen_Ioo ht_oo
        (fun _ _ _ ↦ rfl) hdim y (stdOrthonormalBasis ℝ (TangentSpace I y))
      have hRt := hgU.hasDerivAt_scalarCurvature isOpen_Ioo ht_oo (fun _ _ _ ↦ rfl) y
      have hRy_pos := lt_of_lt_of_le hR₀ (hR_pos_all t ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩ y)
      have hRpow_t := (Real.hasDerivAt_rpow_const (p := -γ) (Or.inl hRy_pos.ne')).comp t hRt
      refine ((hZt.mul hRpow_t).hasDerivWithinAt (s := Icc 0 b)).congr_deriv ?_
      dsimp only [u_t, Function.comp_apply]
      rw [metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim y,
        metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y]
    · let _ : RiemannianBundle (fun z : M ↦ TangentSpace I z) := ⟨(g t).toRiemannianMetric⟩
      have ht_ico : t ∈ Ico 0 T_max := ⟨ht.1.le, lt_of_le_of_lt ht.2 hb.2⟩
      have hR_pos_t : ∀ z : M, 0 < (leviCivitaConnection I M).scalarCurvature z := fun z ↦ by
        rw [← metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z]
        exact lt_of_lt_of_le hR₀ (hR_pos_all t ht_ico z)
      have hpinch_y : ∀ v : TangentSpace I y,
          ε_p * (leviCivitaConnection I M).scalarCurvature y * inner ℝ v v ≤
            (leviCivitaConnection I M).ricciTensor y v v := fun v ↦ by
        have h := hpinch_all t ht_ico y v
        rwa [metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) y,
          metricRicciCLM_eq_ricciTensorCLM (g t) (fun _ _ _ ↦ rfl) y, ricciTensorCLM_apply] at h
      have hft_eq : f t = fun z ↦ bilinTensorNormSq I M (tracelessRicciCLM I M z) *
          (leviCivitaConnection I M).scalarCurvature z ^ (-γ) := funext fun z ↦ by
        dsimp only [f, Z]
        rw [metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim z,
          metricScalarCurvature_eq_scalarCurvature (g t) (fun _ _ _ ↦ rfl) z]
      dsimp only [u_t, X]; rw [hft_eq, add_zero]
      exact pinching_test_pde_le hdim hε0 hδ_pos (by linarith) hδ_le hR_pos_t y hpinch_y
  have hRx_pos : 0 < metricScalarCurvature (g b) x := lt_of_lt_of_le hR₀ (hR_pos_all b hb x)
  have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_pos_of_pos hRx_pos γ).le
  dsimp only [f, Z] at hmul
  rwa [mul_assoc, ← Real.rpow_add hRx_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul

/-- Corollary in intrinsic `bilinTensorNormSq (tracelessRicciCLM)` form (Hamilton Theorem 10.1). -/
theorem IsSmoothRicciFlowOn.ricci_pinching_improvement_bilin_on_Ico (hdim : finrank ℝ E = 3)
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {T_max R₀ ε_p : ℝ} (hT : 0 < T_max) (hg : IsSmoothRicciFlowOn g (Ico 0 T_max))
    (hR₀ : 0 < R₀) (hε0 : 0 < ε_p) (hε3 : ε_p ≤ 1 / 3)
    (hR_init : ∀ x : M, R₀ ≤ metricScalarCurvature (g 0) x)
    (hpinch_init : ∀ x (v : TangentSpace I x),
      ε_p * metricScalarCurvature (g 0) x * (g 0).inner x v v ≤ metricRicciCLM (g 0) x v v) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 8), ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ t ∈ Ico 0 T_max, ∀ x : M,
        let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
        bilinTensorNormSq I M (tracelessRicciCLM I M x) ≤
          C₀ * (metricScalarCurvature (g t) x) ^ (2 - δ) := by
  obtain ⟨C₀, hC₀, hδ, hbound⟩ :=
    hg.ricci_pinching_improvement_on_Ico hdim hT hR₀ hε0 hε3 hR_init hpinch_init
  refine ⟨min (1 / 16 : ℝ) (3 * ε_p ^ 2), hδ, C₀, hC₀, fun t ht x ↦ ?_⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  dsimp only; rw [← metricRicciNormSq_sub_scalarSq_div_three_eq (g t) (fun _ _ _ ↦ rfl) hdim x]
  exact hbound t ht x

end EvolutionPDEs

end TauCeti.Manifold
