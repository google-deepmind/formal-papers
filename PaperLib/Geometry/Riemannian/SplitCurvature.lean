/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperkahlerHarmonicMorphisms.Hyperkahler
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Kähler and Quaternionic Kähler Curvature Splittings

Splitting of the Riemannian Ricci tensor on Kähler and quaternionic Kähler manifolds into
holomorphic / quaternionic sectional curvature and orthogonal Ricci curvature, `O(3)`-invariance of
quaternionic bilinear sums, space-form model curvature tensors, and flat-space curvature models.

## Main declarations

* `PaperLib.holomorphicSectionalCurvature`, `PaperLib.kahlerOrthogonalRicci`,
  `PaperLib.kahlerOrthogonalRicci_eq_sum_ortho_frame`,
  `PaperLib.HasHolomorphicSectionalCurvatureGe`, `PaperLib.HasKahlerOrthogonalRicciGe`,
  `PaperLib.ricciTensor_ge_of_holomorphicSectional_and_orthogonalRicci`: Kähler curvature
  splitting and Ricci bound.
* `PaperLib.LinearHypercomplexStructure.IsHyperhermitian.sum_bilin_eq_of_span_le`:
  `O(3)`-invariance of quaternionic bilinear sums.
* `PaperLib.QuaternionicKahlerStructure`,
  `PaperLib.SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure`,
  `PaperLib.quaternionicSectionalCurvature`, `PaperLib.quaternionicOrthogonalRicci`,
  `PaperLib.quaternionicOrthogonalRicci_eq_sum_ortho_frame`,
  `PaperLib.HasQuaternionicSectionalCurvatureGe`, `PaperLib.HasQuaternionicOrthogonalRicciGe`,
  `PaperLib.ricciTensor_ge_of_quaternionicSectional_and_orthogonalRicci`: quaternionic Kähler
  curvature splitting and Ricci bound.
* `PaperLib.kahlerModelCurvatureTensor`, `PaperLib.kahlerModelRicciEndo`,
  `PaperLib.kahlerModelCurvatureTensor_normalized_models`,
  `PaperLib.quaternionicModelCurvatureTensor`, `PaperLib.quaternionicModelRicciEndo`,
  `PaperLib.quaternionicModelCurvatureTensor_normalized_models`: algebraic space-form model
  curvature tensors.
* `PaperLib.isRiemannianHermitian_ofComplexManifold_complex`,
  `PaperLib.holomorphicSectionalCurvature_ofComplexManifold_complex`,
  `PaperLib.kahlerOrthogonalRicci_ofComplexManifold_complex`,
  `PaperLib.not_hasHolomorphicSectionalCurvatureGe_ofComplexManifold_complex`,
  `PaperLib.not_hasKahlerOrthogonalRicciGe_ofComplexManifold_complex`,
  `PaperLib.quaternionicSectionalCurvature_flatLeftQuat`,
  `PaperLib.quaternionicOrthogonalRicci_flatLeftQuat`,
  `PaperLib.not_hasQuaternionicSectionalCurvatureGe_flatLeftQuat`,
  `PaperLib.not_hasQuaternionicOrthogonalRicciGe_flatLeftQuat`: flat complex and quaternionic
  space-form curvature lemmas.

## References

* Umair Ali Wani, Mehraj Ahmad Lone, *Chen and Casorati curvature inequalities for the
  submanifolds of Quaternionic Kaehler manifolds endowed with Ricci quarter-symmetric metric
  connection*, arXiv:2011.08582 (2020) (source licensed under CC BY 4.0).
-/

noncomputable section

open Bundle FiberBundle CovariantDerivative TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology Quaternion Matrix

namespace PaperLib

private lemma abs_pow_four (c : ℝ) : |c| ^ 4 = c ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

private lemma norm_inv_norm_smul {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]
    {v : W} (hv : 0 < ‖v‖) : ‖‖v‖⁻¹ • v‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv, inv_mul_cancel₀ hv.ne']

/-! ### 1. Kähler holomorphic sectional curvature and orthogonal Ricci curvature -/

section KahlerCurvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private lemma leviCivita_inner_curvature_swap_first_two (x : M) (u v : TangentSpace I x) :
    ⟪(leviCivitaConnection I M).curvatureTensor x u v v, u⟫ =
      ⟪(leviCivitaConnection I M).curvatureTensor x v u u, v⟫ := by
  have hm := isMetricCompatible_leviCivitaConnection I (M := M)
  rw [(leviCivitaConnection I M).curvatureTensor_antisymm x u v, LinearMap.neg_apply,
    inner_neg_left, hm.inner_curvatureTensor_eq_neg, real_inner_comm]; ring

variable (J : SmoothAlmostComplexStructure I M)

/-- The **holomorphic sectional curvature** `H(v) = ⟪R(v, J v)(J v), v⟫ / ‖v‖ ^ 4`. -/
@[expose] public def holomorphicSectionalCurvature (x : M) (v : TangentSpace I x) : ℝ :=
  ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ / ‖v‖ ^ 4

/-- Defining quotient for `holomorphicSectionalCurvature`. -/
public theorem holomorphicSectionalCurvature_def (x : M) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x v =
      ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ / ‖v‖ ^ 4 := rfl

@[simp] public theorem holomorphicSectionalCurvature_zero (x : M) :
    holomorphicSectionalCurvature J x 0 = 0 := by simp [holomorphicSectionalCurvature_def]

/-- On a unit vector `v`, `H(v) = ⟪R(v, J v)(J v), v⟫`. -/
public theorem holomorphicSectionalCurvature_of_norm_eq_one
    (x : M) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    holomorphicSectionalCurvature J x v =
      ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ := by
  rw [holomorphicSectionalCurvature_def, hv, one_pow, div_one]

/-- Scale invariance of holomorphic sectional curvature: `H(c • v) = H(v)` for `c ≠ 0`. -/
public theorem holomorphicSectionalCurvature_smul
    (x : M) {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x (c • v) = holomorphicSectionalCurvature J x v := by
  rw [holomorphicSectionalCurvature_def, holomorphicSectionalCurvature_def]
  have hJv : J x (c • v) = c • J x v := (J.toEndomorphism x).map_smul c v
  simp only [hJv, map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, abs_pow_four]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  field_simp [hc4]

/-- Holomorphic sectional curvature is even: `H(-v) = H(v)`. -/
@[simp] public theorem holomorphicSectionalCurvature_neg (x : M) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x (-v) = holomorphicSectionalCurvature J x v := by
  have h := holomorphicSectionalCurvature_smul J x (by norm_num : (-1 : ℝ) ≠ 0) v
  rwa [neg_one_smul] at h

/-- For a Riemannian-Hermitian structure `J`, `H(J_x v) = H(v)`. -/
public theorem holomorphicSectionalCurvature_apply {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x (J x v) = holomorphicSectionalCurvature J x v := by
  rw [holomorphicSectionalCurvature_def, holomorphicSectionalCurvature_def, J.apply_apply,
    hJ.norm_apply]
  congr 1; simp only [map_neg, LinearMap.neg_apply, neg_neg]
  exact leviCivita_inner_curvature_swap_first_two x (J x v) v

/-- For a Riemannian-Hermitian `J`, `H(v)` equals the sectional curvature of `span{v, J_x v}`. -/
public theorem holomorphicSectionalCurvature_eq_sectionalCurvature
    {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (v : TangentSpace I x) :
    holomorphicSectionalCurvature J x v =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        v (J x v) := by
  rw [holomorphicSectionalCurvature_def, CovariantDerivative.sectionalCurvature_apply,
    Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    hJ.norm_apply, real_inner_comm (J x v) v, hJ.inner_apply_self]; ring_nf

/-- The **Kähler orthogonal Ricci curvature** `Ric^⊥(v, v) = Ric(v, v) - H(v) * ‖v‖ ^ 2`. -/
@[expose] public def kahlerOrthogonalRicci (x : M) (v : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).ricciTensor x v v - holomorphicSectionalCurvature J x v * ‖v‖ ^ 2

/-- Defining formula for `kahlerOrthogonalRicci`. -/
public theorem kahlerOrthogonalRicci_def (x : M) (v : TangentSpace I x) :
    kahlerOrthogonalRicci J x v =
      (leviCivitaConnection I M).ricciTensor x v v -
        holomorphicSectionalCurvature J x v * ‖v‖ ^ 2 := rfl

@[simp] public theorem kahlerOrthogonalRicci_zero (x : M) : kahlerOrthogonalRicci J x 0 = 0 := by
  simp [kahlerOrthogonalRicci_def]

/-- On a unit vector `v`, `Ric^⊥(v, v) = Ric(v, v) - H(v)`. -/
public theorem kahlerOrthogonalRicci_of_norm_eq_one (x : M) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    kahlerOrthogonalRicci J x v =
      (leviCivitaConnection I M).ricciTensor x v v - holomorphicSectionalCurvature J x v := by
  rw [kahlerOrthogonalRicci_def, hv, one_pow, mul_one]

/-- Quadratic homogeneity of `Ric^⊥`: `Ric^⊥(c • v) = c ^ 2 * Ric^⊥(v)`. -/
public theorem kahlerOrthogonalRicci_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    kahlerOrthogonalRicci J x (c • v) = c ^ 2 * kahlerOrthogonalRicci J x v := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [kahlerOrthogonalRicci_def, kahlerOrthogonalRicci_def,
      holomorphicSectionalCurvature_smul J x hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Splitting identity `Ric(v, v) = H(v) * ‖v‖ ^ 2 + Ric^⊥(v, v)`. -/
public theorem ricciTensor_eq_holomorphicSectionalCurvature_add_kahlerOrthogonalRicci (x : M)
    (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v v =
      holomorphicSectionalCurvature J x v * ‖v‖ ^ 2 + kahlerOrthogonalRicci J x v := by
  rw [kahlerOrthogonalRicci_def]; ring

/-- Unit-vector splitting identity `Ric(v, v) = H(v) + Ric^⊥(v, v)`. -/
public theorem ricciTensor_eq_holomorphic_add_kahlerOrthogonalRicci_of_norm_eq_one
    (x : M) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    (leviCivitaConnection I M).ricciTensor x v v =
      holomorphicSectionalCurvature J x v + kahlerOrthogonalRicci J x v := by
  rw [ricciTensor_eq_holomorphicSectionalCurvature_add_kahlerOrthogonalRicci, hv, one_pow, mul_one]

/-- **Orthonormal-frame decomposition of `Ric^⊥`**: for an orthonormal basis `b` of `T_x M` with
`b i₀ = v` and `b i₁ = J_x v` (`i₀ ≠ i₁`), `Ric^⊥(v, v) = ∑_{i ∉ {i₀, i₁}} ⟪R(b i, v) v, b i⟫`. -/
public theorem kahlerOrthogonalRicci_eq_sum_ortho_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {i₀ i₁ : ι} (h01 : i₀ ≠ i₁)
    {v : TangentSpace I x} (hv₀ : b i₀ = v) (hv₁ : b i₁ = J x v) :
    kahlerOrthogonalRicci J x v =
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        ⟪(leviCivitaConnection I M).curvatureTensor x (b i) v v, b i⟫ := by
  have hv_norm : ‖v‖ = 1 := by rw [← hv₀]; exact b.orthonormal.1 i₀
  rw [kahlerOrthogonalRicci_of_norm_eq_one J x hv_norm,
    holomorphicSectionalCurvature_of_norm_eq_one J x hv_norm,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v v]
  let f : ι → ℝ := fun i ↦ ⟪(leviCivitaConnection I M).curvatureTensor x (b i) v v, b i⟫
  simp_rw [show ∀ i, ⟪b i, (leviCivitaConnection I M).curvatureTensor x (b i) v v⟫ = f i from
    fun i ↦ real_inner_comm _ _]
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have h2 := (Finset.add_sum_erase (Finset.univ.erase i₀) f
    (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)).symm
  have hzero : f i₀ = 0 := by simp [f, hv₀, (leviCivitaConnection I M).curvatureTensor_self]
  have hJv : f i₁ = ⟪(leviCivitaConnection I M).curvatureTensor x v (J x v) (J x v), v⟫ := by
    simp only [f, hv₁]; exact leviCivita_inner_curvature_swap_first_two x (J x v) v
  linarith

/-- Lower bound `H ≥ c` on holomorphic sectional curvature over all nonzero tangent vectors. -/
@[expose] public def HasHolomorphicSectionalCurvatureGe (c : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v

@[grind =] public theorem hasHolomorphicSectionalCurvatureGe_iff (c : ℝ) :
    HasHolomorphicSectionalCurvatureGe J c ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ holomorphicSectionalCurvature J x v := Iff.rfl

/-- By scale invariance, `H ≥ c` on nonzero vectors is equivalent to `H ≥ c` on unit vectors. -/
public theorem hasHolomorphicSectionalCurvatureGe_iff_unit (c : ℝ) :
    HasHolomorphicSectionalCurvatureGe J c ↔
      ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → c ≤ holomorphicSectionalCurvature J x v := by
  refine ⟨fun h x v hv ↦ h x v (by intro h0; rw [h0, norm_zero] at hv; norm_num at hv),
    fun h x v hv ↦ ?_⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  simpa only [holomorphicSectionalCurvature_smul J x (inv_ne_zero hpos.ne') v] using
    h x (‖v‖⁻¹ • v) (norm_inv_norm_smul hpos)

/-- Lower bound `Ric^⊥ ≥ c` on Kähler orthogonal Ricci curvature over unit tangent vectors. -/
@[expose] public def HasKahlerOrthogonalRicciGe (c : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → c ≤ kahlerOrthogonalRicci J x v

@[grind =] public theorem hasKahlerOrthogonalRicciGe_iff (c : ℝ) :
    HasKahlerOrthogonalRicciGe J c ↔
      ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → c ≤ kahlerOrthogonalRicci J x v := Iff.rfl

/-- A unit-vector bound `Ric^⊥ ≥ c` implies `c * ‖v‖ ^ 2 ≤ Ric^⊥(v, v)` for all vectors `v`. -/
public theorem HasKahlerOrthogonalRicciGe.le_apply {J : SmoothAlmostComplexStructure I M} {c : ℝ}
    (h : HasKahlerOrthogonalRicciGe J c) (x : M) (v : TangentSpace I x) :
    c * ‖v‖ ^ 2 ≤ kahlerOrthogonalRicci J x v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hbd := h x (‖v‖⁻¹ • v) (norm_inv_norm_smul hpos)
    rw [kahlerOrthogonalRicci_smul, inv_pow] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (sq_nonneg ‖v‖)
    rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul] at hmul

/-- General Ricci lower bound `H ≥ c₁ ∧ Ric^⊥ ≥ c₂ → Ric(v, v) ≥ (c₁ + c₂) * ‖v‖ ^ 2`. -/
public theorem ricciTensor_ge_of_holomorphicSectional_and_orthogonalRicci
    {J : SmoothAlmostComplexStructure I M} {c₁ c₂ : ℝ}
    (hH : HasHolomorphicSectionalCurvatureGe J c₁) (hR : HasKahlerOrthogonalRicciGe J c₂)
    (x : M) (v : TangentSpace I x) :
    (c₁ + c₂) * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [ricciTensor_eq_holomorphicSectionalCurvature_add_kahlerOrthogonalRicci J x v, add_mul]
  refine add_le_add ?_ (hR.le_apply x v)
  by_cases hv : v = 0
  · subst hv; simp
  · exact mul_le_mul_of_nonneg_right (hH x v hv) (sq_nonneg ‖v‖)

end KahlerCurvature

/-! ### 2. `O(3)`-invariance of quaternionic bilinear sums -/

section O3Invariance

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma mem_span_triple_iff_exists_twistorEndo (H : LinearHypercomplexStructure V)
    (L : V →ₗ[ℝ] V) :
    L ∈ Submodule.span ℝ ({H.structI.toLinearMap, H.structJ.toLinearMap,
        H.structK.toLinearMap} : Set (V →ₗ[ℝ] V)) ↔
      ∃ a : EuclideanSpace ℝ (Fin 3), L = H.twistorEndo a := by
  constructor
  · intro hL
    obtain ⟨c₀, L₁, hL₁, rfl⟩ := Submodule.mem_span_insert.mp hL
    obtain ⟨c₁, L₂, hL₂, rfl⟩ := Submodule.mem_span_insert.mp hL₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hL₂
    refine ⟨WithLp.toLp 2 ![c₀, c₁, c₂], LinearMap.ext fun v ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      LinearHypercomplexStructure.twistorEndo_apply]
    change c₀ • H.structI v + (c₁ • H.structJ v + c₂ • H.structK v) =
      c₀ • H.structI v + c₁ • H.structJ v + c₂ • H.structK v; abel
  · rintro ⟨a, rfl⟩
    rw [LinearHypercomplexStructure.twistorEndo_def]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- **`O(3)`-invariance of quaternionic bilinear sums**: for any bilinear form `B` on `V` and two
hyperhermitian triples `H₁, H₂` with `span{I₂, J₂, K₂} ≤ span{I₁, J₁, K₁}`,
`B(I₂ v, I₂ v) + B(J₂ v, J₂ v) + B(K₂ v, K₂ v) = B(I₁ v, I₁ v) + B(J₁ v, J₁ v) + B(K₁ v, K₁ v)`. -/
public theorem LinearHypercomplexStructure.IsHyperhermitian.sum_bilin_eq_of_span_le
    {H₁ H₂ : LinearHypercomplexStructure V} (hH₁ : H₁.IsHyperhermitian) (hH₂ : H₂.IsHyperhermitian)
    (hspan : Submodule.span ℝ ({H₂.structI.toLinearMap, H₂.structJ.toLinearMap,
        H₂.structK.toLinearMap} : Set (V →ₗ[ℝ] V)) ≤
      Submodule.span ℝ ({H₁.structI.toLinearMap, H₁.structJ.toLinearMap,
        H₁.structK.toLinearMap} : Set (V →ₗ[ℝ] V)))
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V) :
    B (H₂.structI v) (H₂.structI v) + B (H₂.structJ v) (H₂.structJ v) +
        B (H₂.structK v) (H₂.structK v) =
      B (H₁.structI v) (H₁.structI v) + B (H₁.structJ v) (H₁.structJ v) +
        B (H₁.structK v) (H₁.structK v) := by
  by_cases hv : v = 0
  · subst hv; simp
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  obtain ⟨a₀, ha₀⟩ := (mem_span_triple_iff_exists_twistorEndo H₁ H₂.structI.toLinearMap).mp
    (hspan (Submodule.subset_span (by simp)))
  obtain ⟨a₁, ha₁⟩ := (mem_span_triple_iff_exists_twistorEndo H₁ H₂.structJ.toLinearMap).mp
    (hspan (Submodule.subset_span (by simp)))
  obtain ⟨a₂, ha₂⟩ := (mem_span_triple_iff_exists_twistorEndo H₁ H₂.structK.toLinearMap).mp
    (hspan (Submodule.subset_span (by simp)))
  let a : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![a₀, a₁, a₂]
  let w₁ : Fin 3 → V := ![H₁.structI v, H₁.structJ v, H₁.structK v]
  let w₂ : Fin 3 → V := ![H₂.structI v, H₂.structJ v, H₂.structK v]
  have hw₂_eq : ∀ p : Fin 3, w₂ p = H₁.twistorEndo (a p) v := fun p ↦ by
    fin_cases p
    · exact LinearMap.congr_fun ha₀ v
    · exact LinearMap.congr_fun ha₁ v
    · exact LinearMap.congr_fun ha₂ v
  have hinner_w₂ : ∀ p q : Fin 3, ⟪w₂ p, w₂ q⟫ = (if p = q then 1 else 0) * ‖v‖ ^ 2 := by
    intro p q
    have hbasis : ∀ r : Fin 3, w₂ r = H₂.twistorEndo (EuclideanSpace.single r (1 : ℝ)) v := by
      intro r; fin_cases r <;> simp [w₂]
    rw [hbasis p, hbasis q, hH₂.inner_twistorEndo_self]
    congr 1; fin_cases p <;> fin_cases q <;> simp [EuclideanSpace.inner_single_left]
  have ha_ortho : ∀ p q : Fin 3, ⟪a p, a q⟫ = if p = q then 1 else 0 := fun p q ↦ by
    have h1 := hH₁.inner_twistorEndo_self (a p) (a q) v
    rw [← hw₂_eq p, ← hw₂_eq q, hinner_w₂ p q] at h1
    exact mul_right_cancel₀ hv_sq h1.symm
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun p r ↦ a p r
  have hMMt : M * Mᵀ = 1 := by
    ext p q
    rw [Matrix.mul_apply, Matrix.one_apply, ← ha_ortho p q, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [M, mul_comm]
  have hMtM : Mᵀ * M = 1 := _root_.mul_eq_one_comm.mp hMMt
  have hcol_ortho : ∀ r s : Fin 3, ∑ p : Fin 3, a p r * a p s = if r = s then 1 else 0 :=
    fun r s ↦ by
      have h := congrFun (congrFun hMtM r) s
      rw [Matrix.mul_apply, Matrix.one_apply] at h; simpa [M] using h
  have htwistor_sum : ∀ p : Fin 3, w₂ p = ∑ r : Fin 3, a p r • w₁ r := fun p ↦ by
    rw [hw₂_eq p, LinearHypercomplexStructure.twistorEndo_apply, Fin.sum_univ_three]; rfl
  calc
    B (H₂.structI v) (H₂.structI v) + B (H₂.structJ v) (H₂.structJ v) +
        B (H₂.structK v) (H₂.structK v)
      = ∑ p : Fin 3, B (w₂ p) (w₂ p) := by rw [Fin.sum_univ_three]; rfl
    _ = ∑ p : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, (a p r * a p s) * B (w₁ r) (w₁ s) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [htwistor_sum p, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
            smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    _ = ∑ r : Fin 3, ∑ s : Fin 3, (∑ p : Fin 3, a p r * a p s) * B (w₁ r) (w₁ s) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ r : Fin 3, B (w₁ r) (w₁ r) := Finset.sum_congr rfl fun r _ ↦ by simp [hcol_ortho r]
    _ = B (H₁.structI v) (H₁.structI v) + B (H₁.structJ v) (H₁.structJ v) +
          B (H₁.structK v) (H₁.structK v) := by rw [Fin.sum_univ_three]; rfl

end O3Invariance

/-! ### 3. Quaternionic Kähler structures and quaternionic curvature splitting -/

section QuaternionicKahler

universe u

/-- A **quaternionic Kähler structure** on `(M, g)`: an open cover `{U_i}` with local smooth
metric-skew `(1, 1)` triples `(I_i, J_i, K_i)` satisfying `I^2 = J^2 = K^2 = IJK = -Id`,
Levi-Civita stability `∇_X {I_i, J_i, K_i} ⊆ span{I_i, J_i, K_i}`, and overlap span equality. -/
public structure QuaternionicKahlerStructure {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type u)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] where
  /-- Index type of the open cover `{U_i}` of `M`. -/
  Index : Type u
  /-- Open chart sets `U_i` covering `M`. -/
  openSet : Index → Set M
  isOpen_openSet : ∀ i, IsOpen (openSet i)
  iUnion_openSet : ⋃ i, openSet i = Set.univ
  /-- First local `(1, 1)` tensor `I_i` on `U_i`. -/
  localI : Index → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Second local `(1, 1)` tensor `J_i` on `U_i`. -/
  localJ : Index → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Third local `(1, 1)` tensor `K_i` on `U_i`. -/
  localK : Index → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x
  /-- Smoothness of `(I_i, J_i, K_i)` on `U_i`. -/
  contMDiffOn_localI : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x (localI i x)) (openSet i)
  contMDiffOn_localJ : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x (localJ i x)) (openSet i)
  contMDiffOn_localK : ∀ i, ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) x (localK i x)) (openSet i)
  /-- Metric skew-symmetry of `(I_i, J_i, K_i)` on `U_i`. -/
  skew_localI : ∀ i, ∀ x ∈ openSet i, ∀ u v : TangentSpace I x,
    ⟪localI i x u, v⟫ = -⟪u, localI i x v⟫
  skew_localJ : ∀ i, ∀ x ∈ openSet i, ∀ u v : TangentSpace I x,
    ⟪localJ i x u, v⟫ = -⟪u, localJ i x v⟫
  skew_localK : ∀ i, ∀ x ∈ openSet i, ∀ u v : TangentSpace I x,
    ⟪localK i x u, v⟫ = -⟪u, localK i x v⟫
  /-- Quaternionic relations `I_i^2 = J_i^2 = K_i^2 = I_i J_i K_i = -Id` on `U_i`. -/
  sq_localI : ∀ i, ∀ x ∈ openSet i, ∀ v : TangentSpace I x, localI i x (localI i x v) = -v
  sq_localJ : ∀ i, ∀ x ∈ openSet i, ∀ v : TangentSpace I x, localJ i x (localJ i x v) = -v
  sq_localK : ∀ i, ∀ x ∈ openSet i, ∀ v : TangentSpace I x, localK i x (localK i x v) = -v
  comp_localI_localJ_localK : ∀ i, ∀ x ∈ openSet i, ∀ v : TangentSpace I x,
    localI i x (localJ i x (localK i x v)) = -v
  /-- Levi-Civita stability `∇_X {I_i, J_i, K_i} ⊆ span{I_i, J_i, K_i}` on `U_i`. -/
  leviCivita_localI_mem_span : ∀ i, ∀ x ∈ openSet i, ∀ u : TangentSpace I x,
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) (localI i) x u ∈
      Submodule.span ℝ ({localI i x, localJ i x, localK i x} :
        Set (TangentSpace I x →L[ℝ] TangentSpace I x))
  leviCivita_localJ_mem_span : ∀ i, ∀ x ∈ openSet i, ∀ u : TangentSpace I x,
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) (localJ i) x u ∈
      Submodule.span ℝ ({localI i x, localJ i x, localK i x} :
        Set (TangentSpace I x →L[ℝ] TangentSpace I x))
  leviCivita_localK_mem_span : ∀ i, ∀ x ∈ openSet i, ∀ u : TangentSpace I x,
    (leviCivitaConnection I M).hom (leviCivitaConnection I M) (localK i) x u ∈
      Submodule.span ℝ ({localI i x, localJ i x, localK i x} :
        Set (TangentSpace I x →L[ℝ] TangentSpace I x))
  /-- Overlap span compatibility `span{I_i, J_i, K_i} = span{I_j, J_j, K_j}` on `U_i ∩ U_j`. -/
  span_eq_on_inter : ∀ i j, ∀ x ∈ openSet i ∩ openSet j,
    Submodule.span ℝ ({localI i x, localJ i x, localK i x} :
        Set (TangentSpace I x →L[ℝ] TangentSpace I x)) =
      Submodule.span ℝ ({localI j x, localJ j x, localK j x} :
        Set (TangentSpace I x →L[ℝ] TangentSpace I x))

namespace QuaternionicKahlerStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (Q : QuaternionicKahlerStructure I M)

/-- Every point `x : M` lies in some chart `Q.openSet i`. -/
public theorem exists_chart (x : M) : ∃ i : Q.Index, x ∈ Q.openSet i :=
  Set.mem_iUnion.mp (by rw [Q.iUnion_openSet]; exact Set.mem_univ x)

/-- On a chart `U_i` containing `x`, `I_i (J_i v) = K_i v`. -/
public theorem localI_apply_localJ {i : Q.Index} {x : M} (hx : x ∈ Q.openSet i)
    (v : TangentSpace I x) :
    Q.localI i x (Q.localJ i x v) = Q.localK i x v := by
  have h1 := Q.comp_localI_localJ_localK i x hx (Q.localK i x v)
  rwa [Q.sq_localK i x hx, map_neg, map_neg, neg_inj] at h1

/-- Induced fiberwise `LinearHypercomplexStructure` on `TangentSpace I x` from chart `i`. -/
@[expose] public def atChart (i : Q.Index) {x : M} (hx : x ∈ Q.openSet i) :
    LinearHypercomplexStructure (TangentSpace I x) where
  structI := ⟨(Q.localI i x).toLinearMap, LinearMap.ext fun v ↦ Q.sq_localI i x hx v⟩
  structJ := ⟨(Q.localJ i x).toLinearMap, LinearMap.ext fun v ↦ Q.sq_localJ i x hx v⟩
  structK := ⟨(Q.localK i x).toLinearMap, LinearMap.ext fun v ↦ Q.sq_localK i x hx v⟩
  comp_structI_structJ := LinearMap.ext fun v ↦ Q.localI_apply_localJ hx v

@[simp] public theorem atChart_structI_apply (i : Q.Index) {x : M} (hx : x ∈ Q.openSet i)
    (v : TangentSpace I x) : (Q.atChart i hx).structI v = Q.localI i x v := rfl

@[simp] public theorem atChart_structJ_apply (i : Q.Index) {x : M} (hx : x ∈ Q.openSet i)
    (v : TangentSpace I x) : (Q.atChart i hx).structJ v = Q.localJ i x v := rfl

@[simp] public theorem atChart_structK_apply (i : Q.Index) {x : M} (hx : x ∈ Q.openSet i)
    (v : TangentSpace I x) : (Q.atChart i hx).structK v = Q.localK i x v := rfl

/-- The local hypercomplex structure `Q.atChart i hx` is hyperhermitian. -/
public theorem isHyperhermitian_atChart (i : Q.Index) {x : M} (hx : x ∈ Q.openSet i) :
    (Q.atChart i hx).IsHyperhermitian :=
  LinearHypercomplexStructure.isHyperhermitian_of_structI_structJ
    (fun u v ↦ by simpa [Q.sq_localI i x hx] using Q.skew_localI i x hx u (Q.localI i x v))
    (fun u v ↦ by simpa [Q.sq_localJ i x hx] using Q.skew_localJ i x hx u (Q.localJ i x v))

/-- On any overlap `x ∈ U_i ∩ U_j`, the linear spans of `Q.atChart i` and `Q.atChart j` coincide. -/
public theorem span_atChart_eq {i j : Q.Index} {x : M} (hxi : x ∈ Q.openSet i)
    (hxj : x ∈ Q.openSet j) :
    Submodule.span ℝ ({(Q.atChart i hxi).structI.toLinearMap,
        (Q.atChart i hxi).structJ.toLinearMap, (Q.atChart i hxi).structK.toLinearMap} :
        Set (TangentSpace I x →ₗ[ℝ] TangentSpace I x)) =
      Submodule.span ℝ ({(Q.atChart j hxj).structI.toLinearMap,
        (Q.atChart j hxj).structJ.toLinearMap, (Q.atChart j hxj).structK.toLinearMap} :
        Set (TangentSpace I x →ₗ[ℝ] TangentSpace I x)) := by
  have hmap := congrArg (Submodule.map (ContinuousLinearMap.coeLM ℝ))
    (Q.span_eq_on_inter i j x ⟨hxi, hxj⟩)
  simp only [Submodule.map_span, Set.image_insert_eq, Set.image_singleton] at hmap; exact hmap

end QuaternionicKahlerStructure

/-- Every hyperkähler structure `(I, J, K)` on `(M, g)` induces a canonical global
`QuaternionicKahlerStructure` on the single-chart cover `{Set.univ}`. -/
@[expose] public def SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {Hstr : SmoothHypercomplexStructure I M} (hHK : Hstr.IsHyperkahler) :
    QuaternionicKahlerStructure I M where
  Index := PUnit
  openSet _ := Set.univ
  isOpen_openSet _ := isOpen_univ
  iUnion_openSet := Set.iUnion_const Set.univ
  localI _ := Hstr.structI.toEndomorphism
  localJ _ := Hstr.structJ.toEndomorphism
  localK _ := Hstr.structK.toEndomorphism
  contMDiffOn_localI _ := Hstr.structI.toEndomorphism.contMDiff.contMDiffOn
  contMDiffOn_localJ _ := Hstr.structJ.toEndomorphism.contMDiff.contMDiffOn
  contMDiffOn_localK _ := Hstr.structK.toEndomorphism.contMDiff.contMDiffOn
  skew_localI _ x _ u v := hHK.1.1.inner_apply_left x u v
  skew_localJ _ x _ u v := hHK.2.1.1.inner_apply_left x u v
  skew_localK _ x _ u v := hHK.2.2.1.inner_apply_left x u v
  sq_localI _ x _ v := Hstr.structI.apply_apply x v
  sq_localJ _ x _ v := Hstr.structJ.apply_apply x v
  sq_localK _ x _ v := Hstr.structK.apply_apply x v
  comp_localI_localJ_localK _ x _ v := by
    change Hstr.structI x (Hstr.structJ x (Hstr.structK x v)) = -v
    rw [Hstr.structJ_apply_structK, Hstr.structI.apply_apply]
  leviCivita_localI_mem_span _ x _ u := by
    convert Submodule.zero_mem _; exact ContinuousLinearMap.ext (hHK.1.leviCivita_hom_eq_zero x u)
  leviCivita_localJ_mem_span _ x _ u := by
    convert Submodule.zero_mem _; exact ContinuousLinearMap.ext (hHK.2.1.leviCivita_hom_eq_zero x u)
  leviCivita_localK_mem_span _ x _ u := by
    convert Submodule.zero_mem _; exact ContinuousLinearMap.ext (hHK.2.2.leviCivita_hom_eq_zero x u)
  span_eq_on_inter _ _ _ _ := rfl

section QuaternionicCurvature

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private def curvatureRadialBilin (x : M) (v : TangentSpace I x) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w₁ w₂ ↦ ⟪(leviCivitaConnection I M).curvatureTensor x v w₁ w₂, v⟫)
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])
    (fun _ _ _ ↦ by simp [inner_add_left]) (fun _ _ _ ↦ by simp [real_inner_smul_left])

variable (Q : QuaternionicKahlerStructure I M)

/-- Chart-independent **quaternionic sectional curvature**
`Q(v) = (⟪R(v, I v)(I v), v⟫ + ⟪R(v, J v)(J v), v⟫ + ⟪R(v, K v)(K v), v⟫) / ‖v‖ ^ 4`. -/
@[expose] public def quaternionicSectionalCurvature (x : M) (v : TangentSpace I x) : ℝ :=
  let i := Classical.choose (Q.exists_chart x)
  (⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localI i x v) (Q.localI i x v), v⟫ +
   ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localJ i x v) (Q.localJ i x v), v⟫ +
   ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localK i x v) (Q.localK i x v), v⟫) /
    ‖v‖ ^ 4

/-- **Chart independence of `Q(v)`**: for any chart `i` with `x ∈ Q.openSet i`, `Q(v)` is computed
by the local triple `(I_i, J_i, K_i)`. -/
public theorem quaternionicSectionalCurvature_eq_of_mem {i : Q.Index} {x : M}
    (hx : x ∈ Q.openSet i) (v : TangentSpace I x) :
    quaternionicSectionalCurvature Q x v =
      (⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localI i x v) (Q.localI i x v), v⟫ +
       ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localJ i x v) (Q.localJ i x v), v⟫ +
       ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localK i x v) (Q.localK i x v), v⟫) /
        ‖v‖ ^ 4 := by
  let j := Classical.choose (Q.exists_chart x)
  have hxj : x ∈ Q.openSet j := Classical.choose_spec (Q.exists_chart x)
  change (curvatureRadialBilin x v ((Q.atChart j hxj).structI v) ((Q.atChart j hxj).structI v) +
      curvatureRadialBilin x v ((Q.atChart j hxj).structJ v) ((Q.atChart j hxj).structJ v) +
      curvatureRadialBilin x v ((Q.atChart j hxj).structK v) ((Q.atChart j hxj).structK v)) /
      ‖v‖ ^ 4 = _
  rw [LinearHypercomplexStructure.IsHyperhermitian.sum_bilin_eq_of_span_le
    (Q.isHyperhermitian_atChart i hx) (Q.isHyperhermitian_atChart j hxj)
    (Q.span_atChart_eq hxj hx).le (curvatureRadialBilin x v) v]; rfl

@[simp] public theorem quaternionicSectionalCurvature_zero (x : M) :
    quaternionicSectionalCurvature Q x 0 = 0 := by
  obtain ⟨i, hx⟩ := Q.exists_chart x; rw [quaternionicSectionalCurvature_eq_of_mem Q hx]; simp

/-- On a unit vector `v` in chart `U_i`, `Q(v)` is the sum of the three curvature pairings. -/
public theorem quaternionicSectionalCurvature_of_norm_eq_one {i : Q.Index} {x : M}
    (hx : x ∈ Q.openSet i) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    quaternionicSectionalCurvature Q x v =
      ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localI i x v) (Q.localI i x v), v⟫ +
      ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localJ i x v) (Q.localJ i x v), v⟫ +
      ⟪(leviCivitaConnection I M).curvatureTensor x v (Q.localK i x v) (Q.localK i x v), v⟫ := by
  rw [quaternionicSectionalCurvature_eq_of_mem Q hx, hv, one_pow, div_one]

/-- Scale invariance of quaternionic sectional curvature: `Q(c • v) = Q(v)` for `c ≠ 0`. -/
public theorem quaternionicSectionalCurvature_smul
    (x : M) {c : ℝ} (hc : c ≠ 0) (v : TangentSpace I x) :
    quaternionicSectionalCurvature Q x (c • v) = quaternionicSectionalCurvature Q x v := by
  obtain ⟨i, hx⟩ := Q.exists_chart x
  rw [quaternionicSectionalCurvature_eq_of_mem Q hx, quaternionicSectionalCurvature_eq_of_mem Q hx]
  simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, abs_pow_four]
  have hc4 : c ^ 4 ≠ 0 := pow_ne_zero 4 hc
  field_simp [hc4]

/-- Quaternionic sectional curvature is even: `Q(-v) = Q(v)`. -/
@[simp] public theorem quaternionicSectionalCurvature_neg (x : M) (v : TangentSpace I x) :
    quaternionicSectionalCurvature Q x (-v) = quaternionicSectionalCurvature Q x v := by
  have h := quaternionicSectionalCurvature_smul Q x (by norm_num : (-1 : ℝ) ≠ 0) v
  rwa [neg_one_smul] at h

/-- In chart `U_i`, `Q(v)` equals the sum of sectional curvatures of `span{v, I_i v}`,
`span{v, J_i v}`, and `span{v, K_i v}`. -/
public theorem quaternionicSectionalCurvature_eq_sum_sectionalCurvature {i : Q.Index} {x : M}
    (hx : x ∈ Q.openSet i) (v : TangentSpace I x) :
    quaternionicSectionalCurvature Q x v =
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        v (Q.localI i x v) +
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        v (Q.localJ i x v) +
      (leviCivitaConnection I M).sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x
        v (Q.localK i x v) := by
  have hH := Q.isHyperhermitian_atChart i hx
  have hgram (A : TangentSpace I x →L[ℝ] TangentSpace I x) (hnorm : ‖A v‖ = ‖v‖)
      (horth : ⟪A v, v⟫ = 0) : (Matrix.gram ℝ ![v, A v]).det = ‖v‖ ^ 4 := by
    rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hnorm, real_inner_comm (A v) v, horth]; ring
  rw [quaternionicSectionalCurvature_eq_of_mem Q hx, CovariantDerivative.sectionalCurvature_apply,
    CovariantDerivative.sectionalCurvature_apply, CovariantDerivative.sectionalCurvature_apply,
    hgram (Q.localI i x) (hH.norm_structI v) (hH.inner_structI_self v),
    hgram (Q.localJ i x) (hH.norm_structJ v) (hH.inner_structJ_self v),
    hgram (Q.localK i x) (hH.norm_structK v) (hH.inner_structK_self v)]; ring

/-- The **quaternionic orthogonal Ricci curvature** `Ric^⊥_Q(v, v) = Ric(v, v) - Q(v) * ‖v‖ ^ 2`.
-/
@[expose] public def quaternionicOrthogonalRicci (x : M) (v : TangentSpace I x) : ℝ :=
  (leviCivitaConnection I M).ricciTensor x v v - quaternionicSectionalCurvature Q x v * ‖v‖ ^ 2

/-- Defining formula for `quaternionicOrthogonalRicci`. -/
public theorem quaternionicOrthogonalRicci_def (x : M) (v : TangentSpace I x) :
    quaternionicOrthogonalRicci Q x v =
      (leviCivitaConnection I M).ricciTensor x v v -
        quaternionicSectionalCurvature Q x v * ‖v‖ ^ 2 := rfl

@[simp] public theorem quaternionicOrthogonalRicci_zero (x : M) :
    quaternionicOrthogonalRicci Q x 0 = 0 := by simp [quaternionicOrthogonalRicci_def]

/-- On a unit vector `v`, `Ric^⊥_Q(v, v) = Ric(v, v) - Q(v)`. -/
public theorem quaternionicOrthogonalRicci_of_norm_eq_one
    (x : M) {v : TangentSpace I x} (hv : ‖v‖ = 1) :
    quaternionicOrthogonalRicci Q x v =
      (leviCivitaConnection I M).ricciTensor x v v - quaternionicSectionalCurvature Q x v := by
  rw [quaternionicOrthogonalRicci_def, hv, one_pow, mul_one]

/-- Quadratic homogeneity of `Ric^⊥_Q`: `Ric^⊥_Q(c • v) = c ^ 2 * Ric^⊥_Q(v)`. -/
public theorem quaternionicOrthogonalRicci_smul (x : M) (c : ℝ) (v : TangentSpace I x) :
    quaternionicOrthogonalRicci Q x (c • v) = c ^ 2 * quaternionicOrthogonalRicci Q x v := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [quaternionicOrthogonalRicci_def, quaternionicOrthogonalRicci_def,
      quaternionicSectionalCurvature_smul Q x hc, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- Splitting identity `Ric(v, v) = Q(v) * ‖v‖ ^ 2 + Ric^⊥_Q(v, v)`. -/
public theorem ricciTensor_eq_quaternionicSectionalCurvature_add_quaternionicOrthogonalRicci
    (x : M) (v : TangentSpace I x) :
    (leviCivitaConnection I M).ricciTensor x v v =
      quaternionicSectionalCurvature Q x v * ‖v‖ ^ 2 + quaternionicOrthogonalRicci Q x v := by
  rw [quaternionicOrthogonalRicci_def]; ring

/-- **Orthonormal-frame decomposition of `Ric^⊥_Q`**: for a chart `i` (`x ∈ Q.openSet i`) and an
orthonormal basis `b` containing `v, I_i v, J_i v, K_i v` at pairwise distinct indices,
`Ric^⊥_Q(v, v) = ∑_{a ∉ {i₀, i₁, i₂, i₃}} ⟪R(b a, v) v, b a⟫`. -/
public theorem quaternionicOrthogonalRicci_eq_sum_ortho_frame {ι : Type*} [Fintype ι]
    [DecidableEq ι] {i : Q.Index} {x : M} (hx : x ∈ Q.openSet i)
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) {i₀ i₁ i₂ i₃ : ι} (h01 : i₀ ≠ i₁)
    (h02 : i₀ ≠ i₂) (h03 : i₀ ≠ i₃) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    {v : TangentSpace I x} (hv₀ : b i₀ = v) (hv₁ : b i₁ = Q.localI i x v)
    (hv₂ : b i₂ = Q.localJ i x v) (hv₃ : b i₃ = Q.localK i x v) :
    quaternionicOrthogonalRicci Q x v =
      ∑ a ∈ (((Finset.univ.erase i₀).erase i₁).erase i₂).erase i₃,
        ⟪(leviCivitaConnection I M).curvatureTensor x (b a) v v, b a⟫ := by
  have hv_norm : ‖v‖ = 1 := by rw [← hv₀]; exact b.orthonormal.1 i₀
  rw [quaternionicOrthogonalRicci_of_norm_eq_one Q x hv_norm,
    quaternionicSectionalCurvature_of_norm_eq_one Q hx hv_norm,
    (leviCivitaConnection I M).ricciTensor_eq_sum_inner x b v v]
  let f : ι → ℝ := fun a ↦ ⟪(leviCivitaConnection I M).curvatureTensor x (b a) v v, b a⟫
  simp_rw [show ∀ a, ⟪b a, (leviCivitaConnection I M).curvatureTensor x (b a) v v⟫ = f a from
    fun a ↦ real_inner_comm _ _]
  have hs0 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
  have hs1 := (Finset.add_sum_erase (Finset.univ.erase i₀) f
    (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)).symm
  have hs2 := (Finset.add_sum_erase ((Finset.univ.erase i₀).erase i₁) f
    (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h02.symm, Finset.mem_univ i₂⟩⟩)).symm
  have hs3 := (Finset.add_sum_erase (((Finset.univ.erase i₀).erase i₁).erase i₂) f
    (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm,
      Finset.mem_erase.mpr ⟨h03.symm, Finset.mem_univ i₃⟩⟩⟩)).symm
  have hf0 : f i₀ = 0 := by simp [f, hv₀, (leviCivitaConnection I M).curvatureTensor_self]
  have hswap (a : ι) (w : TangentSpace I x) (hw : b a = w) :
      f a = ⟪(leviCivitaConnection I M).curvatureTensor x v w w, v⟫ := by
    simp only [f, hw]; exact leviCivita_inner_curvature_swap_first_two x w v
  linarith [hswap i₁ _ hv₁, hswap i₂ _ hv₂, hswap i₃ _ hv₃]

/-- Lower bound `Q ≥ c` on quaternionic sectional curvature over all nonzero tangent vectors. -/
@[expose] public def HasQuaternionicSectionalCurvatureGe (c : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ quaternionicSectionalCurvature Q x v

@[grind =] public theorem hasQuaternionicSectionalCurvatureGe_iff (c : ℝ) :
    HasQuaternionicSectionalCurvatureGe Q c ↔
      ∀ (x : M) (v : TangentSpace I x), v ≠ 0 → c ≤ quaternionicSectionalCurvature Q x v := Iff.rfl

/-- Lower bound `Ric^⊥_Q ≥ c` on quaternionic orthogonal Ricci curvature over unit vectors. -/
@[expose] public def HasQuaternionicOrthogonalRicciGe (c : ℝ) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → c ≤ quaternionicOrthogonalRicci Q x v

@[grind =] public theorem hasQuaternionicOrthogonalRicciGe_iff (c : ℝ) :
    HasQuaternionicOrthogonalRicciGe Q c ↔
      ∀ (x : M) (v : TangentSpace I x), ‖v‖ = 1 → c ≤ quaternionicOrthogonalRicci Q x v := Iff.rfl

/-- A unit-vector bound `Ric^⊥_Q ≥ c` implies `c * ‖v‖ ^ 2 ≤ Ric^⊥_Q(v, v)` for all `v`. -/
public theorem HasQuaternionicOrthogonalRicciGe.le_apply {Q : QuaternionicKahlerStructure I M}
    {c : ℝ} (h : HasQuaternionicOrthogonalRicciGe Q c) (x : M) (v : TangentSpace I x) :
    c * ‖v‖ ^ 2 ≤ quaternionicOrthogonalRicci Q x v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hbd := h x (‖v‖⁻¹ • v) (norm_inv_norm_smul hpos)
    rw [quaternionicOrthogonalRicci_smul, inv_pow] at hbd
    have hmul := mul_le_mul_of_nonneg_right hbd (sq_nonneg ‖v‖)
    rwa [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne'), one_mul] at hmul

/-- General Ricci lower bound `Q ≥ c₁ ∧ Ric^⊥_Q ≥ c₂ → Ric(v, v) ≥ (c₁ + c₂) * ‖v‖ ^ 2`. -/
public theorem ricciTensor_ge_of_quaternionicSectional_and_orthogonalRicci
    {Q : QuaternionicKahlerStructure I M} {c₁ c₂ : ℝ}
    (hQ : HasQuaternionicSectionalCurvatureGe Q c₁)
    (hR : HasQuaternionicOrthogonalRicciGe Q c₂)
    (x : M) (v : TangentSpace I x) :
    (c₁ + c₂) * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [ricciTensor_eq_quaternionicSectionalCurvature_add_quaternionicOrthogonalRicci Q x v, add_mul]
  refine add_le_add ?_ (hR.le_apply x v)
  by_cases hv : v = 0
  · subst hv; simp
  · exact mul_le_mul_of_nonneg_right (hQ x v hv) (sq_nonneg ‖v‖)

end QuaternionicCurvature
end QuaternionicKahler

/-! ### 4. Algebraic model-space curvature tensors -/

section AlgebraicModels

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Complex space-form model curvature tensor of constant holomorphic sectional curvature `c`:
`R_c^J(X, Y) Z = (c / 4) (⟪Y, Z⟫ X - ⟪X, Z⟫ Y + ⟪J Y, Z⟫ J X - ⟪J X, Z⟫ J Y - 2 ⟪J X, Y⟫ J Z)`. -/
@[expose] public def kahlerModelCurvatureTensor (c : ℝ) (J : AlmostComplexStructure V)
    (X Y Z : V) : V :=
  (c / 4) • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y + ⟪J Y, Z⟫ • J X - ⟪J X, Z⟫ • J Y - (2 * ⟪J X, Y⟫) • J Z)

/-- Defining formula for `kahlerModelCurvatureTensor`. -/
public theorem kahlerModelCurvatureTensor_def (c : ℝ) (J : AlmostComplexStructure V) (X Y Z : V) :
    kahlerModelCurvatureTensor c J X Y Z =
      (c / 4) • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y + ⟪J Y, Z⟫ • J X -
        ⟪J X, Z⟫ • J Y - (2 * ⟪J X, Y⟫) • J Z) := rfl

/-- Antisymmetry in the first two slots for an orthogonal almost complex structure `J`. -/
public theorem kahlerModelCurvatureTensor_antisymm (c : ℝ) {J : AlmostComplexStructure V}
    (hJ : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) (X Y Z : V) :
    kahlerModelCurvatureTensor c J Y X Z = -kahlerModelCurvatureTensor c J X Y Z := by
  have hskew : ⟪J Y, X⟫ = -⟪J X, Y⟫ := by
    have h := hJ Y (J X); rw [J.apply_apply, inner_neg_right] at h
    linarith [real_inner_comm (J Y) X, real_inner_comm (J X) Y]
  simp only [kahlerModelCurvatureTensor_def, hskew, mul_neg, neg_smul]; module

/-- Constant holomorphic sectional curvature `⟪R_c^J(v, J v)(J v), v⟫ / ‖v‖ ^ 4 = c` (`v ≠ 0`). -/
public theorem kahlerModelCurvatureTensor_holomorphicSectional (c : ℝ)
    {J : AlmostComplexStructure V} (hJ : ∀ u v : V, ⟪J u, J v⟫ = ⟪u, v⟫) {v : V} (hv : v ≠ 0) :
    ⟪kahlerModelCurvatureTensor c J v (J v) (J v), v⟫ / ‖v‖ ^ 4 = c := by
  have hskew (u w : V) : ⟪J u, w⟫ = -⟪u, J w⟫ := by
    have h := hJ u (J w); rw [J.apply_apply, inner_neg_right] at h; linarith
  have horth : ⟪J v, v⟫ = 0 := by linarith [hskew v v, real_inner_comm v (J v)]
  have horth' : ⟪v, J v⟫ = 0 := by rw [real_inner_comm, horth]
  have hnorm : ⟪J v, J v⟫ = ‖v‖ ^ 2 := by rw [hJ, real_inner_self_eq_norm_sq]
  have hval : kahlerModelCurvatureTensor c J v (J v) (J v) = (c * ‖v‖ ^ 2) • v := by
    rw [kahlerModelCurvatureTensor_def, hnorm, horth', J.apply_apply, inner_neg_left, horth',
      neg_zero, zero_smul, sub_zero, add_zero, smul_neg, sub_neg_eq_add, smul_neg, sub_neg_eq_add]
    module
  rw [hval, real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
  field_simp [hv4]

/-- The Ricci endomorphism `w ↦ R_c^J(w, v) v` of the complex space-form model tensor. -/
@[expose] public def kahlerModelRicciEndo (c : ℝ) (J : AlmostComplexStructure V) (v : V) :
    V →ₗ[ℝ] V :=
  (c / 4) • (‖v‖ ^ 2 • LinearMap.id - (innerₗ V v).smulRight v +
    (3 : ℝ) • (innerₗ V (J v)).smulRight (J v))

/-- Pointwise identity `kahlerModelCurvatureTensor c J w v v = kahlerModelRicciEndo c J v w`. -/
public theorem kahlerModelCurvatureTensor_eq_ricciEndo (c : ℝ) {J : AlmostComplexStructure V}
    (hJ : ∀ u w : V, ⟪J u, J w⟫ = ⟪u, w⟫) (v w : V) :
    kahlerModelCurvatureTensor c J w v v = kahlerModelRicciEndo c J v w := by
  have hskew (u z : V) : ⟪J u, z⟫ = -⟪u, J z⟫ := by
    have h := hJ u (J z); rw [J.apply_apply, inner_neg_right] at h; linarith
  have horth : ⟪J v, v⟫ = 0 := by linarith [hskew v v, real_inner_comm v (J v)]
  rw [kahlerModelCurvatureTensor_def, kahlerModelRicciEndo, real_inner_self_eq_norm_sq, horth,
    zero_smul, add_zero, hskew w v]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, innerₗ_apply_apply, real_inner_comm w v, real_inner_comm w (J v)]
  module

/-- **Kähler model-space Ricci and orthogonal Ricci curvatures**: on a `2m`-dimensional `(V, J)`,
`Ric(v, v) = ((2m + 2) / 4) c ‖v‖ ^ 2` and `Ric^⊥(v, v) = ((2m - 2) / 4) c ‖v‖ ^ 2`. -/
public theorem kahlerModelCurvatureTensor_ricci_and_orthogonalRicci [FiniteDimensional ℝ V]
    (c : ℝ) {J : AlmostComplexStructure V} (hJ : ∀ u w : V, ⟪J u, J w⟫ = ⟪u, w⟫)
    {m : ℕ} (hdim : Module.finrank ℝ V = 2 * m) (v : V) :
    LinearMap.trace ℝ V (kahlerModelRicciEndo c J v) = ((2 * (m : ℝ) + 2) / 4) * c * ‖v‖ ^ 2 ∧
      LinearMap.trace ℝ V (kahlerModelRicciEndo c J v) - c * ‖v‖ ^ 2 =
        ((2 * (m : ℝ) - 2) / 4) * c * ‖v‖ ^ 2 := by
  have htr : LinearMap.trace ℝ V (kahlerModelRicciEndo c J v) =
      ((2 * (m : ℝ) + 2) / 4) * c * ‖v‖ ^ 2 := by
    rw [kahlerModelRicciEndo, map_smul, map_add, map_sub, map_smul, map_smul,
      LinearMap.trace_id, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, hJ, hdim, Nat.cast_mul,
      Nat.cast_ofNat, smul_eq_mul]; ring
  exact ⟨htr, by rw [htr]; ring⟩

/-- Constant-curvature Kähler space-form evaluation of `(H, Ric^⊥)` for flat (`ℂ^m`),
positive (`ℂP^m`), and negative (`ℂH^m`) normalized models. -/
public theorem kahlerModelCurvatureTensor_normalized_models [FiniteDimensional ℝ V]
    {J : AlmostComplexStructure V} (hJ : ∀ u w : V, ⟪J u, J w⟫ = ⟪u, w⟫)
    {m : ℕ} (hdim : Module.finrank ℝ V = 2 * m) {v : V} (hv : ‖v‖ = 1) :
    let Hk (c : ℝ) := ⟪kahlerModelCurvatureTensor c J v (J v) (J v), v⟫ / ‖v‖ ^ 4
    let Rk (c : ℝ) := LinearMap.trace ℝ V (kahlerModelRicciEndo c J v) - c * ‖v‖ ^ 2
    (Hk 0 = 0 ∧ Rk 0 = 0) ∧ (Hk 4 = 4 ∧ Rk 4 = 2 * (m : ℝ) - 2) ∧
      (Hk (-4) = -4 ∧ Rk (-4) = -(2 * (m : ℝ) - 2)) := by
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
  have h0 := (kahlerModelCurvatureTensor_ricci_and_orthogonalRicci 0 hJ hdim v).2
  have h4 := (kahlerModelCurvatureTensor_ricci_and_orthogonalRicci 4 hJ hdim v).2
  have hm4 := (kahlerModelCurvatureTensor_ricci_and_orthogonalRicci (-4) hJ hdim v).2
  simp only [hv, one_pow, mul_one] at h0 h4 hm4 ⊢
  exact ⟨⟨by simpa [hv] using kahlerModelCurvatureTensor_holomorphicSectional 0 hJ hv0,
      by linarith⟩,
    ⟨by simpa [hv] using kahlerModelCurvatureTensor_holomorphicSectional 4 hJ hv0, by linarith⟩,
    ⟨by simpa [hv] using kahlerModelCurvatureTensor_holomorphicSectional (-4) hJ hv0,
      by linarith⟩⟩

/-- Quaternionic space-form model curvature tensor of parameter `k` (`Q = 12 k`) on `(V, H)`. -/
@[expose] public def quaternionicModelCurvatureTensor (k : ℝ) (H : LinearHypercomplexStructure V)
    (X Y Z : V) : V :=
  k • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y +
    (⟪H.structI Y, Z⟫ • H.structI X - ⟪H.structI X, Z⟫ • H.structI Y -
      (2 * ⟪H.structI X, Y⟫) • H.structI Z) +
    (⟪H.structJ Y, Z⟫ • H.structJ X - ⟪H.structJ X, Z⟫ • H.structJ Y -
      (2 * ⟪H.structJ X, Y⟫) • H.structJ Z) +
    (⟪H.structK Y, Z⟫ • H.structK X - ⟪H.structK X, Z⟫ • H.structK Y -
      (2 * ⟪H.structK X, Y⟫) • H.structK Z))

/-- Defining formula for `quaternionicModelCurvatureTensor`. -/
public theorem quaternionicModelCurvatureTensor_def (k : ℝ) (H : LinearHypercomplexStructure V)
    (X Y Z : V) :
    quaternionicModelCurvatureTensor k H X Y Z =
      k • (⟪Y, Z⟫ • X - ⟪X, Z⟫ • Y +
        (⟪H.structI Y, Z⟫ • H.structI X - ⟪H.structI X, Z⟫ • H.structI Y -
          (2 * ⟪H.structI X, Y⟫) • H.structI Z) +
        (⟪H.structJ Y, Z⟫ • H.structJ X - ⟪H.structJ X, Z⟫ • H.structJ Y -
          (2 * ⟪H.structJ X, Y⟫) • H.structJ Z) +
        (⟪H.structK Y, Z⟫ • H.structK X - ⟪H.structK X, Z⟫ • H.structK Y -
          (2 * ⟪H.structK X, Y⟫) • H.structK Z)) := rfl

/-- The Ricci endomorphism `w ↦ R_k^H(w, v) v` of the quaternionic space-form model tensor. -/
@[expose] public def quaternionicModelRicciEndo (k : ℝ) (H : LinearHypercomplexStructure V)
    (v : V) : V →ₗ[ℝ] V :=
  k • (‖v‖ ^ 2 • LinearMap.id - (innerₗ V v).smulRight v +
    (3 : ℝ) • (innerₗ V (H.structI v)).smulRight (H.structI v) +
    (3 : ℝ) • (innerₗ V (H.structJ v)).smulRight (H.structJ v) +
    (3 : ℝ) • (innerₗ V (H.structK v)).smulRight (H.structK v))

/-- Pointwise identity `R_k^H(w, v) v = quaternionicModelRicciEndo k H v w`. -/
public theorem quaternionicModelCurvatureTensor_eq_ricciEndo (k : ℝ)
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) (v w : V) :
    quaternionicModelCurvatureTensor k H w v v = quaternionicModelRicciEndo k H v w := by
  rw [quaternionicModelCurvatureTensor_def, quaternionicModelRicciEndo,
    real_inner_self_eq_norm_sq, hH.inner_structI_self, hH.inner_structJ_self,
    hH.inner_structK_self, hH.inner_structI_left, hH.inner_structJ_left, hH.inner_structK_left]
  simp only [zero_smul, zero_sub, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smulRight_apply, innerₗ_apply_apply, real_inner_comm w v,
    real_inner_comm w (H.structI v), real_inner_comm w (H.structJ v),
    real_inner_comm w (H.structK v)]; module

private lemma quaternionicModel_inner_basis (k : ℝ) {H : LinearHypercomplexStructure V}
    (hH : H.IsHyperhermitian) (v : V) :
    ⟪quaternionicModelCurvatureTensor k H v (H.structI v) (H.structI v), v⟫ = 4 * k * ‖v‖ ^ 4 := by
  have hI := hH.inner_structI v v; have hI0 := hH.inner_structI_self v
  have hJ0 := hH.inner_structJ_self v; have hK0 := hH.inner_structK_self v
  have hJI : ⟪H.structJ v, H.structI v⟫ = 0 := by
    rw [real_inner_comm, hH.inner_structI_left, H.structI_apply_structJ, real_inner_comm, hK0,
      neg_zero]
  have hKI : ⟪H.structK v, H.structI v⟫ = 0 := by
    rw [real_inner_comm, ← H.structI_apply_structJ, hH.inner_structI, real_inner_comm, hJ0]
  have hvI : ⟪v, H.structI v⟫ = 0 := by rw [real_inner_comm, hI0]
  rw [quaternionicModelCurvatureTensor_def, hI, hvI, H.structI.apply_apply,
    H.structJ_apply_structI, H.structK_apply_structI]
  simp only [inner_neg_left, hvI, hKI, hJI, hK0, neg_zero, zero_smul, sub_zero, zero_sub,
    zero_add, real_inner_self_eq_norm_sq, smul_neg, sub_neg_eq_add, real_inner_smul_left,
    inner_add_left]; ring

/-- Constant quaternionic sectional curvature `Q = 12 k` for every nonzero `v : V`. -/
public theorem quaternionicModelCurvatureTensor_quaternionicSectional (k : ℝ)
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) {v : V} (hv : v ≠ 0) :
    (⟪quaternionicModelCurvatureTensor k H v (H.structI v) (H.structI v), v⟫ +
     ⟪quaternionicModelCurvatureTensor k H v (H.structJ v) (H.structJ v), v⟫ +
     ⟪quaternionicModelCurvatureTensor k H v (H.structK v) (H.structK v), v⟫) / ‖v‖ ^ 4 =
      12 * k := by
  have hcycle (H' : LinearHypercomplexStructure V) (X Y Z : V) :
      quaternionicModelCurvatureTensor k H'.cycle X Y Z =
        quaternionicModelCurvatureTensor k H' X Y Z := by
    simp only [quaternionicModelCurvatureTensor_def, LinearHypercomplexStructure.cycle_structI,
      LinearHypercomplexStructure.cycle_structJ, LinearHypercomplexStructure.cycle_structK]; module
  have h1 := quaternionicModel_inner_basis k hH v
  have hJ : ⟪quaternionicModelCurvatureTensor k H v (H.structJ v) (H.structJ v), v⟫ =
      4 * k * ‖v‖ ^ 4 := by
    rw [← hcycle H]
    exact quaternionicModel_inner_basis k (fun u w ↦ ⟨(hH u w).2.1, (hH u w).2.2, (hH u w).1⟩) v
  have hK : ⟪quaternionicModelCurvatureTensor k H v (H.structK v) (H.structK v), v⟫ =
      4 * k * ‖v‖ ^ 4 := by
    rw [← hcycle H, ← hcycle H.cycle]
    exact quaternionicModel_inner_basis k (fun u w ↦ ⟨(hH u w).2.2, (hH u w).1, (hH u w).2.1⟩) v
  rw [h1, hJ, hK]
  have hv4 : ‖v‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr hv)
  field_simp [hv4]; ring

/-- **Quaternionic model-space Ricci and orthogonal Ricci curvatures** on a `4m`-dimensional
hyperhermitian `(V, H)`: `Ric = (4m + 8) k ‖v‖ ^ 2` and `Ric^⊥_Q = (4m - 4) k ‖v‖ ^ 2`. -/
public theorem quaternionicModelCurvatureTensor_ricci_and_orthogonalRicci [FiniteDimensional ℝ V]
    (k : ℝ) {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian)
    {m : ℕ} (hdim : Module.finrank ℝ V = 4 * m) (v : V) :
    LinearMap.trace ℝ V (quaternionicModelRicciEndo k H v) = (4 * (m : ℝ) + 8) * k * ‖v‖ ^ 2 ∧
      LinearMap.trace ℝ V (quaternionicModelRicciEndo k H v) - 12 * k * ‖v‖ ^ 2 =
        (4 * (m : ℝ) - 4) * k * ‖v‖ ^ 2 := by
  have htr : LinearMap.trace ℝ V (quaternionicModelRicciEndo k H v) =
      (4 * (m : ℝ) + 8) * k * ‖v‖ ^ 2 := by
    rw [quaternionicModelRicciEndo, map_smul, map_add, map_add, map_add, map_sub, map_smul,
      map_smul, map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_smulRight,
      LinearMap.trace_smulRight, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
    simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, hH.inner_structI, hH.inner_structJ,
      hH.inner_structK, hdim, Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul]; ring
  exact ⟨htr, by rw [htr]; ring⟩

/-- Constant-curvature quaternionic space-form evaluation of `(Q, Ric^⊥_Q)` for flat (`ℍ^m`),
positive (`ℍP^m`), and negative (`ℍH^m`) normalized models. -/
public theorem quaternionicModelCurvatureTensor_normalized_models [FiniteDimensional ℝ V]
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian)
    {m : ℕ} (hdim : Module.finrank ℝ V = 4 * m) {v : V} (hv : ‖v‖ = 1) :
    let Qk (k : ℝ) :=
      (⟪quaternionicModelCurvatureTensor k H v (H.structI v) (H.structI v), v⟫ +
        ⟪quaternionicModelCurvatureTensor k H v (H.structJ v) (H.structJ v), v⟫ +
        ⟪quaternionicModelCurvatureTensor k H v (H.structK v) (H.structK v), v⟫) / ‖v‖ ^ 4
    let Rk (k : ℝ) := LinearMap.trace ℝ V (quaternionicModelRicciEndo k H v) - 12 * k * ‖v‖ ^ 2
    (Qk 0 = 0 ∧ Rk 0 = 0) ∧ (Qk 1 = 12 ∧ Rk 1 = 4 * (m : ℝ) - 4) ∧
      (Qk (-1) = -12 ∧ Rk (-1) = -(4 * (m : ℝ) - 4)) := by
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; norm_num at hv
  have h0 := (quaternionicModelCurvatureTensor_ricci_and_orthogonalRicci 0 hH hdim v).2
  have h1 := (quaternionicModelCurvatureTensor_ricci_and_orthogonalRicci 1 hH hdim v).2
  have hm1 := (quaternionicModelCurvatureTensor_ricci_and_orthogonalRicci (-1) hH hdim v).2
  simp only [hv, one_pow, mul_one] at h0 h1 hm1 ⊢
  exact ⟨⟨by simpa [hv] using quaternionicModelCurvatureTensor_quaternionicSectional 0 hH hv0,
      by linarith⟩,
    ⟨by simpa [hv] using quaternionicModelCurvatureTensor_quaternionicSectional 1 hH hv0,
      by linarith⟩,
    ⟨by simpa [hv] using quaternionicModelCurvatureTensor_quaternionicSectional (-1) hH hv0,
      by linarith⟩⟩

end AlgebraicModels

/-! ### 5. Flat complex and quaternionic space-form curvature -/

section FlatSpaceModels

/-- The canonical complex structure on `ℂ` is Riemannian-Hermitian for the Euclidean metric. -/
public theorem isRiemannianHermitian_ofComplexManifold_complex :
    (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ).IsRiemannianHermitian := fun z u v ↦ by
  let J := SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ
  change ⟪NormedSpace.fromTangentSpace z (J z u), NormedSpace.fromTangentSpace z (J z v)⟫ =
    ⟪NormedSpace.fromTangentSpace z u, NormedSpace.fromTangentSpace z v⟫
  rw [SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold,
    SmoothAlmostComplexStructure.fromTangentSpace_ofComplexManifold]
  simp [Complex.inner, smul_eq_mul]

/-- Flat Euclidean `ℂ` has identically zero holomorphic sectional curvature. -/
public theorem holomorphicSectionalCurvature_ofComplexManifold_complex
    (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    holomorphicSectionalCurvature (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) z v = 0 := by
  rw [holomorphicSectionalCurvature_def,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- Flat Euclidean `ℂ` has identically zero Kähler orthogonal Ricci curvature. -/
public theorem kahlerOrthogonalRicci_ofComplexManifold_complex
    (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    kahlerOrthogonalRicci (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) z v = 0 := by
  rw [kahlerOrthogonalRicci_def, holomorphicSectionalCurvature_ofComplexManifold_complex,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
  simp

/-- Flat Euclidean `ℂ` does not satisfy `H ≥ c` for any positive `c`. -/
public theorem not_hasHolomorphicSectionalCurvatureGe_ofComplexManifold_complex
    {c : ℝ} (hc : 0 < c) :
    ¬ HasHolomorphicSectionalCurvatureGe
      (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) c := by
  intro hcH
  let v : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm (1 : ℂ)
  have hv : v ≠ 0 := fun h0 ↦ by
    have := congrArg (NormedSpace.fromTangentSpace (0 : ℂ)) h0
    simp [v] at this
  have hle := hcH (0 : ℂ) v hv
  rw [holomorphicSectionalCurvature_ofComplexManifold_complex] at hle
  linarith

/-- Flat Euclidean `ℂ` does not satisfy `Ric^⊥ ≥ c` for any positive `c`. -/
public theorem not_hasKahlerOrthogonalRicciGe_ofComplexManifold_complex
    {c : ℝ} (hc : 0 < c) :
    ¬ HasKahlerOrthogonalRicciGe (SmoothAlmostComplexStructure.ofComplexManifold ℂ ℂ) c := by
  intro hcR
  let v : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) := (NormedSpace.fromTangentSpace (0 : ℂ)).symm (1 : ℂ)
  have hv : ‖v‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    have hinner : ⟪v, v⟫ = 1 := by
      change ⟪NormedSpace.fromTangentSpace (0 : ℂ) v, NormedSpace.fromTangentSpace (0 : ℂ) v⟫ = 1
      simp [v]
    rw [hinner, Real.sqrt_one]
  have hle := hcR (0 : ℂ) v hv
  rw [kahlerOrthogonalRicci_ofComplexManifold_complex] at hle
  linarith

/-- Flat Euclidean `ℍ^ι` has identically zero quaternionic sectional curvature. -/
public theorem quaternionicSectionalCurvature_flatLeftQuat {ι : Type*} [Fintype ι]
    (x : PiLp 2 fun _ : ι ↦ ℍ) (v : TangentSpace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) x) :
    quaternionicSectionalCurvature
      (SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
        (isHyperkahler_flatLeftQuatHypercomplex ι)) x v = 0 := by
  let Q := SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
    (isHyperkahler_flatLeftQuatHypercomplex ι)
  obtain ⟨i, hx⟩ := Q.exists_chart x
  rw [quaternionicSectionalCurvature_eq_of_mem Q hx,
    TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- Flat Euclidean `ℍ^ι` has identically zero quaternionic orthogonal Ricci curvature. -/
public theorem quaternionicOrthogonalRicci_flatLeftQuat {ι : Type*} [Fintype ι]
    (x : PiLp 2 fun _ : ι ↦ ℍ) (v : TangentSpace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) x) :
    quaternionicOrthogonalRicci
      (SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
        (isHyperkahler_flatLeftQuatHypercomplex ι)) x v = 0 := by
  rw [quaternionicOrthogonalRicci_def, quaternionicSectionalCurvature_flatLeftQuat,
    TauCeti.Manifold.ricciTensor_leviCivitaConnection_model_space]
  simp

/-- Nonempty flat Euclidean `ℍ^ι` does not satisfy `Q ≥ c` for any positive `c`. -/
public theorem not_hasQuaternionicSectionalCurvatureGe_flatLeftQuat
    {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    ¬ HasQuaternionicSectionalCurvatureGe
      (SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
        (isHyperkahler_flatLeftQuatHypercomplex ι)) c := by
  intro hcQ
  let x₀ : PiLp 2 fun _ : ι ↦ ℍ := 0
  let e : PiLp 2 fun _ : ι ↦ ℍ := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℍ))
  let v : TangentSpace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) x₀ := (NormedSpace.fromTangentSpace x₀).symm e
  have hv : v ≠ 0 := fun h0 ↦ by
    have h1 := congrArg
      (fun u ↦ WithLp.ofLp (NormedSpace.fromTangentSpace x₀ u) (Classical.arbitrary ι)) h0
    simp [v, e] at h1
  have hle := hcQ x₀ v hv
  rw [quaternionicSectionalCurvature_flatLeftQuat] at hle
  linarith

/-- Nonempty flat Euclidean `ℍ^ι` does not satisfy `Ric^⊥_Q ≥ c` for any positive `c`. -/
public theorem not_hasQuaternionicOrthogonalRicciGe_flatLeftQuat
    {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} (hc : 0 < c) :
    ¬ HasQuaternionicOrthogonalRicciGe
      (SmoothHypercomplexStructure.IsHyperkahler.toQuaternionicKahlerStructure
        (isHyperkahler_flatLeftQuatHypercomplex ι)) c := by
  intro hcR
  let x₀ : PiLp 2 fun _ : ι ↦ ℍ := 0
  let e : PiLp 2 fun _ : ι ↦ ℍ := WithLp.toLp 2 (fun _ : ι ↦ (1 : ℍ))
  have he : e ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun u : PiLp 2 fun _ : ι ↦ ℍ ↦ WithLp.ofLp u (Classical.arbitrary ι)) h0
    simp [e] at h1
  have hpos : 0 < ‖e‖ := norm_pos_iff.mpr he
  let v : TangentSpace 𝓘(ℝ, PiLp 2 fun _ : ι ↦ ℍ) x₀ :=
    (NormedSpace.fromTangentSpace x₀).symm (‖e‖⁻¹ • e)
  have hv : ‖v‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    have hinner : ⟪v, v⟫ = 1 := by
      change ⟪NormedSpace.fromTangentSpace x₀ v, NormedSpace.fromTangentSpace x₀ v⟫ = 1
      dsimp [v]
      rw [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq,
        norm_inv_norm_smul hpos, one_pow]
    rw [hinner, Real.sqrt_one]
  have hle := hcR x₀ v hv
  rw [quaternionicOrthogonalRicci_flatLeftQuat] at hle
  linarith

end FlatSpaceModels

end PaperLib
end
