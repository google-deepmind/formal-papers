/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.LightConeBundle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Lorentzian Orthonormal Tetrads, Light Cone Measures, and Minkowski Spacetime

This module develops past-directed Lorentzian orthonormal frames on signature-`(n, 1)` spacetimes,
the induced tetrad homeomorphisms and reference measures on past light cone fibers, and explicit
`(n + 1)`-dimensional Minkowski spacetime models:

* Dimension constraint `LorentzianGeometry.finrank_eq_of_isLorentzianMetric` and existence of
  past-directed Lorentzian orthonormal frames (`LorentzianGeometry.LorentzOrthonormalFrame`,
  `LorentzianGeometry.exists_lorentzOrthonormalFrame`), basis expansions, dual covectors, and
  tetrad null vectors.
* Fiberwise tetrad homeomorphisms and measurable equivalences
  `LorentzianGeometry.LorentzOrthonormalFrame.tetradHomeomorph` and
  `LorentzianGeometry.LorentzOrthonormalFrame.tetradMeasurableEquiv` realizing
  `ℝ>0 × S^{n-1} ≃ₜ PLCB_x`.
* Canonical spherical surface measure `LorentzianGeometry.sphericalSurfaceMeasure` (with total
  area `4π` on `S²`), tetrad product measure `LorentzianGeometry.tetradProductMeasure`, and
  pushforward fiber measure `LorentzianGeometry.LorentzOrthonormalFrame.tetradMeasure`.
* `(n + 1)`-dimensional Minkowski spacetime (`LorentzianGeometry.MinkowskiSpace`,
  `LorentzianGeometry.minkowskiBilin`, `LorentzianGeometry.minkowskiMetric`,
  `LorentzianGeometry.minkowskiTimeOrientation`,
  `LorentzianGeometry.isLorentzianMetric_minkowskiMetric`,
  `LorentzianGeometry.minkowskiFrame`).

## Main declarations

* `LorentzianGeometry.finrank_eq_of_isLorentzianMetric`,
  `LorentzianGeometry.LorentzOrthonormalFrame`,
  `LorentzianGeometry.exists_lorentzOrthonormalFrame`,
  `LorentzianGeometry.LorentzOrthonormalFrame.basis`,
  `LorentzianGeometry.LorentzOrthonormalFrame.eq_sum_frame`,
  `LorentzianGeometry.LorentzOrthonormalFrame.dualTimelike`,
  `LorentzianGeometry.LorentzOrthonormalFrame.dualSpacelike`,
  `LorentzianGeometry.LorentzOrthonormalFrame.nullVector`,
  `LorentzianGeometry.LorentzOrthonormalFrame.covector_apply_nullVector`,
  `LorentzianGeometry.LorentzOrthonormalFrame.apply_nullVector_self`,
  `LorentzianGeometry.LorentzOrthonormalFrame.isPastLightlikeVector_nullVector`,
  `LorentzianGeometry.LorentzOrthonormalFrame.eq_nullVector_of_isPastLightlikeVector`
* `LorentzianGeometry.LorentzOrthonormalFrame.tetradHomeomorph`,
  `LorentzianGeometry.LorentzOrthonormalFrame.tetradMeasurableEquiv`,
  `LorentzianGeometry.sphericalSurfaceMeasure`,
  `LorentzianGeometry.sphericalSurfaceMeasure_univ_fin3`,
  `LorentzianGeometry.sphericalSurfaceMeasure_univ_fin3_toReal`,
  `LorentzianGeometry.tetradProductMeasure`,
  `LorentzianGeometry.LorentzOrthonormalFrame.tetradMeasure`,
  `LorentzianGeometry.LorentzOrthonormalFrame.integral_tetradMeasure`
* `LorentzianGeometry.MinkowskiSpace`, `LorentzianGeometry.minkowskiBilin`,
  `LorentzianGeometry.minkowskiMetric`, `LorentzianGeometry.minkowskiTimeOrientation`,
  `LorentzianGeometry.isLorentzianMetric_minkowskiMetric`, `LorentzianGeometry.minkowskiFrame`

## References

* José M. Isidro, Claudio F. Paganini, Alessandro Pesci, *Gravitation as a Statistical Theory on
  the Light Cone*, arXiv:2407.13317 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold Topology

namespace LorentzianGeometry

section LorentzTetrad
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A Lorentzian metric of signature `(n, 1)` on a nonempty manifold forces
`finrank ℝ E = n + 1`. -/
theorem finrank_eq_of_isLorentzianMetric {n : ℕ}
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (x : M) :
    Module.finrank ℝ E = n + 1 := by
  have hnd : (g x).toBilinForm.toQuadraticMap.Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.ext₂ fun u w ↦ g.apply_comm x w u)
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd
  have hsig : g.signature x = (n, 1) := (isLorentzianMetric_iff n g).1 hg x
  have hpos : sigPos (g x).toBilinForm.toQuadraticMap = n := by rw [← g.signature_fst x, hsig]
  have hneg : sigNeg (g x).toBilinForm.toQuadraticMap = 1 := by rw [← g.signature_snd x, hsig]
  have htop : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  rw [hpos, hneg, htop] at hsum
  exact hsum.symm

/-- A **past-directed Lorentzian orthonormal frame** at `x : M` of spatial dimension `n`:
a past-directed unit timelike vector `timelike` (`g_x(e₀, e₀) = -1`, `0 < g_x(τ x, e₀)`) and
`n` spacelike orthonormal vectors `spacelike i` orthogonal to `timelike`. -/
@[ext] structure LorentzOrthonormalFrame (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (τ : TimeOrientation g) (x : M) (n : ℕ) where
  /-- The past-directed unit timelike vector `e₀`. -/
  timelike : TangentSpace I x
  /-- The `n` spacelike unit vectors `e₁, ..., eₙ`. -/
  spacelike : Fin n → TangentSpace I x
  /-- Unit timelike normalization `g_x(e₀, e₀) = -1`. -/
  timelike_sq : g x timelike timelike = -1
  /-- Past-directedness `0 < g_x(τ x, e₀)`. -/
  timelike_past : 0 < g x (τ x) timelike
  /-- Orthogonality between `e₀` and `eᵢ`. -/
  timelike_ortho : ∀ i, g x timelike (spacelike i) = 0
  /-- Spatial orthonormality `g_x(eᵢ, eⱼ) = δ_{ij}`. -/
  spacelike_ortho : ∀ i j, g x (spacelike i) (spacelike j) = if i = j then 1 else 0

/-- Every point of a Lorentzian manifold of signature `(n, 1)` admits a past-directed Lorentzian
orthonormal frame. -/
theorem exists_lorentzOrthonormalFrame [FiniteDimensional ℝ E]
    {n : ℕ} {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (τ : TimeOrientation g) (x : M) :
    Nonempty (LorentzOrthonormalFrame g τ x n) := by
  let c : ℝ := Real.sqrt (-g x (τ x) (τ x))
  have hc_pos : 0 < c := Real.sqrt_pos.2 (neg_pos.2 (τ.timelike x))
  have hc_sq : c ^ 2 = -g x (τ x) (τ x) := Real.sq_sqrt (neg_pos.2 (τ.timelike x)).le
  let e₀ : TangentSpace I x := (-c⁻¹) • τ x
  have he₀_sq : g x e₀ e₀ = -1 := by
    simp only [e₀, map_smul, smul_apply, smul_eq_mul]
    rw [show (-c⁻¹) * ((-c⁻¹) * g x (τ x) (τ x)) = -(g x (τ x) (τ x) / (-c ^ 2)) by ring,
      hc_sq, neg_neg, div_self (τ.timelike x).ne]
  have he₀_past : 0 < g x (τ x) e₀ := by
    simp only [e₀, map_smul, smul_eq_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (inv_pos.2 hc_pos)) (τ.timelike x)
  let W : Submodule ℝ (TangentSpace I x) :=
    { carrier := {u | g x e₀ u = 0}
      add_mem' := fun ha hb ↦ by simp only [Set.mem_ofPred_eq, map_add] at *; linarith
      zero_mem' := by simp
      smul_mem' := fun r _ ha ↦ by
        simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul] at *; simp [ha] }
  let instCore : InnerProductSpace.Core ℝ W :=
    { inner := fun u v ↦ g x u.val v.val
      conj_inner_symm := fun u v ↦ by simp [g.apply_comm]
      re_inner_nonneg := fun u ↦
        hg.nonneg_of_ortho_timelike (by rw [he₀_sq]; norm_num) u.property
      definite := fun u hu ↦ Subtype.ext (by
        by_contra hne
        exact (hg.pos_of_ortho_timelike (by rw [he₀_sq]; norm_num) u.property hne).ne' hu)
      add_left := fun u v w ↦ by simp
      smul_left := fun r u v ↦ by simp }
  let _ : NormedAddCommGroup W := instCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ W := InnerProductSpace.ofCore instCore.toCore
  have hdimW : Module.finrank ℝ W = n := by
    let φ : TangentSpace I x →ₗ[ℝ] ℝ := (g x e₀).toLinearMap
    have hker : φ.ker = W := rfl
    have hsurj : Function.Surjective φ := fun r ↦ ⟨(-r) • e₀, by simp [φ, he₀_sq]⟩
    have hrt := LinearMap.finrank_range_add_finrank_ker φ
    have htop : Module.finrank ℝ (TangentSpace I x) = n + 1 :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq.trans
        (finrank_eq_of_isLorentzianMetric hg x)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hker, htop] at hrt
    omega
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdimW)
  refine ⟨⟨e₀, fun i ↦ (b i).val, he₀_sq, he₀_past, fun i ↦ (b i).property, fun i j ↦ ?_⟩⟩
  exact orthonormal_iff_ite.1 b.orthonormal i j

namespace LorentzOrthonormalFrame
variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {τ : TimeOrientation g} {x : M} {n : ℕ} (F : LorentzOrthonormalFrame g τ x n)

/-- The indexed family `Option (Fin n) → TangentSpace I x` of a Lorentzian orthonormal frame. -/
@[expose] def vec (α : Option (Fin n)) : TangentSpace I x := Option.elim α F.timelike F.spacelike

@[simp] theorem vec_none : F.vec none = F.timelike := rfl

@[simp] theorem vec_some (i : Fin n) : F.vec (some i) = F.spacelike i := rfl

/-- The vectors of a Lorentzian orthonormal frame are linearly independent. -/
theorem linearIndependent_vec : LinearIndependent ℝ F.vec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc α
  have hpair : ∀ β : Option (Fin n), g x (F.vec β) (∑ γ, c γ • F.vec γ) = 0 := fun β ↦ by
    rw [hc, map_zero]
  cases α with
  | none =>
    have h0 := hpair none
    rw [vec_none, map_sum, Fintype.sum_option] at h0
    simp only [vec_none, vec_some, map_smul, smul_eq_mul,
      F.timelike_sq, F.timelike_ortho, mul_zero, Finset.sum_const_zero, add_zero] at h0
    linarith
  | some i =>
    have hi := hpair (some i)
    rw [vec_some, map_sum, Fintype.sum_option] at hi
    simp only [vec_none, vec_some, map_smul, smul_eq_mul,
      g.apply_comm x (F.spacelike i) F.timelike, F.timelike_ortho, mul_zero, zero_add,
      F.spacelike_ortho, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
    exact hi

/-- The basis of `TangentSpace I x` formed by a Lorentzian orthonormal frame on a signature
`(n, 1)` manifold. -/
def basis (hg : IsLorentzianMetric n g) :
    Module.Basis (Option (Fin n)) ℝ (TangentSpace I x) :=
  basisOfLinearIndependentOfCardEqFinrank F.linearIndependent_vec (by
    have htop : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E :=
      (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
    rw [Fintype.card_option, Fintype.card_fin, htop, finrank_eq_of_isLorentzianMetric hg x])

@[simp] theorem basis_apply (hg : IsLorentzianMetric n g) (α : Option (Fin n)) :
    F.basis hg α = F.vec α := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Lorentzian orthonormal frame expansion of an arbitrary tangent vector `v : TangentSpace I x`. -/
theorem eq_sum_frame (hg : IsLorentzianMetric n g) (v : TangentSpace I x) :
    v = (-g x F.timelike v) • F.timelike + ∑ i, g x (F.spacelike i) v • F.spacelike i := by
  let b := F.basis hg
  have hrepr : ∀ α : Option (Fin n),
      b.repr v α = Option.elim α (-g x F.timelike v) (fun i ↦ g x (F.spacelike i) v) := by
    have hsum : v = ∑ γ, b.repr v γ • b γ := (b.sum_repr v).symm
    intro α
    cases α with
    | none =>
      have h0 : g x F.timelike v = g x F.timelike (∑ γ, b.repr v γ • b γ) :=
        congrArg (g x F.timelike) hsum
      rw [map_sum, Fintype.sum_option] at h0
      simp only [b, basis_apply, vec_none, vec_some, map_smul, smul_eq_mul,
        F.timelike_sq, F.timelike_ortho, mul_zero, Finset.sum_const_zero, add_zero] at h0
      change ((F.basis hg).repr v) none = -g x F.timelike v
      linarith
    | some i =>
      have hi : g x (F.spacelike i) v = g x (F.spacelike i) (∑ γ, b.repr v γ • b γ) :=
        congrArg (g x (F.spacelike i)) hsum
      rw [map_sum, Fintype.sum_option] at hi
      simp only [b, basis_apply, vec_none, vec_some, map_smul, smul_eq_mul,
        g.apply_comm x (F.spacelike i) F.timelike, F.timelike_ortho, mul_zero, zero_add,
        F.spacelike_ortho, mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      exact hi.symm
  conv_lhs => rw [← b.sum_repr v]
  rw [Fintype.sum_option]
  simp_rw [hrepr]
  simp only [b, basis_apply, vec_none, vec_some]
  rfl

/-- The dual timelike covector `e⁰ = -g_x(e₀, ·)` satisfying `e⁰(e₀) = 1` and `e⁰(eᵢ) = 0`. -/
@[expose] def dualTimelike : TangentSpace I x →L[ℝ] ℝ :=
  -(g x F.timelike)

/-- The dual spacelike covector `eⁱ = g_x(eᵢ, ·)` satisfying `eⁱ(e₀) = 0` and `eⁱ(eⱼ) = δᵢⱼ`. -/
@[expose] def dualSpacelike (i : Fin n) : TangentSpace I x →L[ℝ] ℝ :=
  g x (F.spacelike i)

theorem dualTimelike_apply (v : TangentSpace I x) : F.dualTimelike v = -g x F.timelike v := rfl

theorem dualSpacelike_apply (i : Fin n) (v : TangentSpace I x) :
    F.dualSpacelike i v = g x (F.spacelike i) v := rfl

@[simp] theorem dualTimelike_timelike : F.dualTimelike F.timelike = 1 := by
  simp [dualTimelike_apply, F.timelike_sq]

@[simp] theorem dualTimelike_spacelike (i : Fin n) : F.dualTimelike (F.spacelike i) = 0 := by
  simp [dualTimelike_apply, F.timelike_ortho i]

@[simp] theorem dualSpacelike_timelike (i : Fin n) : F.dualSpacelike i F.timelike = 0 := by
  rw [dualSpacelike_apply, g.apply_comm, F.timelike_ortho i]

@[simp] theorem dualSpacelike_spacelike (i j : Fin n) :
    F.dualSpacelike i (F.spacelike j) = if i = j then 1 else 0 :=
  F.spacelike_ortho i j

/-- The null vector `λ • (e₀ + ∑ i, k i • eᵢ)` determined by `λ : ℝ` and `k ∈ ℝⁿ`. -/
@[expose] def nullVector (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) : TangentSpace I x :=
  lam • (F.timelike + ∑ i, k i • F.spacelike i)

theorem nullVector_def (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    F.nullVector lam k = lam • (F.timelike + ∑ i, k i • F.spacelike i) := rfl

/-- Pairing of `e₀` with `nullVector lam k`. -/
@[simp] theorem apply_timelike_nullVector (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    g x F.timelike (F.nullVector lam k) = -lam := by
  simp only [nullVector_def, map_smul, map_add, map_sum, smul_eq_mul, F.timelike_sq,
    F.timelike_ortho, mul_zero, Finset.sum_const_zero, add_zero, mul_neg, mul_one]

/-- Pairing of `eᵢ` with `nullVector lam k`. -/
@[simp] theorem apply_spacelike_nullVector (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    g x (F.spacelike i) (F.nullVector lam k) = lam * k i := by
  simp only [nullVector_def, map_smul, map_add, map_sum, smul_eq_mul,
    g.apply_comm x (F.spacelike i) F.timelike, F.timelike_ortho, zero_add,
    F.spacelike_ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

@[simp] theorem dualTimelike_nullVector (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    F.dualTimelike (F.nullVector lam k) = lam := by simp [dualTimelike_apply]

@[simp] theorem dualSpacelike_nullVector (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    F.dualSpacelike i (F.nullVector lam k) = lam * k i := by simp [dualSpacelike_apply]

/-- Expansion of any covector `η : TangentSpace I x →L[ℝ] ℝ` evaluated on `F.nullVector lam k`. -/
theorem covector_apply_nullVector (η : TangentSpace I x →L[ℝ] ℝ)
    (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    η (F.nullVector lam k) = lam * (η F.timelike + ∑ i, k i * η (F.spacelike i)) := by
  simp only [nullVector_def, map_smul, map_add, map_sum, smul_eq_mul]

/-- Quadratic norm of `nullVector lam k` in terms of `‖k‖²`. -/
theorem apply_nullVector_self (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    g x (F.nullVector lam k) (F.nullVector lam k) = lam ^ 2 * (‖k‖ ^ 2 - 1) := by
  have hnorm : ‖k‖ ^ 2 = ∑ i : Fin n, k i * k i := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  simp only [nullVector_def, map_smul, map_add, map_sum, smul_apply, add_apply, sum_apply,
    smul_eq_mul, F.timelike_sq, F.timelike_ortho, g.apply_comm x _ F.timelike, F.spacelike_ortho,
    mul_ite, mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum : ∑ i : Fin n, k i * (lam * k i) = lam * ∑ i : Fin n, k i * k i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, ← hnorm]
  ring

/-- For `0 < λ` and `‖k‖ = 1`, `F.nullVector λ k` is past-pointing lightlike. -/
theorem isPastLightlikeVector_nullVector [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric n g) {lam : ℝ} (hlam : 0 < lam)
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    Lorentzian.IsPastLightlikeVector τ x (F.nullVector lam k) := by
  rw [mem_sphere_zero_iff_norm] at hk
  rw [Lorentzian.isPastLightlikeVector_iff]
  refine ⟨?_, ?_⟩
  · rw [F.apply_nullVector_self, hk, one_pow, sub_self, mul_zero]
  · have h3 : g x (F.nullVector lam k) (F.nullVector lam k) = 0 := by
      rw [F.apply_nullVector_self, hk, one_pow, sub_self, mul_zero]
    have hcausal : IsCausalVector g x (F.nullVector lam k) :=
      (isCausalVector_iff g x (F.nullVector lam k)).2 ⟨h3.le, fun heq ↦ by
        have hlt := F.apply_timelike_nullVector lam k
        rw [heq, map_zero] at hlt
        linarith⟩
    rcases hg.isFutureCausalVector_or_neg τ hcausal with ⟨hf, _⟩ | ⟨hb, _⟩
    · exfalso
      have he₀_past : IsPastCausalVector τ x F.timelike :=
        (isPastCausalVector_iff τ x F.timelike).2 ⟨by rw [F.timelike_sq]; norm_num, F.timelike_past⟩
      have hneg := hg.apply_nonpos_of_isFutureCausalVector hf
        ((isPastCausalVector_iff_isFutureCausalVector_neg τ x F.timelike).1 he₀_past)
      have hlt : g x F.timelike (F.nullVector lam k) = -lam := F.apply_timelike_nullVector lam k
      rw [g.apply_comm] at hlt
      simp only [map_neg] at hneg
      linarith
    · have hpos := ((isFutureCausalVector_iff τ x (-F.nullVector lam k)).1 hb).2
      simp only [map_neg] at hpos
      linarith

/-- Every past-pointing lightlike vector expands in a Lorentzian frame with `0 < λ` and
`k ∈ S^{n-1}`. -/
theorem eq_nullVector_of_isPastLightlikeVector [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric n g) {v : TangentSpace I x}
    (hv : Lorentzian.IsPastLightlikeVector τ x v) :
    0 < -g x F.timelike v ∧
      (WithLp.equiv 2 (Fin n → ℝ)).symm
        (fun i ↦ g x (F.spacelike i) v / (-g x F.timelike v)) ∈
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∧
      v = F.nullVector (-g x F.timelike v)
        ((WithLp.equiv 2 (Fin n → ℝ)).symm
          (fun i ↦ g x (F.spacelike i) v / (-g x F.timelike v))) := by
  let lam : ℝ := -g x F.timelike v
  have hlam : 0 < lam := by
    have hlt := apply_lt_zero_of_isPastTimelike_of_isPastCausal hg
      (by rw [F.timelike_sq]; norm_num) F.timelike_past
      (IsPastLightlikeVector.isPastCausalVector hv)
    exact neg_pos.2 hlt
  let k : EuclideanSpace ℝ (Fin n) :=
    (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i ↦ g x (F.spacelike i) v / lam)
  have hveq : v = F.nullVector lam k := by
    conv_lhs => rw [F.eq_sum_frame hg v]
    simp only [nullVector_def, smul_add, Finset.smul_sum, smul_smul, lam, k]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (g x (F.spacelike i) v) • F.spacelike i =
      ((-g x F.timelike v) * (g x (F.spacelike i) v / (-g x F.timelike v))) • F.spacelike i
    have hne : (-g x F.timelike v) ≠ 0 := hlam.ne'
    rw [mul_div_cancel₀ _ hne]
  have hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : g x v v = lam ^ 2 * (‖k‖ ^ 2 - 1) := by
      conv_lhs => rw [hveq]
      exact F.apply_nullVector_self lam k
    rw [((Lorentzian.isPastLightlikeVector_iff τ x v).1 hv).1] at hsq
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam.ne'
    have hsub : ‖k‖ ^ 2 - 1 = 0 := (mul_eq_zero.1 hsq.symm).resolve_left hlam2
    have hprod : (‖k‖ - 1) * (‖k‖ + 1) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right (by linarith [norm_nonneg k]))
  exact ⟨hlam, hk, hveq⟩

/-- Explicit homeomorphism `ℝ>0 × S^{n-1} ≃ₜ PLCB_x` induced by a past-directed Lorentzian
orthonormal frame. -/
@[expose] def tetradHomeomorph [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g) :
    (Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
      PastLightConeFiber τ x where
  toFun q := ⟨F.nullVector q.1.val q.2.val, F.isPastLightlikeVector_nullVector hg q.1.property
      q.2.property⟩
  invFun v :=
    let h := F.eq_nullVector_of_isPastLightlikeVector hg v.property
    ⟨⟨-g x F.timelike v.val, h.1⟩,
      ⟨(WithLp.equiv 2 (Fin n → ℝ)).symm
        (fun i ↦ g x (F.spacelike i) v.val / (-g x F.timelike v.val)), h.2.1⟩⟩
  left_inv q := by
    rcases q with ⟨⟨lam, hlam⟩, ⟨k, hk⟩⟩
    ext
    · simp only [F.apply_timelike_nullVector, neg_neg]
    · change g x (F.spacelike _) (F.nullVector lam k) /
        (-g x F.timelike (F.nullVector lam k)) = k _
      rw [F.apply_spacelike_nullVector, F.apply_timelike_nullVector, neg_neg,
        mul_div_cancel_left₀ _ hlam.ne']
  right_inv v := by
    ext
    exact (F.eq_nullVector_of_isPastLightlikeVector hg v.property).2.2.symm
  continuous_toFun := by
    rw [continuous_induced_rng]
    have h1 : Continuous (fun q : Set.Ioi (0 : ℝ) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ q.1.val) :=
      continuous_subtypeVal.comp continuous_fst
    have hk : Continuous (fun q : Set.Ioi (0 : ℝ) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ (q.2.val : EuclideanSpace ℝ (Fin n))) :=
      continuous_subtypeVal.comp continuous_snd
    have hsum : Continuous (fun q : Set.Ioi (0 : ℝ) ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          F.timelike + ∑ i, (q.2.val : EuclideanSpace ℝ (Fin n)) i • F.spacelike i) := by
      refine continuous_const.add ?_
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).comp hk).smul
          continuous_const).add ih
    exact h1.smul hsum
  continuous_invFun := by
    have hlam : Continuous (fun v : PastLightConeFiber τ x ↦ -g x F.timelike v.val) :=
      ((g x F.timelike).continuous.comp continuous_induced_dom).neg
    refine Continuous.prodMk (Continuous.subtype_mk hlam _) ?_
    rw [continuous_induced_rng]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp ?_
    refine continuous_pi fun i ↦ ?_
    have hi : Continuous (fun v : PastLightConeFiber τ x ↦ g x (F.spacelike i) v.val) :=
      (g x (F.spacelike i)).continuous.comp continuous_induced_dom
    exact hi.div hlam fun v ↦ (F.eq_nullVector_of_isPastLightlikeVector hg v.property).1.ne'

@[simp] theorem tetradHomeomorph_apply [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g)
    (lam : Set.Ioi (0 : ℝ)) (k : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (F.tetradHomeomorph hg (lam, k)).val = F.nullVector lam.val k.val := rfl

@[simp] theorem tetradHomeomorph_symm_apply_fst [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric n g) (v : PastLightConeFiber τ x) :
    ((F.tetradHomeomorph hg).symm v).1.val = -g x F.timelike v.val := rfl

@[simp] theorem tetradHomeomorph_symm_apply_snd [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric n g) (v : PastLightConeFiber τ x) (i : Fin n) :
    (((F.tetradHomeomorph hg).symm v).2.val : EuclideanSpace ℝ (Fin n)) i =
      g x (F.spacelike i) v.val / (-g x F.timelike v.val) := rfl

/-- Measurable equivalence `ℝ>0 × S^{n-1} ≃ᵐ PLCB_x` induced by `F.tetradHomeomorph hg`. -/
@[expose] def tetradMeasurableEquiv [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g) :
    (Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ᵐ
      PastLightConeFiber τ x :=
  (F.tetradHomeomorph hg).toMeasurableEquiv

@[simp] theorem coe_tetradMeasurableEquiv [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g) :
    (F.tetradMeasurableEquiv hg : _ → _) = F.tetradHomeomorph hg := rfl

@[simp] theorem coe_tetradMeasurableEquiv_symm [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric n g) :
    ((F.tetradMeasurableEquiv hg).symm : _ → _) = (F.tetradHomeomorph hg).symm := rfl

end LorentzOrthonormalFrame

/-- Canonical spherical surface measure on the unit sphere `S^{n-1} ⊆ ℝⁿ`. -/
@[expose] def sphericalSurfaceMeasure (n : ℕ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

instance instIsFiniteMeasureSphericalSurfaceMeasure (n : ℕ) :
    IsFiniteMeasure (sphericalSurfaceMeasure n) := by
  rw [sphericalSurfaceMeasure]; infer_instance

instance instIsOpenPosMeasureSphericalSurfaceMeasure (n : ℕ) :
    Measure.IsOpenPosMeasure (sphericalSurfaceMeasure n) := by
  rw [sphericalSurfaceMeasure]; infer_instance

/-- The total surface measure of the unit 2-sphere `S² ⊆ ℝ³` is `4π`. -/
theorem sphericalSurfaceMeasure_univ_fin3 :
    sphericalSurfaceMeasure 3 Set.univ = ENNReal.ofReal (4 * Real.pi) := by
  rw [sphericalSurfaceMeasure, TauCeti.toSphere_volume_apply_univ,
    finrank_euclideanSpace_fin, Nat.cast_ofNat]
  congr 1
  have hG : Real.Gamma ((3 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG, hp]
  field_simp
  ring

/-- The real-valued total surface area of the unit 2-sphere `S² ⊆ ℝ³` is `4π`. -/
theorem sphericalSurfaceMeasure_univ_fin3_toReal :
    (sphericalSurfaceMeasure 3 Set.univ).toReal = 4 * Real.pi := by
  rw [sphericalSurfaceMeasure_univ_fin3, ENNReal.toReal_ofReal (by positivity)]

/-- Canonical product measure `dλ dΩ` on `ℝ>0 × S^{n-1}`. -/
@[expose] def tetradProductMeasure (n : ℕ) :
    Measure (Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  (Measure.comap Subtype.val (volume : Measure ℝ)).prod (sphericalSurfaceMeasure n)

theorem tetradProductMeasure_def (n : ℕ) :
    tetradProductMeasure n =
      (Measure.comap Subtype.val (volume : Measure ℝ)).prod (sphericalSurfaceMeasure n) := rfl

/-- Canonical tetrad reference measure on the past light cone fiber `PLCB_x`, induced from
`dλ dΩ` via `F.tetradHomeomorph hg`. -/
@[expose] def LorentzOrthonormalFrame.tetradMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {n : ℕ} (F : LorentzOrthonormalFrame g τ x n)
    [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g) :
    Measure (PastLightConeFiber τ x) :=
  (tetradProductMeasure n).map (F.tetradHomeomorph hg)

theorem LorentzOrthonormalFrame.tetradMeasure_def
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {n : ℕ} (F : LorentzOrthonormalFrame g τ x n)
    [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g) :
    F.tetradMeasure hg = (tetradProductMeasure n).map (F.tetradHomeomorph hg) := rfl

/-- Pushing forward `tetradProductMeasure n` along `F.tetradHomeomorph hg` computes integrals over
`F.tetradMeasure hg`. -/
theorem LorentzOrthonormalFrame.integral_tetradMeasure
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {τ : TimeOrientation g} {x : M} {n : ℕ} (F : LorentzOrthonormalFrame g τ x n)
    [FiniteDimensional ℝ E] (hg : IsLorentzianMetric n g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : PastLightConeFiber τ x → V) :
    ∫ v, f v ∂F.tetradMeasure hg =
      ∫ q : Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        f (F.tetradHomeomorph hg q) ∂tetradProductMeasure n :=
  (F.tetradHomeomorph hg).measurableEmbedding.integral_map f

end LorentzTetrad

section MinkowskiModel

/-- Underlying manifold type `ℝ × ℝⁿ` for `(n + 1)`-dimensional Minkowski spacetime. -/
abbrev MinkowskiSpace (n : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin n)

/-- Minkowski bilinear form `g((t₁, x₁), (t₂, x₂)) = ⟪x₁, x₂⟫ - t₁ t₂` of signature `(n, 1)`. -/
@[expose] def minkowskiBilin (n : ℕ) : MinkowskiSpace n →L[ℝ] MinkowskiSpace n →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun p ↦
        { toFun := fun q ↦ inner ℝ p.2 q.2 - p.1 * q.1
          map_add' := fun q₁ q₂ ↦ by simp only [Prod.snd_add, inner_add_right, Prod.fst_add]; ring
          map_smul' := fun r q ↦ by
            simp only [Prod.smul_snd, real_inner_smul_right, Prod.smul_fst, smul_eq_mul,
              RingHom.id_apply]; ring }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by
        simp only [Prod.snd_add, inner_add_left, Prod.fst_add, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.add_apply]; ring
      map_smul' := fun r p ↦ LinearMap.ext fun q ↦ by
        simp only [Prod.smul_snd, real_inner_smul_left, Prod.smul_fst, smul_eq_mul,
          LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]; ring }
    2 fun p q ↦ by
      have h1 : |inner ℝ p.2 q.2| ≤ ‖p.2‖ * ‖q.2‖ := abs_real_inner_le_norm p.2 q.2
      calc ‖inner ℝ p.2 q.2 - p.1 * q.1‖
          ≤ |inner ℝ p.2 q.2| + |p.1 * q.1| := by simpa only [Real.norm_eq_abs] using abs_sub _ _
        _ ≤ ‖p.2‖ * ‖q.2‖ + ‖p.1‖ * ‖q.1‖ := by
          rw [abs_mul]
          exact add_le_add h1 (mul_le_mul (le_refl _) (le_refl _) (abs_nonneg _) (abs_nonneg _))
        _ ≤ ‖p‖ * ‖q‖ + ‖p‖ * ‖q‖ :=
          add_le_add (mul_le_mul (norm_snd_le p) (norm_snd_le q) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (norm_fst_le p) (norm_fst_le q) (norm_nonneg _) (norm_nonneg _))
        _ = 2 * ‖p‖ * ‖q‖ := by ring

@[simp] theorem minkowskiBilin_apply (n : ℕ) (p q : MinkowskiSpace n) :
    minkowskiBilin n p q = inner ℝ p.2 q.2 - p.1 * q.1 := rfl

private theorem minkowskiBilin_left_ortho (n : ℕ) (v : MinkowskiSpace n)
    (hv : ∀ w : MinkowskiSpace n, minkowskiBilin n v w = 0) : v = 0 := by
  have h1 : v.1 = 0 := by
    have h := hv ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
    simp only [minkowskiBilin_apply, inner_zero_right, mul_one, zero_sub, neg_eq_zero] at h
    exact h
  have h2 : v.2 = 0 := by
    ext i
    have h := hv ((0 : ℝ), EuclideanSpace.basisFun (Fin n) ℝ i)
    simp only [minkowskiBilin_apply, mul_zero, sub_zero,
      EuclideanSpace.inner_basisFun_real] at h
    exact h
  exact Prod.ext h1 h2

/-- The smooth Minkowski metric of signature `(n, 1)` on `ℝ × ℝⁿ`. -/
@[expose] def minkowskiMetric (n : ℕ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, MinkowskiSpace n)) (M := MinkowskiSpace n) where
  toContMDiffSection :=
    { toFun := fun x : MinkowskiSpace n ↦
        (minkowskiBilin n :
          TangentSpace 𝓘(ℝ, MinkowskiSpace n) x →L[ℝ]
            TangentSpace 𝓘(ℝ, MinkowskiSpace n) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := minkowskiBilin n)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ by
            refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
            let b : TangentSpace 𝓘(ℝ, MinkowskiSpace n) x →L[ℝ]
                TangentSpace 𝓘(ℝ, MinkowskiSpace n) x →L[ℝ] ℝ := minkowskiBilin n
            change ((trivializationAt (MinkowskiSpace n →L[ℝ] MinkowskiSpace n →L[ℝ] ℝ)
              (fun y ↦ TangentSpace 𝓘(ℝ, MinkowskiSpace n) y →L[ℝ]
                TangentSpace 𝓘(ℝ, MinkowskiSpace n) y →L[ℝ] ℝ) x₀)
              ⟨x, b⟩).2 v w = minkowskiBilin n v w
            simp only [hom_trivializationAt_apply]
            rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
            simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
              LinearMap.id_apply]
            have hsymm (u : MinkowskiSpace n) :
                (trivializationAt (MinkowskiSpace n)
                  (TangentSpace 𝓘(ℝ, MinkowskiSpace n)) x₀).symm x u = u := by
              have h := (trivializationAt (MinkowskiSpace n)
                (TangentSpace 𝓘(ℝ, MinkowskiSpace n)) x₀).symm_apply_apply_mk
                (by simp : x ∈ (trivializationAt (MinkowskiSpace n)
                  (TangentSpace 𝓘(ℝ, MinkowskiSpace n)) x₀).baseSet)
                (u : TangentSpace 𝓘(ℝ, MinkowskiSpace n) x)
              rwa [trivializationAt_model_space_apply] at h
            rw [hsymm v, hsymm w]; rfl }
  symm _ := ⟨fun v w ↦ by
    have hv : ∀ a b : MinkowskiSpace n, minkowskiBilin n a b = minkowskiBilin n b a :=
      fun a b ↦ by simp only [minkowskiBilin_apply, real_inner_comm, mul_comm]
    exact hv v w⟩
  nondegenerate _ :=
    ⟨fun v hv ↦ (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) _).injective (by
       rw [map_zero]
       exact minkowskiBilin_left_ortho n _ fun w ↦
         hv ((tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) _).symm w)),
     fun v hv ↦ (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) _).injective (by
       rw [map_zero]
       exact minkowskiBilin_left_ortho n _ fun w ↦ by
         rw [minkowskiBilin_apply, real_inner_comm, mul_comm]
         exact hv ((tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) _).symm w))⟩

@[simp] theorem minkowskiMetric_apply (n : ℕ) (x : MinkowskiSpace n)
    (v w : TangentSpace 𝓘(ℝ, MinkowskiSpace n) x) :
    minkowskiMetric n x v w =
      inner ℝ (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x v).2
          (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x w).2 -
        (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x v).1 *
          (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x w).1 := rfl

/-- Standard future-directed time orientation `∂_t = (1, 0)` on `(n + 1)`-dimensional Minkowski
spacetime. -/
@[expose] def minkowskiTimeOrientation (n : ℕ) : TimeOrientation (minkowskiMetric n) where
  timeField :=
    { toFun := fun x : MinkowskiSpace n ↦
        (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).symm (1, 0)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (contMDiffAt_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ by
            change ((trivializationAt (MinkowskiSpace n)
              (TangentSpace 𝓘(ℝ, MinkowskiSpace n)) x₀)
              ⟨x, (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).symm (1, 0)⟩).2 =
              ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))
            rw [trivializationAt_model_space_apply]; rfl) }
  timelike x := by
    rw [minkowskiMetric_apply]
    change inner ℝ (0 : EuclideanSpace ℝ (Fin n)) 0 - (1 : ℝ) * 1 < 0; norm_num

@[simp] theorem minkowskiTimeOrientation_cast (n : ℕ) (x : MinkowskiSpace n) :
    tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x (minkowskiTimeOrientation n x) = (1, 0) := rfl

/-- `(n + 1)`-dimensional Minkowski spacetime has Lorentzian signature `(n, 1)`. -/
theorem isLorentzianMetric_minkowskiMetric (n : ℕ) :
    IsLorentzianMetric n (minkowskiMetric n) := by
  rw [isLorentzianMetric_iff]
  intro x
  let Qpos : QuadraticForm ℝ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun u ↦ ∑ i, u i ^ 2
      toFun_smul := fun a u ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      exists_companion' := ⟨
        { toFun := fun u ↦
            { toFun := fun w ↦ 2 * inner ℝ u w
              map_add' := fun w₁ w₂ ↦ by rw [inner_add_right]; ring
              map_smul' := fun r w ↦ by
                change 2 * inner ℝ u (r • w) = _
                rw [real_inner_smul_right]; simp only [RingHom.id_apply]; ring }
          map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
            simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
            rw [inner_add_left]; ring
          map_smul' := fun r u ↦ LinearMap.ext fun w ↦ by
            simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
              RingHom.id_apply]
            rw [real_inner_smul_left]; ring },
        fun u w ↦ by
          dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
          simp only [PiLp.add_apply, add_sq, Finset.sum_add_distrib]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          simp only [star_trivial, Finset.mul_sum]
          have hmul : ∑ i : Fin n, 2 * u i * w i = ∑ i : Fin n, 2 * (w i * u i) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hmul]; ring⟩ }
  let Qneg : QuadraticForm ℝ ℝ := -(QuadraticMap.sq (R := ℝ))
  let Q₀ : QuadraticForm ℝ (MinkowskiSpace n) := Qneg.prod Qpos
  have hmap : ∀ v : TangentSpace 𝓘(ℝ, MinkowskiSpace n) x,
      Q₀ ((tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).toLinearEquiv v) =
        (minkowskiMetric n x).toBilinForm.toQuadraticMap v := fun v ↦ by
    let w : MinkowskiSpace n := tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x v
    have hQpos : Qpos w.2 = ∑ i, w.2 i ^ 2 := rfl
    have hsq : (∑ i : Fin n, w.2 i ^ 2) = ∑ i : Fin n, w.2 i * w.2 i :=
      Finset.sum_congr rfl fun i _ ↦ sq (w.2 i)
    change Q₀ w = minkowskiMetric n x v v
    rw [minkowskiMetric_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    dsimp only [Q₀, Qneg]
    rw [QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply, hQpos, hsq]
    simp only [star_trivial]; ring
  let e : (minkowskiMetric n x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).toLinearEquiv
      map_app' := hmap }
  have hpos_pd : Qpos.PosDef := fun u hu ↦ by
    obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (by ext i; exact h i)
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (u j)) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have hpos_iff := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qpos).mp hpos_pd
  have hpos_pos : sigPos Qpos = n := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qpos
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hpos_iff.2)
    rw [hpos_iff.1, finrank_euclideanSpace_fin] at hsum; omega
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hsq_pd : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hsq_iff := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hsq_pd
  have hpos_sq : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hsq_iff.2)
    rw [hsq_iff.1, Module.finrank_self] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, sigPos_neg, hsq_iff.1, hpos_pos, zero_add]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, sigNeg_neg, hpos_sq, hpos_iff.1, add_zero]

/-- The standard past-directed Lorentzian orthonormal frame at any point `x` of Minkowski space:
`e₀ = (-1, 0)` and `eᵢ = (0, δᵢ)`. -/
@[expose] def minkowskiFrame (n : ℕ) (x : MinkowskiSpace n) :
    LorentzOrthonormalFrame (minkowskiMetric n) (minkowskiTimeOrientation n) x n where
  timelike := (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).symm (-1, 0)
  spacelike i := (tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x).symm
    (0, EuclideanSpace.single i (1 : ℝ))
  timelike_sq := by rw [minkowskiMetric_apply, ContinuousLinearEquiv.apply_symm_apply]; simp
  timelike_past := by
    rw [minkowskiMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
      minkowskiTimeOrientation_cast]; simp
  timelike_ortho i := by
    rw [minkowskiMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]; simp
  spacelike_ortho i j := by
    rw [minkowskiMetric_apply, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.inner_single_left]
    simp [PiLp.single_apply]

@[simp] theorem minkowskiFrame_timelike_cast (n : ℕ) (x : MinkowskiSpace n) :
    tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x (minkowskiFrame n x).timelike = (-1, 0) := rfl

@[simp] theorem minkowskiFrame_spacelike_cast (n : ℕ) (x : MinkowskiSpace n) (i : Fin n) :
    tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x ((minkowskiFrame n x).spacelike i) =
      (0, EuclideanSpace.single i 1) := rfl

@[simp] theorem minkowskiFrame_nullVector_cast (n : ℕ) (x : MinkowskiSpace n)
    (lam : ℝ) (k : EuclideanSpace ℝ (Fin n)) :
    tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace n) x ((minkowskiFrame n x).nullVector lam k) =
      (-lam, lam • k) := by
  rw [LorentzOrthonormalFrame.nullVector_def, map_smul, map_add, map_sum,
    minkowskiFrame_timelike_cast]
  simp_rw [map_smul, minkowskiFrame_spacelike_cast]
  refine Prod.ext ?_ ?_
  · have hsum : (∑ i : Fin n, (k i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))).1 = 0 := by
      change LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))
        (∑ i : Fin n, k i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) = 0
      rw [map_sum]; simp
    simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, hsum, add_zero, mul_neg, mul_one]
  · have hsum : (∑ i : Fin n, (k i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)))).2 = k := by
      change LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))
        (∑ i : Fin n, k i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) = k
      rw [map_sum]; apply (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).injective
      rw [map_sum]; ext j; simp [Pi.single_apply]
    simp only [Prod.smul_snd, Prod.snd_add, hsum, zero_add]

end MinkowskiModel
end LorentzianGeometry
end
