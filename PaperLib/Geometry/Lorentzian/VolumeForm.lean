/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import TauCeti.Geometry.Manifold.Orientation.TopForm

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Multilinear.Basis
import TauCeti.LinearAlgebra.Orientation.Basis
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Metric Volume Form and Musical Flat One-Forms on Pseudo-Riemannian Manifolds

This module constructs, under standard Lean axioms, the canonical smooth top-degree metric volume
form `Lorentzian.metricVolumeForm` on an oriented smooth manifold equipped with a smooth
symmetric nondegenerate metric, together with algebraic exterior-power dualities, musical flat
1-forms `Lorentzian.flatForm`, and explicit wedge-product evaluation formulas.

## Main declarations

* `Lorentzian.continuousAlternatingLinearEquiv`, `Lorentzian.topFormVolumeEquiv`,
  `Lorentzian.bilinFormExteriorEquiv`, `Lorentzian.oneFormOfLinear`:
  linear equivalences between exterior powers and continuous alternating forms induced by top
  forms and nondegenerate bilinear forms.
* `Lorentzian.tetrad_linearIndependent`: biorthogonality and linear independence of a
  four-dimensional Lorentzian null tetrad `(s, l, α, n)`.
* `Lorentzian.metricVolumeFormAt`, `Lorentzian.metricVolumeForm`,
  `Lorentzian.metricVolumeForm_apply_of_orientation`, `Lorentzian.metricVolumeForm_ne_zero`,
  `Lorentzian.metricVolumeForm_tetrad_sq`:
  the canonical smooth metric volume form on an oriented nondegenerate manifold and its unit-square
  evaluation on four-dimensional Lorentzian null tetrads.
* `Lorentzian.flatOneFormAt`, `Lorentzian.flatForm`, `Lorentzian.wedge_flat_eq_pairedWedge`,
  `Lorentzian.wedge_two_one_apply`, `Lorentzian.wedge_one_two_apply`:
  musical flat 1-forms of tangent vectors and smooth vector fields, and three-vector evaluations of
  wedge products of 1-forms and 2-forms.

## References

* Govind Menon, Rakshak Adhikari, *Further Results on Null and Force-free Electromagnetic
  Fields*, arXiv:2603.14046 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Lorentzian

open Bundle Filter Module Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Algebraic Exterior-Power Equivalences and Null Tetrad Independence -/

section AlgebraicExterior

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]

/-- Linear equivalence between continuous alternating `k`-forms on `V` and linear functionals on
`⋀[ℝ]^k V`. -/
def continuousAlternatingLinearEquiv (k : ℕ) :
    (V [⋀^Fin k]→L[ℝ] ℝ) ≃ₗ[ℝ] (⋀[ℝ]^k V →ₗ[ℝ] ℝ) :=
  AlternatingMap.toContinuousAlternatingMap.symm.trans exteriorPower.alternatingMapLinearEquiv

@[simp]
theorem continuousAlternatingLinearEquiv_apply_ιMulti (k : ℕ)
    (f : V [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → V) :
    continuousAlternatingLinearEquiv k f (exteriorPower.ιMulti ℝ k v) = f v := by
  simp [continuousAlternatingLinearEquiv]

@[simp]
theorem continuousAlternatingLinearEquiv_symm_apply (k : ℕ)
    (F : ⋀[ℝ]^k V →ₗ[ℝ] ℝ) (v : Fin k → V) :
    (continuousAlternatingLinearEquiv k).symm F v = F (exteriorPower.ιMulti ℝ k v) := by
  simp [continuousAlternatingLinearEquiv]

/-- Top-degree exterior power trivialization induced by a nonzero continuous top form `Ω`. -/
def topFormVolumeEquiv {n : ℕ} (hn : Module.finrank ℝ V = n)
    (Ω : V [⋀^Fin n]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) :
    ⋀[ℝ]^(Module.finrank ℝ V) V ≃ₗ[ℝ] ℝ := by
  subst hn
  have hsurj : Function.Surjective (continuousAlternatingLinearEquiv (Module.finrank ℝ V) Ω) := by
    let b := Module.finBasis ℝ V
    have hb : Ω b ≠ 0 := (Ω.map_basis_ne_zero_iff b).mpr hΩ
    intro r
    refine ⟨(r * (Ω b)⁻¹) • exteriorPower.ιMulti ℝ (Module.finrank ℝ V) b, ?_⟩
    simp [mul_assoc, inv_mul_cancel₀ hb]
  have hinj : Function.Injective (continuousAlternatingLinearEquiv (Module.finrank ℝ V) Ω) := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank] at hsurj
    · exact hsurj
    · simp
  exact LinearEquiv.ofBijective (continuousAlternatingLinearEquiv (Module.finrank ℝ V) Ω)
    ⟨hinj, hsurj⟩

@[simp]
theorem topFormVolumeEquiv_apply_ιMulti {n : ℕ} (hn : Module.finrank ℝ V = n)
    (Ω : V [⋀^Fin n]→L[ℝ] ℝ) (hΩ : Ω ≠ 0) (v : Fin (Module.finrank ℝ V) → V) :
    topFormVolumeEquiv hn Ω hΩ (exteriorPower.ιMulti ℝ (Module.finrank ℝ V) v) =
      Ω (v ∘ Fin.cast hn.symm) := by
  subst hn
  change (continuousAlternatingLinearEquiv (Module.finrank ℝ V) Ω)
    (exteriorPower.ιMulti ℝ (Module.finrank ℝ V) v) = _
  rw [continuousAlternatingLinearEquiv_apply_ιMulti]
  rfl

/-- Linear equivalence between `⋀[ℝ]^k V` and continuous alternating `k`-forms on `V` induced by a
bijective bilinear form `B`. -/
def bilinFormExteriorEquiv (B : LinearMap.BilinForm ℝ V) (hB : Function.Bijective B) (k : ℕ) :
    ⋀[ℝ]^k V ≃ₗ[ℝ] (V [⋀^Fin k]→L[ℝ] ℝ) :=
  (LinearEquiv.ofBijective (B.exteriorPower k) (B.bijective_exteriorPower k hB)).trans
    (continuousAlternatingLinearEquiv k).symm

@[simp]
theorem bilinFormExteriorEquiv_apply (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (k : ℕ) (ζ : ⋀[ℝ]^k V) (w : Fin k → V) :
    bilinFormExteriorEquiv B hB k ζ w = B.exteriorPower k ζ (exteriorPower.ιMulti ℝ k w) := by
  simp [bilinFormExteriorEquiv]

/-- Evaluation of `bilinFormExteriorEquiv` on a decomposable `k`-vector as a Gram determinant. -/
theorem bilinFormExteriorEquiv_apply_ιMulti (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (k : ℕ) (v w : Fin k → V) :
    bilinFormExteriorEquiv B hB k (exteriorPower.ιMulti ℝ k v) w =
      (Matrix.of fun i j ↦ B (v i) (w j)).det := by
  rw [bilinFormExteriorEquiv_apply, B.exteriorPower_ιMulti_ιMulti]

/-- Continuous 1-form associated to a linear functional on a finite-dimensional real space. -/
def oneFormOfLinear (f : V →ₗ[ℝ] ℝ) : V [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) f.toContinuousLinearMap

@[simp]
theorem oneFormOfLinear_apply (f : V →ₗ[ℝ] ℝ) (w : Fin 1 → V) :
    oneFormOfLinear f w = f (w 0) := by
  rfl

/-- Under `bilinFormExteriorEquiv`, a decomposable 2-vector `u₁ ∧ u₂` corresponds to the paired
wedge product of the dual 1-forms `B u₁` and `B u₂`. -/
theorem bilinFormExteriorEquiv_ιMulti_two (B : LinearMap.BilinForm ℝ V)
    (hB : Function.Bijective B) (u₁ u₂ : V) :
    bilinFormExteriorEquiv B hB 2 (exteriorPower.ιMulti ℝ 2 ![u₁, u₂]) =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (oneFormOfLinear (B u₁)) (oneFormOfLinear (B u₂)) := by
  ext w
  have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, bilinFormExteriorEquiv_apply_ιMulti, ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp [Matrix.det_fin_two]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] in
/-- Two continuous alternating `k`-forms on `V` coincide whenever they agree on all `k`-tuples
drawn from a basis of `V`. -/
theorem continuousAlternatingMap_eq_of_apply_basis {n k : ℕ}
    (b : Module.Basis (Fin n) ℝ V) (φ ψ : V [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ f : Fin k → Fin n, φ (b ∘ f) = ψ (b ∘ f)) : φ = ψ := by
  ext v
  have hφ := φ.toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ ↦ b) v
  have hψ := ψ.toMultilinearMap.apply_eq_sum_prod_repr_smul (fun _ ↦ b) v
  exact (hφ.trans (Finset.sum_congr rfl fun s _ ↦ congrArg _ (h s))).trans hψ.symm

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V] in
/-- A four-element Lorentzian null tetrad `(s, l, α, n)` has dual frame `(s, -n, α, -l)` under `B`
and is linearly independent over `ℝ`. -/
theorem tetrad_linearIndependent (B : LinearMap.BilinForm ℝ V)
    (s l α n : V)
    (hss : B s s = 1) (hαα : B α α = 1) (hnl : B n l = -1) (hln : B l n = -1)
    (hll : B l l = 0) (hnn : B n n = 0) (hsl : B s l = 0) (hls : B l s = 0)
    (hsα : B s α = 0) (hαs : B α s = 0) (hsn : B s n = 0) (hns : B n s = 0)
    (hlα : B l α = 0) (hαl : B α l = 0) (hαn : B α n = 0) (hnα : B n α = 0) :
    (∀ j i : Fin 4, B (![s, -n, α, -l] j) (![s, l, α, n] i) = if j = i then (1 : ℝ) else 0) ∧
      LinearIndependent ℝ ![s, l, α, n] := by
  have hed_B : ∀ j i : Fin 4,
      B (![s, -n, α, -l] j) (![s, l, α, n] i) = if j = i then (1 : ℝ) else 0 := fun j i ↦ by
    fin_cases j <;> fin_cases i <;>
      simp [hss, hαα, hnl, hln, hll, hnn, hsl, hls, hsα, hαs, hsn, hns, hlα, hαl, hαn, hnα]
  refine ⟨hed_B, Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_⟩
  have h0 : B (![s, -n, α, -l] i) (∑ j : Fin 4, c j • ![s, l, α, n] j) = 0 := by
    rw [hc, map_zero]
  simpa [map_sum, map_smul, hed_B] using h0

end AlgebraicExterior

/-! ### 2. Canonical Metric Volume Form -/

section MetricVolumeForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

include g

/-- Nondegeneracy of the metric `g` at `x` makes `(g x).toBilinForm` bijective on finite-dimensional
tangent spaces. -/
theorem bijective_toBilinForm (x : M) :
    Function.Bijective (g x).toBilinForm := by
  have hinj : Function.Injective (g x).toBilinForm := fun u v huv ↦
    (g.isStrong.isInvertible x).bijective.injective
      (ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun huv w)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj⟩

/-- Pointwise value of the canonical metric volume form on an oriented manifold `(M, g, o)`. -/
def metricVolumeFormAt {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) (x : M) :
    TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  let B := (Module.finBasis ℝ E).reindex (finCongr hn)
  let b₀ := (trivializationAt E (TangentSpace I) x).basisAt B
    (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x)
  let sgn : ℝ := ((_root_.Orientation.signBasis (o.orientationAt x) b₀ : ℤ) : ℝ)
  (sgn * g.chartVolumeDensity x x) • AlternatingMap.toContinuousAlternatingMap b₀.det

private theorem metricVolumeFormAt_apply_of_basis {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x)) :
    metricVolumeFormAt g o hn x b =
      ((_root_.Orientation.signBasis (o.orientationAt x) b : ℤ) : ℝ) *
        Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
  let B := (Module.finBasis ℝ E).reindex (finCongr hn)
  let hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  let b₀ := (trivializationAt E (TangentSpace I) x).basisAt B hx
  let b₀' := (trivializationAt E (TangentSpace I) x).basisAt (Module.finBasis ℝ E) hx
  let b' : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    b.reindex (finCongr hn.symm)
  have hgram : g.chartGramMatrix x x =
      LinearMap.BilinForm.toMatrix b₀' (g x).toBilinForm :=
    g.chartGramMatrix_eq_toMatrix x hx
  have hdet_mat : (g.chartGramMatrix x x).det =
      (b.toMatrix b₀).det ^ 2 * (Matrix.of fun i j ↦ g x (b i) (b j)).det := by
    have h2 : (Matrix.of fun i j ↦ g x (b' i) (b' j)) =
        LinearMap.BilinForm.toMatrix b' (g x).toBilinForm := by
      ext i j; simp [LinearMap.BilinForm.toMatrix_apply]
    have h3 : (Matrix.of fun i j ↦ g x (b' i) (b' j)).det =
        (Matrix.of fun i j ↦ g x (b i) (b j)).det := by
      rw [← Matrix.det_submatrix_equiv_self (finCongr hn)]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Matrix.of_apply, b', Module.Basis.reindex_apply]; rfl
    have h4 : (b'.toMatrix b₀').det = (b.toMatrix b₀).det := by
      rw [← Matrix.det_submatrix_equiv_self (finCongr hn)]
      congr 1; ext i j
      simp only [Matrix.submatrix_apply, Module.Basis.toMatrix_apply, b',
        Module.Basis.repr_reindex_apply, b₀', b₀, B, basisAt_apply, Module.Basis.reindex_apply,
        Equiv.symm_apply_apply]; rfl
    rw [hgram, ← LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' b₀' (g x).toBilinForm,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← h2, h3, h4]
    ring
  have hsqrt : g.chartVolumeDensity x x =
      |(b.toMatrix b₀).det| * Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
    rw [g.chartVolumeDensity_def, hdet_mat, abs_mul, abs_pow, sq_abs,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hdet_rel : (AlternatingMap.toContinuousAlternatingMap b₀.det) b =
      (b.toMatrix b₀).det⁻¹ := by
    rw [AlternatingMap.coe_toContinuousAlternatingMap]
    have hmul := (AlternatingMap.toContinuousAlternatingMap b.det).apply_eq_det_mul b₀ b
    simp only [AlternatingMap.coe_toContinuousAlternatingMap, b.det_self, b.det_apply] at hmul
    exact eq_inv_of_mul_eq_one_left hmul.symm
  have hdiv : ((_root_.Orientation.signBasis (o.orientationAt x) b₀ : ℤ) : ℝ) *
      ((b.toMatrix b₀).det⁻¹ * |(b.toMatrix b₀).det|) =
      ((_root_.Orientation.signBasis (o.orientationAt x) b : ℤ) : ℝ) := by
    have hs := _root_.Orientation.signBasis_mul_det_div_abs (o.orientationAt x) b b₀
    rw [b.det_apply] at hs
    have hinv : (b.toMatrix b₀).det⁻¹ * |(b.toMatrix b₀).det| =
        (b.toMatrix b₀).det / |(b.toMatrix b₀).det| := by
      by_cases hd : (b.toMatrix b₀).det = 0
      · simp [hd]
      · field_simp [hd]
        exact sq_abs _
    rw [hinv, hs]
  change (((_root_.Orientation.signBasis (o.orientationAt x) b₀ : ℤ) : ℝ) *
      g.chartVolumeDensity x x) * (AlternatingMap.toContinuousAlternatingMap b₀.det) b = _
  rw [hsqrt, hdet_rel]
  calc
    ((_root_.Orientation.signBasis (o.orientationAt x) b₀ : ℤ) : ℝ) *
        (|(b.toMatrix b₀).det| * Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det|) *
        (b.toMatrix b₀).det⁻¹
      = (((_root_.Orientation.signBasis (o.orientationAt x) b₀ : ℤ) : ℝ) *
          ((b.toMatrix b₀).det⁻¹ * |(b.toMatrix b₀).det|)) *
          Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by ring
    _ = ((_root_.Orientation.signBasis (o.orientationAt x) b : ℤ) : ℝ) *
          Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by rw [hdiv]

/-- The rough top form `metricVolumeFormAt` is `C^∞`-smooth on `M`. -/
theorem isSmoothForm_metricVolumeFormAt {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) :
    IsSmoothForm I ∞ (metricVolumeFormAt g o hn : RoughForm I M ℝ n) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let B := (Module.finBasis ℝ E).reindex (finCongr hn)
  let e := trivializationAt E (TangentSpace I) x₀
  obtain ⟨l, rfl, hmodel⟩ := o.exists_lift_modelOrientation_eq B.orientation
  have heq : (fun y ↦ metricVolumeFormAt g (Orientation.mk l) hn y (e.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀]
      fun y ↦ (((l.sign x₀ ⟨x₀, mem_chart_source H x₀⟩ : ℤ) : ℝ) *
        g.chartVolumeDensity x₀ y) * B.det v := by
    have hbase : e.baseSet ∈ 𝓝 x₀ :=
      e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀)
    have hsign_ev : ∀ᶠ y in 𝓝 x₀, ∀ hy : y ∈ (chartAt H x₀).source,
        l.sign x₀ ⟨y, hy⟩ = l.sign x₀ ⟨x₀, mem_chart_source H x₀⟩ := by
      have hlc := (l.locallyConstant_sign x₀).eventually_eq ⟨x₀, mem_chart_source H x₀⟩
      rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hlc
      filter_upwards [hlc] with y hy hys
      exact hy ⟨y, hys⟩ rfl
    filter_upwards [hbase, hsign_ev] with y hy_base hy_sign
    have hy_chart : y ∈ (chartAt H x₀).source := by
      simpa only [e, TangentBundle.trivializationAt_baseSet] using hy_base
    let by_ := e.basisAt B hy_base
    have hv_eq : e.symmL ℝ y ∘ v = fun i ↦ ∑ j : Fin n, B.repr (v i) j • by_ j := by
      ext i
      have hv_i : v i = ∑ j : Fin n, B.repr (v i) j • B j := (B.sum_repr (v i)).symm
      conv_lhs => simp only [Function.comp_apply]; rw [hv_i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, basisAt_apply B hy_base]
    have hdet_v : B.det v = by_.det (e.symmL ℝ y ∘ v) := by
      rw [hv_eq, by_.det_apply, B.det_apply]
      congr 1; ext i j
      simp [by_.toMatrix_apply, B.toMatrix_apply]
    have hform_val : metricVolumeFormAt g (Orientation.mk l) hn y (e.symmL ℝ y ∘ v) =
        metricVolumeFormAt g (Orientation.mk l) hn y by_ * by_.det (e.symmL ℝ y ∘ v) := by
      simpa [mul_comm] using
        (metricVolumeFormAt g (Orientation.mk l) hn y).apply_eq_det_mul by_ (e.symmL ℝ y ∘ v)
    rw [hform_val, ← hdet_v, metricVolumeFormAt_apply_of_basis g (Orientation.mk l) hn y by_]
    have hgram_y : (Matrix.of fun i j ↦ g y (by_ i) (by_ j)).det =
        (g.chartGramMatrix x₀ y).det := by
      rw [← Matrix.det_submatrix_equiv_self (finCongr hn)]
      congr 1
      rw [g.chartGramMatrix_eq_toMatrix x₀ hy_base]
      ext i j
      simp [LinearMap.BilinForm.toMatrix_apply, by_, B, e, basisAt_apply]
    have hsign_y : _root_.Orientation.signBasis ((Orientation.mk l).orientationAt y) by_ =
        l.sign x₀ ⟨y, hy_chart⟩ := by
      have hmap_o := l.mapOrientation_orientationAt hy_chart
      have hmap_b : e.mapOrientation (Fin n) hy_base by_.orientation = B.orientation := by
        rw [Bundle.Trivialization.mapOrientation_apply, ← Module.Basis.orientation_map]
        congr 1; ext i
        simp [by_, Bundle.Trivialization.basisAt, e.apply_mk_symm hy_base]
      rw [l.chartOrientation_eq_ite, hmodel, ← _root_.Orientation.intCast_units_smul_eq_ite]
        at hmap_o
      dsimp only [e] at hmap_b ⊢
      rcases Int.units_eq_one_or (l.sign x₀ ⟨y, hy_chart⟩) with hs | hs
      · have hor : (Orientation.mk l).orientationAt y = by_.orientation := by
          rw [Orientation.orientationAt_mk,
            ← ((trivializationAt E (TangentSpace I) x₀).mapOrientation
              (Fin n) hy_base).apply_eq_iff_eq,
            hmap_o, hmap_b, hs]
          simp
        rw [hor, _root_.Orientation.signBasis_orientation, hs]
      · have hor : (Orientation.mk l).orientationAt y = -by_.orientation := by
          rw [Orientation.orientationAt_mk,
            ← ((trivializationAt E (TangentSpace I) x₀).mapOrientation
              (Fin n) hy_base).apply_eq_iff_eq]
          simp only [Bundle.Trivialization.mapOrientation_apply, _root_.Orientation.map_neg]
          rw [← Bundle.Trivialization.mapOrientation_apply,
            ← Bundle.Trivialization.mapOrientation_apply, hmap_o, hmap_b, hs]
          simp
        rw [hor, _root_.Orientation.signBasis_neg, _root_.Orientation.signBasis_orientation, hs]
    rw [hsign_y, hy_sign hy_chart, hgram_y, ← g.chartVolumeDensity_def]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
  have hdens : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (g.chartVolumeDensity x₀) x₀ :=
    (g.contMDiffOn_chartVolumeDensity x₀).contMDiffAt
      (e.open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀))
  exact (contMDiffAt_const.mul hdens).mul contMDiffAt_const

/-- The canonical smooth top-degree metric volume form on an oriented manifold `(M, g, o)`. -/
def metricVolumeForm {n : ℕ} (o : Orientation I M (Fin n)) (hn : Module.finrank ℝ E = n) :
    SmoothForm I M ℝ n :=
  ⟨metricVolumeFormAt g o hn, (isSmoothForm_metricVolumeFormAt g o hn).mem_smoothBundleForms⟩

/-- Pointwise coercion of `metricVolumeForm` to `metricVolumeFormAt`. -/
theorem metricVolumeForm_coe {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) (x : M) :
    (metricVolumeForm g o hn).val x = metricVolumeFormAt g o hn x := by
  rfl

@[simp]
theorem metricVolumeForm_apply {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) (x : M) (v : Fin n → TangentSpace I x) :
    (metricVolumeForm g o hn).val x v = metricVolumeFormAt g o hn x v := by
  rfl

/-- On any positively oriented basis `b` of `T_x M`, `metricVolumeForm` evaluates to the square
root of the absolute value of the Gram determinant of `b`. -/
theorem metricVolumeForm_apply_of_orientation {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) {x : M} (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hb : b.orientation = o.orientationAt x) :
    (metricVolumeForm g o hn).val x b =
      Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| := by
  rw [metricVolumeForm_apply, metricVolumeFormAt_apply_of_basis g o hn x b, ← hb,
    _root_.Orientation.signBasis_orientation, Units.val_one, Int.cast_one, one_mul]

/-- The metric volume form is nowhere vanishing on `M`. -/
theorem metricVolumeForm_ne_zero {n : ℕ} (o : Orientation I M (Fin n))
    (hn : Module.finrank ℝ E = n) (x : M) :
    (metricVolumeForm g o hn).val x ≠ 0 := by
  let B := Module.finBasisOfFinrankEq ℝ E hn
  let hx := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x
  let b := (trivializationAt E (TangentSpace I) x).basisAt B hx
  intro hzero
  have hval := metricVolumeFormAt_apply_of_basis g o hn x b
  rw [← metricVolumeForm_apply, hzero] at hval
  simp only [FunLike.coe_zero, Pi.zero_apply] at hval
  have hdet : (Matrix.of fun i j ↦ g x (b i) (b j)).det ≠ 0 := by
    convert (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 (g.nondegenerate x)
    ext i j
    simp [LinearMap.BilinForm.toMatrix_apply]
  have hsqrt : Real.sqrt |(Matrix.of fun i j ↦ g x (b i) (b j)).det| ≠ 0 :=
    (Real.sqrt_pos.mpr (abs_pos.mpr hdet)).ne'
  have hsgn : ((_root_.Orientation.signBasis (o.orientationAt x) b : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or (_root_.Orientation.signBasis (o.orientationAt x) b) with h | h <;>
      simp [h]
  exact mul_ne_zero hsgn hsqrt hval.symm

/-- On any four-dimensional Lorentzian null tetrad `(s, l, α, n)` at `x`, the metric volume form
evaluates to `±1`, so its square equals `1`. -/
theorem metricVolumeForm_tetrad_sq (o : Orientation I M (Fin 4)) (h4 : Module.finrank ℝ E = 4)
    {x : M} (s l α n : TangentSpace I x)
    (hss : g x s s = 1) (hαα : g x α α = 1) (hnl : g x n l = -1)
    (hll : g x l l = 0) (hnn : g x n n = 0) (hsl : g x s l = 0)
    (hsα : g x s α = 0) (hsn : g x s n = 0) (hlα : g x l α = 0) (hαn : g x α n = 0) :
    ((metricVolumeForm g o h4).val x ![s, l, α, n]) ^ 2 = 1 := by
  have hln : g x l n = -1 := (g.apply_comm x l n).trans hnl
  have hls : g x l s = 0 := (g.apply_comm x l s).trans hsl
  have hαs : g x α s = 0 := (g.apply_comm x α s).trans hsα
  have hns : g x n s = 0 := (g.apply_comm x n s).trans hsn
  have hαl : g x α l = 0 := (g.apply_comm x α l).trans hlα
  have hnα : g x n α = 0 := (g.apply_comm x n α).trans hαn
  obtain ⟨-, he_li⟩ := tetrad_linearIndependent (g x).toBilinForm s l α n
    hss hαα hnl hln hll hnn hsl hls hsα hαs hsn hns hlα hαl hαn hnα
  let be : Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank he_li (by simp [TauCeti.finrank_tangentSpace, h4])
  have hbe_eq : (be : Fin 4 → TangentSpace I x) = ![s, l, α, n] := funext fun i ↦ by simp [be]
  have hgram : (Matrix.of fun i j : Fin 4 ↦ g x (be i) (be j)).det = -1 := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [Matrix.det_fin_three, hbe_eq, hss, hαα, hnl, hln, hll, hnn, hsl, hls, hsα, hαs,
      hsn, hns, hlα, hαl, hαn, hnα]
  have hgram' :
      (Matrix.of fun i j : Fin 4 ↦ g x (![s, l, α, n] i) (![s, l, α, n] j)).det = -1 := by
    simpa [hbe_eq] using hgram
  have hval := metricVolumeFormAt_apply_of_basis g o h4 x be
  rw [← metricVolumeForm_apply, hbe_eq, hgram', abs_neg, abs_one, Real.sqrt_one, mul_one] at hval
  rw [hval]
  rcases Int.units_eq_one_or (_root_.Orientation.signBasis (o.orientationAt x) be) with hs | hs <;>
    simp [hs]

end MetricVolumeForm

/-! ### 3. Musical Flat One-Forms and Wedge Product Evaluations -/

section MusicalFlatForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

include g

omit [FiniteDimensional ℝ E] in
/-- The musical flat 1-form `v♭` of a tangent vector `v` at `x`. -/
def flatOneFormAt {x : M} (v : TangentSpace I x) :
    TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1) (g x v)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem flatOneFormAt_apply {x : M} (v : TangentSpace I x)
    (w : Fin 1 → TangentSpace I x) :
    flatOneFormAt g v w = g x v (w 0) := by
  rfl

/-- Pointwise identification of `flatOneFormAt g v` with `oneFormOfLinear ((g x).toBilinForm v)`. -/
theorem flatOneFormAt_eq_oneFormOfLinear {x : M} (v : TangentSpace I x) :
    flatOneFormAt g v = oneFormOfLinear ((g x).toBilinForm v) := by
  rfl

/-- The smooth musical flat 1-form `X♭` associated to a smooth vector field `X`. -/
def flatForm (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) : SmoothForm I M ℝ 1 :=
  ⟨fun x ↦ flatOneFormAt g (X x),
    (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mpr <| by
      intro x₀ v
      let e := trivializationAt E (TangentSpace I) x₀
      have hx₀ := FiberBundle.mem_baseSet_trivializationAt' (F := E) (E := TangentSpace I) x₀
      have heq : (fun y ↦ flatOneFormAt g (X y) (e.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀]
          fun y ↦ g.inCoordinates x₀ y (e ⟨y, X y⟩).2 (v 0) := by
        filter_upwards [e.open_baseSet.mem_nhds hx₀] with y hy
        rw [flatOneFormAt_apply, Function.comp_apply, g.inCoordinates_apply x₀ hy,
          e.symmL_apply hy (v 0), e.symm_apply_apply_mk hy (X y)]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ heq
      have hX : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y ↦ (e ⟨y, X y⟩).2) x₀ :=
        (e.contMDiffAt_section_iff (IB := I) (n := ∞) (s := X) hx₀).mp (X.contMDiff x₀)
      exact ((g.contMDiffAt_inCoordinates x₀ hx₀).clm_apply hX).clm_apply
        contMDiffAt_const).mem_smoothBundleForms⟩

@[simp]
theorem flatForm_apply (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M)
    (w : Fin 1 → TangentSpace I x) :
    (flatForm g X).val x w = g x (X x) (w 0) := by
  rfl

/-- Pointwise identification of the smooth wedge product of two flat 1-forms with the paired wedge
of `flatOneFormAt`. -/
theorem wedge_flat_eq_pairedWedge
    (U V : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M) :
    (SmoothForm.wedge (flatForm g U) (flatForm g V)).val x =
      ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
        (ContinuousLinearMap.mul ℝ ℝ).continuous₂
        (flatOneFormAt g (U x)) (flatOneFormAt g (V x)) := by
  ext w
  have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hw, SmoothForm.wedge_apply_one_one, ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp

omit [FiniteDimensional ℝ E] g in
/-- Pointwise evaluation of the wedge product of a 2-form and a 1-form on three tangent vectors. -/
theorem wedge_two_one_apply (η : SmoothForm I M ℝ 2) (θ : SmoothForm I M ℝ 1) (x : M)
    (u₀ u₁ u₂ : TangentSpace I x) :
    (η.wedge θ).val x ![u₀, u₁, u₂] =
      η.val x ![u₀, u₁] * θ.val x ![u₂] - η.val x ![u₀, u₂] * θ.val x ![u₁] +
        η.val x ![u₁, u₂] * θ.val x ![u₀] := by
  rw [SmoothForm.wedge_apply]
  have h2 : ∀ f : Fin 2 → TangentSpace I x, f = ![f 0, f 1] := fun f ↦
    funext fun i ↦ by fin_cases i <;> rfl
  have h1 : ∀ f : Fin 1 → TangentSpace I x, f = ![f 0] := fun f ↦
    funext fun i ↦ by fin_cases i; rfl
  simp_rw [h2 (fun i ↦ ![u₀, u₁, u₂] _), h1 (fun j ↦ ![u₀, u₁, u₂] _)]
  simp only [Nat.factorial_two, Nat.factorial_one, Finset.univ_perm_fin_succ, Finset.sum_map,
    Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Fintype.sum_unique]
  have hswap : ∀ a b : TangentSpace I x, η.val x ![b, a] = -η.val x ![a, b] := fun a b ↦ by
    simpa [Matrix.cons_swap] using (η.val x).map_swap ![a, b] Fin.zero_ne_one
  have hp1 : (Equiv.Perm.decomposeFin.symm (0, Equiv.swap (0 : Fin 2) 1)) 2 = 1 := by decide
  have hp2 : (Equiv.Perm.decomposeFin.symm (2, Equiv.swap (0 : Fin 2) 1)) 2 = 1 := by decide
  have hp3 : (Equiv.Perm.decomposeFin.symm (1, Equiv.swap (0 : Fin 2) 1)) 2 = 0 := by decide
  have hp4 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
  have hp5 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  simp [hswap u₁ u₀, hswap u₂ u₀, hswap u₂ u₁, hp1, hp2, hp3, hp4, hp5]
  ring

omit [FiniteDimensional ℝ E] g in
/-- Pointwise evaluation of the wedge product of a 1-form and a 2-form on three tangent vectors. -/
theorem wedge_one_two_apply (θ : SmoothForm I M ℝ 1) (η : SmoothForm I M ℝ 2) (x : M)
    (u₀ u₁ u₂ : TangentSpace I x) :
    (θ.wedge η).val x ![u₀, u₁, u₂] =
      θ.val x ![u₀] * η.val x ![u₁, u₂] - θ.val x ![u₁] * η.val x ![u₀, u₂] +
        θ.val x ![u₂] * η.val x ![u₀, u₁] := by
  have hcomm := SmoothForm.wedge_comm θ η x ![u₀, u₁, u₂]
  have hcast : (![u₀, u₁, u₂] ∘ Fin.cast (Nat.add_comm 2 1) :
      Fin (2 + 1) → TangentSpace I x) = ![u₀, u₁, u₂] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hcomm, hcast, wedge_two_one_apply]
  norm_num
  ring

end MusicalFlatForms

end

end Lorentzian
