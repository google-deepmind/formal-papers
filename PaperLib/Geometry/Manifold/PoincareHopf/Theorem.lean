/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PoincareHopf.VectorFieldIndex
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Morse.Basic
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Covering
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.RealProjective
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Morse.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.Generic.Basic
import TauCeti.Geometry.Manifold.Morse.Lemma
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Topology.CWComplex.Classical.RealProjective.Basic
import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
import TauCeti.Topology.CWComplex.Classical.RealProjective.Inclusion

/-!
# The Poincaré–Hopf Theorem and Vanishing Obstructions

Establishes the identification of the tangent bundle Euler number with the Euler characteristic,
the Poincaré–Hopf index theorem on arbitrary closed smooth manifolds (orientable or
non-orientable), and its vanishing consequences including the Hairy Ball Theorem for even real
projective spaces, non-triviality of tangent bundles of even spheres, and smooth nowhere-vanishing
tangent vector fields on odd spheres.

## Main declarations

- `PaperLib.PoincareHopf.vectorFieldIndex_mgradient`: at every nondegenerate critical point `z`
  of a smooth function `f` on a smooth Riemannian manifold, the Riemannian gradient field
  `TauCeti.Manifold.mgradient 𝓘(ℝ, E) f` has intrinsic local index
  `(-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f z`.
- `PaperLib.PoincareHopf.evalFundamentalClass_eulerClass_tangentBundle_neg`,
  `PaperLib.PoincareHopf.evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar`: orientation
  independence of the tangent Euler number and its equality with `TauCeti.eulerChar M`.
- `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_orientation`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_subset`,
  `PaperLib.PoincareHopf.finite_zeroSet_of_isolated`,
  `PaperLib.PoincareHopf.sum_vectorFieldIndex_eq_eulerChar_of_isolated`: the Poincaré–Hopf theorem
  for oriented and general (possibly non-orientable) closed smooth manifolds of dimension
  `n + 1 ≥ 1`.
- `PaperLib.PoincareHopf.eulerChar_eq_zero_of_forall_ne_zero`,
  `PaperLib.PoincareHopf.exists_eq_zero_of_eulerChar_ne_zero`: Euler characteristic obstruction to
  nowhere-vanishing continuous tangent vector fields (for any finite-dimensional real normed model).
- `PaperLib.PoincareHopf.exists_eq_zero_realProjectiveSpace_even`,
  `PaperLib.PoincareHopf.not_exists_trivialization_tangentBundle_sphere_even`,
  `PaperLib.PoincareHopf.exists_smooth_vectorField_ne_zero_sphere_odd`: Hairy Ball theorem for
  even real projective spaces, non-triviality of `TS^{2m}`, and smooth nowhere-vanishing fields on
  odd spheres `S^{2m+1}`.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Metric Module Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold Matrix Topology LinearAlgebra.Projectivization

namespace PaperLib.PoincareHopf

/-! ### Section 1: Morse gradient index and the tangent Euler number -/

section MorseAndEulerNumber

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The product of the `±1` diagonal weights of a Morse chart is `(-1) ^ λ`. -/
private theorem prod_weight_morseChart {f : M → ℝ} {z : M} (φ : MorseChart E f z) :
    ∏ i, φ.weight i = (-1 : ℝ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
  classical
  let s : Finset (Fin (finrank ℝ E)) := Finset.univ.filter fun i ↦ φ.weight i < 0
  have hcard : s.card = manifoldMorseIndex 𝓘(ℝ, E) f z := by
    rw [← φ.ncard_weight_neg]
    simpa [s, Set.ncard_coe_finset] using (Set.ncard_coe_finset s).symm
  rw [← hcard, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ φ.weight i < 0)]
  have hneg : ∏ i ∈ s, φ.weight i = (-1 : ℝ) ^ s.card := by
    calc
      ∏ i ∈ s, φ.weight i = ∏ _i ∈ s, (-1 : ℝ) := Finset.prod_congr rfl fun i hi ↦ by
        rcases φ.weight_eq_neg_one_or_eq_one i with h | h
        · exact h
        · exfalso; have := (Finset.mem_filter.1 hi).2; linarith
      _ = (-1 : ℝ) ^ s.card := Finset.prod_const (-1 : ℝ)
  have hpos : ∏ i ∈ Finset.univ.filter (fun i ↦ ¬φ.weight i < 0), φ.weight i = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rcases φ.weight_eq_neg_one_or_eq_one i with h | h
      · exfalso; have := (Finset.mem_filter.1 hi).2; linarith
      · exact h
  rw [show Finset.univ.filter (fun i ↦ φ.weight i < 0) = s from rfl, hneg, hpos, mul_one]

/-- The sign of `(-1 : ℝ) ^ k` is `(-1 : ℤ) ^ k`. -/
private theorem sign_neg_one_pow (k : ℕ) : (SignType.sign ((-1 : ℝ) ^ k) : ℤ) = (-1 : ℤ) ^ k := by
  rw [sign_pow, sign_neg (by norm_num : (-1 : ℝ) < 0)]
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- **Local index of a Riemannian gradient field at a nondegenerate critical point.** Let
`f : M → ℝ` be a smooth function on a smooth boundaryless Riemannian manifold `M` of dimension
`n + 1`. At every nondegenerate critical point `z` of `f`, the Riemannian gradient field
`mgradient 𝓘(ℝ, E) f` has intrinsic local index `(-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f z`. -/
theorem vectorFieldIndex_mgradient
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (hE : finrank ℝ E = n + 1) {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {z : M} (hz : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f z) :
    vectorFieldIndex hE (v := mgradient 𝓘(ℝ, E) f)
        (contMDiff_mgradient (n := 1) (hf.of_le (by simp))).continuous z =
      (-1 : ℤ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
  obtain ⟨φ⟩ := hz.nonempty_morseChart (Filter.Eventually.of_forall fun y ↦ hf y)
  let Y : (x : M) → TangentSpace 𝓘(ℝ, E) x := mgradient 𝓘(ℝ, E) f
  have hY_cm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ TotalSpace.mk' E x (Y x)) :=
    contMDiff_mgradient (n := 1) (hf.of_le (by simp))
  have hz0 : φ.toChart z = 0 := φ.apply_self
  have h0_tgt : (0 : E) ∈ φ.toChart.target := hz0 ▸ φ.toChart.map_source φ.mem_source
  have hsymm0 : φ.toChart.symm 0 = z := hz0 ▸ φ.toChart.left_inv φ.mem_source
  have hY_z : Y z = 0 := mgradient_eq_zero_iff.2 φ.mfderiv_self
  have hφ_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.toChart φ.toChart.source :=
    contMDiffOn_of_mem_maximalAtlas φ.mem_maximalAtlas
  have hφsymm_cm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.toChart.symm φ.toChart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas φ.mem_maximalAtlas
  let V : E → E := fun y ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y) (Y (φ.toChart.symm y))
  have hV0 : V 0 = 0 := by
    have hY0 : Y (φ.toChart.symm 0) = 0 :=
      mgradient_eq_zero_iff.2 (by rw [hsymm0]; exact φ.mfderiv_self)
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm 0) (Y (φ.toChart.symm 0)) = 0
    rw [hY0, map_zero]
  have hV_diff : DifferentiableAt ℝ V 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 φ.toChart.symm 0 :=
      (hφsymm_cm.contMDiffAt (φ.toChart.open_target.mem_nhds h0_tgt)).of_le (by simp)
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun y ↦ TotalSpace.mk' E (φ.toChart.symm y) (Y (φ.toChart.symm y))) 0 :=
      (hY_cm (φ.toChart.symm 0)).comp 0 h1
    have h3 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart)
        (TotalSpace.mk' E (φ.toChart.symm 0) (Y (φ.toChart.symm 0))) :=
      ContMDiffAt.contMDiffAt_tangentMap
        (hφ_cm.contMDiffAt (φ.toChart.open_source.mem_nhds (by rw [hsymm0]; exact φ.mem_source)))
        (by norm_num)
    have h32 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
        (fun y ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart
          (TotalSpace.mk' E (φ.toChart.symm y) (Y (φ.toChart.symm y)))) 0 :=
      h3.comp 0 h2
    have h4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 1 V 0 :=
      ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E) (n := 1)) _).comp 0 h32
    exact mdifferentiableAt_iff_differentiableAt.1 (h4.mdifferentiableAt one_ne_zero)
  let A : E →L[ℝ] E := fderiv ℝ V 0
  let W : E → (y : E) → TangentSpace 𝓘(ℝ, E) (φ.toChart.symm y) := fun v y ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm y v
  have hW_cm (v : E) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y ↦ TotalSpace.mk' E (φ.toChart.symm y) (W v y)) 0 := by
    have htg : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent 1
        (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm)
        (⟨(0 : E), v⟩ : TangentBundle 𝓘(ℝ, E) E) :=
      ContMDiffAt.contMDiffAt_tangentMap
        (hφsymm_cm.contMDiffAt (φ.toChart.open_target.mem_nhds h0_tgt)) (by norm_num)
    exact htg.comp 0 (contMDiff_tangentBundle_mk_const (E := E) (n := 1) v 0)
  have hinv_left {y : E} (hy : y ∈ φ.toChart.target) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm y) = ContinuousLinearMap.id ℝ E := by
    have hcomp := mfderiv_comp y
      ((hφ_cm.contMDiffAt (φ.toChart.open_source.mem_nhds
        (φ.toChart.map_target hy))).mdifferentiableAt (by simp))
      ((hφsymm_cm.contMDiffAt (φ.toChart.open_target.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [← hcomp]
    refine (Filter.EventuallyEq.mfderiv_eq ?_).trans mfderiv_id
    filter_upwards [φ.toChart.open_target.mem_nhds hy] with y' hy'
    exact φ.toChart.right_inv hy'
  have hinv_right {y : E} (hy : y ∈ φ.toChart.target) :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm y).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) (φ.toChart.symm y)) := by
    have hsrc : φ.toChart.symm y ∈ φ.toChart.source := φ.toChart.map_target hy
    have hcomp := mfderiv_comp (φ.toChart.symm y)
      ((hφsymm_cm.contMDiffAt (φ.toChart.open_target.mem_nhds
        (by rw [φ.toChart.right_inv hy]; exact hy))).mdifferentiableAt (by simp))
      ((hφ_cm.contMDiffAt (φ.toChart.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp))
    rw [φ.toChart.right_inv hy] at hcomp
    rw [← hcomp]
    refine (Filter.EventuallyEq.mfderiv_eq ?_).trans mfderiv_id
    filter_upwards [φ.toChart.open_source.mem_nhds hsrc] with x' hx'
    exact φ.toChart.left_inv hx'
  have hinner_A (u w : E) :
      inner ℝ (W (A u) 0) (W w 0) = ∑ i, φ.weight i * φ.coord u i * φ.coord w i := by
    let b : Fin (finrank ℝ E) → E := fun i ↦ φ.coord.symm (Pi.single i 1)
    have hdecomp (v : E) : v = ∑ i, φ.coord v i • b i := by
      apply φ.coord.injective
      ext j
      simp [b, Pi.single_apply]
    have hW_lin (y v : E) : W v y = ∑ i, φ.coord v i • W (b i) y := by
      let L : E →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (φ.toChart.symm y) :=
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm y).toLinearMap
      change L v = ∑ i, φ.coord v i • L (b i)
      conv_lhs => rw [hdecomp v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul L (φ.coord v i) (b i)
    have heq : (fun y ↦ ∑ i, φ.coord (V y) i * inner ℝ (W (b i) y) (W w y)) =ᶠ[𝓝 (0 : E)]
        (fun y ↦ ∑ i, φ.weight i * φ.coord y i * φ.coord w i) := by
      filter_upwards [φ.toChart.open_target.mem_nhds h0_tgt] with y hy
      have hW_V : W (V y) y = Y (φ.toChart.symm y) :=
        congrArg (fun L ↦ L (Y (φ.toChart.symm y))) (hinv_right hy)
      have hW_sum : ∑ i, φ.coord (V y) i * inner ℝ (W (b i) y) (W w y) =
          inner ℝ (W (V y) y) (W w y) := by
        rw [hW_lin y (V y), sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
      rw [hW_sum, hW_V, inner_mgradient, φ.mvfderiv_apply (φ.toChart.map_target hy)]
      have hphi_W : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm y) (W w y) : E) = w :=
        congrArg (fun L ↦ L w) (hinv_left hy)
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      · congr 1
        exact congrArg (fun e ↦ φ.coord e i) (φ.toChart.right_inv hy)
      · exact congrArg (fun e ↦ φ.coord e i) hphi_W
    have hderiv_lhs : HasFDerivAt
        (fun y ↦ ∑ i, φ.coord (V y) i * inner ℝ (W (b i) y) (W w y))
        (∑ i, inner ℝ (W (b i) 0) (W w 0) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp (φ.coordL.toContinuousLinearMap.comp A)))
        0 := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      have ha : HasFDerivAt (fun y ↦ φ.coord (V y) i)
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            (φ.coordL.toContinuousLinearMap.comp A)) 0 := by
        have hL : HasFDerivAt (fun x ↦ φ.coord x i)
            ((ContinuousLinearMap.proj (R := ℝ) i).comp φ.coordL.toContinuousLinearMap) (V 0) :=
          ((ContinuousLinearMap.proj (R := ℝ) i).comp
            φ.coordL.toContinuousLinearMap).hasFDerivAt.congr_of_eventuallyEq
            (.of_forall fun x ↦ by simp [MorseBottChart.coordL_apply])
        exact hL.comp 0 hV_diff.hasFDerivAt
      have hb : DifferentiableAt ℝ (fun y ↦ inner ℝ (W (b i) y) (W w y)) 0 := by
        have hmd := MDifferentiableAt.inner_bundle
          (IB := 𝓘(ℝ, E)) (F := E) (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
          (IM := 𝓘(ℝ, E)) (b := φ.toChart.symm)
          ((hW_cm (b i)).mdifferentiableAt one_ne_zero)
          ((hW_cm w).mdifferentiableAt one_ne_zero)
        exact mdifferentiableAt_iff_differentiableAt.1 hmd
      have hmul := ha.fun_mul hb.hasFDerivAt
      have ha0 : φ.coord (V 0) i = 0 := by rw [hV0, map_zero]; rfl
      rw [ha0, zero_smul, zero_add] at hmul
      exact hmul
    have hderiv_rhs : HasFDerivAt
        (fun y ↦ ∑ i, φ.weight i * φ.coord y i * φ.coord w i)
        (∑ i, (φ.weight i * φ.coord w i) •
          ((ContinuousLinearMap.proj (R := ℝ) i).comp φ.coordL.toContinuousLinearMap)) 0 := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      exact (((φ.weight i * φ.coord w i) •
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          φ.coordL.toContinuousLinearMap))).hasFDerivAt.congr_of_eventuallyEq
        (.of_forall fun y ↦ by simp [MorseBottChart.coordL_apply]; ring)
    have huniq := (hderiv_lhs.congr_of_eventuallyEq heq.symm).unique hderiv_rhs
    have happly : ∑ i, inner ℝ (W (b i) 0) (W w 0) * φ.coord (A u) i =
        ∑ i, φ.weight i * φ.coord w i * φ.coord u i := by
      simpa [MorseBottChart.coordL_apply] using congrArg (fun L ↦ L u) huniq
    calc
      inner ℝ (W (A u) 0) (W w 0)
          = ∑ i, φ.coord (A u) i * inner ℝ (W (b i) 0) (W w 0) := by
            rw [hW_lin 0 (A u), sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      _ = ∑ i, inner ℝ (W (b i) 0) (W w 0) * φ.coord (A u) i :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = ∑ i, φ.weight i * φ.coord w i * φ.coord u i := happly
      _ = ∑ i, φ.weight i * φ.coord u i * φ.coord w i :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
  let W0 : E ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (φ.toChart.symm 0) :=
    LinearEquiv.ofLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart.symm 0).toLinearMap
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart (φ.toChart.symm 0)).toLinearMap
      (by ext x; exact congrArg (fun L ↦ L x) (hinv_right h0_tgt))
      (by ext x; exact congrArg (fun L ↦ L x) (hinv_left h0_tgt))
  have hfin_T : finrank ℝ (TangentSpace 𝓘(ℝ, E) (φ.toChart.symm 0)) = finrank ℝ E :=
    W0.symm.finrank_eq
  let e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) (φ.toChart.symm 0)) :=
    (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) (φ.toChart.symm 0))).reindex (finCongr hfin_T)
  let T : E ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) :=
    W0.trans (e.repr.toLinearEquiv.trans (EuclideanSpace.equiv (Fin (finrank ℝ E)) ℝ).toLinearEquiv)
  let Q : (Fin (finrank ℝ E) → ℝ) ≃ₗ[ℝ] (Fin (finrank ℝ E) → ℝ) := T.symm.trans φ.coord
  let MQ : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := LinearMap.toMatrix' Q.toLinearMap
  let D : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ := Matrix.diagonal φ.weight
  have hT_inner (u w : E) : inner ℝ (W u 0) (W w 0) = ∑ i, T u i * T w i := by
    have h1 := e.repr.inner_map_map (W u 0) (W w 0)
    rw [← h1, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ((e.repr (W w 0)).ofLp i) * ((e.repr (W u 0)).ofLp i) =
      ((e.repr (W u 0)).ofLp i) * ((e.repr (W w 0)).ofLp i)
    exact mul_comm _ _
  have hconj : T.toLinearMap.comp (A.toLinearMap.comp T.symm.toLinearMap) =
      Matrix.mulVecLin (MQᵀ * D * MQ) := by
    refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    have hinner := hinner_A (T.symm x) (T.symm (Pi.single j 1))
    rw [hT_inner, T.apply_symm_apply] at hinner
    have hlhs : ∑ i, T (A (T.symm x)) i * Pi.single (M := fun _ ↦ ℝ) j 1 i =
        T (A (T.symm x)) j := by
      simp [Pi.single_apply]
    rw [hlhs] at hinner
    change T (A (T.symm x)) j = ((MQᵀ * D * MQ).mulVec x) j
    rw [hinner, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hMQ (v : Fin (finrank ℝ E) → ℝ) : MQ.mulVec v = Q v :=
      LinearMap.toMatrix'_mulVec Q.toLinearMap v
    rw [hMQ x, Matrix.mulVec_transpose, Matrix.vecMul, dotProduct]
    simp only [D, Matrix.mulVec_diagonal, Q, LinearEquiv.trans_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcol : MQ i j = φ.coord (T.symm (Pi.single j 1)) i := by
      have h := congrFun (hMQ (Pi.single j 1)) i
      simpa [Matrix.mulVec_single, Q] using h
    rw [hcol]
  have hAdet : A.det = MQ.det ^ 2 * (-1 : ℝ) ^ manifoldMorseIndex 𝓘(ℝ, E) f z := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_conj A.toLinearMap T, hconj,
      Matrix.det_mulVecLin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_diagonal, prod_weight_morseChart φ]
    ring
  have hMQ_ne : MQ.det ≠ 0 := by
    have h1 : MQ.det = LinearMap.det Q.toLinearMap := by
      rw [← Matrix.det_mulVecLin, show Matrix.mulVecLin MQ = Q.toLinearMap from
        LinearMap.ext fun v ↦ LinearMap.toMatrix'_mulVec Q.toLinearMap v]
    rw [h1]
    intro h0
    have hcomp := LinearMap.det_comp Q.symm.toLinearMap Q.toLinearMap
    rw [show Q.symm.toLinearMap.comp Q.toLinearMap = LinearMap.id from by ext x; simp,
      LinearMap.det_id, h0, mul_zero] at hcomp
    norm_num at hcomp
  have hMQ_sq_pos : 0 < MQ.det ^ 2 := sq_pos_of_ne_zero hMQ_ne
  have hdet_ne : A.det ≠ 0 := by
    rw [hAdet]
    exact mul_ne_zero hMQ_sq_pos.ne' (pow_ne_zero _ (by norm_num))
  rw [vectorFieldIndex_eq_sign_det_of_hasFDerivAt hE
      (v := Y) hY_cm.continuous hY_z φ.toChart φ.mem_maximalAtlas_one φ.mem_source
      (hz0 ▸ hV_diff.hasFDerivAt) hdet_ne,
    hAdet, sign_mul, sign_pos hMQ_sq_pos, one_mul, sign_neg_one_pow]

/-- **Orientation independence of the tangent Euler number.** Reversing the orientation of a
compact oriented boundaryless `C¹` manifold leaves `⟨e(TM, o), [M]_o⟩` unchanged. -/
theorem evalFundamentalClass_eulerClass_tangentBundle_neg [CompactSpace M]
    (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) :
    (((-o).toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        ((-o).toVectorBundleOrientation.eulerClass hE)).down =
      ((o.toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.toVectorBundleOrientation.eulerClass hE)).down := by
  rw [Manifold.Orientation.toHomologicalOrientation_neg,
    Manifold.Orientation.toVectorBundleOrientation_neg,
    VectorBundleOrientation.eulerClass_neg,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.evalFundamentalClass_apply,
    HomologicalOrientation.mapFundamentalClass_neg, map_neg, map_neg,
    ModuleCat.hom_neg, LinearMap.neg_apply, neg_neg]

/-- **The tangent Euler number equals the topological Euler characteristic.** For any compact
oriented smooth boundaryless manifold `M` of dimension `n + 1`, evaluating the Euler class of its
tangent bundle on its fundamental class gives `TauCeti.eulerChar M`. -/
theorem evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar [CompactSpace M]
    (hE : finrank ℝ E = n + 1) (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1))) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ((o.toHomologicalOrientation hE).evalFundamentalClass hE
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id M)
        (o.toVectorBundleOrientation.eulerClass hE)).down =
      eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  apply of_forall_riemannianBundle (I := 𝓘(ℝ, E)) (M := M)
  intro _ _
  obtain ⟨f, hf⟩ := exists_isMorse (I := 𝓘(ℝ, E)) (M := M)
  let Y : (x : M) → TangentSpace 𝓘(ℝ, E) x := mgradient 𝓘(ℝ, E) f
  have hY_cont : Continuous fun x ↦ TotalSpace.mk' E x (Y x) :=
    (contMDiff_mgradient (n := 1) (hf.contMDiff.of_le (by simp))).continuous
  have hZeq : {x : M | Y x = 0} = criticalPoints 𝓘(ℝ, E) f := by
    ext x
    rw [mem_ofPred_eq, mgradient_eq_zero_iff, ← not_iff_not,
      ← isRegularPoint_iff_notMem_criticalPoints, isRegularPoint_iff_mvfderiv_ne_zero]
  have hZfin : {x : M | Y x = 0}.Finite := hZeq ▸ hf.finite_criticalPoints
  have heval := o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
    hE (o.toHomologicalOrientation hE) hY_cont hE hZfin
  have hfin_eq : hZfin.toFinset = hf.finite_criticalPoints.toFinset := by
    ext x; simp [hZeq]
  rw [heval, hfin_eq, ← hf.sum_range_neg_one_pow_mul_toNat_criticalCount_eq_eulerChar,
    sum_range_neg_one_pow_mul_toNat_criticalCount_eq_sum hf.finite_criticalPoints le_rfl]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [← vectorFieldIndex_eq_sectionIndex hE o hY_cont z]
  exact vectorFieldIndex_mgradient hE hf.contMDiff
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (hf.finite_criticalPoints.mem_toFinset.1 hz))

end MorseAndEulerNumber

/-! ### Section 2: Oriented and general Poincaré–Hopf theorems -/

section PoincareHopfTheorem

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]

/-- **Poincaré–Hopf Theorem for oriented manifolds.** On a compact oriented smooth boundaryless
manifold `M` of dimension `n + 1`, the sum of the intrinsic local indices of a continuous tangent
vector field with finitely many zeros equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_orientation (hE : finrank ℝ E = n + 1)
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (n + 1)))
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hZ : {x | v x = 0}.Finite) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z = eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  rw [← evalFundamentalClass_eulerClass_tangentBundle_eq_eulerChar hE o,
    o.toVectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sectionIndex
      hE (o.toHomologicalOrientation hE) hv hE hZ]
  exact Finset.sum_congr rfl fun z _ ↦ vectorFieldIndex_eq_sectionIndex hE o hv z

omit [T2Space M] [CompactSpace M] in
/-- Each fibre of the orientation double cover has cardinality `2` (the two opposite orientations
of `E` at `x`). -/
private theorem natCard_fiber_orientationCover (x : M) :
    Nat.card ↥((VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M) ⁻¹' {x}) =
      2 := by
  classical
  let p₀ : OrientationCover 𝓘(ℝ, E) M := ⟨x, (Module.finBasis ℝ E).orientation⟩
  have hne : p₀ ≠ VectorBundleOrientationCover.deck p₀ := fun h ↦ by
    have ho := VectorBundleOrientationCover.mk_eq_mk_iff.1
      (h.trans (VectorBundleOrientationCover.deck_apply p₀))
    exact Module.Ray.ne_neg_self _ ho
  let e : Bool ≃ ↥((VectorBundleOrientationCover.proj : OrientationCover 𝓘(ℝ, E) M → M) ⁻¹'
      {x}) :=
    { toFun := fun b ↦ if b then ⟨p₀, rfl⟩ else
        ⟨VectorBundleOrientationCover.deck p₀, VectorBundleOrientationCover.proj_deck p₀⟩
      invFun := fun p ↦ decide (p.val = p₀)
      left_inv := fun b ↦ by
        cases b <;> simp [hne.symm]
      right_inv := fun ⟨p, hp⟩ ↦ by
        have hproj : p.proj = x := hp
        obtain ⟨y, ori⟩ := p
        dsimp at hproj
        subst hproj
        rcases _root_.Orientation.eq_or_eq_neg ori (Module.finBasis ℝ E).orientation (by simp) with
          rfl | rfl
        · simp [p₀]
        · have hne' : (⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) ≠ p₀ :=
            fun h ↦ Module.Ray.ne_neg_self (Module.finBasis ℝ E).orientation
              (VectorBundleOrientationCover.mk_eq_mk_iff.1 h).symm
          apply Subtype.ext
          have hcond : ¬(decide
              ((⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) = p₀) =
              true) := by simpa using hne'
          change (if decide
              ((⟨y, -(Module.finBasis ℝ E).orientation⟩ : OrientationCover 𝓘(ℝ, E) M) = p₀) = true
              then (⟨p₀, rfl⟩ : ↥((VectorBundleOrientationCover.proj :
                OrientationCover 𝓘(ℝ, E) M → M) ⁻¹' {y}))
              else ⟨VectorBundleOrientationCover.deck p₀,
                VectorBundleOrientationCover.proj_deck p₀⟩).val = _
          rw [ite_eq_right hcond]
          exact VectorBundleOrientationCover.deck_apply p₀ }
  rw [← Nat.card_congr e]
  simp

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The orientation double cover of a compact smooth boundaryless manifold is compact. -/
private theorem compactSpace_orientationCover : CompactSpace (OrientationCover 𝓘(ℝ, E) M) :=
  isCompact_univ_iff.1 <| by
    simpa only [preimage_univ] using
      (OrientationCover.isProperMap_proj 𝓘(ℝ, E) M).isCompact_preimage isCompact_univ

/-- **Poincaré–Hopf Theorem (general case, orientable or non-orientable).** For any compact smooth
boundaryless manifold `M` of dimension `n + 1 ≥ 1` and any continuous tangent vector field `v` on
`M` with finitely many zeros, the sum of the intrinsic local indices of `v` at its zeros equals
`TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hZ : {x | v x = 0}.Finite) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z = eulerChar M := by
  classical
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have : CompactSpace (OrientationCover 𝓘(ℝ, E) M) := compactSpace_orientationCover
  let pr : OrientationCover 𝓘(ℝ, E) M → M := VectorBundleOrientationCover.proj
  have hpr : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) 1 pr :=
    OrientationCover.isLocalDiffeomorph_proj (I := 𝓘(ℝ, E)) (M := M) (n := 1)
  let oCov : Manifold.Orientation 𝓘(ℝ, E) (OrientationCover 𝓘(ℝ, E) M) (Fin (n + 1)) :=
    (OrientationCover.canonicalOrientation (I := 𝓘(ℝ, E)) (M := M)).reindex (finCongr hE)
  let vCov := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) pr v
  have hvCov := continuous_mpullback hpr hv
  have hfib_fin (x : M) : Finite ↥(pr ⁻¹' {x}) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_fiber_orientationCover x]; decide)
  have hZcov_eq : {p : OrientationCover 𝓘(ℝ, E) M | vCov p = 0} = pr ⁻¹' {x | v x = 0} := by
    ext p
    exact mpullback_eq_zero_iff hpr v p
  have hZcov : {p : OrientationCover 𝓘(ℝ, E) M | vCov p = 0}.Finite := by
    rw [hZcov_eq]
    exact hZ.preimage' fun x _ ↦ Set.toFinite (pr ⁻¹' {x})
  have hsum_cov := sum_vectorFieldIndex_eq_eulerChar_of_orientation hE oCov hvCov hZcov
  dsimp only at hsum_cov
  have heuler_cov := eulerChar_eq_mul_of_isCoveringMap (OrientationCover.isCoveringMap_proj
    𝓘(ℝ, E) M) hfib_fin (d := 2) (fun x ↦ natCard_fiber_orientationCover x)
  -- Group the sum over `hZcov.toFinset` by fibres of `pr`, each of cardinality `2`.
  have hsum_eq : ∑ p ∈ hZcov.toFinset, vectorFieldIndex hE hvCov p =
      2 * ∑ z ∈ hZ.toFinset, vectorFieldIndex hE hv z := by
    have hmap : ∀ p ∈ hZcov.toFinset, pr p ∈ hZ.toFinset := fun p hp ↦
      hZ.mem_toFinset.2 ((mpullback_eq_zero_iff hpr v p).1 (hZcov.mem_toFinset.1 hp))
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    let p₀ : OrientationCover 𝓘(ℝ, E) M := ⟨z, (Module.finBasis ℝ E).orientation⟩
    let p₁ : OrientationCover 𝓘(ℝ, E) M := VectorBundleOrientationCover.deck p₀
    have hne : p₀ ≠ p₁ := fun h ↦
      Module.Ray.ne_neg_self _ (VectorBundleOrientationCover.mk_eq_mk_iff.1
        (h.trans (VectorBundleOrientationCover.deck_apply p₀)))
    have hfib_set : hZcov.toFinset.filter (fun p ↦ pr p = z) = {p₀, p₁} := by
      ext p
      simp only [Finset.mem_filter, hZcov.mem_toFinset, mem_ofPred_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hpz⟩
        obtain ⟨y, ori⟩ := p
        dsimp [pr] at hpz
        subst hpz
        rcases _root_.Orientation.eq_or_eq_neg ori (Module.finBasis ℝ E).orientation (by simp) with
          rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (VectorBundleOrientationCover.deck_apply p₀).symm
      · rintro (rfl | rfl)
        · exact ⟨(mpullback_eq_zero_iff hpr v p₀).2 (hZ.mem_toFinset.1 hz), rfl⟩
        · exact ⟨(mpullback_eq_zero_iff hpr v p₁).2
            (by
              dsimp only [pr, p₁]
              rw [VectorBundleOrientationCover.proj_deck p₀]
              exact hZ.mem_toFinset.1 hz),
            VectorBundleOrientationCover.proj_deck p₀⟩
    rw [hfib_set, Finset.sum_pair hne]
    have hidx (q : OrientationCover 𝓘(ℝ, E) M) (hq : pr q = z) :
        vectorFieldIndex hE hvCov q = vectorFieldIndex hE hv z := by
      rw [vectorFieldIndex_eq_sectionIndex hE oCov hvCov q,
        ← vectorFieldIndex_eq_sectionIndex_orientationCover hE hv q]
      exact congrArg (vectorFieldIndex hE hv) hq
    rw [hidx p₀ rfl, hidx p₁ (VectorBundleOrientationCover.proj_deck p₀), two_mul]
  rw [hsum_eq, heuler_cov] at hsum_cov
  omega

/-- **Poincaré–Hopf Theorem over any finite superset of the zeros.** If `Z : Finset M` contains
all zeros of a continuous tangent vector field `v`, then `∑ z ∈ Z, vectorFieldIndex hE hv z`
equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_subset (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) {Z : Finset M}
    (hZ : ∀ x, v x = 0 → x ∈ Z) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ Z, vectorFieldIndex hE hv z = eulerChar M := by
  dsimp only
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  have hfin : {x | v x = 0}.Finite := Z.finite_toSet.subset fun x hx ↦ hZ x hx
  rw [← sum_vectorFieldIndex_eq_eulerChar hE hv hfin]
  symm
  refine Finset.sum_subset (fun x hx ↦ hZ x (hfin.mem_toFinset.1 hx)) fun x _ hx ↦ ?_
  exact vectorFieldIndex_of_ne_zero hE hv (by simpa [hfin.mem_toFinset] using hx)

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A continuous tangent vector field on a compact Hausdorff manifold whose zeros are all isolated
has only finitely many zeros. -/
theorem finite_zeroSet_of_isolated {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x))
    (hiso : ∀ z, v z = 0 → ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v x = 0 → x = z) :
    {x | v x = 0}.Finite := by
  have hclosed : IsClosed {x : M | v x = 0} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x
    have hxe : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hcont : ContinuousOn (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) e.baseSet :=
      continuous_snd.comp_continuousOn (e.continuousOn.comp hv.continuousOn fun y hy ↦
        e.mem_source.2 hy)
    have hopen : IsOpen (e.baseSet ∩ (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) ⁻¹' {0}ᶜ) :=
      hcont.isOpen_inter_preimage e.open_baseSet isOpen_compl_singleton
    refine ⟨e.baseSet ∩ (fun y ↦ (e (TotalSpace.mk' E y (v y))).2) ⁻¹' {0}ᶜ,
      fun y hy hvy ↦ hy.2 ?_, hopen, ⟨hxe, ?_⟩⟩
    · change (e (TotalSpace.mk' E y (v y))).2 = 0
      exact not_ne_iff.1 ((e.snd_apply_ne_zero_iff ℝ hy.1).not.2 (not_not.2 hvy))
    · change (e (TotalSpace.mk' E x (v x))).2 ≠ 0
      exact (e.snd_apply_ne_zero_iff ℝ hxe).2 hx
  refine hclosed.isCompact.finite ?_
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  obtain ⟨U, hUo, hzU, hUz⟩ := hiso z hz
  rw [Filter.inf_principal_eq_bot]
  exact Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds (hUo.mem_nhds hzU))
    self_mem_nhdsWithin) fun x hx hxz ↦ hx.2 (hUz x hx.1 hxz)

/-- **Poincaré–Hopf Theorem for isolated zeros.** If every zero of a continuous tangent vector
field `v` on a compact smooth boundaryless manifold `M` is isolated, then `{x | v x = 0}` is
finite and the sum of intrinsic local indices over it equals `TauCeti.eulerChar M`. -/
theorem sum_vectorFieldIndex_eq_eulerChar_of_isolated (hE : finrank ℝ E = n + 1)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x))
    (hiso : ∀ z, v z = 0 → ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, v x = 0 → x = z) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    ∑ z ∈ (finite_zeroSet_of_isolated hv hiso).toFinset, vectorFieldIndex hE hv z = eulerChar M :=
  sum_vectorFieldIndex_eq_eulerChar hE hv (finite_zeroSet_of_isolated hv hiso)

end PoincareHopfTheorem

/-! ### Section 3: Vanishing obstructions, Hairy Ball, and odd spheres -/

section VanishingObstructions

/-- Auxiliary type synonym to transport a manifold's `ChartedSpace` along a model diffeomorphism
without conflicting with existing `ChartedSpace` instances on `M`. -/
private def ModelTransported (M : Type) : Type := M

private instance {M : Type} [TopologicalSpace M] : TopologicalSpace (ModelTransported M) :=
  inferInstanceAs (TopologicalSpace M)

private instance {M : Type} [TopologicalSpace M] [T2Space M] : T2Space (ModelTransported M) :=
  inferInstanceAs (T2Space M)

private instance {M : Type} [TopologicalSpace M] [CompactSpace M] :
    CompactSpace (ModelTransported M) :=
  inferInstanceAs (CompactSpace M)

/-- **Euler characteristic obstruction to nowhere-vanishing tangent vector fields.** If a compact
smooth boundaryless manifold `M` of dimension `n + 1 ≥ 1` (modelled on any finite-dimensional real
normed space `E`) admits a continuous nowhere-vanishing tangent vector field, then
`TauCeti.eulerChar M = 0`. -/
theorem eulerChar_eq_zero_of_forall_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) (hne : ∀ x, v x ≠ 0) :
    have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
    eulerChar M = 0 := by
  have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let L : E ≃L[ℝ] F :=
    ((Module.finBasisOfFinrankEq ℝ E hE).equivFun.trans
      (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toLinearEquiv).toContinuousLinearEquiv
  let Φ : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, F)⟯ F := L.toDiffeomorph
  let _ : ChartedSpace F (ModelTransported M) := Φ.toHomeomorph.chartedSpaceComp M
  have _ : IsManifold 𝓘(ℝ, F) ∞ (ModelTransported M) := Φ.isManifold_chartedSpaceComp M
  let fDiffeo : ModelTransported M ≃ₘ^1⟮𝓘(ℝ, F), 𝓘(ℝ, E)⟯ M :=
    { toEquiv := Equiv.refl M
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, F) (M := ModelTransported M) 𝓘(ℝ, E) (M' := M) ∞ (fun x ↦ x) :=
          (Φ.contMDiff_chartedSpaceComp_left_iff (I'' := 𝓘(ℝ, E)) (X := M) (M := M)
            (f := id)).2 contMDiff_id
        exact h.of_le (by simp)
      contMDiff_invFun := by
        have h : ContMDiff 𝓘(ℝ, E) (M := M) 𝓘(ℝ, F) (M' := ModelTransported M) ∞ (fun x ↦ x) :=
          (Φ.contMDiff_chartedSpaceComp_iff (I'' := 𝓘(ℝ, E)) (X := M) (M := M)
            (f := id)).2 contMDiff_id
        exact h.of_le (by simp) }
  have hf : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, E) 1 fDiffeo := fDiffeo.isLocalDiffeomorph
  let vF := VectorField.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E) fDiffeo v
  have hvF := continuous_mpullback hf hv
  have hZ : {x : ModelTransported M | vF x = 0} = ∅ := by
    ext x
    simp only [vF, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rw [mpullback_eq_zero_iff hf]
    exact hne x
  have hsum := sum_vectorFieldIndex_eq_eulerChar
    (E := F) (M := ModelTransported M) (finrank_euclideanSpace_fin (𝕜 := ℝ)) hvF
    (hZ ▸ finite_empty)
  dsimp only at hsum
  have htoFinset : (hZ ▸ finite_empty : {x : ModelTransported M | vF x = 0}.Finite).toFinset =
      ∅ := by
    ext x
    simp [hZ]
  rw [htoFinset, Finset.sum_empty] at hsum
  exact hsum.symm

/-- **Existence of a zero whenever `χ(M) ≠ 0`.** On a compact smooth boundaryless manifold `M` of
dimension `n + 1 ≥ 1` with `TauCeti.eulerChar M ≠ 0`, every continuous tangent vector field
vanishes at some point. -/
theorem exists_eq_zero_of_eulerChar_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [CompactSpace M] (hχ : have : FiniteCWType M := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) M
      eulerChar M ≠ 0)
    {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' E x (v x)) :
    ∃ x : M, v x = 0 := by
  by_contra h
  push Not at h
  exact hχ (eulerChar_eq_zero_of_forall_ne_zero hE hv h)

/-- **Hairy Ball Theorem for even-dimensional real projective spaces.** For every `m ≥ 1`, every
continuous tangent vector field on `ℝP^{2m} = ℙ ℝ (Fin (2 * m + 1) → ℝ)` vanishes at some point. -/
theorem exists_eq_zero_realProjectiveSpace_even (m : ℕ) (hm : 1 ≤ m)
    {v : (x : ℙ ℝ (Fin (2 * m + 1) → ℝ)) → TangentSpace 𝓘(ℝ, Fin (2 * m) → ℝ) x}
    (hv : Continuous fun x ↦ TotalSpace.mk' (Fin (2 * m) → ℝ) x (v x)) :
    ∃ x, v x = 0 := by
  have hE : finrank ℝ (Fin (2 * m) → ℝ) = (2 * m - 1) + 1 := by
    rw [Module.finrank_fin_fun]
    omega
  refine exists_eq_zero_of_eulerChar_ne_zero hE ?_ hv
  dsimp only
  have : FiniteCWType (ℙ ℝ (Fin (2 * m + 1) → ℝ)) :=
    FiniteCWType.of_isManifold (I := 𝓘(ℝ, Fin (2 * m) → ℝ)) (ℙ ℝ (Fin (2 * m + 1) → ℝ))
  have hχ : eulerChar (ℙ ℝ (Fin (2 * m + 1) → ℝ)) = 1 := by
    rw [← (RealProjectiveSpace.homeomorphProjectivization (2 * m)).eulerChar_eq,
      eulerChar_realProjectiveSpace (2 * m)]
    simp
  rw [hχ]
  norm_num

/-- **Non-triviality of tangent bundles of even spheres.** For every `m ≥ 1`, the tangent bundle of
the even sphere `S^{2m}` admits no global continuous linear trivialization. -/
theorem not_exists_trivialization_tangentBundle_sphere_even (m : ℕ) (hm : 1 ≤ m) :
    ¬ ∃ (e : Trivialization (EuclideanSpace ℝ (Fin (2 * m)))
          (π (EuclideanSpace ℝ (Fin (2 * m)))
            (TangentSpace (𝓡 (2 * m)) :
              sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 → Type))),
        e.IsLinear ℝ ∧ e.baseSet = univ := by
  rintro ⟨e, he, huniv⟩
  let u₀ : EuclideanSpace ℝ (Fin (2 * m)) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hu₀ : u₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin (2 * m)) ↦ w ⟨0, by omega⟩) h
    simp [u₀] at h0
  let s : (x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) →
      TangentSpace (𝓡 (2 * m)) x := fun x ↦ e.symm x u₀
  have hs_cont : Continuous fun x ↦
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m))) x (s x) := by
    have hinv : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1 ↦
        e.invFun (x, u₀) :=
      e.toOpenPartialHomeomorph.continuousOn_invFun.comp_continuous
        (continuous_id.prodMk continuous_const) fun x ↦ e.mem_target.2 (by simp [huniv])
    refine hinv.congr fun x ↦ ?_
    have hbase : x ∈ e.baseSet := by simp [huniv]
    have hfst : (e.invFun (x, u₀)).proj = x := e.proj_symm_apply' hbase
    exact TotalSpace.ext hfst (by simp [s, Trivialization.symm_apply, hbase])
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin (2 * m))) = (2 * m - 1) + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  obtain ⟨x, hx⟩ := exists_eq_zero_of_eulerChar_ne_zero hE (by
    dsimp only
    have hχ : eulerChar (sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 1))) 1) = 2 := by
      rw [eulerChar_sphere (n := 2 * m) (finrank_euclideanSpace_fin (𝕜 := ℝ)), pow_mul,
        neg_one_sq, one_pow]
      norm_num
    rw [hχ]
    norm_num) hs_cont
  have hbase : x ∈ e.baseSet := by simp [huniv]
  have h0 : (e.linearEquivAt ℝ x hbase).symm u₀ = 0 := by
    simpa [s, Trivialization.linearEquivAt_symm_apply] using hx
  exact hu₀ ((e.linearEquivAt ℝ x hbase).symm.map_eq_zero_iff.1 h0)

/-- The canonical complex-structure isometry `J` on `ℝ^{2(m+1)}` pairing coordinates `2k` and
`2k + 1` as `(a, b) ↦ (-b, a)`. -/
private def oddSphereComplexStructure (m : ℕ) :
    EuclideanSpace ℝ (Fin (2 * m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin (2 * m + 2) ↦
        if h : i.val % 2 = 0 then -x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩
      map_add' := fun x y ↦ by
        ext i
        change (if h : i.val % 2 = 0 then -(x + y) ⟨i.val + 1, by omega⟩
            else (x + y) ⟨i.val - 1, by omega⟩) =
          (if h : i.val % 2 = 0 then -x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩) +
          (if h : i.val % 2 = 0 then -y ⟨i.val + 1, by omega⟩ else y ⟨i.val - 1, by omega⟩)
        split_ifs
        · change -(x _ + y _) = -x _ + -y _; ring
        · rfl
      map_smul' := fun c x ↦ by
        ext i
        change (if h : i.val % 2 = 0 then -(c • x) ⟨i.val + 1, by omega⟩
            else (c • x) ⟨i.val - 1, by omega⟩) =
          c * (if h : i.val % 2 = 0 then -x ⟨i.val + 1, by omega⟩ else x ⟨i.val - 1, by omega⟩)
        split_ifs
        · change -(c * x _) = c * -x _; ring
        · rfl }

/-- `oddSphereComplexStructure m` is orthogonal to the identity: `⟪x, J x⟫ = 0`. -/
private theorem inner_oddSphereComplexStructure (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    inner ℝ x (oddSphereComplexStructure m x) = 0 := by
  rw [PiLp.inner_apply]
  have hpair : ∀ k : Fin (m + 1),
      (oddSphereComplexStructure m x ⟨2 * k.val, by omega⟩ * x ⟨2 * k.val, by omega⟩) +
      (oddSphereComplexStructure m x ⟨2 * k.val + 1, by omega⟩ * x ⟨2 * k.val + 1, by omega⟩) =
          0 := by
    intro k
    have h0 : (2 * k.val) % 2 = 0 := by omega
    simp [oddSphereComplexStructure, h0]
    ring
  have hsum : (∑ i : Fin (2 * m + 2), oddSphereComplexStructure m x i * x i) =
      ∑ k : Fin (m + 1),
        ((oddSphereComplexStructure m x ⟨2 * k.val, by omega⟩ * x ⟨2 * k.val, by omega⟩) +
         (oddSphereComplexStructure m x ⟨2 * k.val + 1, by omega⟩ * x ⟨2 * k.val +
             1, by omega⟩)) := by
    let e : Fin (m + 1) × Fin 2 ≃ Fin (2 * m + 2) :=
      { toFun := fun ⟨k, j⟩ ↦ ⟨2 * k.val + j.val, by omega⟩
        invFun := fun i ↦ (⟨i.val / 2, by omega⟩, ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨k, j⟩ ↦ by ext <;> dsimp <;> omega
        right_inv := fun i ↦ by ext; dsimp; omega }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Fin.sum_univ_two, e]
  simpa only [RCLike.inner_apply, conj_trivial] using
    hsum.trans (Finset.sum_eq_zero fun k _ ↦ hpair k)

/-- `oddSphereComplexStructure m` preserves the Euclidean norm: `‖J x‖ = ‖x‖`. -/
private theorem norm_oddSphereComplexStructure (m : ℕ) (x : EuclideanSpace ℝ (Fin (2 * m + 2))) :
    ‖oddSphereComplexStructure m x‖ = ‖x‖ := by
  have hsq : ‖oddSphereComplexStructure m x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let σ : Equiv.Perm (Fin (2 * m + 2)) :=
      { toFun := fun i ↦ if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
        invFun := fun i ↦ if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
        left_inv := fun i ↦ by
          by_cases h : i.val % 2 = 0
          · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
            ext; simp [h, h1]
          · have h1 : (i.val - 1) % 2 = 0 := by omega
            ext; simp [h, h1]; omega
        right_inv := fun i ↦ by
          by_cases h : i.val % 2 = 0
          · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
            ext; simp [h, h1]
          · have h1 : (i.val - 1) % 2 = 0 := by omega
            ext; simp [h, h1]; omega }
    rw [← Equiv.sum_comp σ (fun i : Fin (2 * m + 2) ↦ ‖x i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : i.val % 2 = 0
    · simp [oddSphereComplexStructure, σ, h]
    · simp [oddSphereComplexStructure, σ, h]
  nlinarith [norm_nonneg (oddSphereComplexStructure m x), norm_nonneg x]

/-- **Nowhere-vanishing smooth tangent vector fields on odd-dimensional spheres.** For every
`m : ℕ`, the odd sphere `S^{2m+1} = Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1`
admits a smooth nowhere-vanishing tangent vector field. -/
theorem exists_smooth_vectorField_ne_zero_sphere_odd (m : ℕ) :
    ∃ v : (x : sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1) →
        TangentSpace (𝓡 (2 * m + 1)) x,
      ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞
        (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m + 1))) x (v x)) ∧
      ∀ x, v x ≠ 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (2 * m + 2))) = 2 * m + 1 + 1) :=
    ⟨finrank_euclideanSpace_fin (𝕜 := ℝ)⟩
  let S := sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1
  let J := oddSphereComplexStructure m
  have hmem (x : S) (t : ℝ) : Real.cos t • x.val + Real.sin t • J x.val ∈
      sphere (0 : EuclideanSpace ℝ (Fin (2 * m + 2))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hx1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.1 x.property
    have hJ1 : ‖J x.val‖ = 1 := (norm_oddSphereComplexStructure m x.val).trans hx1
    have hsq : ‖Real.cos t • x.val + Real.sin t • J x.val‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx1, hJ1,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
        inner_oddSphereComplexStructure, mul_zero, mul_zero, mul_zero, add_zero,
        Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (Real.cos t • x.val + Real.sin t • J x.val)]
  let F : S × ℝ → S := fun p ↦ ⟨Real.cos p.2 • p.1.val + Real.sin p.2 • J p.1.val, hmem p.1 p.2⟩
  have hF_smooth : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) ∞ F := by
    refine ContMDiff.codRestrict_sphere ?_ _
    have h1 : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2))) ∞
        (fun p : S × ℝ ↦ p.1.val) :=
      (contMDiff_coe_sphere (n := 2 * m + 1)).comp contMDiff_fst
    have h2 : ContMDiff ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun p : S × ℝ ↦ p.2) := contMDiff_snd
    exact ((Real.contDiff_cos.contMDiff.comp h2).smul h1).add
      ((Real.contDiff_sin.contMDiff.comp h2).smul (J.contDiff.contMDiff.comp h1))
  have hF0 (x : S) : F (x, 0) = x := by
    ext : 1; simp [F]
  let e1 : TangentSpace 𝓘(ℝ) (0 : ℝ) := (1 : ℝ)
  let v : (x : S) → TangentSpace (𝓡 (2 * m + 1)) x := fun x ↦
    cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) (hF0 x))
      (mfderiv 𝓘(ℝ) (𝓡 (2 * m + 1)) (fun t ↦ F (x, t)) 0 e1)
  have hpair_mdiff (x : S) : MDifferentiable 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ))
      (fun t : ℝ ↦ (x, t)) :=
    (contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) ∞ _).mdifferentiable (by simp)
  refine ⟨v, ?_, fun x hvx ↦ ?_⟩
  · let ι : S → TangentBundle ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (S × ℝ) := fun x ↦
      (equivTangentBundleProd (𝓡 (2 * m + 1)) S 𝓘(ℝ) ℝ).symm
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin (2 * m + 1))) x
            (0 : TangentSpace (𝓡 (2 * m + 1)) x),
          TotalSpace.mk' ℝ (0 : ℝ) e1)
    have hι : ContMDiff (𝓡 (2 * m + 1)) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)).tangent ∞ ι :=
      (contMDiff_equivTangentBundleProd_symm (I := 𝓡 (2 * m + 1)) (M := S)
        (I' := 𝓘(ℝ)) (M' := ℝ)).comp
        ((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 (2 * m + 1)) : S → Type)).prodMk
          contMDiff_const)
    have htg : ContMDiff (𝓡 (2 * m + 1)) (𝓡 (2 * m + 1)).tangent ∞
        (fun x : S ↦ tangentMap ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) F (ι x)) :=
      (hF_smooth.contMDiff_tangentMap (by simp)).comp hι
    refine htg.congr fun x ↦ ?_
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := (𝓡 (2 * m + 1)).prod 𝓘(ℝ))
      (I'' := 𝓡 (2 * m + 1)) (0 : ℝ)
      (hF_smooth.mdifferentiable (by simp) (x, 0)) (hpair_mdiff x 0)
    have hpair : mfderiv 𝓘(ℝ) ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (fun t : ℝ ↦ (x, t)) 0 e1 =
        (ι x).snd := by
      have hm := mfderiv_prodMk (I := 𝓘(ℝ)) (I' := 𝓡 (2 * m + 1)) (I'' := 𝓘(ℝ))
        (f := fun _ : ℝ ↦ x) (g := id) (x := (0 : ℝ))
        mdifferentiableAt_const mdifferentiableAt_id
      have h1 := congrArg (fun L ↦ L e1) hm
      rw [mfderiv_const, mfderiv_id] at h1
      exact h1
    have hval := congrArg (fun L ↦ L e1) hcomp
    simp only [ContinuousLinearMap.comp_apply, hpair] at hval
    refine TotalSpace.ext (hF0 x).symm ?_
    change HEq (v x) (mfderiv ((𝓡 (2 * m + 1)).prod 𝓘(ℝ)) (𝓡 (2 * m + 1)) F (x, 0) (ι x).snd)
    rw [← hval]
    exact cast_heq _ _
  · have hv0 : mfderiv 𝓘(ℝ) (𝓡 (2 * m + 1)) (fun t ↦ F (x, t)) 0 e1 = 0 := by
      have h1 := congrArg (cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) (hF0 x).symm)) hvx
      simp only [v, cast_cast, cast_eq] at h1
      have hcast0 : ∀ {a b : S} (hab : a = b),
          cast (congrArg (TangentSpace (𝓡 (2 * m + 1))) hab)
            (0 : TangentSpace (𝓡 (2 * m + 1)) a) = 0 := by
        rintro a _ rfl; rfl
      exact h1.trans (hcast0 (hF0 x).symm)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 (2 * m + 1))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))) (0 : ℝ)
      ((contMDiff_coe_sphere (n := 2 * m + 1) : ContMDiff _ _ ∞ _).mdifferentiable (by simp)
        (F (x, 0)))
      ((hF_smooth.mdifferentiable (by simp) (x, 0)).comp 0 (hpair_mdiff x 0))
    have hzero_push : mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))
        (fun t : ℝ ↦ Real.cos t • x.val + Real.sin t • J x.val) 0 e1 = 0 := by
      have h1 := congrArg (fun L ↦ L e1) hcomp
      simp only [ContinuousLinearMap.comp_apply] at h1
      change mfderiv 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 2)))
        (Subtype.val ∘ F ∘ Prod.mk x) 0 e1 = 0
      rw [h1, show (F ∘ Prod.mk x) = (fun t ↦ F (x, t)) from rfl, hv0, map_zero]
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.cos t • x.val +
        Real.sin t • J x.val) (J x.val) 0 := by
      have hc := (Real.hasDerivAt_cos 0).smul_const x.val
      have hs := (Real.hasDerivAt_sin 0).smul_const (J x.val)
      have hadd := hc.add hs
      simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at hadd
      exact hadd
    have hJx0 : J x.val = 0 := by
      have hf := hderiv.hasFDerivAt.fderiv
      have hval := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 2)) ↦ L 1) hf
      have hmf : (fderiv ℝ (fun t : ℝ ↦ Real.cos t • x.val + Real.sin t • J x.val) 0) 1 = 0 := by
        rw [mfderiv_eq_fderiv] at hzero_push
        exact hzero_push
      rw [hmf] at hval
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hval.symm
    have hnorm := (norm_oddSphereComplexStructure m x.val).trans
        (mem_sphere_zero_iff_norm.1 x.property)
    rw [hJx0, norm_zero] at hnorm
    norm_num at hnorm

end VanishingObstructions

end PaperLib.PoincareHopf
