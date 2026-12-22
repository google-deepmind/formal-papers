module

public import PaperLib.AlgebraicTopology.ToricTopology.QuadricMomentAngle
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Geometry.Manifold.LinearSlice
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Smooth Manifold Structures on Quadric Moment-Angle Spaces

Constructs explicit $C^\infty$ linear-slice atlases on the quadric real and complex moment-angle
spaces `P.QuadricRealMomentAngle` (dimension `n`, modeled on `𝓡 n`) and
`P.QuadricComplexMomentAngle` (dimension `Fintype.card F + n`, modeled on
`𝓡 (Fintype.card F + n)`) of any compact simple facet $H$-polytope `P : GeomHPolytope F n`,
establishes that the ambient inclusions into `F → ℝ` and `F → ℂ` are $C^\infty$ smooth embeddings,
and proves smoothness of the coordinatewise torus/sign translations and the real-locus inclusion.

## Main declarations

- `GeomHPolytope.chartedSpaceQuadricReal`, `GeomHPolytope.instChartedSpaceQuadricReal`,
  `GeomHPolytope.isManifold_quadricReal`, `GeomHPolytope.instIsManifoldQuadricReal`,
  `GeomHPolytope.isSmoothEmbedding_quadricReal_val`, `GeomHPolytope.contMDiff_quadricReal_iff`:
  explicit $C^\infty$ linear-slice manifold structure and smooth embedding for
  $\mathbb{R}\mathcal{Z}_P \hookrightarrow \mathbb{R}^F$.
- `GeomHPolytope.chartedSpaceQuadricComplex`, `GeomHPolytope.instChartedSpaceQuadricComplex`,
  `GeomHPolytope.isManifold_quadricComplex`, `GeomHPolytope.instIsManifoldQuadricComplex`,
  `GeomHPolytope.isSmoothEmbedding_quadricComplex_val`,
  `GeomHPolytope.contMDiff_quadricComplex_iff`:
  explicit $C^\infty$ polar-shear linear-slice manifold structure and smooth embedding for
  $\mathcal{Z}_P \hookrightarrow \mathbb{C}^F$.
- `GeomHPolytope.contMDiff_smul_quadricComplex`, `GeomHPolytope.contMDiff_smul_quadricReal`,
  `GeomHPolytope.contMDiff_realToComplexQuadric`:
  smoothness of left translations and the real-to-complex inclusion.

## References

* Nikolai Erokhovets, Elena Erokhovets, *On uniqueness of the equivariant smooth structure on a
  real moment-angle manifold*, arXiv:2503.00446 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Topology
open scoped Matrix Manifold ContDiff ComplexConjugate

namespace GeomHPolytope

/-! ### 1. Smooth manifold structure on `QuadricRealMomentAngle` -/

section RealManifold

variable {F : Type*} [Fintype F] {n : ℕ}

private noncomputable def realAmbientCLE (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) :
    (EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) ≃L[ℝ] (F → ℝ) := by
  let e := P.vertexFacetSplitEquiv hv
  let eLin : (EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) ≃ₗ[ℝ] (F → ℝ) :=
    { toFun := fun p f ↦ match e.symm f with
        | Sum.inl s => p.1 s
        | Sum.inr k => p.2 k
      invFun := fun u ↦ (WithLp.toLp 2 fun s ↦ u (e (Sum.inl s)), fun k ↦ u (e (Sum.inr k)))
      left_inv := fun ⟨a, b⟩ ↦ by
        ext i <;> simp only [Equiv.symm_apply_apply]
      right_inv := fun u ↦ by
        ext f
        dsimp only
        generalize h : e.symm f = y
        cases y with
        | inl s =>
          have hf : e (Sum.inl s) = f := by rw [← h, Equiv.apply_symm_apply]
          simp [hf]
        | inr k =>
          have hf : e (Sum.inr k) = f := by rw [← h, Equiv.apply_symm_apply]
          simp [hf]
      map_add' := fun p q ↦ by
        ext f
        dsimp only [Pi.add_apply]
        cases e.symm f <;> rfl
      map_smul' := fun c p ↦ by
        ext f
        dsimp only [Pi.smul_apply, RingHom.id_apply]
        cases e.symm f <;> rfl }
  exact eLin.toContinuousLinearEquiv

private lemma realAmbientCLE_apply_active (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (p : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ))
    (s : Fin n) :
    realAmbientCLE P hv p (P.vertexActiveEquiv hv s).val = p.1 s := by
  rw [← P.vertexFacetSplitEquiv_inl hv s]
  change (match (P.vertexFacetSplitEquiv hv).symm (P.vertexFacetSplitEquiv hv (Sum.inl s)) with
    | Sum.inl s' => p.1 s' | Sum.inr k' => p.2 k') = p.1 s
  rw [Equiv.symm_apply_apply]

private lemma realAmbientCLE_apply_inactive (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (p : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ))
    (k : Fin (Fintype.card F - n)) :
    realAmbientCLE P hv p (P.vertexInactiveEquiv hv k).val = p.2 k := by
  rw [← P.vertexFacetSplitEquiv_inr hv k]
  change (match (P.vertexFacetSplitEquiv hv).symm (P.vertexFacetSplitEquiv hv (Sum.inr k)) with
    | Sum.inl s' => p.1 s' | Sum.inr k' => p.2 k') = p.2 k
  rw [Equiv.symm_apply_apply]

private lemma realAmbientCLE_symm_fst (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (u : F → ℝ) (s : Fin n) :
    ((realAmbientCLE P hv).symm u).1 s = u (P.vertexActiveEquiv hv s).val := by
  have h := realAmbientCLE_apply_active P hv ((realAmbientCLE P hv).symm u) s
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

private lemma realAmbientCLE_symm_snd (P : GeomHPolytope F n) {v : Fin n → ℝ}
    (hv : v ∈ P.vertices) (u : F → ℝ) (k : Fin (Fintype.card F - n)) :
    ((realAmbientCLE P hv).symm u).2 k = u (P.vertexInactiveEquiv hv k).val := by
  have h := realAmbientCLE_apply_inactive P hv ((realAmbientCLE P hv).symm u) k
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def realSliceSrc {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) : Set (F → ℝ) :=
  {u | ∀ k : Fin (Fintype.card F - n),
    0 < sgn k * u (P.vertexInactiveEquiv hv k).val ∧
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2)}

private noncomputable def realSliceTgt {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) :=
  {p | ∀ k : Fin (Fintype.card F - n),
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2) ∧
    0 < sgn k * (p.2 k + sgn k * Real.sqrt
      (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2)))}

private noncomputable def realSliceToFun {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) (u : F → ℝ) :
    EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ) :=
  (WithLp.toLp 2 fun s ↦ u (P.vertexActiveEquiv hv s).val,
    fun k ↦ u (P.vertexInactiveEquiv hv k).val -
      sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2)))

private noncomputable def realSliceInvFun {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) : F → ℝ :=
  realAmbientCLE P hv
    (p.1, fun k ↦ p.2 k + sgn k * Real.sqrt
      (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2)))

private lemma contDiff_realSlackSq {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (k : Fin (Fintype.card F - n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦
      P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (y s) ^ 2)) :=
  (contDiff_vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val).comp
    (contDiff_pi.mpr fun s ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) s).pow 2)

private noncomputable def realSliceAmbientChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) :
    OpenPartialHomeomorph (F → ℝ)
      (EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) where
  toFun := realSliceToFun hP hv sgn
  invFun := realSliceInvFun hP hv sgn
  source := realSliceSrc hP hv sgn
  target := realSliceTgt hP hv sgn
  map_source' u hu k := by
    obtain ⟨h1, h2⟩ := hu k
    refine ⟨h2, ?_⟩
    dsimp only [realSliceToFun]
    simpa [sub_add_cancel] using h1
  map_target' p hp k := by
    obtain ⟨h1, h2⟩ := hp k
    dsimp only [realSliceInvFun]
    have hact : ∀ s, realAmbientCLE P hv
        (p.1, fun j ↦ p.2 j + sgn j * Real.sqrt
          (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv j).val (fun s' ↦ (p.1 s') ^ 2)))
        (P.vertexActiveEquiv hv s).val = p.1 s :=
      fun s ↦ realAmbientCLE_apply_active P hv _ s
    simp only [realAmbientCLE_apply_inactive, hact]
    exact ⟨h2, h1⟩
  left_inv' u _ := by
    apply (realAmbientCLE P hv).symm.injective
    dsimp only [realSliceInvFun, realSliceToFun]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    ext i
    · simp [realAmbientCLE_symm_fst]
    · simp [realAmbientCLE_symm_snd]
  right_inv' p _ := by
    ext i
    · dsimp only [realSliceToFun, realSliceInvFun]
      simp [realAmbientCLE_apply_active]
    · dsimp only [realSliceToFun, realSliceInvFun]
      have hact : ∀ s, realAmbientCLE P hv
          (p.1, fun j ↦ p.2 j + sgn j * Real.sqrt
            (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv j).val (fun s' ↦ (p.1 s') ^ 2)))
          (P.vertexActiveEquiv hv s).val = p.1 s :=
        fun s ↦ realAmbientCLE_apply_active P hv _ s
      simp only [realAmbientCLE_apply_inactive, hact]
      ring
  open_source := by
    have h : realSliceSrc hP hv sgn = ⋂ k : Fin (Fintype.card F - n),
        ({u : F → ℝ | 0 < sgn k * u (P.vertexInactiveEquiv hv k).val} ∩
         {u : F → ℝ | 0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
           (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2)}) := by
      ext u; simp [realSliceSrc]
    rw [h]
    refine isOpen_iInter_of_finite fun k ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const (continuous_const.mul (continuous_apply _))
    · exact isOpen_lt continuous_const ((contDiff_realSlackSq hP hv k).continuous.comp
        (continuous_pi fun s ↦ continuous_apply _))
  open_target := by
    have h : realSliceTgt hP hv sgn = ⋂ k : Fin (Fintype.card F - n),
        ({p : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ) |
            0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2)} ∩
         {p | 0 < sgn k * (p.2 k + sgn k * Real.sqrt
            (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦
                (p.1 s) ^ 2)))}) := by
      ext p; simp [realSliceTgt]
    rw [h]
    have hcont_p1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin (Fintype.card F - n) → ℝ) ↦ fun s : Fin n ↦ p.1 s) :=
      continuous_pi fun s ↦ (PiLp.continuous_apply 2 _ s).comp continuous_fst
    refine isOpen_iInter_of_finite fun k ↦ IsOpen.inter ?_ ?_
    · exact isOpen_lt continuous_const ((contDiff_realSlackSq hP hv k).continuous.comp hcont_p1)
    · exact isOpen_lt continuous_const (continuous_const.mul
        (((continuous_apply k).comp continuous_snd).add
          (continuous_const.mul (Real.continuous_sqrt.comp
            ((contDiff_realSlackSq hP hv k).continuous.comp hcont_p1)))))
  continuousOn_toFun := by
    have h1 : Continuous (fun u : F → ℝ ↦
        WithLp.toLp 2 fun s ↦ u (P.vertexActiveEquiv hv s).val) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s ↦ continuous_apply _)
    have h2 : Continuous (fun u : F → ℝ ↦ fun k ↦
        u (P.vertexInactiveEquiv hv k).val -
          sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
            (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2))) :=
      continuous_pi fun k ↦ (continuous_apply _).sub
        (continuous_const.mul (Real.continuous_sqrt.comp
          ((contDiff_realSlackSq hP hv k).continuous.comp
            (continuous_pi fun s ↦ continuous_apply _))))
    exact (h1.prodMk h2).continuousOn
  continuousOn_invFun := by
    have hcont_p1 : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin (Fintype.card F - n) → ℝ) ↦ fun s : Fin n ↦ p.1 s) :=
      continuous_pi fun s ↦ (PiLp.continuous_apply 2 _ s).comp continuous_fst
    have h2 : Continuous (fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin (Fintype.card F - n) → ℝ) ↦ fun k ↦
        p.2 k + sgn k * Real.sqrt
          (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2))) :=
      continuous_pi fun k ↦ ((continuous_apply k).comp continuous_snd).add
        (continuous_const.mul (Real.continuous_sqrt.comp
          ((contDiff_realSlackSq hP hv k).continuous.comp hcont_p1)))
    exact ((realAmbientCLE P hv).continuous.comp (continuous_fst.prodMk h2)).continuousOn

private lemma realSliceAmbientChart_isSliceChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) (hsgn : ∀ k, sgn k = 1 ∨ sgn k = -1) :
    TauCeti.IsSliceChart (realSliceAmbientChart hP hv sgn)
      ((univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({0} : Set (Fin (Fintype.card F - n) → ℝ)))
      P.quadricRealMomentAngleSet := by
  have hsgn_sq : ∀ k, sgn k ^ 2 = 1 := fun k ↦ by rcases hsgn k with h | h <;> simp [h]
  refine TauCeti.isSliceChart_iff.2 fun u hu ↦ ?_
  have hu' : ∀ k, 0 < sgn k * u (P.vertexInactiveEquiv hv k).val ∧
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2) := hu
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · intro huM
    obtain ⟨x, hx, hux⟩ := mem_quadricRealMomentAngleSet_iff.mp huM
    ext k
    have hR : P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2) =
        P.slack x (P.vertexInactiveEquiv hv k).val := by
      have hact : (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2) =
          (fun s ↦ P.slack x (P.vertexActiveEquiv hv s).val) := funext fun s ↦ hux _
      rw [hact, vertexSlackExpr_slack]
    change u (P.vertexInactiveEquiv hv k).val -
      sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2)) = 0
    rw [hR, ← hux (P.vertexInactiveEquiv hv k).val, Real.sqrt_sq_eq_abs]
    have hpos : 0 < sgn k * u (P.vertexInactiveEquiv hv k).val := (hu' k).1
    rcases hsgn k with h1 | hm1
    · rw [h1] at hpos ⊢
      rw [one_mul] at hpos ⊢
      rw [abs_of_pos hpos, sub_self]
    · rw [hm1] at hpos ⊢
      have hneg : u (P.vertexInactiveEquiv hv k).val < 0 := by linarith
      rw [abs_of_neg hneg]; ring
  · intro hzero
    let y : Fin n → ℝ := fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2
    let x : Fin n → ℝ := (P.vertexSlackHomeomorph hP hv).symm y
    have hx : x ∈ P.carrier :=
      vertexSlackHomeomorph_symm_mem_carrier hP hv (fun s ↦ sq_nonneg _)
        (fun k ↦ (hu' k).2.le)
    refine mem_quadricRealMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
    by_cases hf : f ∈ P.activeFacets v
    · let s := (P.vertexActiveEquiv hv).symm ⟨f, hf⟩
      have hs : (P.vertexActiveEquiv hv s).val = f := by simp [s]
      rw [← hs]
      exact (slack_vertexSlackHomeomorph_symm_active hP hv y s).symm
    · let k := (P.vertexInactiveEquiv hv).symm ⟨f, hf⟩
      have hk : (P.vertexInactiveEquiv hv k).val = f := by simp [k]
      rw [← hk]
      have hk0 : u (P.vertexInactiveEquiv hv k).val -
          sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) = 0 :=
        congr_fun hzero k
      have hueq : u (P.vertexInactiveEquiv hv k).val =
          sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) :=
        sub_eq_zero.mp hk0
      rw [hueq, mul_pow, hsgn_sq k, one_mul, Real.sq_sqrt (hu' k).2.le, vertexSlackExpr_def]

private lemma contMDiffOn_realSliceAmbientChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) :
    ContMDiffOn 𝓘(ℝ, F → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) ∞
      (realSliceAmbientChart hP hv sgn)
      (realSliceAmbientChart hP hv sgn).source := by
  intro u hu
  have hu' : ∀ k, 0 < sgn k * u (P.vertexInactiveEquiv hv k).val ∧
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2) := hu
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  have h1 : ContDiff ℝ ∞ (fun u : F → ℝ ↦
      WithLp.toLp 2 fun s ↦ u (P.vertexActiveEquiv hv s).val) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun s ↦ contDiff_apply ℝ (fun _ : F ↦ ℝ) _)
  have h2 : ContDiffAt ℝ ∞ (fun u : F → ℝ ↦ fun k ↦
      u (P.vertexInactiveEquiv hv k).val -
        sgn k * Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2))) u := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    have hR : ContDiffAt ℝ ∞ (fun u : F → ℝ ↦
        P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ (u (P.vertexActiveEquiv hv s).val) ^ 2)) u :=
      ((contDiff_realSlackSq hP hv k).comp
        (contDiff_pi.mpr fun s ↦ contDiff_apply ℝ (fun _ : F ↦ ℝ) _)).contDiffAt
    exact (contDiff_apply ℝ (fun _ : F ↦ ℝ) _).contDiffAt.sub
      (contDiffAt_const.mul ((Real.contDiffAt_sqrt (hu' k).2.ne').comp u hR))
  exact (h1.contDiffAt.prodMk h2).contDiffWithinAt

private lemma contMDiffOn_realSliceAmbientChart_symm {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (sgn : Fin (Fintype.card F - n) → ℝ) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ))
      𝓘(ℝ, F → ℝ) ∞
      (realSliceAmbientChart hP hv sgn).symm
      (realSliceAmbientChart hP hv sgn).target := by
  intro p hp
  have hp' : ∀ k,
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2) ∧
      0 < sgn k * (p.2 k + sgn k * Real.sqrt
        (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (p.1 s) ^ 2))) := hp
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  have hp1 : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ) ↦
      fun s : Fin n ↦ q.1 s) :=
    (EuclideanSpace.equiv (Fin n) ℝ).contDiff.comp contDiff_fst
  have h2 : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ) ↦
      fun k ↦ q.2 k + sgn k * Real.sqrt
        (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (q.1 s) ^ 2))) p := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    have hR : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ×
        (Fin (Fintype.card F - n) → ℝ) ↦
        P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ (q.1 s) ^ 2)) p :=
      ((contDiff_realSlackSq hP hv k).comp hp1).contDiffAt
    exact ((contDiff_apply ℝ (fun _ : Fin (Fintype.card F - n) ↦ ℝ) k).comp
      contDiff_snd).contDiffAt.add
      (contDiffAt_const.mul ((Real.contDiffAt_sqrt (hp' k).1.ne').comp p hR))
  exact ((realAmbientCLE P hv).contDiff.contDiffAt.comp p
    (contDiff_fst.contDiffAt.prodMk h2)).contDiffWithinAt

private noncomputable def realSliceSgn {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle) :
    Fin (Fintype.card F - n) → ℝ := fun k ↦
  let hv := (exists_vertex_mem_vertexOpen hP (P.realOrbitProj hP u)).choose_spec.1
  if 0 < (u : F → ℝ) (P.vertexInactiveEquiv hv k).val then 1 else -1

private lemma realSliceSgn_eq_one_or_neg_one {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle)
    (k : Fin (Fintype.card F - n)) :
    realSliceSgn hP u k = 1 ∨ realSliceSgn hP u k = -1 := by
  dsimp only [realSliceSgn]; split_ifs <;> simp

private noncomputable def realSliceAt {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle) :
    OpenPartialHomeomorph (F → ℝ)
      (EuclideanSpace ℝ (Fin n) × (Fin (Fintype.card F - n) → ℝ)) :=
  realSliceAmbientChart hP (exists_vertex_mem_vertexOpen hP (P.realOrbitProj hP u)).choose_spec.1
    (realSliceSgn hP u)

private lemma realSliceAt_isSlice {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle) :
    TauCeti.IsSliceChart (realSliceAt hP u)
      ((univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ ({0} : Set (Fin (Fintype.card F - n) → ℝ)))
      P.quadricRealMomentAngleSet :=
  realSliceAmbientChart_isSliceChart hP _ _ (realSliceSgn_eq_one_or_neg_one hP u)

private lemma realSliceAt_cover {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (u : P.QuadricRealMomentAngle) :
    (u : F → ℝ) ∈ (realSliceAt hP u).source := by
  set hspec := (exists_vertex_mem_vertexOpen hP (P.realOrbitProj hP u)).choose_spec
  set v := (exists_vertex_mem_vertexOpen hP (P.realOrbitProj hP u)).choose
  have hv : v ∈ P.vertices := hspec.1
  have hopen : P.realOrbitProj hP u ∈ P.vertexOpen v := hspec.2
  change ∀ k, 0 < realSliceSgn hP u k * (u : F → ℝ) (P.vertexInactiveEquiv hv k).val ∧
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ((u : F → ℝ) (P.vertexActiveEquiv hv s).val) ^ 2)
  intro k
  have hslack_pos : 0 < P.slack (P.realOrbitProj hP u).val (P.vertexInactiveEquiv hv k).val :=
    mem_vertexOpen_iff.mp hopen (P.vertexInactiveEquiv hv k).val
        (P.vertexInactiveEquiv hv k).property
  have hsq_pos : 0 < ((u : F → ℝ) (P.vertexInactiveEquiv hv k).val) ^ 2 := by
    rwa [← slack_realOrbitProj hP u]
  have hne : (u : F → ℝ) (P.vertexInactiveEquiv hv k).val ≠ 0 := by
    intro h0; rw [h0] at hsq_pos; norm_num at hsq_pos
  have hR : P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ((u : F → ℝ) (P.vertexActiveEquiv hv s).val) ^ 2) =
      P.slack (P.realOrbitProj hP u).val (P.vertexInactiveEquiv hv k).val := by
    have hact : (fun s ↦ ((u : F → ℝ) (P.vertexActiveEquiv hv s).val) ^ 2) =
        (fun s ↦ P.slack (P.realOrbitProj hP u).val (P.vertexActiveEquiv hv s).val) :=
      funext fun s ↦ (slack_realOrbitProj hP u _).symm
    rw [hact, vertexSlackExpr_slack]
  refine ⟨?_, by rwa [hR]⟩
  dsimp only [realSliceSgn]
  split_ifs with hpos
  · linarith
  · have hlt : (u : F → ℝ) (P.vertexInactiveEquiv hv k).val < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) hne
    linarith

/-- Explicit $C^\infty$ `ChartedSpace` structure on `P.QuadricRealMomentAngle` modeled on
`EuclideanSpace ℝ (Fin n)`. -/
@[instance_reducible]
noncomputable def chartedSpaceQuadricReal (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) P.QuadricRealMomentAngle :=
  TauCeti.linearSliceChartedSpace (realSliceAt hP) (realSliceAt_isSlice hP) (realSliceAt_cover hP)

/-- Canonical `ChartedSpace` instance on `P.QuadricRealMomentAngle` under
`[Fact P.IsCompactSimpleHPolytope]`. -/
noncomputable instance instChartedSpaceQuadricReal (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) P.QuadricRealMomentAngle :=
  P.chartedSpaceQuadricReal hP.out

/-- `P.QuadricRealMomentAngle` is a $C^\infty$ real manifold modeled on `𝓡 n`. -/
theorem isManifold_quadricReal {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    let := P.chartedSpaceQuadricReal hP
    IsManifold (𝓡 n) ∞ P.QuadricRealMomentAngle := by
  let := P.chartedSpaceQuadricReal hP
  exact TauCeti.isManifold_linearSliceChartedSpace (realSliceAt hP) (realSliceAt_isSlice hP)
    (fun u z hz ↦ (contMDiffOn_realSliceAmbientChart hP _ _).contMDiffAt
      ((realSliceAt hP u).open_source.mem_nhds hz))
    (fun u z hz ↦ (contMDiffOn_realSliceAmbientChart_symm hP _ _).contMDiffAt
      ((realSliceAt hP u).open_target.mem_nhds hz))
    (realSliceAt_cover hP)

noncomputable instance instIsManifoldQuadricReal (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    IsManifold (𝓡 n) ∞ P.QuadricRealMomentAngle :=
  isManifold_quadricReal hP.out

/-- The subtype inclusion `P.QuadricRealMomentAngle → (F → ℝ)` is a $C^\infty$ smooth embedding. -/
theorem isSmoothEmbedding_quadricReal_val (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    Manifold.IsSmoothEmbedding (𝓡 n) 𝓘(ℝ, F → ℝ) ∞
      (fun u : P.QuadricRealMomentAngle ↦ (u.val : F → ℝ)) := by
  exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace
    (I := 𝓘(ℝ, F → ℝ)) (realSliceAt hP.out) (realSliceAt_isSlice hP.out)
    (fun u ↦ realAmbientCLE P (exists_vertex_mem_vertexOpen hP.out
      (P.realOrbitProj hP.out u)).choose_spec.1)
    (fun u ↦ contMDiffOn_realSliceAmbientChart hP.out _ _)
    (fun u ↦ contMDiffOn_realSliceAmbientChart_symm hP.out _ _)
    (realSliceAt_cover hP.out)

/-- A map into `P.QuadricRealMomentAngle` is $C^r$ iff its composition with `Subtype.val` into
`F → ℝ` is $C^r$. -/
theorem contMDiff_quadricReal_iff (P : GeomHPolytope F n) [hP : Fact P.IsCompactSimpleHPolytope]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} (hr : r ≤ ∞)
    {f : M → P.QuadricRealMomentAngle} :
    ContMDiff I (𝓡 n) r f ↔ ContMDiff I 𝓘(ℝ, F → ℝ) r (fun x ↦ (f x).val) :=
  ((isSmoothEmbedding_quadricReal_val P).of_le hr).contMDiff_iff_comp

end RealManifold

/-! ### 2. Smooth manifold structure on `QuadricComplexMomentAngle` -/

section ComplexManifold

variable {F : Type*} [Fintype F] {n : ℕ}

private noncomputable def complexTangCLE (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    ((Fin n → ℂ) × (Fin (Fintype.card F - n) → ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Fintype.card F + n)) := by
  have hle : n ≤ Fintype.card F := dim_le_card_facets hP
  have hdim : Module.finrank ℝ ((Fin n → ℂ) × (Fin (Fintype.card F - n) → ℝ)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (Fintype.card F + n))) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_fin_fun,
      finrank_euclideanSpace_fin]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  exact ContinuousLinearEquiv.ofFinrankEq hdim

private noncomputable def complexAmbientCLE (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    (EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) ≃L[ℝ]
      (F → ℂ) := by
  have hle : n ≤ Fintype.card F := dim_le_card_facets hP
  have hdim : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) =
      Module.finrank ℝ (F → ℂ) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun,
      Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    omega
  exact ContinuousLinearEquiv.ofFinrankEq hdim

private lemma contDiff_complexSlackSq {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (k : Fin (Fintype.card F - n)) :
    ContDiff ℝ ∞ (fun y : Fin n → ℂ ↦
      P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ ‖y s‖ ^ 2)) :=
  (contDiff_vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val).comp
    (contDiff_pi.mpr fun s ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) s).norm_sq ℝ)

private noncomputable def complexSliceSrc {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) : Set (F → ℂ) :=
  {z | ∀ k : Fin (Fintype.card F - n),
    0 < (starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val).re ∧
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2)}

private noncomputable def complexSliceTgt {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices) :
    Set (EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) :=
  {p | ∀ k : Fin (Fintype.card F - n),
    let y := ((complexTangCLE P hP).symm p.1).1
    let θ := ((complexTangCLE P hP).symm p.1).2 k
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ ‖y s‖ ^ 2) ∧
    0 < p.2 k + Real.sqrt
      (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val (fun s ↦ ‖y s‖ ^ 2)) ∧
    θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}

private noncomputable def complexSliceToFun {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) (z : F → ℂ) :
    EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ) :=
  (complexTangCLE P hP (fun s ↦ z (P.vertexActiveEquiv hv s).val,
      fun k ↦ Complex.arg (starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val)),
    fun k ↦ ‖z (P.vertexInactiveEquiv hv k).val‖ -
      Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2)))

private noncomputable def complexSliceInvFun {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ)
    (p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) :
    F → ℂ := fun f ↦
  let y := ((complexTangCLE P hP).symm p.1).1
  let θ := ((complexTangCLE P hP).symm p.1).2
  match (P.vertexFacetSplitEquiv hv).symm f with
  | Sum.inl s => y s
  | Sum.inr k =>
    ζ k * ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ‖y s‖ ^ 2)) : ℝ) : ℂ) * Complex.exp ((θ k : ℂ) * Complex.I)

private lemma complexSliceInvFun_active {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ)
    (p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ))
    (s : Fin n) :
    complexSliceInvFun hP hv ζ p (P.vertexActiveEquiv hv s).val =
      ((complexTangCLE P hP).symm p.1).1 s := by
  rw [← P.vertexFacetSplitEquiv_inl hv s]
  dsimp only [complexSliceInvFun]
  rw [Equiv.symm_apply_apply]

private lemma complexSliceInvFun_inactive {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ)
    (p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ))
    (k : Fin (Fintype.card F - n)) :
    complexSliceInvFun hP hv ζ p (P.vertexInactiveEquiv hv k).val =
      ζ k * ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖((complexTangCLE P hP).symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
        Complex.exp ((((complexTangCLE P hP).symm p.1).2 k : ℂ) * Complex.I) := by
  conv_lhs => rw [← P.vertexFacetSplitEquiv_inr hv k]
  dsimp only [complexSliceInvFun]
  rw [Equiv.symm_apply_apply]

private noncomputable def complexSliceAmbientChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) :
    OpenPartialHomeomorph (F → ℂ)
      (EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) := by
  have hζ_mul : ∀ k, ζ k * starRingEnd ℂ (ζ k) = 1 := fun k ↦ by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ k]; simp
  have hζ_mul' : ∀ k, starRingEnd ℂ (ζ k) * ζ k = 1 := fun k ↦ by
    rw [mul_comm]; exact hζ_mul k
  let eT := complexTangCLE P hP
  refine
    { toFun := complexSliceToFun hP hv ζ
      invFun := complexSliceInvFun hP hv ζ
      source := complexSliceSrc hP hv ζ
      target := complexSliceTgt hP hv
      map_source' := fun z hz k ↦ by
        obtain ⟨hre, hRpos⟩ := hz k
        dsimp only [complexSliceToFun]
        rw [ContinuousLinearEquiv.symm_apply_apply]
        have hnz : z (P.vertexInactiveEquiv hv k).val ≠ 0 := by
          intro h0; rw [h0, mul_zero, Complex.zero_re] at hre; exact lt_irrefl 0 hre
        refine ⟨hRpos, by rw [sub_add_cancel]; exact norm_pos_iff.mpr hnz, ?_⟩
        exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre),
          Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre)⟩
      map_target' := fun p hp k ↦ by
        obtain ⟨hRpos, hrpos, hθ⟩ := hp k
        have hact : ∀ s, complexSliceInvFun hP hv ζ p (P.vertexActiveEquiv hv s).val =
            (eT.symm p.1).1 s := complexSliceInvFun_active hP hv ζ p
        simp only [complexSliceInvFun_inactive, hact]
        refine ⟨?_, hRpos⟩
        have hmul : starRingEnd ℂ (ζ k) *
            (ζ k * ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
              Complex.exp (((eT.symm p.1).2 k : ℂ) * Complex.I)) =
            ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
              Complex.exp (((eT.symm p.1).2 k : ℂ) * Complex.I) := by
          calc _ = (starRingEnd ℂ (ζ k) * ζ k) *
                (((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                    (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (((eT.symm p.1).2 k : ℂ) * Complex.I)) := by ring
            _ = _ := by rw [hζ_mul' k, one_mul]
        rw [hmul, Complex.exp_mul_I]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        exact mul_pos hrpos (Real.cos_pos_of_mem_Ioo hθ)
      left_inv' := fun z _ ↦ by
        ext f
        dsimp only [complexSliceInvFun, complexSliceToFun]
        rw [ContinuousLinearEquiv.symm_apply_apply]
        generalize hf : (P.vertexFacetSplitEquiv hv).symm f = y
        cases y with
        | inl s =>
          have hfeq : (P.vertexActiveEquiv hv s).val = f := by
            rw [← P.vertexFacetSplitEquiv_inl hv s, ← hf, Equiv.apply_symm_apply]
          simp [hfeq]
        | inr k =>
          have hfeq : (P.vertexInactiveEquiv hv k).val = f := by
            rw [← P.vertexFacetSplitEquiv_inr hv k, ← hf, Equiv.apply_symm_apply]
          dsimp only
          rw [sub_add_cancel]
          set w : ℂ := starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val
          have hnorm_w : ‖w‖ = ‖z (P.vertexInactiveEquiv hv k).val‖ := by
            simp [w, hζ k]
          calc ζ k * (‖z (P.vertexInactiveEquiv hv k).val‖ : ℂ) *
                Complex.exp ((Complex.arg w : ℂ) * Complex.I)
              = ζ k * ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by
                rw [hnorm_w]; ring
            _ = ζ k * w := by rw [Complex.norm_mul_exp_arg_mul_I]
            _ = (ζ k * starRingEnd ℂ (ζ k)) * z (P.vertexInactiveEquiv hv k).val := by
                dsimp only [w]; ring
            _ = z f := by rw [hζ_mul k, one_mul, hfeq]
      right_inv' := fun p hp ↦ by
        ext1
        · dsimp only [complexSliceToFun]
          have hact : (fun s ↦ complexSliceInvFun hP hv ζ p (P.vertexActiveEquiv hv s).val) =
              (eT.symm p.1).1 := funext (complexSliceInvFun_active hP hv ζ p)
          have harg : (fun k ↦ Complex.arg (starRingEnd ℂ (ζ k) *
              complexSliceInvFun hP hv ζ p (P.vertexInactiveEquiv hv k).val)) =
                  (eT.symm p.1).2 := by
            ext k
            obtain ⟨_, hrpos, hθ⟩ := hp k
            rw [complexSliceInvFun_inactive]
            have hmul : starRingEnd ℂ (ζ k) *
                (ζ k * ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                    (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
                  Complex.exp (((eT.symm p.1).2 k : ℂ) * Complex.I)) =
                ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                    (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
                  (Complex.cos ((eT.symm p.1).2 k) +
                    Complex.sin ((eT.symm p.1).2 k) * Complex.I) := by
              rw [← Complex.exp_mul_I]
              calc _ = (starRingEnd ℂ (ζ k) * ζ k) *
                    (((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                        (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ) *
                      Complex.exp (((eT.symm p.1).2 k : ℂ) * Complex.I)) := by ring
                _ = _ := by rw [hζ_mul' k, one_mul]
            rw [hmul]
            have hIoc : (eT.symm p.1).2 k ∈ Set.Ioc (-Real.pi) Real.pi :=
              ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
            exact Complex.arg_mul_cos_add_sin_mul_I hrpos hIoc
          rw [hact, harg]
          simp [eT]
        · ext k
          dsimp only [complexSliceToFun]
          obtain ⟨_, hrpos, _⟩ := hp k
          have hact : ∀ s, complexSliceInvFun hP hv ζ p (P.vertexActiveEquiv hv s).val =
              (eT.symm p.1).1 s := complexSliceInvFun_active hP hv ζ p
          simp only [complexSliceInvFun_inactive, hact, norm_mul, hζ k, one_mul,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
            Complex.norm_exp_ofReal_mul_I, mul_one, eT, add_sub_cancel_right]
      open_source := by
        have h : complexSliceSrc hP hv ζ = ⋂ k : Fin (Fintype.card F - n),
            ({z : F → ℂ | 0 < (starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val).re} ∩
             {z : F → ℂ | 0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
               (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2)}) := by
          ext z; simp [complexSliceSrc]
        rw [h]
        refine isOpen_iInter_of_finite fun k ↦ IsOpen.inter ?_ ?_
        · exact isOpen_lt continuous_const
            (Complex.continuous_re.comp (continuous_const.mul (continuous_apply _)))
        · exact isOpen_lt continuous_const ((contDiff_complexSlackSq hP hv k).continuous.comp
            (continuous_pi fun s ↦ continuous_apply _))
      open_target := by
        have h : complexSliceTgt hP hv = ⋂ k : Fin (Fintype.card F - n),
            ({p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
                (Fin (Fintype.card F - n) → ℝ) |
                0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                  (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)} ∩
             {p | 0 < p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                  (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2))} ∩
             {p | (eT.symm p.1).2 k ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)}) := by
          ext p; simp [complexSliceTgt, eT, and_assoc]
        rw [h]
        have hy_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
            (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm p.1).1) :=
          continuous_fst.comp (eT.symm.continuous.comp continuous_fst)
        have hθ_cont : ∀ k, Continuous (fun p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
            (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm p.1).2 k) := fun k ↦
          (continuous_apply k).comp (continuous_snd.comp (eT.symm.continuous.comp continuous_fst))
        refine isOpen_iInter_of_finite fun k ↦ (IsOpen.inter ?_ ?_).inter ?_
        · exact isOpen_lt continuous_const
            ((contDiff_complexSlackSq hP hv k).continuous.comp hy_cont)
        · exact isOpen_lt continuous_const (((continuous_apply k).comp continuous_snd).add
            (Real.continuous_sqrt.comp
              ((contDiff_complexSlackSq hP hv k).continuous.comp hy_cont)))
        · exact isOpen_Ioo.preimage (hθ_cont k)
      continuousOn_toFun := by
        refine ContinuousOn.prodMk ?_ ?_
        · refine eT.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
          · exact (continuous_pi fun s ↦ continuous_apply _).continuousOn
          · refine continuousOn_pi.mpr fun k z hz ↦ ?_
            have hslit : starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val ∈
                Complex.slitPlane := Or.inl (hz k).1
            have hmul_cont : Continuous (fun w : F → ℂ ↦
                starRingEnd ℂ (ζ k) * w (P.vertexInactiveEquiv hv k).val) :=
              continuous_const.mul (continuous_apply _)
            exact ((Complex.continuousAt_arg hslit).comp
              (f := fun w : F → ℂ ↦ starRingEnd ℂ (ζ k) * w (P.vertexInactiveEquiv hv k).val)
              (x := z) hmul_cont.continuousAt).continuousWithinAt
        · exact (continuous_pi fun k ↦
            (continuous_norm.comp (continuous_apply _)).sub
              (Real.continuous_sqrt.comp ((contDiff_complexSlackSq hP hv k).continuous.comp
                (continuous_pi fun s ↦ continuous_apply _)))).continuousOn
      continuousOn_invFun := by
        have hy_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
            (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm p.1).1) :=
          continuous_fst.comp (eT.symm.continuous.comp continuous_fst)
        have hθ_cont : ∀ k, Continuous (fun p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
            (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm p.1).2 k) := fun k ↦
          (continuous_apply k).comp (continuous_snd.comp (eT.symm.continuous.comp continuous_fst))
        refine (continuous_pi fun f ↦ ?_).continuousOn
        dsimp only [complexSliceInvFun]
        cases (P.vertexFacetSplitEquiv hv).symm f with
        | inl s => exact (continuous_apply s).comp hy_cont
        | inr k =>
          have hr_cont : Continuous (fun p : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
              (Fin (Fintype.card F - n) → ℝ) ↦
              ((p.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
                (fun s ↦ ‖(eT.symm p.1).1 s‖ ^ 2)) : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp
              (((continuous_apply k).comp continuous_snd).add
                (Real.continuous_sqrt.comp
                  ((contDiff_complexSlackSq hP hv k).continuous.comp hy_cont)))
          exact (continuous_const.mul hr_cont).mul
            (Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp (hθ_cont k)).mul continuous_const)) }

private lemma complexSliceAmbientChart_isSliceChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) :
    TauCeti.IsSliceChart (complexSliceAmbientChart hP hv ζ hζ)
      ((univ : Set (EuclideanSpace ℝ (Fin (Fintype.card F + n)))) ×ˢ
        ({0} : Set (Fin (Fintype.card F - n) → ℝ)))
      P.quadricComplexMomentAngleSet := by
  refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
  have hz' : ∀ k, 0 < (starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val).re ∧
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2) := hz
  simp only [Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff, true_and]
  constructor
  · intro hzM
    obtain ⟨x, hx, hzx⟩ := mem_quadricComplexMomentAngleSet_iff.mp hzM
    ext k
    have hR : P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2) =
        P.slack x (P.vertexInactiveEquiv hv k).val := by
      have hact : (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2) =
          (fun s ↦ P.slack x (P.vertexActiveEquiv hv s).val) := funext fun s ↦ hzx _
      rw [hact, vertexSlackExpr_slack]
    change ‖z (P.vertexInactiveEquiv hv k).val‖ -
      Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2)) = 0
    rw [hR, ← hzx (P.vertexInactiveEquiv hv k).val, Real.sqrt_sq (norm_nonneg _), sub_self]
  · intro hzero
    let y : Fin n → ℝ := fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2
    let x : Fin n → ℝ := (P.vertexSlackHomeomorph hP hv).symm y
    have hx : x ∈ P.carrier :=
      vertexSlackHomeomorph_symm_mem_carrier hP hv (fun s ↦ sq_nonneg _)
        (fun k ↦ (hz' k).2.le)
    refine mem_quadricComplexMomentAngleSet_iff.mpr ⟨x, hx, fun f ↦ ?_⟩
    by_cases hf : f ∈ P.activeFacets v
    · let s := (P.vertexActiveEquiv hv).symm ⟨f, hf⟩
      have hs : (P.vertexActiveEquiv hv s).val = f := by simp [s]
      rw [← hs]
      exact (slack_vertexSlackHomeomorph_symm_active hP hv y s).symm
    · let k := (P.vertexInactiveEquiv hv).symm ⟨f, hf⟩
      have hk : (P.vertexInactiveEquiv hv k).val = f := by simp [k]
      rw [← hk]
      have hk0 : ‖z (P.vertexInactiveEquiv hv k).val‖ -
          Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) = 0 :=
        congr_fun hzero k
      have hnorm : ‖z (P.vertexInactiveEquiv hv k).val‖ =
          Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val y) :=
        sub_eq_zero.mp hk0
      rw [hnorm, Real.sq_sqrt (hz' k).2.le, vertexSlackExpr_def]

private lemma contMDiffOn_complexSliceAmbientChart {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) :
    ContMDiffOn 𝓘(ℝ, F → ℂ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) ∞
      (complexSliceAmbientChart hP hv ζ hζ)
      (complexSliceAmbientChart hP hv ζ hζ).source := by
  intro z hz
  have hz' : ∀ k, 0 < (starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val).re ∧
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖z (P.vertexActiveEquiv hv s).val‖ ^ 2) := hz
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  have hact : ContDiff ℝ ∞ (fun w : F → ℂ ↦ fun s ↦ w (P.vertexActiveEquiv hv s).val) :=
    contDiff_pi.mpr fun s ↦ contDiff_apply ℝ (fun _ : F ↦ ℂ) _
  have harg : ContDiffAt ℝ ∞ (fun w : F → ℂ ↦ fun k ↦
      Complex.arg (starRingEnd ℂ (ζ k) * w (P.vertexInactiveEquiv hv k).val)) z := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    have hslit : starRingEnd ℂ (ζ k) * z (P.vertexInactiveEquiv hv k).val ∈ Complex.slitPlane :=
      Or.inl (hz' k).1
    have hmul : ContDiff ℝ ∞ (fun w : F → ℂ ↦
        starRingEnd ℂ (ζ k) * w (P.vertexInactiveEquiv hv k).val) :=
      contDiff_const.mul (contDiff_apply ℝ (fun _ : F ↦ ℂ) _)
    exact (Complex.contDiffAt_arg hslit).comp z hmul.contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun w : F → ℂ ↦
      complexTangCLE P hP
        (fun s ↦ w (P.vertexActiveEquiv hv s).val,
         fun k ↦ Complex.arg (starRingEnd ℂ (ζ k) * w (P.vertexInactiveEquiv hv k).val))) z :=
    (complexTangCLE P hP).contDiff.contDiffAt.comp z (hact.contDiffAt.prodMk harg)
  have h2 : ContDiffAt ℝ ∞ (fun w : F → ℂ ↦ fun k ↦
      ‖w (P.vertexInactiveEquiv hv k).val‖ -
        Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ ‖w (P.vertexActiveEquiv hv s).val‖ ^ 2))) z := by
    refine contDiffAt_pi.mpr fun k ↦ ?_
    have hnz : z (P.vertexInactiveEquiv hv k).val ≠ 0 := by
      intro h0; have hre := (hz' k).1; rw [h0, mul_zero, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have hnorm : ContDiffAt ℝ ∞ (fun w : F → ℂ ↦ ‖w (P.vertexInactiveEquiv hv k).val‖) z :=
      (contDiffAt_norm ℝ hnz).comp z (contDiff_apply ℝ (fun _ : F ↦ ℂ) _).contDiffAt
    have hR : ContDiffAt ℝ ∞ (fun w : F → ℂ ↦
        P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ ‖w (P.vertexActiveEquiv hv s).val‖ ^ 2)) z :=
      ((contDiff_complexSlackSq hP hv k).comp hact).contDiffAt
    exact hnorm.sub ((Real.contDiffAt_sqrt (hz' k).2.ne').comp z hR)
  exact (h1.prodMk h2).contDiffWithinAt

private lemma contMDiffOn_complexSliceAmbientChart_symm {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) {v : Fin n → ℝ} (hv : v ∈ P.vertices)
    (ζ : Fin (Fintype.card F - n) → ℂ) (hζ : ∀ k, ‖ζ k‖ = 1) :
    ContMDiffOn
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ))
      𝓘(ℝ, F → ℂ) ∞
      (complexSliceAmbientChart hP hv ζ hζ).symm
      (complexSliceAmbientChart hP hv ζ hζ).target := by
  intro p hp
  have hp' : ∀ k,
      0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
        (fun s ↦ ‖((complexTangCLE P hP).symm p.1).1 s‖ ^ 2) := fun k ↦ (hp k).1
  rw [contMDiffWithinAt_iff_contDiffWithinAt]
  let eT := complexTangCLE P hP
  have hy : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
      (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm q.1).1) :=
    contDiff_fst.comp (eT.symm.contDiff.comp contDiff_fst)
  have hθ : ∀ k, ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
      (Fin (Fintype.card F - n) → ℝ) ↦ (eT.symm q.1).2 k) := fun k ↦
    (contDiff_apply ℝ (fun _ : Fin (Fintype.card F - n) ↦ ℝ) k).comp
      (contDiff_snd.comp (eT.symm.contDiff.comp contDiff_fst))
  refine (contDiffAt_pi.mpr fun f ↦ ?_).contDiffWithinAt
  change ContDiffAt ℝ ∞ (fun q ↦ complexSliceInvFun hP hv ζ q f) p
  dsimp only [complexSliceInvFun]
  cases (P.vertexFacetSplitEquiv hv).symm f with
  | inl s => exact ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) s).comp hy).contDiffAt
  | inr k =>
    have hR : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
        (Fin (Fintype.card F - n) → ℝ) ↦
        P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ ‖(eT.symm q.1).1 s‖ ^ 2)) p :=
      ((contDiff_complexSlackSq hP hv k).comp hy).contDiffAt
    have hr : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
        (Fin (Fintype.card F - n) → ℝ) ↦
        ((q.2 k + Real.sqrt (P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
          (fun s ↦ ‖(eT.symm q.1).1 s‖ ^ 2)) : ℝ) : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p
        (((contDiff_apply ℝ (fun _ : Fin (Fintype.card F - n) ↦ ℝ) k).comp
          contDiff_snd).contDiffAt.add
          ((Real.contDiffAt_sqrt (hp' k).ne').comp p hR))
    have hexp : ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin (Fintype.card F + n)) ×
        (Fin (Fintype.card F - n) → ℝ) ↦
        Complex.exp (((eT.symm q.1).2 k : ℂ) * Complex.I)) :=
      ((Complex.ofRealCLM.contDiff.comp (hθ k)).mul contDiff_const).cexp
    exact (contDiffAt_const.mul hr).mul hexp.contDiffAt

private noncomputable def complexSliceDir {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (z : P.QuadricComplexMomentAngle) :
    Fin (Fintype.card F - n) → ℂ := fun k ↦
  let hv := (exists_vertex_mem_vertexOpen hP (P.complexOrbitProj hP z)).choose_spec.1
  (z : F → ℂ) (P.vertexInactiveEquiv hv k).val /
    (‖(z : F → ℂ) (P.vertexInactiveEquiv hv k).val‖ : ℂ)

private lemma norm_complexSliceDir {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (z : P.QuadricComplexMomentAngle)
    (k : Fin (Fintype.card F - n)) : ‖complexSliceDir hP z k‖ = 1 := by
  set hspec := (exists_vertex_mem_vertexOpen hP (P.complexOrbitProj hP z)).choose_spec
  have hpos : 0 < P.slack (P.complexOrbitProj hP z).val (P.vertexInactiveEquiv hspec.1 k).val :=
    mem_vertexOpen_iff.mp hspec.2 (P.vertexInactiveEquiv hspec.1 k).val
      (P.vertexInactiveEquiv hspec.1 k).property
  rw [slack_complexOrbitProj] at hpos
  have hnz : ‖(z : F → ℂ) (P.vertexInactiveEquiv hspec.1 k).val‖ ≠ 0 := by
    intro h0; rw [h0] at hpos; norm_num at hpos
  dsimp only [complexSliceDir]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), div_self hnz]

private noncomputable def complexSliceAt {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (z : P.QuadricComplexMomentAngle) :
    OpenPartialHomeomorph (F → ℂ)
      (EuclideanSpace ℝ (Fin (Fintype.card F + n)) × (Fin (Fintype.card F - n) → ℝ)) :=
  complexSliceAmbientChart hP
    (exists_vertex_mem_vertexOpen hP (P.complexOrbitProj hP z)).choose_spec.1
    (complexSliceDir hP z) (norm_complexSliceDir hP z)

private lemma complexSliceAt_isSlice {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (z : P.QuadricComplexMomentAngle) :
    TauCeti.IsSliceChart (complexSliceAt hP z)
      ((univ : Set (EuclideanSpace ℝ (Fin (Fintype.card F + n)))) ×ˢ
        ({0} : Set (Fin (Fintype.card F - n) → ℝ)))
      P.quadricComplexMomentAngleSet :=
  complexSliceAmbientChart_isSliceChart hP _ _ _

private lemma complexSliceAt_cover {P : GeomHPolytope F n}
    (hP : P.IsCompactSimpleHPolytope) (z : P.QuadricComplexMomentAngle) :
    (z : F → ℂ) ∈ (complexSliceAt hP z).source := by
  set hspec := (exists_vertex_mem_vertexOpen hP (P.complexOrbitProj hP z)).choose_spec
  set v := (exists_vertex_mem_vertexOpen hP (P.complexOrbitProj hP z)).choose
  have hv : v ∈ P.vertices := hspec.1
  have hopen : P.complexOrbitProj hP z ∈ P.vertexOpen v := hspec.2
  change ∀ k,
    0 < (starRingEnd ℂ (complexSliceDir hP z k) * (z : F → ℂ) (P.vertexInactiveEquiv hv k).val).re ∧
    0 < P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ‖(z : F → ℂ) (P.vertexActiveEquiv hv s).val‖ ^ 2)
  intro k
  have hslack_pos : 0 < P.slack (P.complexOrbitProj hP z).val (P.vertexInactiveEquiv hv k).val :=
    mem_vertexOpen_iff.mp hopen (P.vertexInactiveEquiv hv k).val
        (P.vertexInactiveEquiv hv k).property
  have hsq_pos : 0 < ‖(z : F → ℂ) (P.vertexInactiveEquiv hv k).val‖ ^ 2 := by
    rwa [← slack_complexOrbitProj hP z]
  have hnorm_pos : 0 < ‖(z : F → ℂ) (P.vertexInactiveEquiv hv k).val‖ := by
    nlinarith [norm_nonneg ((z : F → ℂ) (P.vertexInactiveEquiv hv k).val)]
  have hR : P.vertexSlackExpr hP hv (P.vertexInactiveEquiv hv k).val
      (fun s ↦ ‖(z : F → ℂ) (P.vertexActiveEquiv hv s).val‖ ^ 2) =
      P.slack (P.complexOrbitProj hP z).val (P.vertexInactiveEquiv hv k).val := by
    have hact : (fun s ↦ ‖(z : F → ℂ) (P.vertexActiveEquiv hv s).val‖ ^ 2) =
        (fun s ↦ P.slack (P.complexOrbitProj hP z).val (P.vertexActiveEquiv hv s).val) :=
      funext fun s ↦ (slack_complexOrbitProj hP z _).symm
    rw [hact, vertexSlackExpr_slack]
  refine ⟨?_, by rwa [hR]⟩
  set w : ℂ := (z : F → ℂ) (P.vertexInactiveEquiv hv k).val
  have hprod : starRingEnd ℂ (w / (‖w‖ : ℂ)) * w = (‖w‖ : ℂ) := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul']
    have hnz : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
    field_simp [hnz]
  dsimp only [complexSliceDir]
  change 0 < (starRingEnd ℂ (w / (‖w‖ : ℂ)) * w).re
  rw [hprod, Complex.ofReal_re]
  exact hnorm_pos

/-- Explicit $C^\infty$ `ChartedSpace` structure on `P.QuadricComplexMomentAngle` modeled on
`EuclideanSpace ℝ (Fin (Fintype.card F + n))`. -/
@[instance_reducible]
noncomputable def chartedSpaceQuadricComplex (P : GeomHPolytope F n)
    (hP : P.IsCompactSimpleHPolytope) :
    ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card F + n))) P.QuadricComplexMomentAngle :=
  TauCeti.linearSliceChartedSpace (complexSliceAt hP) (complexSliceAt_isSlice hP)
    (complexSliceAt_cover hP)

/-- Canonical `ChartedSpace` instance on `P.QuadricComplexMomentAngle` under
`[Fact P.IsCompactSimpleHPolytope]`. -/
noncomputable instance instChartedSpaceQuadricComplex (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ChartedSpace (EuclideanSpace ℝ (Fin (Fintype.card F + n))) P.QuadricComplexMomentAngle :=
  P.chartedSpaceQuadricComplex hP.out

/-- `P.QuadricComplexMomentAngle` is a $C^\infty$ real manifold modeled on
`𝓡 (Fintype.card F + n)`. -/
theorem isManifold_quadricComplex {P : GeomHPolytope F n} (hP : P.IsCompactSimpleHPolytope) :
    let := P.chartedSpaceQuadricComplex hP
    IsManifold (𝓡 (Fintype.card F + n)) ∞ P.QuadricComplexMomentAngle := by
  let := P.chartedSpaceQuadricComplex hP
  exact TauCeti.isManifold_linearSliceChartedSpace (complexSliceAt hP) (complexSliceAt_isSlice hP)
    (fun z w hw ↦ (contMDiffOn_complexSliceAmbientChart hP _ _ _).contMDiffAt
      ((complexSliceAt hP z).open_source.mem_nhds hw))
    (fun z w hw ↦ (contMDiffOn_complexSliceAmbientChart_symm hP _ _ _).contMDiffAt
      ((complexSliceAt hP z).open_target.mem_nhds hw))
    (complexSliceAt_cover hP)

noncomputable instance instIsManifoldQuadricComplex (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    IsManifold (𝓡 (Fintype.card F + n)) ∞ P.QuadricComplexMomentAngle :=
  isManifold_quadricComplex hP.out

/-- The subtype inclusion `P.QuadricComplexMomentAngle → (F → ℂ)` is a $C^\infty$ smooth
embedding. -/
theorem isSmoothEmbedding_quadricComplex_val (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    Manifold.IsSmoothEmbedding (𝓡 (Fintype.card F + n)) 𝓘(ℝ, F → ℂ) ∞
      (fun z : P.QuadricComplexMomentAngle ↦ (z.val : F → ℂ)) := by
  exact TauCeti.isSmoothEmbedding_subtypeVal_linearSliceChartedSpace
    (I := 𝓘(ℝ, F → ℂ)) (complexSliceAt hP.out) (complexSliceAt_isSlice hP.out)
    (fun _ ↦ complexAmbientCLE P hP.out)
    (fun _ ↦ contMDiffOn_complexSliceAmbientChart hP.out _ _ _)
    (fun _ ↦ contMDiffOn_complexSliceAmbientChart_symm hP.out _ _ _)
    (complexSliceAt_cover hP.out)

/-- A map into `P.QuadricComplexMomentAngle` is $C^r$ iff its composition with `Subtype.val` into
`F → ℂ` is $C^r$. -/
theorem contMDiff_quadricComplex_iff (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {r : ℕ∞ω} (hr : r ≤ ∞)
    {f : M → P.QuadricComplexMomentAngle} :
    ContMDiff I (𝓡 (Fintype.card F + n)) r f ↔ ContMDiff I 𝓘(ℝ, F → ℂ) r (fun x ↦ (f x).val) :=
  ((isSmoothEmbedding_quadricComplex_val P).of_le hr).contMDiff_iff_comp

/-- For fixed `t : F → Circle`, left translation `t • ·` is $C^\infty$ on
`P.QuadricComplexMomentAngle`. -/
theorem contMDiff_smul_quadricComplex (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (t : F → Circle) :
    ContMDiff (𝓡 (Fintype.card F + n)) (𝓡 (Fintype.card F + n)) ∞
      (fun z : P.QuadricComplexMomentAngle ↦ t • z) := by
  rw [contMDiff_quadricComplex_iff P le_rfl]
  let L : (F → ℂ) →L[ℝ] (F → ℂ) :=
    ({ toFun := fun w f ↦ (t f : ℂ) * w f
       map_add' := fun x y ↦ by ext f; simp [mul_add]
       map_smul' := fun a x ↦ by
         ext f
         simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]
         ring } : (F → ℂ) →ₗ[ℝ] (F → ℂ)).toContinuousLinearMap
  have heq : (fun z : P.QuadricComplexMomentAngle ↦ (t • z).val) =
      L ∘ (fun z : P.QuadricComplexMomentAngle ↦ z.val) := by
    ext z f; exact smul_quadricComplex_val t z f
  rw [heq]
  exact L.contDiff.contMDiff.comp (isSmoothEmbedding_quadricComplex_val P).contMDiff

/-- For fixed `ε : F → ℤˣ`, left translation `ε • ·` is $C^\infty$ on
`P.QuadricRealMomentAngle`. -/
theorem contMDiff_smul_quadricReal (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] (ε : F → ℤˣ) :
    ContMDiff (𝓡 n) (𝓡 n) ∞ (fun u : P.QuadricRealMomentAngle ↦ ε • u) := by
  rw [contMDiff_quadricReal_iff P le_rfl]
  let L : (F → ℝ) →L[ℝ] (F → ℝ) :=
    ({ toFun := fun w f ↦ ((ε f : ℤ) : ℝ) * w f
       map_add' := fun x y ↦ by ext f; simp [mul_add]
       map_smul' := fun a x ↦ by
         ext f; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
      (F → ℝ) →ₗ[ℝ] (F → ℝ)).toContinuousLinearMap
  have heq : (fun u : P.QuadricRealMomentAngle ↦ (ε • u).val) =
      L ∘ (fun u : P.QuadricRealMomentAngle ↦ u.val) := by
    ext u f; exact smul_quadricReal_val ε u f
  rw [heq]
  exact L.contDiff.contMDiff.comp (isSmoothEmbedding_quadricReal_val P).contMDiff

/-- The real-to-complex inclusion `P.realToComplexQuadric` is $C^\infty$. -/
theorem contMDiff_realToComplexQuadric (P : GeomHPolytope F n)
    [hP : Fact P.IsCompactSimpleHPolytope] :
    ContMDiff (𝓡 n) (𝓡 (Fintype.card F + n)) ∞ P.realToComplexQuadric := by
  rw [contMDiff_quadricComplex_iff P le_rfl]
  let L : (F → ℝ) →L[ℝ] (F → ℂ) :=
    ({ toFun := fun w f ↦ (w f : ℂ)
       map_add' := fun x y ↦ by ext f; simp
       map_smul' := fun a x ↦ by ext f; simp [Complex.real_smul] } :
      (F → ℝ) →ₗ[ℝ] (F → ℂ)).toContinuousLinearMap
  have heq : (fun u : P.QuadricRealMomentAngle ↦ (P.realToComplexQuadric u).val) =
      L ∘ (fun u : P.QuadricRealMomentAngle ↦ u.val) := by
    ext u f; exact realToComplexQuadric_val P u f
  rw [heq]
  exact L.contDiff.contMDiff.comp (isSmoothEmbedding_quadricReal_val P).contMDiff

end ComplexManifold

end GeomHPolytope
