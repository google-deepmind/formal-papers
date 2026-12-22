/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import TauCeti.Geometry.Manifold.Foliation.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Adjoint
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom

import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Geometry.Manifold.Distribution.VectorBundle
import TauCeti.Geometry.Manifold.MFDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Leafwise Riemannian Operators, Foliated Tension, and Extrinsic Parseval Frames

Intrinsic leafwise Riemannian differential calculus for a smooth distribution `D` (and involutive
foliation `F : TauCeti.Foliation I n M k`) on a Riemannian manifold, together with the extrinsic
immersion frame apparatus for `f : M → EuclideanSpace ℝ (Fin N)`:

1. Regularity of the orthogonal projection `y ↦ (D y).starProjection` for any `C^n` distribution
   `TauCeti.IsContMDiffDistribution I n k D` (`TauCeti.Manifold.contMDiff_starProjection`).
2. Leafwise gradient `foliatedGrad`, projected connection `foliatedConn`, leafwise divergence
   `foliatedDiv` (with basis independence and Leibniz rule), leafwise Hessian `foliatedHessian`
   (symmetric for involutive distributions), leafwise Laplacian `foliatedLaplacian`, and the
   extension-free foliated tension / normal mean curvature vector `foliatedTension` satisfying
   `⟪foliatedTension I D x, X x⟫ = foliatedDiv I D X x - divergence I X x` for fields tangent to
   `D`.
3. Extrinsic isometric-immersion frame `ambientTangentVec` (`X̃_i`) and `foliatedFrameVec`
   (`X_i = P (X̃_i)`), Parseval rank-one completeness, ambient leaf projector identities, and
   extrinsic sum-of-squares leafwise calculus (`foliatedGrad_eq_sum`, `foliatedDiv_eq_sum`,
   `sum_foliatedConn_foliatedFrameVec_eq_zero`, and `foliatedLaplacian_eq_sum_sq`).
4. `[Nontrivial]` witnesses on flat `EuclideanSpace ℝ (Fin 3)` and on the hyperbolic upper
   half-plane `UpperHalfSpace ℝ` where `foliatedTension ≠ 0` and the exact tension sign is
   verified.

## Main declarations
- `TauCeti.Manifold.contMDiff_starProjection`,
  `TauCeti.Manifold.contMDiff_starProjection_orthogonal`,
  `TauCeti.Manifold.mdifferentiableAt_starProjection`.
- `TauCeti.Manifold.foliatedGrad`, `TauCeti.Manifold.foliatedConn`,
  `TauCeti.Manifold.foliatedDiv`, `TauCeti.Manifold.foliatedHessian`,
  `TauCeti.Manifold.foliatedLaplacian`, `TauCeti.Manifold.foliatedTension`.
- `TauCeti.Manifold.inner_foliatedTension_eq_foliatedDiv_sub_divergence`.
- `TauCeti.Manifold.ambientTangentVec`, `TauCeti.Manifold.foliatedFrameVec`,
  `TauCeti.Manifold.ambientLeafProj`,
  `TauCeti.Manifold.inner_mvfderiv_ambientLeafProj_selfAdjoint`.
- `TauCeti.Manifold.sum_foliatedConn_foliatedFrameVec_eq_zero`,
  `TauCeti.Manifold.foliatedLaplacian_eq_sum_sq`.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module Set VectorField
open PaperLib.Geometry.Riemannian
open scoped Bundle ContDiff InnerProductSpace Manifold Matrix RealInnerProductSpace TauCeti
  Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Regularity of distribution orthogonal projections -/

section ProjectionRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem contMDiffOn_matrix_det {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) n (fun x ↦ A x i j) s) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (A x).det) s := by
  have hexp : (fun x : M ↦ (A x).det) =
      fun x : M ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) * ∏ i, A x (σ i) i := by
    funext x
    rw [Matrix.det_apply]
    simp [Units.smul_def]
  rw [hexp]
  exact contMDiffOn_finsetSum fun σ _ ↦
    ContMDiffOn.mul (contMDiffOn_const (c := ((Equiv.Perm.sign σ : ℤ) : ℝ)))
      (contMDiffOn_finsetProd fun i _ ↦ hA (σ i) i)

private theorem contMDiffOn_matrix_inv_of_posDef {n : ℕ∞ω} {k : ℕ}
    {A : M → Matrix (Fin k) (Fin k) ℝ} {s : Set M}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ) n (fun x ↦ A x i j) s) (hpos : ∀ x ∈ s, (A x).PosDef)
    (i j : Fin k) :
    ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (A x)⁻¹ i j) s := by
  classical
  have hadj : ContMDiffOn I 𝓘(ℝ) n (fun x ↦ (A x).adjugate i j) s := by
    have hexp : (fun x ↦ (A x).adjugate i j) =
        fun x ↦ ((A x).updateRow j (Pi.single i (1 : ℝ))).det := by
      funext x
      exact Matrix.adjugate_apply _ _ _
    rw [hexp]
    refine contMDiffOn_matrix_det fun r c ↦ ?_
    by_cases hrj : r = j
    · subst r
      simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simp only [Matrix.updateRow_apply, hrj, ite_false]
      exact hA r c
  have hdet : ContMDiffOn I 𝓘(ℝ) n (fun x ↦ ((A x).det)⁻¹) s :=
    (contMDiffOn_matrix_det hA).inv₀ fun x hx ↦ (hpos x hx).det_pos.ne'
  refine (hdet.mul hadj).congr fun x _ ↦ ?_
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rfl

private theorem gram_mulVec_starProjection_eq {k : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : Submodule ℝ V} [FiniteDimensional ℝ D]
    {X : Fin k → V} (hli : LinearIndependent ℝ X) (hspan : Submodule.span ℝ (Set.range X) = D)
    (v : V) :
    ∑ i, ((Matrix.gram ℝ X)⁻¹ *ᵥ fun j ↦ inner ℝ (X j) v) i • X i = D.starProjection v := by
  let G := Matrix.gram ℝ X
  let c : Fin k → ℝ := G⁻¹ *ᵥ fun j ↦ inner ℝ (X j) v
  let u : V := ∑ i, c i • X i
  have hu_mem : u ∈ D := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hGGinv : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (Matrix.posDef_gram_of_linearIndependent hli).det_pos.ne')
  have h_inner (l : Fin k) : inner ℝ (X l) u = inner ℝ (X l) v := by
    calc inner ℝ (X l) u
        = ∑ i, G l i * c i := by
          simp only [u, inner_sum, real_inner_smul_right, G, Matrix.gram_apply, mul_comm]
      _ = (G *ᵥ c) l := (rfl)
      _ = ((G * G⁻¹) *ᵥ fun j ↦ inner ℝ (X j) v) l := by simp only [c, Matrix.mulVec_mulVec]
      _ = inner ℝ (X l) v := by rw [hGGinv, Matrix.one_mulVec]
  have horth : v - u ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← hspan] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨l, rfl⟩ := hz
      rw [inner_sub_right, h_inner l, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul r a _ ha => rw [inner_smul_left, ha, mul_zero]
  exact (Submodule.eq_starProjection_of_mem_orthogonal hu_mem horth).symm

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- For a `C^n` distribution `D` of rank `k` on a `C^(n+1)` Riemannian manifold with `C^n`
metric, the fibrewise orthogonal projection `x ↦ (D x).starProjection` is a `C^n` section of the
tangent endomorphism bundle. -/
theorem contMDiff_starProjection [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (D x).starProjection) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  intro a
  obtain ⟨U, hU, haU, X, hX⟩ := isContMDiffDistribution_iff.mp hD a
  let e := trivializationAt E (TangentSpace I) a
  have hae : a ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) a
  let b := Module.finBasis ℝ E
  let G (y : M) : Matrix (Fin k) (Fin k) ℝ := Matrix.gram ℝ fun i ↦ X i y
  have hGpos (y : M) (hy : y ∈ U ∩ e.baseSet) : (G y).PosDef :=
    Matrix.posDef_gram_of_linearIndependent (hX.linearIndependent hy.1)
  have hG_entry (i j : Fin k) :
      ContMDiffOn I 𝓘(ℝ) n (fun y ↦ G y i j) (U ∩ e.baseSet) :=
    ContMDiffOn.inner_bundle (IB := I) (n := n) (F := E) (E := fun y : M ↦ TangentSpace I y)
      ((hX.contMDiffOn i).mono inter_subset_left)
      ((hX.contMDiffOn j).mono inter_subset_left)
  have hGinv (i j : Fin k) :
      ContMDiffOn I 𝓘(ℝ) n (fun y ↦ (G y)⁻¹ i j) (U ∩ e.baseSet) :=
    contMDiffOn_matrix_inv_of_posDef hG_entry hGpos i j
  have hs := Manifold.contMDiffOn_hom_of_localFrame (I := I) (n := n) (e := e) (e' := e) b
    (f := id) contMDiffOn_id (fun _ hx ↦ ⟨hx.2, hx.2⟩) (u := U ∩ e.baseSet)
    (A := fun x ↦ (D x).starProjection) fun m x hx ↦ by
      have hF : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y (e.localFrame b m y)) (U ∩ e.baseSet) :=
        (e.contMDiffOn_localFrame_baseSet (I := I) n b m).mono inter_subset_right
      have hcoeff (i : Fin k) : ContMDiffOn I 𝓘(ℝ) n
          (fun y ↦ ((G y)⁻¹ *ᵥ fun j ↦ inner ℝ (X j y) (e.localFrame b m y)) i)
          (U ∩ e.baseSet) := by
        simp only [Matrix.mulVec, dotProduct]
        exact contMDiffOn_finsetSum fun j _ ↦ (hGinv i j).mul
          (ContMDiffOn.inner_bundle (IB := I) (n := n) (F := E)
            (E := fun y : M ↦ TangentSpace I y)
            ((hX.contMDiffOn j).mono inter_subset_left) hF)
      have hsum : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y
            (∑ i, ((G y)⁻¹ *ᵥ fun j ↦ inner ℝ (X j y) (e.localFrame b m y)) i • X i y))
          (U ∩ e.baseSet) :=
        ContMDiffOn.sum_section fun i _ ↦
          (hcoeff i).smul_section ((hX.contMDiffOn i).mono inter_subset_left)
      have hcongr : ContMDiffOn I (I.prod 𝓘(ℝ, E)) n
          (fun y ↦ TotalSpace.mk' E y ((D y).starProjection (e.localFrame b m y)))
          (U ∩ e.baseSet) :=
        hsum.congr fun y hy ↦ congrArg (TotalSpace.mk' E y)
          (gram_mulVec_starProjection_eq (hX.linearIndependent hy.1) (hX.span_eq hy.1) _).symm
      exact hcongr x hx
  exact hs.contMDiffAt ((hU.inter e.open_baseSet).mem_nhds ⟨haU, hae⟩)

/-- For a `C^n` distribution `D`, the orthogonal-complement projection `x ↦ (D x)ᗮ.starProjection`
is also a `C^n` section of the tangent endomorphism bundle. -/
theorem contMDiff_starProjection_orthogonal [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x (D x)ᗮ.starProjection) := by
  let := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := n)
  have hid : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) :=
    (TauCeti.contMDiff_hom_bundle_iff _).mpr contMDiff_id
  refine (hid.sub_section (contMDiff_starProjection hD)).congr fun x ↦ ?_
  simp only [Pi.sub_apply, Submodule.starProjection_orthogonal]

/-- For `1 ≤ n`, a `C^n` distribution has differentiable orthogonal projection at every point. -/
theorem mdifferentiableAt_starProjection [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) (hn : 1 ≤ n) (x : M) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E))
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (D y).starProjection) x :=
  (contMDiff_starProjection hD x).mdifferentiableAt
    (pos_iff_ne_zero.mp (lt_of_lt_of_le (by simp) hn))

/-- Projecting a differentiable vector field orthogonally onto a `C^1` distribution yields
a differentiable vector field. -/
theorem mdifferentiableAt_starProjection_apply [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I 1 k D) {V : Π y : M, TangentSpace I y} {x : M}
    (hV : MDiffAt (T% V) x) :
    MDiffAt (T% (fun y ↦ (D y).starProjection (V y))) x := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact (mdifferentiableAt_starProjection hD le_rfl x).clm_bundle_apply hV

/-- Self-adjointness of `(∇_v P)` where `P y = (D y).starProjection` along the Levi-Civita
connection when `y ↦ P y` is differentiable at `x`. -/
theorem inner_hom_starProjection_selfAdjoint [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (D y).starProjection) x)
    (v a b : TangentSpace I x) :
    inner ℝ (((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (fun y ↦ (D y).starProjection) x v) a) b =
      inner ℝ a (((leviCivitaConnection I M).hom (leviCivitaConnection I M)
        (fun y ↦ (D y).starProjection) x v) b) := by
  let cov := leviCivitaConnection I M
  let P : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y := fun y ↦ (D y).starProjection
  let sa := FiberBundle.extend E a
  let sb := FiberBundle.extend E b
  have hsa := FiberBundle.mdifferentiableAt_extend I E a
  have hsb := FiberBundle.mdifferentiableAt_extend I E b
  have hmetric := isMetricCompatible_leviCivitaConnection I (M := M)
  have h1 := hmetric.mvfderiv_inner_eq (FiberBundle.extend E v) (hP.clm_bundle_apply hsa) hsb
  have h2 := hmetric.mvfderiv_inner_eq (FiberBundle.extend E v) hsa (hP.clm_bundle_apply hsb)
  have heq : (fun y ↦ inner ℝ (P y (sa y)) (sb y)) = fun y ↦ inner ℝ (sa y) (P y (sb y)) :=
    funext fun y ↦ Submodule.inner_starProjection_left_eq_right _ (sa y) (sb y)
  rw [heq] at h1
  have ha := CovariantDerivative.hom_apply cov cov hP hsa v
  have hb := CovariantDerivative.hom_apply cov cov hP hsb v
  dsimp only [sa, sb, P, cov] at h1 h2 ha hb
  simp only [FiberBundle.extend_apply_self] at h1 h2 ha hb
  rw [eq_add_of_sub_eq ha.symm] at h1
  rw [eq_add_of_sub_eq hb.symm] at h2
  simp only [inner_add_left, inner_add_right, Submodule.inner_starProjection_left_eq_right] at h1 h2
  linarith

end ProjectionRegularity

/-! ### 2. Leafwise gradient, connection, divergence, Hessian, Laplacian, and tension -/

section LeafwiseOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem starProjection_apply_of_mem_orthogonal {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {S : Submodule ℝ V} [S.HasOrthogonalProjection] {w : V} (hw : w ∈ Sᗮ) :
    S.starProjection w = 0 :=
  Submodule.eq_starProjection_of_mem_orthogonal (zero_mem S) (by simpa using hw) |>.symm |> Eq.symm

private theorem starProjection_idem' {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (S : Submodule ℝ V) [S.HasOrthogonalProjection] (w : V) :
    S.starProjection (S.starProjection w) = S.starProjection w :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S w)

private def splitOrthonormalBasis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (S : Submodule ℝ V) {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (b₁ : OrthonormalBasis κ₁ ℝ S) (b₂ : OrthonormalBasis κ₂ ℝ Sᗮ) :
    OrthonormalBasis (κ₁ ⊕ κ₂) ℝ V := by
  classical
  let v : κ₁ ⊕ κ₂ → V := Sum.elim (fun k ↦ (b₁ k : V)) (fun β ↦ (b₂ β : V))
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    rintro (i | α) (j | β)
    · simp only [v, Sum.elim_inl, Sum.inl.injEq]
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b₁.orthonormal i j
    · simp only [v, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_right_of_mem_orthogonal (b₁ i).property (b₂ β).property
    · simp only [v, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      exact Submodule.inner_left_of_mem_orthogonal (b₁ j).property (b₂ α).property
    · simp only [v, Sum.elim_inr, Sum.inr.injEq]
      simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b₂.orthonormal α β
  refine OrthonormalBasis.mk hv fun w _ ↦ ?_
  rw [← S.starProjection_add_starProjection_orthogonal w]
  refine add_mem ?_ ?_
  · rw [Submodule.starProjection_apply, ← b₁.sum_repr' (S.orthogonalProjectionOnto w),
      Submodule.coe_sum]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl k, rfl⟩)
  · rw [Submodule.starProjection_apply, ← b₂.sum_repr' (Sᗮ.orthogonalProjectionOnto w),
      Submodule.coe_sum]
    exact Submodule.sum_mem _ fun β _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr β, rfl⟩)

private theorem splitOrthonormalBasis_inl {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (b₁ : OrthonormalBasis κ₁ ℝ S) (b₂ : OrthonormalBasis κ₂ ℝ Sᗮ) (k : κ₁) :
    splitOrthonormalBasis S b₁ b₂ (Sum.inl k) = (b₁ k : V) := by
  simp [splitOrthonormalBasis]

private theorem splitOrthonormalBasis_inr {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    (b₁ : OrthonormalBasis κ₁ ℝ S) (b₂ : OrthonormalBasis κ₂ ℝ Sᗮ) (β : κ₂) :
    splitOrthonormalBasis S b₁ b₂ (Sum.inr β) = (b₂ β : V) := by
  simp [splitOrthonormalBasis]

variable (I) in
/-- **Leafwise (foliated) gradient** of `f : M → ℝ` along a distribution `D`: the orthogonal
projection `∇^D f(x) = P_x(grad f(x))` of the Riemannian gradient onto `D x`. -/
def foliatedGrad (D : Π x : M, Submodule ℝ (TangentSpace I x)) [IsManifold I 1 M]
    (f : M → ℝ) (x : M) : TangentSpace I x :=
  (D x).starProjection (mgradient I f x)

/-- Definitional unfolding of `foliatedGrad`. -/
theorem foliatedGrad_def [IsManifold I 1 M] (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → ℝ) (x : M) :
    foliatedGrad I D f x = (D x).starProjection (mgradient I f x) := (rfl)

/-- `foliatedGrad I D f x` lies in `D x`. -/
@[simp]
theorem foliatedGrad_mem [IsManifold I 1 M] (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → ℝ) (x : M) :
    foliatedGrad I D f x ∈ D x :=
  Submodule.starProjection_apply_mem _ _

@[simp, grind =]
theorem starProjection_foliatedGrad [IsManifold I 1 M]
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ) (x : M) :
    (D x).starProjection (foliatedGrad I D f x) = foliatedGrad I D f x :=
  Submodule.starProjection_eq_self_iff.mpr (foliatedGrad_mem D f x)

/-- Pairing `foliatedGrad I D f x` with any tangent vector `v` computes `df_x (P_x v)`. -/
theorem inner_foliatedGrad [IsManifold I 1 M] (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → ℝ) (x : M) (v : TangentSpace I x) :
    inner ℝ (foliatedGrad I D f x) v = mvfderiv I f x ((D x).starProjection v) := by
  rw [foliatedGrad_def, Submodule.inner_starProjection_left_eq_right, inner_mgradient]

/-- Pairing `foliatedGrad I D f x` with a vector `v ∈ D x` computes `df_x v`. -/
@[simp, grind =]
theorem inner_foliatedGrad_of_mem [IsManifold I 1 M]
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (f : M → ℝ) {x : M} {v : TangentSpace I x}
    (hv : v ∈ D x) :
    inner ℝ (foliatedGrad I D f x) v = mvfderiv I f x v := by
  rw [inner_foliatedGrad, Submodule.starProjection_eq_self_iff.mpr hv]

/-- Regularity of `foliatedGrad I D f` for a `C^n` distribution and `C^(n+1)` function. -/
theorem contMDiff_foliatedGrad [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (n + 1) f) :
    ContMDiff I I.tangent n (T% (foliatedGrad I D f)) :=
  (contMDiff_starProjection hD).clm_bundle_apply (contMDiff_mgradient hf)

section SecondOrder

variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- **Leafwise (projected Levi-Civita) covariant derivative** `∇^D_v Y = P_x(∇_v Y)`. -/
def foliatedConn (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  (D x).starProjection.comp (leviCivitaConnection I M Y x)

theorem foliatedConn_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (Y : Π x : M, TangentSpace I x) (x : M) :
    foliatedConn I D Y x = (D x).starProjection.comp (leviCivitaConnection I M Y x) := (rfl)

@[simp, grind =]
theorem foliatedConn_apply (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    foliatedConn I D Y x v = (D x).starProjection (leviCivitaConnection I M Y x v) := (rfl)

theorem foliatedConn_mem (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    foliatedConn I D Y x v ∈ D x := Submodule.starProjection_apply_mem _ _

/-- Metric compatibility of `foliatedConn` on differentiable sections tangent to `D`. -/
theorem mvfderiv_inner_eq_foliatedConn {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (X : Π y : M, TangentSpace I y) {Y Z : Π y : M, TangentSpace I y}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) (hYD : Y x ∈ D x) (hZD : Z x ∈ D x) :
    mvfderiv I (fun y ↦ inner ℝ (Y y) (Z y)) x (X x) =
      inner ℝ (foliatedConn I D Y x (X x)) (Z x) + inner ℝ (Y x) (foliatedConn I D Z x (X x)) := by
  rw [(isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq X hY hZ]
  simp only [foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
    ← Submodule.inner_starProjection_left_eq_right (D x) (Y x),
    Submodule.starProjection_eq_self_iff.mpr hZD, Submodule.starProjection_eq_self_iff.mpr hYD]

/-- Torsion-freeness of `foliatedConn` for an involutive distribution (`Foliation`). -/
theorem foliatedConn_sub_comm_eq_mlieBracket {n : ℕ∞ω} {k : ℕ} [IsManifold I (n + 1) M]
    (F : Foliation I n M k) {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiff[U] (T% X)) (hY : MDiff[U] (T% Y))
    (hXD : ∀ y ∈ U, X y ∈ F.distribution y) (hYD : ∀ y ∈ U, Y y ∈ F.distribution y) :
    foliatedConn I F.distribution Y x (X x) - foliatedConn I F.distribution X x (Y x) =
      mlieBracket I X Y x := by
  have ht := (leviCivitaConnection I M).torsion_apply
    ((hX x hx).mdifferentiableAt (hU.mem_nhds hx)) ((hY x hx).mdifferentiableAt (hU.mem_nhds hx))
  rw [torsion_leviCivitaConnection_eq_zero I] at ht
  have hbr : leviCivitaConnection I M Y x (X x) - leviCivitaConnection I M X x (Y x) =
      mlieBracket I X Y x := sub_eq_zero.mp (by simpa using ht.symm)
  rw [foliatedConn_apply, foliatedConn_apply, ← map_sub, hbr,
    Submodule.starProjection_eq_self_iff.mpr
      (F.isInvolutiveDistribution.mlieBracket_mem hU hX hY hXD hYD hx)]

variable (I) in
/-- **Leafwise (foliated) divergence** `div_D(X)(x) = trace (v ↦ P_x(∇_{P_x v} X))`. -/
def foliatedDiv (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((foliatedConn I D X x).comp (D x).starProjection).toLinearMap

theorem foliatedDiv_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (x : M) :
    foliatedDiv I D X x = LinearMap.trace ℝ (TangentSpace I x)
      ((foliatedConn I D X x).comp (D x).starProjection).toLinearMap := (rfl)

/-- **Basis formula for leafwise divergence**: `div_D(X)(x) = ∑ k, ⟪∇_{b k} X, b k⟫`. -/
theorem foliatedDiv_eq_sum_inner (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (X : Π x : M, TangentSpace I x) (x : M) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (D x)) :
    foliatedDiv I D X x =
      ∑ k, inner ℝ (leviCivitaConnection I M X x (b k)) (b k : TangentSpace I x) := by
  let bOrth := stdOrthonormalBasis ℝ (D x)ᗮ
  let B := splitOrthonormalBasis (D x) b bOrth
  rw [foliatedDiv_def, LinearMap.trace_eq_sum_inner _ B, Fintype.sum_sum_type]
  have hzero : ∑ β, inner ℝ (B (Sum.inr β))
      (((foliatedConn I D X x).comp (D x).starProjection).toLinearMap (B (Sum.inr β))) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by
      rw [splitOrthonormalBasis_inr]; simp [starProjection_apply_of_mem_orthogonal
          (bOrth β).property]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [splitOrthonormalBasis_inl]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, foliatedConn_apply,
    Submodule.starProjection_eq_self_iff.mpr (b k).property,
    ← Submodule.inner_starProjection_left_eq_right, real_inner_comm]

@[simp]
theorem foliatedDiv_zero (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    foliatedDiv I D 0 x = 0 := by
  rw [foliatedDiv_eq_sum_inner D 0 x (stdOrthonormalBasis ℝ (D x))]
  simp [(leviCivitaConnection I M).isCovariantDerivativeOnUniv.zero]

theorem foliatedDiv_add (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (X Y : Π x : M, TangentSpace I x) (x : M) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    foliatedDiv I D (X + Y) x = foliatedDiv I D X x + foliatedDiv I D Y x := by
  let b := stdOrthonormalBasis ℝ (D x)
  rw [foliatedDiv_eq_sum_inner D (X + Y) x b, foliatedDiv_eq_sum_inner D X x b,
    foliatedDiv_eq_sum_inner D Y x b,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.add hX hY]
  simp [inner_add_left, Finset.sum_add_distrib]

theorem foliatedDiv_smul (D : Π x : M, Submodule ℝ (TangentSpace I x)) (c : ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) (hX : MDiffAt (T% X) x) :
    foliatedDiv I D (c • X) x = c * foliatedDiv I D X x := by
  let b := stdOrthonormalBasis ℝ (D x)
  rw [foliatedDiv_eq_sum_inner D (c • X) x b, foliatedDiv_eq_sum_inner D X x b,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.smul_const c hX]
  simp [real_inner_smul_left, Finset.mul_sum]

/-- **Product rule for leafwise divergence**:
`foliatedDiv I D (f • X) x = f x * foliatedDiv I D X x + d_x f (P_x (X x))`. -/
theorem foliatedDiv_smul_function (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ)
    (X : Π x : M, TangentSpace I x) (x : M) (hf : MDiffAt f x) (hX : MDiffAt (T% X) x) :
    foliatedDiv I D (f • X) x =
      f x * foliatedDiv I D X x + mvfderiv I f x ((D x).starProjection (X x)) := by
  let b := stdOrthonormalBasis ℝ (D x)
  rw [foliatedDiv_eq_sum_inner D (f • X) x b, foliatedDiv_eq_sum_inner D X x b,
    (leviCivitaConnection I M).isCovariantDerivativeOnUniv.leibniz hX hf]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  calc ∑ k, mvfderiv I f x (b k) * inner ℝ (X x) (b k : TangentSpace I x)
      = mvfderiv I f x
          (∑ k, inner ℝ (X x) (b k : TangentSpace I x) • (b k : TangentSpace I x)) := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = mvfderiv I f x ((D x).starProjection (X x)) := by
        congr 1
        rw [Submodule.starProjection_apply, ← b.sum_repr' ((D x).orthogonalProjectionOnto (X x)),
          Submodule.coe_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Submodule.coe_smul]; congr 1
        rw [Submodule.coe_inner, ← Submodule.starProjection_apply,
          ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr (b k).property, real_inner_comm]

variable (I) in
/-- **Leafwise Hessian** `foliatedHessian I D f x u v = ⟪∇^D_{P u} (∇^D f), P v⟫`. -/
def foliatedHessian (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  inner ℝ (foliatedConn I D (foliatedGrad I D f) x ((D x).starProjection u))
    ((D x).starProjection v)

theorem foliatedHessian_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    foliatedHessian I D f x u v =
      inner ℝ (foliatedConn I D (foliatedGrad I D f) x ((D x).starProjection u))
        ((D x).starProjection v) := (rfl)

/-- For a `C^n` (`1 ≤ n`) foliation `F` and a `C²` function `f`, the leafwise Hessian is
symmetric in `u, v : TangentSpace I x`. -/
theorem foliatedHessian_symm {n : ℕ∞ω} {k : ℕ} [IsManifold I (n + 1) M] (F : Foliation I n M k)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (u v : TangentSpace I x) :
    foliatedHessian I F.distribution f x u v = foliatedHessian I F.distribution f x v u := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (minSmoothness ℝ 2) M := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let D := F.distribution
  let hD1 : IsContMDiffDistribution I 1 k D := by
    have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by simp)
    exact F.isContMDiffDistribution.of_le F.one_le
  have hGrad : MDiffAt (T% (foliatedGrad I D f)) x :=
    ((contMDiff_starProjection hD1 x).clm_bundle_apply
      (contMDiffAt_mgradient (I := I) (n := 1)
        (by simpa only [one_add_one_eq_two] using hf))).mdifferentiableAt one_ne_zero
  let u' : D x := ⟨(D x).starProjection u, Submodule.starProjection_apply_mem _ _⟩
  let v' : D x := ⟨(D x).starProjection v, Submodule.starProjection_apply_mem _ _⟩
  obtain ⟨U, hU, hxU, U', hU'cmd, hU'D, hU'x⟩ :=
    (F.isContMDiffDistribution.of_le F.one_le).exists_contMDiffOn_apply_eq u'
  obtain ⟨V, hV, hxV, V', hV'cmd, hV'D, hV'x⟩ :=
    (F.isContMDiffDistribution.of_le F.one_le).exists_contMDiffOn_apply_eq v'
  let W := U ∩ V
  have hW : IsOpen W := hU.inter hV
  have hxW : x ∈ W := ⟨hxU, hxV⟩
  have hU'm : MDiff[W] (T% U') := (hU'cmd.mono inter_subset_left).mdifferentiableOn one_ne_zero
  have hV'm : MDiff[W] (T% V') := (hV'cmd.mono inter_subset_right).mdifferentiableOn one_ne_zero
  have hU'a : MDiffAt (T% U') x := (hU'm x hxW).mdifferentiableAt (hW.mem_nhds hxW)
  have hV'a : MDiffAt (T% V') x := (hV'm x hxW).mdifferentiableAt (hW.mem_nhds hxW)
  have hinner_eq (A : Π y : M, TangentSpace I y) (hAD : ∀ y ∈ W, A y ∈ D y)
      (hAa : MDiffAt (T% A) x) (Z : Π y : M, TangentSpace I y) :
      foliatedHessian I D f x (Z x) (A x) =
        mvfderiv I (fun y ↦ mvfderiv I f y (A y)) x ((D x).starProjection (Z x)) -
          mvfderiv I f x (foliatedConn I D A x ((D x).starProjection (Z x))) := by
    have hmetric := (isMetricCompatible_leviCivitaConnection I (M := M)).mvfderiv_inner_eq
      (fun y ↦ (D y).starProjection (Z y)) hGrad hAa
    have hev : (fun y ↦ inner ℝ (foliatedGrad I D f y) (A y)) =ᶠ[𝓝 x]
        (fun y ↦ mvfderiv I f y (A y)) :=
      Filter.eventually_of_mem (hW.mem_nhds hxW) fun y hy ↦ inner_foliatedGrad_of_mem f (hAD y hy)
    rw [hev.mvfderiv_eq] at hmetric
    rw [foliatedHessian_def, Submodule.starProjection_eq_self_iff.mpr (hAD x hxW),
      foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hAD x hxW)]
    have hg : inner ℝ (foliatedGrad I D f x)
        (leviCivitaConnection I M A x ((D x).starProjection (Z x))) =
        mvfderiv I f x (foliatedConn I D A x ((D x).starProjection (Z x))) := by
      rw [foliatedGrad_def, Submodule.inner_starProjection_left_eq_right, inner_mgradient]; rfl
    linarith
  have h1 := hinner_eq V' (fun y hy ↦ hV'D y hy.2) hV'a U'
  have h2 := hinner_eq U' (fun y hy ↦ hU'D y hy.1) hU'a V'
  rw [hU'x, hV'x] at h1 h2
  have hPu : (D x).starProjection (u' : TangentSpace I x) = (D x).starProjection u :=
    Submodule.starProjection_eq_self_iff.mpr u'.property
  have hPv : (D x).starProjection (v' : TangentSpace I x) = (D x).starProjection v :=
    Submodule.starProjection_eq_self_iff.mpr v'.property
  rw [show foliatedHessian I D f x u' v' = foliatedHessian I D f x u v by
      simp [foliatedHessian_def, hPu, hPv], hPu] at h1
  rw [show foliatedHessian I D f x v' u' = foliatedHessian I D f x v u by
      simp [foliatedHessian_def, hPu, hPv], hPv] at h2
  have hbr := mvfderiv_mlieBracket (I := I) (𝕜 := ℝ) (F := ℝ) (n := (2 : ℕ∞ω)) hf (by simp)
    hU'a hV'a
  have htor := foliatedConn_sub_comm_eq_mlieBracket F hW hxW hU'm hV'm
    (fun y hy ↦ hU'D y hy.1) (fun y hy ↦ hV'D y hy.2)
  rw [hU'x, hV'x] at htor hbr
  have htor_d := congrArg (mvfderiv I f x) htor
  rw [map_sub] at htor_d
  change mvfderiv I f x (foliatedConn I D V' x ((D x).starProjection u)) -
      mvfderiv I f x (foliatedConn I D U' x ((D x).starProjection v)) =
    mvfderiv I f x (mlieBracket I U' V' x) at htor_d
  change mvfderiv I f x (mlieBracket I U' V' x) =
    mvfderiv I (fun y ↦ mvfderiv I f y (V' y)) x ((D x).starProjection u) -
      mvfderiv I (fun y ↦ mvfderiv I f y (U' y)) x ((D x).starProjection v) at hbr
  linarith

variable (I) in
/-- **Leafwise (foliated) Laplacian** of `f : M → ℝ` along `D`: `Δ_D f = div_D (grad_D f)`. -/
def foliatedLaplacian (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ) (x : M) : ℝ :=
  foliatedDiv I D (foliatedGrad I D f) x

theorem foliatedLaplacian_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (f : M → ℝ) (x : M) :
    foliatedLaplacian I D f x = foliatedDiv I D (foliatedGrad I D f) x := (rfl)

theorem foliatedLaplacian_eq_sum_foliatedHessian (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → ℝ) (x : M) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (D x)) :
    foliatedLaplacian I D f x = ∑ k, foliatedHessian I D f x (b k) (b k) := by
  rw [foliatedLaplacian_def, foliatedDiv_eq_sum_inner D _ x b]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [foliatedHessian_def, foliatedConn_apply,
    Submodule.starProjection_eq_self_iff.mpr
        (b k).property, Submodule.inner_starProjection_left_eq_right]

variable (I) in
/-- **Foliated tension / normal mean curvature vector** `κ(x) = -∑ β, P_x((∇_{n_β} P)(n_β))`.
For differentiable `X` tangent to `D`,
`⟪foliatedTension I D x, X x⟫ = foliatedDiv I D X x - divergence I X x`. -/
def foliatedTension (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) : TangentSpace I x :=
  -∑ β, (D x).starProjection ((leviCivitaConnection I M).hom (leviCivitaConnection I M)
    (fun y ↦ (D y).starProjection) x
    (stdOrthonormalBasis ℝ (D x)ᗮ β) (stdOrthonormalBasis ℝ (D x)ᗮ β))

theorem foliatedTension_def (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    foliatedTension I D x = -∑ β, (D x).starProjection ((leviCivitaConnection I M).hom
      (leviCivitaConnection I M) (fun y ↦ (D y).starProjection) x
      (stdOrthonormalBasis ℝ (D x)ᗮ β) (stdOrthonormalBasis ℝ (D x)ᗮ β)) := (rfl)

@[simp]
theorem foliatedTension_mem (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    foliatedTension I D x ∈ D x := by
  rw [foliatedTension_def]
  exact neg_mem (Submodule.sum_mem _ fun _ _ ↦ Submodule.starProjection_apply_mem _ _)

@[simp, grind =]
theorem starProjection_foliatedTension (D : Π x : M, Submodule ℝ (TangentSpace I x)) (x : M) :
    (D x).starProjection (foliatedTension I D x) = foliatedTension I D x :=
  Submodule.starProjection_eq_self_iff.mpr (foliatedTension_mem D x)

/-- Orthonormal-basis independence of `foliatedTension I D x` over `(D x)ᗮ`. -/
theorem foliatedTension_eq_sum (D : Π x : M, Submodule ℝ (TangentSpace I x)) {x : M}
    {κ : Type*} [Fintype κ] (bN : OrthonormalBasis κ ℝ (D x)ᗮ) :
    foliatedTension I D x = -∑ β, (D x).starProjection ((leviCivitaConnection I M).hom
      (leviCivitaConnection I M) (fun y ↦ (D y).starProjection) x (bN β) (bN β)) := by
  refine ext_inner_left ℝ fun w ↦ ?_
  rw [foliatedTension_def, inner_neg_right, inner_neg_right, neg_inj, inner_sum, inner_sum]
  let T := (leviCivitaConnection I M).hom (leviCivitaConnection I M)
    (fun y ↦ (D y).starProjection) x
  let A : (D x)ᗮ →ₗ[ℝ] (D x)ᗮ :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℝ (D x)ᗮ).symm
        { toFun := fun v ↦ inner ℝ w ((D x).starProjection (T u v))
          map_add' := fun _ _ ↦ by simp [map_add, inner_add_right]
          map_smul' := fun _ _ ↦ by simp [map_smul, real_inner_smul_right]
          cont := by fun_prop }
      map_add' := fun _ _ ↦ (InnerProductSpace.toDual ℝ (D x)ᗮ).injective <| by
        ext v; simp [map_add, inner_add_right]
      map_smul' := fun _ _ ↦ (InnerProductSpace.toDual ℝ (D x)ᗮ).injective <| by
        ext v; simp [map_smul, real_inner_smul_right] }
  have h1 : LinearMap.trace ℝ (D x)ᗮ A =
      ∑ β, inner ℝ w ((D x).starProjection (T (stdOrthonormalBasis ℝ (D x)ᗮ β)
        (stdOrthonormalBasis ℝ (D x)ᗮ β))) := by
    rw [LinearMap.trace_eq_sum_inner A (stdOrthonormalBasis ℝ (D x)ᗮ)]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := (D x)ᗮ)
  have h2 : LinearMap.trace ℝ (D x)ᗮ A =
      ∑ β, inner ℝ w ((D x).starProjection (T (bN β) (bN β))) := by
    rw [LinearMap.trace_eq_sum_inner A bN]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := (D x)ᗮ)
  exact h1.symm.trans h2

/-- In any local differentiable orthonormal frame `N_β` of `(D ·)ᗮ`,
`foliatedTension I D x = ∑ β, P_x(∇_{N_β} N_β)`. -/
theorem foliatedTension_eq_sum_normal_fields {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (D y).starProjection) x)
    {κ : Type*} [Fintype κ] (N : κ → Π y : M, TangentSpace I y)
    (hN : ∀ β, MDiffAt (T% (N β)) x) (hN_orth : ∀ β, ∀ᶠ y in 𝓝 x, N β y ∈ (D y)ᗮ)
    (bN : OrthonormalBasis κ ℝ (D x)ᗮ) (hbN : ∀ β, (bN β : TangentSpace I x) = N β x) :
    foliatedTension I D x =
      ∑ β, (D x).starProjection (leviCivitaConnection I M (N β) x (N β x)) := by
  rw [foliatedTension_eq_sum D bN, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  let cov := leviCivitaConnection I M
  let sβ : Π y : M, TangentSpace I y := fun y ↦ (D y).starProjection (N β y)
  have hzero : cov sβ x = 0 := by
    have hzero_md : MDiffAt (T% (0 : Π y : M, TangentSpace I y)) x :=
      (contMDiff_zeroSection ℝ (TangentSpace I) x).mdifferentiableAt one_ne_zero
    rw [cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hP.clm_bundle_apply (hN β))
        hzero_md Filter.univ_mem ((hN_orth β).mono fun y hy ↦
          starProjection_apply_of_mem_orthogonal hy),
      cov.isCovariantDerivativeOnUniv.zero]
  rw [hbN β, CovariantDerivative.hom_apply cov cov hP (hN β) (N β x)]
  change -(D x).starProjection (cov sβ x (N β x) - (D x).starProjection (cov (N β) x (N β x))) = _
  rw [hzero, zero_apply, zero_sub, map_neg, neg_neg, starProjection_idem']

/-- **Duality characterization of foliated tension**:
`⟪foliatedTension I D x, X x⟫ = foliatedDiv I D X x - divergence I X x`. -/
theorem inner_foliatedTension_eq_foliatedDiv_sub_divergence
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} {x : M}
    (hP : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (D y).starProjection) x)
    {X : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hXD : ∀ᶠ y in 𝓝 x, X y ∈ D y) :
    inner ℝ (foliatedTension I D x) (X x) = foliatedDiv I D X x - divergence I X x := by
  let b := stdOrthonormalBasis ℝ (D x)
  let bOrth := stdOrthonormalBasis ℝ (D x)ᗮ
  let B := splitOrthonormalBasis (D x) b bOrth
  rw [divergence_eq_sum_inner I X x B, Fintype.sum_sum_type]
  have hsum_L : ∑ k, inner ℝ (leviCivitaConnection I M X x (B (Sum.inl k))) (B (Sum.inl k)) =
      foliatedDiv I D X x := by
    rw [foliatedDiv_eq_sum_inner D X x b]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [splitOrthonormalBasis_inl]
  rw [hsum_L, sub_add_cancel_left]
  let cov := leviCivitaConnection I M
  let PX : Π y : M, TangentSpace I y := fun y ↦ (D y).starProjection (X y)
  have hcov_PX : cov PX x = cov X x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hP.clm_bundle_apply hX) hX
      Filter.univ_mem (hXD.mono fun y hy ↦ Submodule.starProjection_eq_self_iff.mpr hy)
  rw [foliatedTension_def, inner_neg_left, sum_inner, neg_inj]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hhom := CovariantDerivative.hom_apply cov cov hP hX (bOrth β : TangentSpace I x)
  change cov.hom cov (fun y ↦ (D y).starProjection) x (bOrth β) (X x) =
      cov PX x (bOrth β) - (D x).starProjection (cov X x (bOrth β)) at hhom
  rw [hcov_PX] at hhom
  have horth :
      inner ℝ ((D x).starProjection (cov X x (bOrth β))) (bOrth β : TangentSpace I x) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.starProjection_apply_mem _ _)
        (bOrth β).property
  have h1 : inner ℝ (cov X x (bOrth β)) (bOrth β : TangentSpace I x) =
      inner ℝ ((cov.hom cov (fun y ↦ (D y).starProjection) x (bOrth β)) (X x))
        (bOrth β : TangentSpace I x) := by rw [hhom, inner_sub_left, horth, sub_zero]
  rw [splitOrthonormalBasis_inr, h1,
    inner_hom_starProjection_selfAdjoint hP (bOrth β) (X x) (bOrth β),
    Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hXD.self_of_nhds, real_inner_comm]

theorem inner_foliatedTension_eq_foliatedDiv_sub_divergence_of_foliation
    {n : ℕ∞ω} {k : ℕ} [IsManifold I (n + 1) M] (F : Foliation I n M k)
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x)
    (hXD : ∀ᶠ y in 𝓝 x, X y ∈ F.distribution y) :
    inner ℝ (foliatedTension I F.distribution x) (X x) =
      foliatedDiv I F.distribution X x - divergence I X x := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) (by simp)
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  exact inner_foliatedTension_eq_foliatedDiv_sub_divergence
    (mdifferentiableAt_starProjection (F.isContMDiffDistribution.of_le F.one_le) le_rfl x) hX hXD

end SecondOrder

end LeafwiseOperators

/-! ### 3. Extrinsic isometric-immersion frame and Parseval leafwise calculus -/

section ExtrinsicFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {N : ℕ}

variable (I) in
/-- **Ambient gradient coordinate field** `X̃_i(x) = (df_x)^*(e_i)` for `f : M → ℝ^N`. -/
def ambientTangentVec (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) :
    TangentSpace I x := (mvfderiv I f x).adjoint (EuclideanSpace.single i 1)

theorem ambientTangentVec_def (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) :
    ambientTangentVec I f i x = (mvfderiv I f x).adjoint (EuclideanSpace.single i 1) := (rfl)

@[simp, grind =]
theorem inner_ambientTangentVec (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M)
    (u : TangentSpace I x) : inner ℝ (ambientTangentVec I f i x) u = mvfderiv I f x u i := by
  rw [ambientTangentVec_def, ContinuousLinearMap.adjoint_inner_left,
    EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Smoothness of `ambientTangentVec` for a `C^(n+1)` map into `ℝ^N`. -/
theorem contMDiff_ambientTangentVec [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {f : M → EuclideanSpace ℝ (Fin N)} (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (n + 1) f)
    (i : Fin N) : ContMDiff I I.tangent n (T% (ambientTangentVec I f i)) := by
  let W : (y : M) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (f y) :=
    fun _ ↦ EuclideanSpace.single i (1 : ℝ)
  have hW : ContMDiff I (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) n
      (fun y : M ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin N)) (f y) (W y)) := fun x ↦ by
    rw [Bundle.contMDiffAt_totalSpace_iff]
    refine ⟨(hf.of_le le_self_add) x, ?_⟩
    have htriv :
        (fun x₁ ↦ (trivializationAt (EuclideanSpace ℝ (Fin N))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (f x) ⟨f x₁, W x₁⟩).2) =
        fun _ ↦ EuclideanSpace.single i (1 : ℝ) := funext fun _ ↦ by simp [W]
    rw [htriv]; exact contMDiffAt_const
  refine (hf.mfderiv_adjoint_apply hW).congr fun y ↦ congrArg (TotalSpace.mk' E y) <|
    ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_ambientTangentVec]
  change (mvfderiv I f y u) i = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (mvfderiv I f y u)
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

variable (I) in
/-- **Foliated frame vector** `X_i(x) = P_x(X̃_i(x))` obtained by projecting `ambientTangentVec`
onto `D x`. -/
def foliatedFrameVec (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) : TangentSpace I x :=
  (D x).starProjection (ambientTangentVec I f i x)

theorem foliatedFrameVec_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) :
    foliatedFrameVec I D f i x = (D x).starProjection (ambientTangentVec I f i x) := (rfl)

@[simp]
theorem foliatedFrameVec_mem (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) :
    foliatedFrameVec I D f i x ∈ D x := Submodule.starProjection_apply_mem _ _

@[simp, grind =]
theorem inner_foliatedFrameVec (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (i : Fin N) (x : M) (u : TangentSpace I x) :
    inner ℝ (foliatedFrameVec I D f i x) u = mvfderiv I f x ((D x).starProjection u) i := by
  rw [foliatedFrameVec_def, Submodule.inner_starProjection_left_eq_right, inner_ambientTangentVec]

theorem contMDiff_foliatedFrameVec [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    (hD : IsContMDiffDistribution I n k D) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (n + 1) f) (i : Fin N) :
    ContMDiff I I.tangent n (T% (foliatedFrameVec I D f i)) :=
  (contMDiff_starProjection hD).clm_bundle_apply (contMDiff_ambientTangentVec hf i)

/-- **Parseval scalar identity**: `∑ i, ⟪u, X_i x⟫ * ⟪v, X_i x⟫ = ⟪P_x u, P_x v⟫`. -/
theorem sum_inner_foliatedFrameVec_mul_inner {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u v : TangentSpace I x) :
    ∑ i, inner ℝ u (foliatedFrameVec I D f i x) * inner ℝ v (foliatedFrameVec I D f i x) =
      inner ℝ ((D x).starProjection u) ((D x).starProjection v) := by
  have hiso (a b : TangentSpace I x) :
      inner ℝ (mvfderiv I f x a) (mvfderiv I f x b) = inner ℝ a b := by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  calc ∑ i, inner ℝ u (foliatedFrameVec I D f i x) * inner ℝ v (foliatedFrameVec I D f i x)
      = ∑ i, mvfderiv I f x ((D x).starProjection u) i *
          mvfderiv I f x ((D x).starProjection v) i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [real_inner_comm (foliatedFrameVec I D f i x) u,
            real_inner_comm (foliatedFrameVec I D f i x) v,
            inner_foliatedFrameVec, inner_foliatedFrameVec]
    _ = inner ℝ (mvfderiv I f x ((D x).starProjection v))
          (mvfderiv I f x ((D x).starProjection u)) := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    _ = inner ℝ ((D x).starProjection u) ((D x).starProjection v) := by
        rw [real_inner_comm, hiso]

/-- **Parseval vector identity**: `∑ i, ⟪u, X_i x⟫ • X_i x = P_x u`. -/
theorem sum_inner_foliatedFrameVec_smul {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u : TangentSpace I x) :
    ∑ i, inner ℝ u (foliatedFrameVec I D f i x) • foliatedFrameVec I D f i x =
      (D x).starProjection u := by
  refine ext_inner_left ℝ fun v ↦ ?_
  rw [inner_sum]; simp only [real_inner_smul_right]
  have hP : inner ℝ v ((D x).starProjection u) =
      inner ℝ ((D x).starProjection v) ((D x).starProjection u) := by
    rw [Submodule.inner_starProjection_left_eq_right, starProjection_idem']
  rw [hP, ← sum_inner_foliatedFrameVec_mul_inner D hf x v u]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- **Parseval endomorphism trace formula**: `∑ i, ⟪A (X_i x), X_i x⟫ = trace (P_x ∘ A ∘ P_x)`. -/
theorem sum_inner_clm_foliatedFrameVec {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (A : TangentSpace I x →L[ℝ] TangentSpace I x) :
    ∑ i, inner ℝ (A (foliatedFrameVec I D f i x)) (foliatedFrameVec I D f i x) =
      LinearMap.trace ℝ (TangentSpace I x)
        ((D x).starProjection.comp (A.comp (D x).starProjection)).toLinearMap := by
  let bD := stdOrthonormalBasis ℝ (D x)
  let bOrth := stdOrthonormalBasis ℝ (D x)ᗮ
  let B := splitOrthonormalBasis (D x) bD bOrth
  rw [LinearMap.trace_eq_sum_inner _ B, Fintype.sum_sum_type]
  have hzero : ∑ β, inner ℝ (B (Sum.inr β))
      (((D x).starProjection.comp (A.comp (D x).starProjection)).toLinearMap (B (Sum.inr β))) = 0 :=
    Finset.sum_eq_zero fun β _ ↦ by
      rw [splitOrthonormalBasis_inr]; simp [starProjection_apply_of_mem_orthogonal
          (bOrth β).property]
  rw [hzero, add_zero]
  calc ∑ i, inner ℝ (A (foliatedFrameVec I D f i x)) (foliatedFrameVec I D f i x)
      = ∑ i, ∑ k, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f i x) *
          inner ℝ (A (bD k)) (foliatedFrameVec I D f i x) :=
        Finset.sum_congr rfl fun i _ ↦ by
          let xi := foliatedFrameVec I D f i x
          have hrepr :
              ∑ k, inner ℝ (bD k : TangentSpace I x) xi • (bD k : TangentSpace I x) = xi := by
            simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] using
              congrArg Subtype.val (bD.sum_repr' ⟨xi, foliatedFrameVec_mem D f i x⟩)
          have hA : A xi = ∑ k, inner ℝ (bD k : TangentSpace I x) xi • A (bD k) := by
            simpa only [map_sum, map_smul] using congrArg A hrepr.symm
          change inner ℝ (A xi) xi = _
          rw [hA, sum_inner]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left]
    _ = ∑ k, ∑ i, inner ℝ (bD k : TangentSpace I x) (foliatedFrameVec I D f i x) *
          inner ℝ (A (bD k)) (foliatedFrameVec I D f i x) := Finset.sum_comm
    _ = ∑ k, inner ℝ ((D x).starProjection (bD k)) ((D x).starProjection (A (bD k))) :=
        Finset.sum_congr rfl fun k _ ↦ sum_inner_foliatedFrameVec_mul_inner D hf x (bD k) (A (bD k))
    _ = ∑ k, inner ℝ (B (Sum.inl k))
          (((D x).starProjection.comp (A.comp (D x).starProjection)).toLinearMap
            (B (Sum.inl k))) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [splitOrthonormalBasis_inl]
          simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
            Submodule.starProjection_eq_self_iff.mpr (bD k).property]

/-- Frame expansion of the leafwise gradient: `grad_D g x = ∑ i, (dg_x (X_i x)) • X_i x`. -/
theorem foliatedGrad_eq_sum [IsManifold I 1 M] {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x))
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (g : M → ℝ) (x : M) :
    foliatedGrad I D g x =
      ∑ i, mvfderiv I g x (foliatedFrameVec I D f i x) • foliatedFrameVec I D f i x := by
  rw [foliatedGrad_def, ← sum_inner_foliatedFrameVec_smul D hf x (mgradient I g x)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_mgradient]

variable (I) in
/-- **Ambient leafwise orthogonal projector** `P̃_x(w) = df_x (P_x ((df_x)^* w))`. -/
def ambientLeafProj (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (mvfderiv I f x).comp ((D x).starProjection.comp (mvfderiv I f x).adjoint)

theorem ambientLeafProj_def (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) :
    ambientLeafProj I D f x =
      (mvfderiv I f x).comp ((D x).starProjection.comp (mvfderiv I f x).adjoint) := (rfl)

@[simp, grind =]
theorem ambientLeafProj_apply (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (w : EuclideanSpace ℝ (Fin N)) :
    ambientLeafProj I D f x w =
      mvfderiv I f x ((D x).starProjection ((mvfderiv I f x).adjoint w)) := (rfl)

theorem ambientLeafProj_single (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (i : Fin N) :
    ambientLeafProj I D f x (EuclideanSpace.single i 1) =
      mvfderiv I f x (foliatedFrameVec I D f i x) := by
  rw [ambientLeafProj_apply, foliatedFrameVec_def, ambientTangentVec_def]

theorem inner_ambientLeafProj_left (D : Π x : M, Submodule ℝ (TangentSpace I x))
    (f : M → EuclideanSpace ℝ (Fin N)) (x : M) (u v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (ambientLeafProj I D f x u) v = inner ℝ u (ambientLeafProj I D f x v) := by
  rw [ambientLeafProj_apply, ambientLeafProj_apply,
    ← ContinuousLinearMap.adjoint_inner_right, Submodule.inner_starProjection_left_eq_right,
    ContinuousLinearMap.adjoint_inner_left]

theorem ambientLeafProj_comp_self {r : ℕ∞ω} (D : Π x : M, Submodule ℝ (TangentSpace I x))
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M) :
    (ambientLeafProj I D f x).comp (ambientLeafProj I D f x) = ambientLeafProj I D f x := by
  ext1 w; refine ext_inner_right ℝ fun z ↦ ?_
  have hiso (a b : TangentSpace I x) :
      inner ℝ (mvfderiv I f x a) (mvfderiv I f x b) = inner ℝ a b := by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  simp only [ContinuousLinearMap.comp_apply, ambientLeafProj_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, Submodule.inner_starProjection_left_eq_right,
    ContinuousLinearMap.adjoint_inner_left, hiso, Submodule.inner_starProjection_left_eq_right,
    starProjection_idem', ← Submodule.inner_starProjection_left_eq_right,
    ContinuousLinearMap.adjoint_inner_right]

theorem ambientLeafProj_mvfderiv_starProjection {r : ℕ∞ω}
    (D : Π x : M, Submodule ℝ (TangentSpace I x)) {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (x : M)
    (u : TangentSpace I x) :
    ambientLeafProj I D f x (mvfderiv I f x ((D x).starProjection u)) =
      mvfderiv I f x ((D x).starProjection u) := by
  refine ext_inner_right ℝ fun z ↦ ?_
  have hiso (a b : TangentSpace I x) :
      inner ℝ (mvfderiv I f x a) (mvfderiv I f x b) = inner ℝ a b := by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  rw [ambientLeafProj_apply, ← ContinuousLinearMap.adjoint_inner_right,
    Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_left, hiso,
    Submodule.inner_starProjection_left_eq_right, starProjection_idem',
    ← Submodule.inner_starProjection_left_eq_right, ContinuousLinearMap.adjoint_inner_right]

theorem contMDiff_ambientLeafProj [IsManifold I 1 M] {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I n k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (n + 1) f) :
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) n
      (ambientLeafProj I D f) := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have hcol (i : Fin N) :
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) n (fun y ↦ ambientLeafProj I D f y (b i)) :=
    ((hf.contMDiff_mvfderiv_apply le_rfl).comp
      (contMDiff_foliatedFrameVec hD hf i)).congr fun y ↦ by
      simp only [b, EuclideanSpace.basisFun_apply, ambientLeafProj_single, Function.comp_apply]
  have hfun : ambientLeafProj I D f = fun y ↦
      ∑ i, (innerSL ℝ (b i)).smulRight (ambientLeafProj I D f y (b i)) :=
    funext fun y ↦ ContinuousLinearMap.ext fun w ↦ by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
      conv_lhs => rw [← b.sum_repr' w]
      simp only [map_sum, map_smul]
  rw [hfun]
  exact contMDiff_finsetSum fun i _ ↦
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))
      (innerSL ℝ (b i))).contMDiff.comp (hcol i)

/-- Self-adjointness of the directional derivative `d_x P̃ (u)` of the ambient leaf projector. -/
theorem inner_mvfderiv_ambientLeafProj_selfAdjoint {D : Π x : M, Submodule ℝ (TangentSpace I x)}
    {f : M → EuclideanSpace ℝ (Fin N)} {x : M}
    (hP : MDiffAt (ambientLeafProj I D f) x) (u : TangentSpace I x)
    (a b : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (mvfderiv I (ambientLeafProj I D f) x u a) b =
      inner ℝ a (mvfderiv I (ambientLeafProj I D f) x u b) := by
  let F := EuclideanSpace ℝ (Fin N)
  let P := ambientLeafProj I D f
  have hPa : MDiffAt (fun y ↦ P y a) x :=
    (ContinuousLinearMap.apply ℝ F a).differentiableAt.mdifferentiableAt.comp x hP
  have hPb : MDiffAt (fun y ↦ P y b) x :=
    (ContinuousLinearMap.apply ℝ F b).differentiableAt.mdifferentiableAt.comp x hP
  have h1 := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) hPa (mdifferentiableAt_const (c := b)) (v := u)
  have h2 := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ) (mdifferentiableAt_const (c := a)) hPb (v := u)
  rw [show (fun y ↦ inner ℝ (P y a) b) = fun y ↦ inner ℝ a (P y b) from
    funext fun y ↦ inner_ambientLeafProj_left D f y a b] at h1
  rw [mvfderiv_const, zero_apply, inner_zero_right, add_zero,
    TauCeti.mvfderiv_clm_apply_const hP a u] at h1
  rw [mvfderiv_const, zero_apply, inner_zero_left, zero_add,
    TauCeti.mvfderiv_clm_apply_const hP b u] at h2
  exact h1.symm.trans h2

section SecondOrderFrame
variable [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Frame expansion of the leafwise divergence:
`foliatedDiv I D Y x = ∑ i, ⟪foliatedConn I D Y x (X_i x), X_i x⟫`. -/
theorem foliatedDiv_eq_sum {r : ℕ∞ω} (D : Π x : M, Submodule ℝ (TangentSpace I x))
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f)
    (Y : Π y : M, TangentSpace I y) (x : M) :
    foliatedDiv I D Y x =
      ∑ i, inner ℝ (foliatedConn I D Y x (foliatedFrameVec I D f i x))
        (foliatedFrameVec I D f i x) := by
  have h := sum_inner_clm_foliatedFrameVec D hf x (leviCivitaConnection I M Y x)
  rw [foliatedDiv_def]
  change LinearMap.trace ℝ (TangentSpace I x)
      ((D x).starProjection.comp
        ((leviCivitaConnection I M Y x).comp (D x).starProjection)).toLinearMap = _
  rw [← h]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (foliatedFrameVec_mem D f i x)]

/-- **Algebraic derivative identity `P̃ ∘ dP̃ ∘ P̃ = 0`** for the ambient leaf projector. -/
theorem ambientLeafProj_comp_mvfderiv_ambientLeafProj_apply {r : ℕ∞ω}
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f)
    (hr : 2 ≤ r) {x : M} (u : TangentSpace I x) (v : EuclideanSpace ℝ (Fin N)) :
    ambientLeafProj I D f x
        (mvfderiv I (ambientLeafProj I D f) x u (ambientLeafProj I D f x v)) = 0 := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  let P := ambientLeafProj I D f
  have hP : MDiffAt P x := (contMDiff_ambientLeafProj hD hf2 x).mdifferentiableAt one_ne_zero
  have hPv : MDiffAt (fun y ↦ P y v) x :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin N)) v).differentiableAt.mdifferentiableAt
      |>.comp x hP
  have hcomp_deriv :
      mvfderiv I (fun y ↦ P y (P y v)) x u =
        mvfderiv I P x u (P x v) + P x (mvfderiv I P x u v) := by
    rw [TauCeti.mvfderiv_clm_apply hP hPv u, TauCeti.mvfderiv_clm_apply_const hP v u]
  have hidem : (fun y ↦ P y (P y v)) = fun y ↦ P y v :=
    funext fun y ↦ by simpa [P] using DFunLike.congr_fun (ambientLeafProj_comp_self D hf y) v
  rw [hidem, TauCeti.mvfderiv_clm_apply_const hP v u] at hcomp_deriv
  have hP_applied := congrArg (P x) hcomp_deriv
  have hP2 : ∀ w, P x (P x w) = P x w := fun w ↦
    DFunLike.congr_fun (ambientLeafProj_comp_self D hf x) w
  rw [map_add, hP2] at hP_applied
  have hzero : P x (mvfderiv I P x u (P x v)) = 0 := by
    simpa using eq_sub_of_add_eq hP_applied.symm
  exact hzero

/-- Globally across the extrinsic immersion frame, `∑ i, ∇^D_{X_i} X_i = 0`. -/
theorem sum_foliatedConn_foliatedFrameVec_eq_zero {r : ℕ∞ω}
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r) (x : M) :
    ∑ i, foliatedConn I D (foliatedFrameVec I D f i) x (foliatedFrameVec I D f i x) = 0 := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  let P := ambientLeafProj I D f
  have hP : MDiffAt P x := (contMDiff_ambientLeafProj hD hf2 x).mdifferentiableAt one_ne_zero
  have hXi (i : Fin N) : MDiffAt (T% (foliatedFrameVec I D f i)) x :=
    (contMDiff_foliatedFrameVec hD hf2 i x).mdifferentiableAt one_ne_zero
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_zero_left, sum_inner]
  let w' := (D x).starProjection w
  let v := mvfderiv I f x w'
  have hv_mem : P x v = v := ambientLeafProj_mvfderiv_starProjection D hf x w
  have hg : ∀ y (a b : TangentSpace I y),
      inner ℝ a b = inner ℝ (mvfderiv I f y a) (mvfderiv I f y b) := fun y a b ↦ by
    rw [← inner_mfderiv_eq_inner_mvfderiv, hf.inner_mfderiv]
  have hterm (i : Fin N) :
      inner ℝ (foliatedConn I D (foliatedFrameVec I D f i) x (foliatedFrameVec I D f i x)) w =
        inner ℝ (mvfderiv I P x (foliatedFrameVec I D f i x) (EuclideanSpace.single i 1)) v := by
    rw [foliatedConn_apply, Submodule.inner_starProjection_left_eq_right,
      (isLeviCivitaConnection_leviCivitaConnection I (M := M)).inner_apply_eq_inner_mvfderiv
        (hf2.of_le (by norm_num) x) (Filter.Eventually.of_forall hg) (hXi i) (hXi i) w']
    congr 1
    rw [show (fun y ↦ mvfderiv I f y (foliatedFrameVec I D f i y)) =
        fun y ↦ P y (EuclideanSpace.single i 1) from
      funext fun y ↦ (ambientLeafProj_single D f y i).symm, TauCeti.mvfderiv_clm_apply_const hP]
  let R : EuclideanSpace ℝ (Fin N) →L[ℝ] TangentSpace I x :=
    (D x).starProjection.comp (mvfderiv I f x).adjoint
  let S : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin N) := (mvfderiv I P x).flip v
  have hT_eq : ∑ i, inner ℝ (mvfderiv I P x (foliatedFrameVec I D f i x)
        (EuclideanSpace.single i 1)) v =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin N)) (S.comp R).toLinearMap := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin N) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, S, R, ContinuousLinearMap.flip_apply]
    rw [inner_mvfderiv_ambientLeafProj_selfAdjoint hP, foliatedFrameVec_def, ambientTangentVec_def]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, hT_eq]
  have hRS : R.toLinearMap.comp S.toLinearMap = 0 := by
    ext z
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, R, S,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, LinearMap.zero_apply]
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [inner_zero_right, ← Submodule.inner_starProjection_left_eq_right,
      ContinuousLinearMap.adjoint_inner_right,
      ← ambientLeafProj_mvfderiv_starProjection D hf x y, inner_ambientLeafProj_left, ← hv_mem,
      ambientLeafProj_comp_mvfderiv_ambientLeafProj_apply hD hf hr z v, inner_zero_right]
  rw [show (S.comp R).toLinearMap = S.toLinearMap.comp R.toLinearMap from rfl,
    LinearMap.trace_comp_comm', hRS, map_zero]

/-- Sum-of-squares formula for the leafwise Laplacian: for a `C²` function `g : M → ℝ`,
`Δ^D g(x) = ∑ i, X_i (X_i g)(x)`. -/
theorem foliatedLaplacian_eq_sum_sq {r : ℕ∞ω}
    {k : ℕ} {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContMDiffDistribution I 1 k D)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf : IsIsometricImmersion I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) (hr : 2 ≤ r)
    {g : M → ℝ} {x : M} (hg : ContMDiffAt I 𝓘(ℝ) 2 g x) :
    foliatedLaplacian I D g x =
      ∑ i, mvfderiv I (fun y ↦ mvfderiv I g y (foliatedFrameVec I D f i y)) x
        (foliatedFrameVec I D f i x) := by
  have : IsManifold I ((1 : ℕ∞ω) + 1) M := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold I 2 M)
  have hf2 : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) (1 + 1) f :=
    hf.contMDiff.of_le (by simpa only [one_add_one_eq_two] using hr)
  have hGrad : MDiffAt (T% (foliatedGrad I D g)) x :=
    ((contMDiff_starProjection hD x).clm_bundle_apply
      (contMDiffAt_mgradient (I := I) (n := 1)
        (by simpa only [one_add_one_eq_two] using hg))).mdifferentiableAt one_ne_zero
  have hXi (i : Fin N) : MDiffAt (T% (foliatedFrameVec I D f i)) x :=
    (contMDiff_foliatedFrameVec hD hf2 i x).mdifferentiableAt one_ne_zero
  rw [foliatedLaplacian_def, foliatedDiv_eq_sum D hf]
  have hterm (i : Fin N) :
      mvfderiv I (fun y ↦ mvfderiv I g y (foliatedFrameVec I D f i y)) x
          (foliatedFrameVec I D f i x) =
        inner ℝ (foliatedConn I D (foliatedGrad I D g) x (foliatedFrameVec I D f i x))
            (foliatedFrameVec I D f i x) +
          inner ℝ (foliatedGrad I D g x)
            (foliatedConn I D (foliatedFrameVec I D f i) x (foliatedFrameVec I D f i x)) := by
    rw [show (fun y ↦ mvfderiv I g y (foliatedFrameVec I D f i y)) =
        fun y ↦ inner ℝ (foliatedGrad I D g y) (foliatedFrameVec I D f i y) from
      funext fun y ↦ (inner_foliatedGrad_of_mem g (foliatedFrameVec_mem D f i y)).symm]
    exact mvfderiv_inner_eq_foliatedConn (foliatedFrameVec I D f i) hGrad (hXi i)
      (foliatedGrad_mem D g x) (foliatedFrameVec_mem D f i x)
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← inner_sum,
    sum_foliatedConn_foliatedFrameVec_eq_zero hD hf hr x, inner_zero_right, add_zero]

end SecondOrderFrame

end ExtrinsicFrame

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- On flat `ℝ³` with the horizontal `2`-plane foliation `D = span{e₀, e₁}`,
the foliated tension vanishes while the leafwise Laplacian of `x ↦ ‖x‖²` is nonzero (`= 4`). -/
theorem exists_flat_foliation_tension_zero_laplacian_ne_zero :
    let F := Foliation.ofSubmodule (𝕜 := ℝ) (n := ∞)
      (Submodule.span ℝ ({EuclideanSpace.single (0 : Fin 3) (1 : ℝ),
        EuclideanSpace.single (1 : Fin 3) 1} : Set (EuclideanSpace ℝ (Fin 3)))) (by simp)
    ∀ x : EuclideanSpace ℝ (Fin 3),
      foliatedTension 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution x = 0 ∧
      foliatedLaplacian 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution
        (fun y ↦ ‖y‖ ^ 2) x ≠ 0 := by
  intro F x
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ EuclideanSpace.single i 1
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({e 0, e 1} : Set _)
  have hD : ∀ y : EuclideanSpace ℝ (Fin 3), F.distribution y = S :=
    fun y ↦ Foliation.ofSubmodule_distribution _ _ y
  have he2 : e 2 ∈ Sᗮ := (Submodule.mem_orthogonal _ _).2 fun v hv ↦
    Submodule.span_induction
      (by rintro w (rfl | rfl) <;> simp [e, EuclideanSpace.inner_single_left])
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun _ _ _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
  constructor
  · have hP := mdifferentiableAt_starProjection (F.isContMDiffDistribution.of_le (by simp)) le_rfl x
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_zero_left]
    let w₀ : EuclideanSpace ℝ (Fin 3) := (F.distribution x).starProjection w
    let W : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun _ ↦ w₀
    have hW_md : MDiffAt (T% W) x :=
      mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const w₀)
    have h1 := inner_foliatedTension_eq_foliatedDiv_sub_divergence hP hW_md
      (Filter.Eventually.of_forall fun y ↦ by
        rw [hD y]; exact (hD x) ▸ Submodule.starProjection_apply_mem (F.distribution x) w)
    have hWx : inner ℝ (foliatedTension 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution x) w =
        inner ℝ (foliatedTension 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution x) (W x) := by
      change inner ℝ _ w = inner ℝ _ ((F.distribution x).starProjection w)
      rw [← Submodule.inner_starProjection_left_eq_right, starProjection_foliatedTension]
    have hlc : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) W x =
        0 := by
      ext v
      let vE : EuclideanSpace ℝ (Fin 3) := v
      refine (leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 3))
        (V := W) (x := x) (differentiableAt_const w₀) v).trans ?_
      change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 3) ↦ w₀) x vE = 0
      simp [fderiv_fun_const]
    rw [hWx, h1, foliatedDiv_eq_sum_inner _ _ _ (stdOrthonormalBasis ℝ (F.distribution x)),
      divergence_eq_sum_inner _ _ _ (stdOrthonormalBasis ℝ _), hlc]
    simp only [zero_apply, inner_zero_left, Finset.sum_const_zero, sub_self]
  · have hS_eq : F.distribution x = S := hD x
    have he_mem (k : Fin 2) : e k.castSucc ∈ S := by
      fin_cases k
      · exact Submodule.subset_span (Set.mem_insert (e 0) ({e 1} : Set _))
      · exact Submodule.subset_span (Set.mem_insert_of_mem (e 0) (Set.mem_singleton (e 1)))
    let eT (k : Fin 2) : F.distribution x := ⟨e k.castSucc, hS_eq ▸ he_mem k⟩
    let b : OrthonormalBasis (Fin 2) ℝ (F.distribution x) :=
      OrthonormalBasis.mkOfOrthogonalEqBot (v := eT)
        (by
          rw [orthonormal_iff_ite]; intro i j
          change inner ℝ (e i.castSucc) (e j.castSucc) = if i = j then 1 else 0
          fin_cases i <;> fin_cases j <;> simp [e, EuclideanSpace.inner_single_left])
        (by
          rw [Submodule.eq_bot_iff]; rintro ⟨v, hv⟩ hvo
          apply Subtype.ext
          let vE : EuclideanSpace ℝ (Fin 3) := v
          change vE = 0
          refine PiLp.ext fun i ↦ ?_
          rw [PiLp.zero_apply]
          fin_cases i
          · have h0 := hvo (eT 0) (Submodule.subset_span ⟨0, rfl⟩)
            change inner ℝ (e 0) vE = 0 at h0
            simpa [e, EuclideanSpace.inner_single_left] using h0
          · have h1 := hvo (eT 1) (Submodule.subset_span ⟨1, rfl⟩)
            change inner ℝ (e 1) vE = 0 at h1
            simpa [e, EuclideanSpace.inner_single_left] using h1
          · have h2 : inner ℝ vE (e 2) = 0 :=
              Submodule.inner_right_of_mem_orthogonal (hS_eq ▸ hv) he2
            simpa [e, EuclideanSpace.inner_single_right] using h2)
    have hgrad : ∀ y : EuclideanSpace ℝ (Fin 3),
        mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun z ↦ ‖z‖ ^ 2) y = (2 : ℝ) • y := by
      intro y; refine ext_inner_right ℝ fun v ↦ ?_
      have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ z z)
          ((innerSL ℝ y) + (innerSL ℝ y)) y := by
        refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
        ext w; simp [fderivInnerCLM_apply, real_inner_comm]
      have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ 2) = fun z ↦ inner ℝ z z :=
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm
      rw [inner_mgradient, mvfderiv_eq_fderiv, heq, hfd.fderiv]
      let vE : EuclideanSpace ℝ (Fin 3) := v
      change inner ℝ y vE + inner ℝ y vE = inner ℝ ((2 : ℝ) • y) vE
      rw [real_inner_smul_left]; ring
    have hfg : foliatedGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution (fun z ↦ ‖z‖ ^ 2) =
        fun y ↦ (2 : ℝ) • S.starProjection y := by
      funext y
      refine ext_inner_right ℝ fun (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y) ↦ ?_
      let vE : EuclideanSpace ℝ (Fin 3) := v
      let v1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := S.starProjection vE
      let v2 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y := vE - S.starProjection vE
      have hv : v = v1 + v2 := (add_sub_cancel (S.starProjection vE) vE).symm
      have hmem : v1 ∈ F.distribution y := by
        rw [hD y]; exact Submodule.starProjection_apply_mem S vE
      have horth : v2 ∈ (F.distribution y)ᗮ := by
        rw [hD y]; exact Submodule.sub_starProjection_mem_orthogonal vE
      conv_lhs => rw [hv, inner_add_right]
      rw [inner_foliatedGrad_of_mem _ hmem,
        Submodule.inner_right_of_mem_orthogonal (foliatedGrad_mem _ _ _) horth, add_zero,
        ← inner_mgradient, hgrad y]
      change inner ℝ ((2 : ℝ) • y) (S.starProjection vE) = inner ℝ ((2 : ℝ) • S.starProjection y) vE
      rw [real_inner_smul_left, real_inner_smul_left, Submodule.inner_starProjection_left_eq_right]
    have hfg_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦
        foliatedGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution (fun z ↦ ‖z‖ ^ 2) y) x := by
      rw [hfg]; exact ((2 : ℝ) • S.starProjection).differentiableAt
    rw [foliatedLaplacian_def, foliatedDiv_eq_sum_inner _ _ _ b]
    have hlc_v (k : Fin 2) :
        leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (foliatedGrad 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) F.distribution (fun z ↦ ‖z‖ ^ 2)) x
          (b k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) =
        (2 : ℝ) • (b k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) := by
      let vk : EuclideanSpace ℝ (Fin 3) := (b k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
      refine (leviCivitaConnection_eq_fderiv_model_space (F := EuclideanSpace ℝ (Fin 3))
        hfg_diff vk : _ = _).trans ?_
      rw [hfg]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ ((2 : ℝ) • S.starProjection) y) x vk =
        (2 : ℝ) • vk
      rw [ContinuousLinearMap.fderiv]
      simp [Submodule.starProjection_eq_self_iff.mpr (hS_eq ▸ (b k).property : vk ∈ S)]
    have h1 (k : Fin 2) : inner ℝ (b k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
        (b k : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) = 1 := by
      simpa only [Submodule.coe_inner] using b.inner_eq_one k
    simp_rw [hlc_v, real_inner_smul_left, h1]; norm_num

/-- On the hyperbolic upper half-plane `UpperHalfSpace ℝ` (`ds² = (dx² + dt²) / t²`), the unit
horizontal vector field `η = t ∂_x` satisfies `∇_η η = ∂_t` at `(0, 1)`. -/
theorem upperHalfSpace_leviCivita_horiz_unit_at_one :
    let J := 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
    let eH : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let eV : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
    let N : Π x : UpperHalfSpace ℝ, TangentSpace J x :=
      (UpperHalfSpace.height (E := ℝ)) • UpperHalfSpace.constantField eH
    let x₀ : UpperHalfSpace ℝ := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    leviCivitaConnection J (UpperHalfSpace ℝ) N x₀ (N x₀) =
      (tangentSpaceCastModel J x₀).symm eV := by
  intro J eH eV N x₀
  have hx0 : UpperHalfSpace.height x₀ = 1 := UpperHalfSpace.height_mk _ _
  have hht : ContMDiff J 𝓘(ℝ) 1 (UpperHalfSpace.height (E := ℝ)) :=
    (((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contMDiff.of_le (by exact_mod_cast le_top)).comp
      (UpperHalfSpace.contMDiff_coe.of_le le_top)).congr fun x ↦ (UpperHalfSpace.snd_coe x).symm
  have hleib := (leviCivitaConnection J (UpperHalfSpace ℝ)).isCovariantDerivativeOnUniv.leibniz
    ((UpperHalfSpace.contMDiff_constantField eH x₀).mdifferentiableAt (by simp))
    (hht.mdifferentiable one_ne_zero x₀)
  have hdh : mvfderiv J UpperHalfSpace.height x₀ (N x₀) = 0 := by
    let L : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) := (WithLp.sndL 2 ℝ ℝ ℝ).smulRight eV
    let projV : UpperHalfSpace ℝ → UpperHalfSpace ℝ := fun y ↦
      UpperHalfSpace.mk (WithLp.toLp 2 (0, UpperHalfSpace.height y)) (UpperHalfSpace.height_pos y)
    have hcomp : UpperHalfSpace.coe ∘ projV =
        (L : WithLp 2 (ℝ × ℝ) → WithLp 2 (ℝ × ℝ)) ∘ UpperHalfSpace.coe := funext fun y ↦ by
      change (projV y : WithLp 2 (ℝ × ℝ)) = L (y : WithLp 2 (ℝ × ℝ))
      rw [show (projV y : WithLp 2 (ℝ × ℝ)) = WithLp.toLp 2 (0, UpperHalfSpace.height y) from
        UpperHalfSpace.coe_mk _ _]
      exact (WithLp.ext_iff 2).2 (by simp [L, eV, UpperHalfSpace.snd_coe])
    have hprojV : ContMDiff J J 1 projV := by
      rw [← UpperHalfSpace.contMDiff_coe_comp_iff, hcomp]
      exact (L.contDiff.contMDiff.of_le (by exact_mod_cast le_top)).comp
        (UpperHalfSpace.contMDiff_coe.of_le le_top)
    have hmf0 : mfderiv J J projV x₀ (N x₀) = 0 := (tangentSpaceCastModel J (projV x₀)).injective <|
      by rw [UpperHalfSpace.tangentSpaceCastModel_mfderiv_apply L.hasFDerivAt hcomp,
        show tangentSpaceCastModel J x₀ (N x₀) = UpperHalfSpace.height x₀ • eH by
          simp [J, N, UpperHalfSpace.constantField_apply],
        map_zero]; exact (WithLp.ext_iff 2).2 (by simp [L, eH, eV])
    conv_lhs => rw [show UpperHalfSpace.height = UpperHalfSpace.height ∘ projV from funext fun y ↦
      (UpperHalfSpace.height_mk (WithLp.toLp 2 (0, UpperHalfSpace.height y))
        (UpperHalfSpace.height_pos y)).symm]
    rw [mvfderiv_comp_apply x₀ (hht.mdifferentiable one_ne_zero (projV x₀))
      (hprojV.mdifferentiable one_ne_zero x₀), hmf0, map_zero]
  have hleibN := congrArg (fun f : TangentSpace J x₀ →L[ℝ] TangentSpace J x₀ ↦ f (N x₀)) hleib
  change leviCivitaConnection J (UpperHalfSpace ℝ) N x₀ (N x₀) =
      UpperHalfSpace.height x₀ • leviCivitaConnection J (UpperHalfSpace ℝ)
        (UpperHalfSpace.constantField eH) x₀ (N x₀) +
      mvfderiv J UpperHalfSpace.height x₀ (N x₀) • UpperHalfSpace.constantField eH x₀ at hleibN
  apply (tangentSpaceCastModel J x₀).injective
  rw [hleibN, hdh, zero_smul, add_zero, show N x₀ = (tangentSpaceCastModel J x₀).symm eH by
      simp [J, N, hx0, UpperHalfSpace.constantField_apply],
    map_smul, UpperHalfSpace.leviCivitaConnection_const_apply, hx0, inv_one, one_smul, one_smul,
    show inner ℝ eH eH = 1 by simp [eH], one_smul]
  change WithLp.toLp 2 (0, (1 : ℝ)) - (0 : ℝ) • eH - (0 : ℝ) • eH = eV
  simp [eV]

/-- On the hyperbolic upper half-plane `UpperHalfSpace ℝ` (`ds² = (dx² + dt²) / t²`) equipped with
the vertical geodesic foliation `D = span{∂_t}`, the foliated tension is nonzero
(`⟪foliatedTension, t ∂_t⟫ = 1 = foliatedDiv (t ∂_t) - divergence (t ∂_t)`), witnessing both
non-vanishing tension and the positive normal-geodesic curvature sign. -/
theorem exists_hyperbolic_foliation_tension_ne_zero :
    let J := 𝓘(ℝ, WithLp 2 (ℝ × ℝ))
    let D : Π x : UpperHalfSpace ℝ, Submodule ℝ (TangentSpace J x) :=
      fun x ↦ ℝ ∙ ((tangentSpaceCastModel J x).symm (WithLp.toLp 2 (0, 1)))
    let x₀ : UpperHalfSpace ℝ := UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    foliatedTension J D x₀ ≠ 0 ∧
      inner ℝ (foliatedTension J D x₀)
        ((tangentSpaceCastModel J x₀).symm (WithLp.toLp 2 (0, 1))) = 1 := by
  intro J D x₀
  let eH : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
  let eV : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (0, 1)
  let N : Π x : UpperHalfSpace ℝ, TangentSpace J x :=
    (UpperHalfSpace.height (E := ℝ)) • UpperHalfSpace.constantField eH
  let V : Π x : UpperHalfSpace ℝ, TangentSpace J x :=
    (UpperHalfSpace.height (E := ℝ)) • UpperHalfSpace.constantField eV
  have hcast_N (x) : tangentSpaceCastModel J x (N x) = UpperHalfSpace.height x • eH := by
    simp [J, N, UpperHalfSpace.constantField_apply]
  have hcast_V (x) : tangentSpaceCastModel J x (V x) = UpperHalfSpace.height x • eV := by
    simp [J, V, UpperHalfSpace.constantField_apply]
  have hunit (e : WithLp 2 (ℝ × ℝ)) (he : inner ℝ e e = 1) (x) :
      inner ℝ ((UpperHalfSpace.height (E := ℝ) • UpperHalfSpace.constantField e) x)
        ((UpperHalfSpace.height (E := ℝ) • UpperHalfSpace.constantField e) x) = 1 := by
    rw [UpperHalfSpace.inner_def, show tangentSpaceCastModel J x
        ((UpperHalfSpace.height (E := ℝ) • UpperHalfSpace.constantField e) x) =
        UpperHalfSpace.height x • e by simp [J, UpperHalfSpace.constantField_apply],
      real_inner_smul_left, real_inner_smul_right, he, mul_one, ← sq,
      div_self (pow_ne_zero 2 (UpperHalfSpace.height_pos x).ne')]
  have hV_unit (x) : inner ℝ (V x) (V x) = 1 := hunit eV (by simp [eV]) x
  have hN_unit (x) : inner ℝ (N x) (N x) = 1 := hunit eH (by simp [eH]) x
  have hD_span (x) : D x = ℝ ∙ (V x) := by
    rw [show V x = UpperHalfSpace.height x • (tangentSpaceCastModel J x).symm eV by
      simp [J, V, UpperHalfSpace.constantField_apply],
      Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (UpperHalfSpace.height_pos x).ne')]
  have hN_orth (x) : N x ∈ (D x)ᗮ := by
    rw [hD_span x, Submodule.mem_orthogonal_singleton_iff_inner_left, UpperHalfSpace.inner_def,
      hcast_N, hcast_V, real_inner_smul_left, real_inner_smul_right,
      show inner ℝ eH eV = 0 by simp [eH, eV], mul_zero, mul_zero, zero_div]
  have hx0 : UpperHalfSpace.height x₀ = 1 := UpperHalfSpace.height_mk _ _
  have hht : ContMDiff J 𝓘(ℝ) 1 (UpperHalfSpace.height (E := ℝ)) :=
    (((WithLp.sndL 2 ℝ ℝ ℝ).contDiff.contMDiff.of_le (by exact_mod_cast le_top)).comp
      (UpperHalfSpace.contMDiff_coe.of_le le_top)).congr fun x ↦ (UpperHalfSpace.snd_coe x).symm
  have hV_cmd := hht.smul_section ((UpperHalfSpace.contMDiff_constantField eV).of_le (by simp))
  have hN_cmd := hht.smul_section ((UpperHalfSpace.contMDiff_constantField eH).of_le (by simp))
  have hP_md := mdifferentiableAt_starProjection (IsDistributionFrameOn.isContMDiffDistribution
      (D := D) (X := fun _ : Fin 1 ↦ V)
      { contMDiffOn := fun _ ↦ hV_cmd.contMDiffOn
        linearIndependent := fun {x} _ ↦ linearIndependent_unique_iff.mpr fun h0 ↦ by
          have := hV_unit x; rw [h0, inner_zero_left] at this; norm_num at this
        span_eq := fun {x} _ ↦ by rw [hD_span x]; simp }) le_rfl x₀
  let bN : OrthonormalBasis (Fin 1) ℝ (D x₀)ᗮ :=
    OrthonormalBasis.mkOfOrthogonalEqBot (v := fun _ ↦ ⟨N x₀, hN_orth x₀⟩)
      (by rw [orthonormal_iff_ite]; intro i j; fin_cases i; fin_cases j; simpa using hN_unit x₀)
      (by
        rw [Submodule.eq_bot_iff]; rintro ⟨w, hw⟩ hwo
        have hwV : inner ℝ (V x₀) w = 0 := by
          rw [hD_span x₀, Submodule.mem_orthogonal_singleton_iff_inner_right] at hw; exact hw
        have hwN : inner ℝ (N x₀) w = 0 := by
          simpa [real_inner_comm] using hwo ⟨N x₀, hN_orth x₀⟩ (Submodule.subset_span ⟨0, rfl⟩)
        rw [UpperHalfSpace.inner_def, hcast_V, hx0, one_smul, one_pow, div_one] at hwV
        rw [UpperHalfSpace.inner_def, hcast_N, hx0, one_smul, one_pow, div_one] at hwN
        have hwx : tangentSpaceCastModel J x₀ w = 0 := (WithLp.ext_iff 2).2 (Prod.ext
          (by simpa [eH, WithLp.prod_inner_apply] using hwN)
          (by simpa [eV, WithLp.prod_inner_apply] using hwV))
        exact Subtype.ext ((tangentSpaceCastModel J x₀).injective (by simpa using hwx)))
  have hinner : inner ℝ (foliatedTension J D x₀) ((tangentSpaceCastModel J x₀).symm eV) = 1 := by
    rw [foliatedTension_eq_sum_normal_fields hP_md (fun _ : Fin 1 ↦ N)
      (fun _ ↦ hN_cmd.mdifferentiable one_ne_zero x₀) (fun _ ↦ Filter.Eventually.of_forall hN_orth)
      bN (fun _ ↦ by simp [bN]), Fin.sum_univ_one, upperHalfSpace_leviCivita_horiz_unit_at_one,
      ← (show V x₀ = (tangentSpaceCastModel J x₀).symm eV by
        simp [J, V, hx0, UpperHalfSpace.constantField_apply]),
      Submodule.starProjection_eq_self_iff.mpr
        (by rw [hD_span]; exact Submodule.mem_span_singleton_self _), hV_unit]
  exact ⟨fun h0 ↦ by rw [h0, inner_zero_left] at hinner; norm_num at hinner, hinner⟩
end Witnesses
end TauCeti.Manifold
