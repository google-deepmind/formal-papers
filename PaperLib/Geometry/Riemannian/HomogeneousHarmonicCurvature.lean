/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HarmonicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant

import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Homogeneous Riemannian Manifolds with Harmonic Curvature and Parallel Ricci Tensor

This module develops the Riemannian-geometric theory of homogeneous Riemannian manifolds,
Ricci-parallel Riemannian manifolds ($\nabla \mathrm{Ric} = 0$), and the Aberaouze–Boucetta
conjecture asserting that every homogeneous Riemannian manifold with harmonic curvature
($\delta \mathrm{Rm} = 0$) has parallel Ricci tensor.

## Main declarations

- `Manifold.IsHomogeneousRiemannian`, `Manifold.isHomogeneousRiemannian_def`,
  `Manifold.isHomogeneousRiemannian_iff`, `Manifold.isHomogeneousRiemannian_of_mulLeftIsom`,
  `Manifold.isHomogeneousRiemannian_euclideanSpace`, `Manifold.isHomogeneousRiemannian_sphere`,
  `Manifold.isHomogeneousRiemannian_nil`:
  homogeneous Riemannian manifolds via transitive action of `TauCeti.Isom`, left-invariant Lie
  group criterion, and canonical witnesses ($\mathbb{R}^n$, $\mathbb{S}^n$, $\mathrm{Nil}^3$).
- `Manifold.HasParallelRicci`, `Manifold.hasParallelRicci_def`, `Manifold.hasParallelRicci_iff`,
  `Manifold.HasParallelRicci.hasCodazziRicci`, `Manifold.HasParallelRicci.hasHarmonicCurvature`,
  `Manifold.hasParallelRicci_of_hasParallelCurvature`,
  `Manifold.hasParallelRicci_of_isLocalRiemannianIsometry`,
  `Manifold.hasParallelRicci_iff_of_isLocalRiemannianIsometry_of_surjective`,
  `Manifold.hasParallelRicci_snd_of_prod`, `Manifold.hasParallelRicci_fst_of_prod`,
  `Manifold.hasParallelRicci_prod`, `Manifold.hasParallelRicci_prod_iff`,
  `Manifold.hasParallelRicci_euclideanSpace`, `Manifold.hasParallelRicci_sphere`,
  `Manifold.not_hasParallelRicci_nil`:
  Ricci-parallel Riemannian manifolds, hierarchy implications
  ($\nabla R = 0 \implies \nabla \mathrm{Ric} = 0 \implies \delta \mathrm{Rm} = 0$), local
  isometry invariance, Riemannian product splitting, and positive/negative witnesses.
- `Manifold.HomogeneousHarmonicCurvatureConjecture`,
  `Manifold.HomogeneousHarmonicCurvatureConjectureFor`,
  `Manifold.HomogeneousHarmonicCurvatureConjecture.conjectureFor`,
  `Manifold.homogeneousHarmonicCurvatureConjectureFor_of_hasParallelCurvature`,
  `Manifold.homogeneousHarmonicCurvatureConjectureFor_euclideanSpace`,
  `Manifold.homogeneousHarmonicCurvatureConjectureFor_sphere`,
  `Manifold.homogeneousHarmonicCurvatureConjectureFor_nil`:
  the Aberaouze–Boucetta conjecture and unconditional special cases under standard Lean axioms.

## Literature references

- I. Aberaouze and M. Boucetta, *Left invariant Riemannian metrics with harmonic curvature are
  Ricci-parallel in solvable Lie groups and Lie groups of dimension $\le 6$*, Journal of Geometry
  and Physics, Vol. 177 (2022), 104521, Conjecture 1.
- A. Besse, *Einstein Manifolds*, Ergebnisse der Mathematik und ihrer Grenzgebiete (3), Vol. 10,
  Springer-Verlag (1987), Chapter 16 (harmonic curvature and Codazzi Ricci tensors).

## References

* Ilyes Aberaouze, Mohamed Boucetta, *Left-invariant Codazzi tensors and harmonic curvature on
  Lie groups endowed with a left invariant Lorentzian metric*, arXiv:2402.16381 (2024) (source
  licensed under CC BY 4.0).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Module Set Topology
open TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

universe u

namespace Manifold

/-! ### 1. Homogeneous Riemannian Manifolds -/

section Homogeneous

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A Riemannian manifold $(M, g)$ modelled on $I$ is **homogeneous** if its group of smooth
Riemannian self-isometries `TauCeti.Isom I M` acts transitively on $M$. -/
def IsHomogeneousRiemannian : Prop :=
  MulAction.IsPretransitive (TauCeti.Isom I M) M

theorem isHomogeneousRiemannian_def :
    IsHomogeneousRiemannian I M ↔ MulAction.IsPretransitive (TauCeti.Isom I M) M := Iff.rfl

@[simp, grind =]
theorem isHomogeneousRiemannian_iff :
    IsHomogeneousRiemannian I M ↔ MulAction.IsPretransitive (TauCeti.Isom I M) M := Iff.rfl

end General

/-- Every smooth Lie group $G$ equipped with a left-invariant Riemannian metric—meaning that
left-invariant vector fields have constant inner products—is a homogeneous Riemannian manifold via
left translations `TauCeti.mulLeftIsom`. -/
theorem isHomogeneousRiemannian_of_mulLeftIsom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
    [RiemannianBundle (fun x : G ↦ TangentSpace I x)]
    (hL : ∀ (x : G) (a c : TangentSpace I (1 : G)),
      inner ℝ (mulInvariantVectorField a x) (mulInvariantVectorField c x) = inner ℝ a c) :
    IsHomogeneousRiemannian I G :=
  TauCeti.isPretransitive_isom_of_inner_mulInvariantVectorField hL

/-- Flat Euclidean space $\mathbb{R}^n$ is a homogeneous Riemannian manifold. -/
theorem isHomogeneousRiemannian_euclideanSpace (n : ℕ) :
    IsHomogeneousRiemannian (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.RiemannianIsometry.isPretransitive_innerProductSpace

/-- The unit round $n$-sphere $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ is a homogeneous
Riemannian manifold via the transitive orthogonal action `LinearIsometryEquiv.unitSphereIsomHom`. -/
theorem isHomogeneousRiemannian_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    IsHomogeneousRiemannian (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _
  exact TauCeti.isPretransitive_isom_sphere

/-- The $3$-dimensional Heisenberg Lie group `TauCeti.Nil` with its standard left-invariant
Riemannian metric is a homogeneous Riemannian manifold. -/
theorem isHomogeneousRiemannian_nil :
    IsHomogeneousRiemannian 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil :=
  TauCeti.Nil.isPretransitive_isom

end Homogeneous

/-! ### 2. Ricci-Parallel Riemannian Manifolds -/

section ParallelRicci

section Basic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A smooth Riemannian manifold $(M, g)$ is **Ricci-parallel** ($\nabla \mathrm{Ric} = 0$) if the
Levi-Civita covariant derivative of its Ricci tensor vanishes identically at every point and on all
tangent vectors. -/
def HasParallelRicci : Prop :=
  ∀ (x : M) (u v w : TangentSpace I x), (leviCivitaConnection I M).derivRicciTensor x u v w = 0

theorem hasParallelRicci_def :
    HasParallelRicci I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x u v w = 0 := Iff.rfl

@[simp, grind =]
theorem hasParallelRicci_iff :
    HasParallelRicci I M ↔
      ∀ (x : M) (u v w : TangentSpace I x),
        (leviCivitaConnection I M).derivRicciTensor x u v w = 0 := Iff.rfl

variable {I M}

/-- Every Ricci-parallel Riemannian manifold has a Codazzi Ricci tensor. -/
theorem HasParallelRicci.hasCodazziRicci (h : HasParallelRicci I M) :
    TauCeti.Manifold.HasCodazziRicci I M := by
  rw [hasCodazziRicci_iff]
  intro x u v w
  rw [h x u v w, h x u w v]

/-- Every Ricci-parallel Riemannian manifold has harmonic curvature ($\delta \mathrm{Rm} = 0$). -/
theorem HasParallelRicci.hasHarmonicCurvature (h : HasParallelRicci I M) :
    TauCeti.Manifold.HasHarmonicCurvature I M :=
  hasHarmonicCurvature_iff_hasCodazziRicci.mpr h.hasCodazziRicci

/-- Every locally symmetric Riemannian manifold ($\nabla R = 0$) is Ricci-parallel
($\nabla \mathrm{Ric} = 0$). -/
theorem hasParallelRicci_of_hasParallelCurvature
    (h : (leviCivitaConnection I M).HasParallelCurvature) : HasParallelRicci I M := by
  rw [hasParallelCurvature_iff] at h
  intro x u v w
  rw [(leviCivitaConnection I M).derivRicciTensor_eq_trace x u v w, h x]
  convert map_zero (LinearMap.trace ℝ (TangentSpace I x))
  ext
  simp

end Basic

section IsometryAndProduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-- Parallelism of the Ricci tensor pulls back along any local Riemannian isometry $f : M \to N$. -/
theorem hasParallelRicci_of_isLocalRiemannianIsometry {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hN : HasParallelRicci J N) :
    HasParallelRicci I M := by
  intro x u v w
  rw [← hf.derivRicciTensor_mfderiv x u v w]
  exact hN (f x) (mfderiv I J f x u) (mfderiv I J f x v) (mfderiv I J f x w)

/-- Along a surjective local Riemannian isometry $f : M \to N$, $(N, g_N)$ is Ricci-parallel if and
only if $(M, g_M)$ is Ricci-parallel. -/
theorem hasParallelRicci_iff_of_isLocalRiemannianIsometry_of_surjective {f : M → N}
    (hf : TauCeti.IsLocalRiemannianIsometry I J f) (hs : Surjective f) :
    HasParallelRicci J N ↔ HasParallelRicci I M := by
  refine ⟨hasParallelRicci_of_isLocalRiemannianIsometry hf, fun hM y u' v' w' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨u, rfl⟩ := hf.mfderiv_surjective x u'
  obtain ⟨v, rfl⟩ := hf.mfderiv_surjective x v'
  obtain ⟨w, rfl⟩ := hf.mfderiv_surjective x w'
  rw [hf.derivRicciTensor_mfderiv]
  exact hM x u v w

/-- If a Riemannian product $M \times N$ is Ricci-parallel and $M$ is nonempty, then $N$ is
Ricci-parallel. -/
theorem hasParallelRicci_snd_of_prod [Nonempty M]
    (hprod : HasParallelRicci (I.prod J) (M × N)) : HasParallelRicci J N := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  intro y u₂ v₂ w₂
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x₀, y)
  simpa only [derivRicciTensor_leviCivitaConnection_prod, e,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, zero_add] using
    hprod (x₀, y) (e.symm (0, u₂)) (e.symm (0, v₂)) (e.symm (0, w₂))

/-- If a Riemannian product $M \times N$ is Ricci-parallel and $N$ is nonempty, then $M$ is
Ricci-parallel. -/
theorem hasParallelRicci_fst_of_prod [Nonempty N]
    (hprod : HasParallelRicci (I.prod J) (M × N)) : HasParallelRicci I M := by
  obtain ⟨y₀⟩ := ‹Nonempty N›
  intro x u₁ v₁ w₁
  let e := tangentSpaceProdEquiv (I := I) (J := J) (x, y₀)
  simpa only [derivRicciTensor_leviCivitaConnection_prod, e,
    ContinuousLinearEquiv.apply_symm_apply, map_zero, add_zero] using
    hprod (x, y₀) (e.symm (u₁, 0)) (e.symm (v₁, 0)) (e.symm (w₁, 0))

/-- If both $(M, g_M)$ and $(N, g_N)$ are Ricci-parallel, then their Riemannian product
$M \times N$ is Ricci-parallel. -/
theorem hasParallelRicci_prod (hM : HasParallelRicci I M) (hN : HasParallelRicci J N) :
    HasParallelRicci (I.prod J) (M × N) := by
  intro p u v w
  rw [derivRicciTensor_leviCivitaConnection_prod, hM p.1, hN p.2, add_zero]

/-- For nonempty factors $M$ and $N$, the Riemannian product $M \times N$ is Ricci-parallel if and
only if both $M$ and $N$ are Ricci-parallel. -/
theorem hasParallelRicci_prod_iff [Nonempty M] [Nonempty N] :
    HasParallelRicci (I.prod J) (M × N) ↔ HasParallelRicci I M ∧ HasParallelRicci J N :=
  ⟨fun h ↦ ⟨hasParallelRicci_fst_of_prod h, hasParallelRicci_snd_of_prod h⟩,
   fun ⟨hM, hN⟩ ↦ hasParallelRicci_prod hM hN⟩

end IsometryAndProduct

section Witnesses

/-- Flat Euclidean space $\mathbb{R}^n$ has parallel Ricci tensor. -/
theorem hasParallelRicci_euclideanSpace (n : ℕ) :
    HasParallelRicci (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  hasParallelRicci_of_hasParallelCurvature <|
    hasParallelCurvature_of_curvatureTensor_eq_zero _ fun x ↦
      curvatureTensor_leviCivitaConnection_model_space x

/-- The unit round $n$-sphere $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$ has parallel Ricci
tensor. -/
theorem hasParallelRicci_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HasParallelRicci (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _
  exact hasParallelRicci_of_hasParallelCurvature <|
    (TauCeti.hasConstantSectionalCurvature_sphere
      (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)).hasParallelCurvature
      (torsion_leviCivitaConnection_eq_zero (𝓡 n))

/-- The $3$-dimensional Heisenberg group `TauCeti.Nil` with its standard left-invariant Riemannian
metric is not Ricci-parallel. -/
theorem not_hasParallelRicci_nil :
    ¬ HasParallelRicci 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun h ↦ not_hasHarmonicCurvature_nil h.hasHarmonicCurvature

end Witnesses

end ParallelRicci

/-! ### 3. The Aberaouze–Boucetta Conjecture and Unconditional Special Cases -/

section Conjecture

/-- **Aberaouze–Boucetta Conjecture** (Aberaouze and Boucetta, *Journal of Geometry and Physics*,
Vol. 177, 2022, 104521, Conjecture 1): every smooth homogeneous Riemannian manifold $(M, g)$
modelled on $\mathbb{R}^n$ with harmonic curvature ($\delta \mathrm{Rm} = 0$) is Ricci-parallel
($\nabla \mathrm{Ric} = 0$). -/
def HomogeneousHarmonicCurvatureConjecture : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)],
    IsHomogeneousRiemannian (𝓡 n) M →
    TauCeti.Manifold.HasHarmonicCurvature (𝓡 n) M →
    HasParallelRicci (𝓡 n) M

theorem homogeneousHarmonicCurvatureConjecture_def :
    HomogeneousHarmonicCurvatureConjecture.{u} ↔
      ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [T2Space M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)],
        IsHomogeneousRiemannian (𝓡 n) M →
        TauCeti.Manifold.HasHarmonicCurvature (𝓡 n) M →
        HasParallelRicci (𝓡 n) M := Iff.rfl

@[simp, grind =]
theorem homogeneousHarmonicCurvatureConjecture_iff :
    HomogeneousHarmonicCurvatureConjecture.{u} ↔
      ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [T2Space M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun x : M ↦ TangentSpace (𝓡 n) x)],
        IsHomogeneousRiemannian (𝓡 n) M →
        TauCeti.Manifold.HasHarmonicCurvature (𝓡 n) M →
        HasParallelRicci (𝓡 n) M := Iff.rfl

section ConjectureFor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Pointwise manifold instance of the Aberaouze–Boucetta implication on a specific smooth
Riemannian manifold $(M, g)$ modelled on $I$: if $(M, g)$ is homogeneous and has harmonic
curvature, then $(M, g)$ is Ricci-parallel. -/
def HomogeneousHarmonicCurvatureConjectureFor : Prop :=
  IsHomogeneousRiemannian I M →
    TauCeti.Manifold.HasHarmonicCurvature I M →
    HasParallelRicci I M

theorem homogeneousHarmonicCurvatureConjectureFor_def :
    HomogeneousHarmonicCurvatureConjectureFor I M ↔
      (IsHomogeneousRiemannian I M →
        TauCeti.Manifold.HasHarmonicCurvature I M →
        HasParallelRicci I M) := Iff.rfl

@[simp, grind =]
theorem homogeneousHarmonicCurvatureConjectureFor_iff :
    HomogeneousHarmonicCurvatureConjectureFor I M ↔
      (IsHomogeneousRiemannian I M →
        TauCeti.Manifold.HasHarmonicCurvature I M →
        HasParallelRicci I M) := Iff.rfl

/-- Unconditional special case (locally symmetric spaces): every Riemannian manifold with parallel
curvature ($\nabla R = 0$) satisfies `HomogeneousHarmonicCurvatureConjectureFor`. -/
theorem homogeneousHarmonicCurvatureConjectureFor_of_hasParallelCurvature
    (h : (leviCivitaConnection I M).HasParallelCurvature) :
    HomogeneousHarmonicCurvatureConjectureFor I M :=
  fun _ _ ↦ hasParallelRicci_of_hasParallelCurvature h

end ConjectureFor

/-- Specialization of `HomogeneousHarmonicCurvatureConjecture.{u}` to an individual smooth
Riemannian $n$-manifold $M : \mathrm{Type}\ u$. -/
theorem HomogeneousHarmonicCurvatureConjecture.conjectureFor
    (hconj : HomogeneousHarmonicCurvatureConjecture.{u}) (n : ℕ) (M : Type u)
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [T2Space M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    HomogeneousHarmonicCurvatureConjectureFor (𝓡 n) M :=
  hconj n M

/-- Unconditional special case: flat Euclidean space $\mathbb{R}^n$ satisfies the
Aberaouze–Boucetta implication. -/
theorem homogeneousHarmonicCurvatureConjectureFor_euclideanSpace (n : ℕ) :
    HomogeneousHarmonicCurvatureConjectureFor (𝓡 n) (EuclideanSpace ℝ (Fin n)) :=
  fun _ _ ↦ hasParallelRicci_euclideanSpace n

/-- Unconditional special case: the unit round $n$-sphere $\mathbb{S}^n \subseteq \mathbb{R}^{n+1}$
satisfies the Aberaouze–Boucetta implication. -/
theorem homogeneousHarmonicCurvatureConjectureFor_sphere (n : ℕ) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    HomogeneousHarmonicCurvatureConjectureFor (𝓡 n)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  intro _ _ _
  exact hasParallelRicci_sphere n

/-- Unconditional special case and sharpness witness: Thurston's $3$-dimensional Heisenberg group
`TauCeti.Nil` is homogeneous (`isHomogeneousRiemannian_nil`) and not Ricci-parallel
(`not_hasParallelRicci_nil`), yet satisfies `HomogeneousHarmonicCurvatureConjectureFor` because its
curvature is not harmonic (`not_hasHarmonicCurvature_nil`). -/
theorem homogeneousHarmonicCurvatureConjectureFor_nil :
    HomogeneousHarmonicCurvatureConjectureFor 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil := by
  let _ : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ TauCeti.Nil := IsManifold.of_le (n := ω) (by simp)
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun p : TauCeti.Nil ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  exact fun _ hharm ↦ (not_hasHarmonicCurvature_nil hharm).elim

end Conjecture

end Manifold
