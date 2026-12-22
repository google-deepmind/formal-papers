/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.AlgebraicTopology.Sphere.HopfHomotopy
public import TauCeti.Analysis.CayleyDickson.Quaternion

import PaperLib.AlgebraicTopology.Homotopy.SimpleSpace.FreeHomotopy
import PaperLib.AlgebraicTopology.Sphere.HopfClassification

/-!
# Euclidean Division-Algebra Hopf Fibrations and Complex Self-Equivalence Commutation

This module constructs uniform Euclidean sphere models of the complex ($S^1 \hookrightarrow S^3 \to
S^2$), quaternionic ($S^3 \hookrightarrow S^7 \to S^4$), and octonionic ($S^7 \hookrightarrow S^{15}
\to S^8$) Hopf fibrations together with their equatorial fiber inclusions and stereographic
sections, proves the complete degree-commutation theorem for homotopy self-equivalences on the
complex Hopf fibration, and establishes general degree-zero and degree-one sphere-homotopy
commutation lemmas. All results in this module are proved unconditionally under standard Lean
axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber`: equatorial fiber inclusion
  $S^1 \hookrightarrow S^3$ over $(1, 0, 0) \in S^2$ of `TauCeti.euclideanHopfMap`.
- `PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber`, and
  `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap`: Euclidean model
  $S^3 \hookrightarrow S^7 \to S^4$ of the quaternionic Hopf fibration.
- `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap`,
  `PaperLib.AlgebraicTopology.Sphere.octonionicHopfSection`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber`, and
  `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap`: explicit octonionic Hopf
  fibration $S(\mathbb{O}^2) \to S^8$, stereographic section, and Euclidean model
  $S^7 \hookrightarrow S^{15} \to S^8$.
- `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj` and
  `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect`: complex-conjugation involution on
  $S^3$ and equatorial reflection on $S^2$.

## Main results

All results below live in `namespace PaperLib.AlgebraicTopology.Sphere`:

- `PaperLib.AlgebraicTopology.Sphere.isEmbedding_euclideanComplexHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.range_euclideanComplexHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanHopfMap_comp_euclideanComplexHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanComplexHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.surjective_classicalHopfMap`, and
  `PaperLib.AlgebraicTopology.Sphere.surjective_euclideanHopfMap`: fiber characterization,
  null-homotopy, and surjectivity for `TauCeti.classicalHopfMap` and `TauCeti.euclideanHopfMap`.
- `PaperLib.AlgebraicTopology.Sphere.isEmbedding_euclideanQuaternionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.range_euclideanQuaternionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanQuaternionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.surjective_quaternionicHopfMap`,
  `PaperLib.AlgebraicTopology.Sphere.surjective_euclideanQuaternionicHopfMap`, and
  the constant-composition identity
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap_comp_euclideanQuaternionicHopfFiber`
  for `TauCeti.quaternionicHopfMap` and the Euclidean quaternionic Hopf fibration.
- `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap_octonionicHopfSection`,
  `PaperLib.AlgebraicTopology.Sphere.surjective_octonionicHopfMap`,
  `PaperLib.AlgebraicTopology.Sphere.isEmbedding_euclideanOctonionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.range_euclideanOctonionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap_comp_euclideanOctonionicHopfFiber`,
  `PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanOctonionicHopfFiber`, and
  `PaperLib.AlgebraicTopology.Sphere.surjective_euclideanOctonionicHopfMap`: right-inverse section,
  fiber characterization, null-homotopy, and surjectivity for the octonionic Hopf fibration.
- `PaperLib.AlgebraicTopology.Sphere.sphereDegree_euclideanComplexHopfConj`,
  `PaperLib.AlgebraicTopology.Sphere.sphereDegree_euclideanSphere2Reflect`,
  `PaperLib.AlgebraicTopology.Sphere.euclideanHopfMap_comp_euclideanComplexHopfConj`, and
  `PaperLib.AlgebraicTopology.Sphere.euclideanHopfMap_homotopic_comp_iff_of_isUnit_sphereDegree`:
  complex-conjugation commutation $\eta_{\mathbb{C}} \circ \tau_{\mathbb{C}} = R_3 \circ
  \eta_{\mathbb{C}}$ and the characterization $\eta_{\mathbb{C}} \circ f_1 \simeq f_2 \circ
  \eta_{\mathbb{C}} \iff \mathrm{deg}(f_1) = 1$ for self-maps of unit degree.
- `PaperLib.AlgebraicTopology.Sphere.homotopic_comp_of_sphereDegree_eq_zero` and
  `PaperLib.AlgebraicTopology.Sphere.homotopic_comp_of_sphereDegree_eq_one`: general homotopy
  commutation $g \circ f_1 \simeq f_2 \circ g$ across any continuous map $g \colon S(E) \to
  S(F)$ between spheres of dimension $\ge 1$ when $\mathrm{deg}(f_1) = \mathrm{deg}(f_2) = 0$
  or $\mathrm{deg}(f_1) = \mathrm{deg}(f_2) = 1$.

## References

- H. Hopf (1935), "Über die Abbildungen von Sphären auf Sphäre niedrigerer Dimension",
  *Fundamenta Mathematicae* **25**, 427–440, `doi:10.4064/fm-25-1-427-440`.
- N. Steenrod (1951), *The Topology of Fibre Bundles*, Princeton Mathematical Series **14**,
  Princeton University Press.
- A. Hatcher (2002), *Algebraic Topology*, Cambridge University Press, `ISBN 0-521-79540-0`.
- J.-R. Kim and N. Oda (2013), "The set of cyclic-element preserving maps", *Topology and its
  Applications* **160**, no. 6, 794–805, `doi:10.1016/j.topol.2013.02.002`.
* Toshihiro Yamaguchi, Shoji Yokura, *The group of homotopy self-equivalences is a Lax functor*,
  arXiv:2605.30835 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Metric Module Set Topology
open scoped Quaternion Topology.Homotopy ContinuousMap RealInnerProductSpace

namespace PaperLib.AlgebraicTopology.Sphere

/-! ### 1. Shared linear-isometric block helpers and sphere homotopy utilities -/

section BlockHelpers

private def firstBlockLinearIsometry (k m : ℕ) :
    EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + m)) where
  toFun x := WithLp.toLp 2 fun j : Fin (k + m) ↦ if h : (j : ℕ) < k then x.ofLp ⟨j, h⟩ else 0
  map_add' x y := by
    ext j
    change (if h : (j : ℕ) < k then (x + y).ofLp ⟨j, h⟩ else 0) =
      (if h : (j : ℕ) < k then x.ofLp ⟨j, h⟩ else 0) +
        (if h : (j : ℕ) < k then y.ofLp ⟨j, h⟩ else 0)
    split_ifs <;> simp
  map_smul' r x := by
    ext j
    change (if h : (j : ℕ) < k then (r • x).ofLp ⟨j, h⟩ else 0) =
      r * (if h : (j : ℕ) < k then x.ofLp ⟨j, h⟩ else 0)
    split_ifs <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add, PiLp.norm_sq_eq_of_L2]
    change (∑ i : Fin k,
        ‖(if h : ((Fin.castAdd m i : Fin (k + m)) : ℕ) < k then
          x.ofLp ⟨(Fin.castAdd m i : ℕ), h⟩ else 0)‖ ^ 2) +
      (∑ j : Fin m,
        ‖(if h : ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k then
          x.ofLp ⟨(Fin.natAdd k j : ℕ), h⟩ else 0)‖ ^ 2) =
      ∑ i : Fin k, ‖x.ofLp i‖ ^ 2
    have h1' : (∑ i : Fin k,
        ‖(if h : ((Fin.castAdd m i : Fin (k + m)) : ℕ) < k then
          x.ofLp ⟨(Fin.castAdd m i : ℕ), h⟩ else 0)‖ ^ 2) =
        ∑ i : Fin k, ‖x.ofLp i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have h2' : (∑ j : Fin m,
        ‖(if h : ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k then
          x.ofLp ⟨(Fin.natAdd k j : ℕ), h⟩ else 0)‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp
    rw [h1', h2', add_zero]

private lemma firstBlockLinearIsometry_apply_castAdd {k m : ℕ}
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    firstBlockLinearIsometry k m x (Fin.castAdd m i) = x i := by
  change (if h : ((Fin.castAdd m i : Fin (k + m)) : ℕ) < k then
    x.ofLp ⟨(Fin.castAdd m i : ℕ), h⟩ else 0) = x.ofLp i
  simp [i.isLt]

private lemma firstBlockLinearIsometry_apply_natAdd {k m : ℕ}
    (x : EuclideanSpace ℝ (Fin k)) (j : Fin m) :
    firstBlockLinearIsometry k m x (Fin.natAdd k j) = 0 := by
  change (if h : ((Fin.natAdd k j : Fin (k + m)) : ℕ) < k then
    x.ofLp ⟨(Fin.natAdd k j : ℕ), h⟩ else 0) = 0
  simp

private def firstBlockSphereMap (k m : ℕ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin k)) 1, sphere (0 : EuclideanSpace ℝ (Fin (k + m))) 1) :=
  ⟨(firstBlockLinearIsometry k m).unitSphereMap,
    (firstBlockLinearIsometry k m).continuous_unitSphereMap⟩

private lemma coe_firstBlockSphereMap_apply (k m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin k)) 1) :
    (firstBlockSphereMap k m x : EuclideanSpace ℝ (Fin (k + m))) =
      firstBlockLinearIsometry k m x.val :=
  (firstBlockLinearIsometry k m).coe_unitSphereMap_apply x

private lemma nullhomotopic_firstBlockSphereMap (k m : ℕ) :
    (firstBlockSphereMap k (m + 1)).Nullhomotopic := by
  let idx : Fin (k + (m + 1)) := Fin.natAdd k (0 : Fin (m + 1))
  let p : sphere (0 : EuclideanSpace ℝ (Fin (k + (m + 1)))) 1 :=
    ⟨EuclideanSpace.single idx 1, by simp⟩
  refine ⟨p, ContinuousMap.homotopic_of_forall_ne_neg fun x h ↦ ?_⟩
  have hc := congrArg (fun u : EuclideanSpace ℝ (Fin (k + (m + 1))) ↦ u idx) h
  change (firstBlockSphereMap k (m + 1) x :
      EuclideanSpace ℝ (Fin (k + (m + 1)))) idx = -(p : EuclideanSpace ℝ _) idx at hc
  rw [coe_firstBlockSphereMap_apply, firstBlockLinearIsometry_apply_natAdd] at hc
  simp [p] at hc

private def doubleJoinCoords {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (v : PiLp 2 (fun _ : Fin 2 ↦ A)) (j : Fin (k + k)) : ℝ :=
  if h : (j : ℕ) < k then (e (v.ofLp 0)).ofLp ⟨j, h⟩
  else (e (v.ofLp 1)).ofLp ⟨(j : ℕ) - k, by omega⟩

private lemma doubleJoinCoords_castAdd {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (v : PiLp 2 (fun _ : Fin 2 ↦ A)) (i : Fin k) :
    doubleJoinCoords e v (Fin.castAdd k i) = (e (v.ofLp 0)).ofLp i := by
  simp [doubleJoinCoords, i.isLt]

private lemma doubleJoinCoords_natAdd {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k))
    (v : PiLp 2 (fun _ : Fin 2 ↦ A)) (i : Fin k) :
    doubleJoinCoords e v (Fin.natAdd k i) = (e (v.ofLp 1)).ofLp i := by
  have hlt : ¬ ((Fin.natAdd k i : Fin (k + k)) : ℕ) < k := by simp
  simp only [doubleJoinCoords, hlt, ↓reduceDIte]
  exact congrArg (e (v.ofLp 1)).ofLp (Fin.ext (by simp))

private def euclideanDoubleEquivPiLp2 {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} (e : A ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + k)) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ A) where
  toFun x := !₂[e.symm (WithLp.toLp 2 fun i ↦ x.ofLp (Fin.castAdd k i)),
    e.symm (WithLp.toLp 2 fun i ↦ x.ofLp (Fin.natAdd k i))]
  invFun v := WithLp.toLp 2 (doubleJoinCoords e v)
  map_add' x y := by
    ext j; fin_cases j <;>
      [change e.symm _ = e.symm _ + e.symm _; change e.symm _ = e.symm _ + e.symm _] <;>
      (rw [← map_add]; rfl)
  map_smul' r x := by
    ext j; fin_cases j <;>
      [change e.symm _ = r • e.symm _; change e.symm _ = r • e.symm _] <;>
      (rw [← map_smul]; rfl)
  left_inv x := by
    ext j
    refine @Fin.addCases k k (fun j ↦ (WithLp.toLp 2 (doubleJoinCoords e _)).ofLp j = x.ofLp j)
      (fun i ↦ ?_) (fun i ↦ ?_) j
    · change doubleJoinCoords e _ (Fin.castAdd k i) = x.ofLp (Fin.castAdd k i)
      rw [doubleJoinCoords_castAdd]; simp
    · change doubleJoinCoords e _ (Fin.natAdd k i) = x.ofLp (Fin.natAdd k i)
      rw [doubleJoinCoords_natAdd]; simp
  right_inv v := by
    ext j; fin_cases j
    · change e.symm (WithLp.toLp 2 fun i ↦ doubleJoinCoords e v (Fin.castAdd k i)) = v.ofLp 0
      simp [doubleJoinCoords_castAdd]
    · change e.symm (WithLp.toLp 2 fun i ↦ doubleJoinCoords e v (Fin.natAdd k i)) = v.ofLp 1
      rw [show (fun i ↦ doubleJoinCoords e v (Fin.natAdd k i)) = (e (v.ofLp 1)).ofLp from
        funext (doubleJoinCoords_natAdd e v)]
      simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_add]
    have h0 : ‖e.symm (WithLp.toLp 2 fun i ↦ x.ofLp (Fin.castAdd k i))‖ ^ 2 =
        ∑ i : Fin k, ‖x.ofLp (Fin.castAdd k i)‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
    have h1 : ‖e.symm (WithLp.toLp 2 fun i ↦ x.ofLp (Fin.natAdd k i))‖ ^ 2 =
        ∑ i : Fin k, ‖x.ofLp (Fin.natAdd k i)‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
    exact congrArg₂ (· + ·) h0 h1

end BlockHelpers

/-! ### 2. Complex Hopf fibration ($S^1 \hookrightarrow S^3 \to S^2$) -/

section ComplexHopf

/-- Equatorial fiber inclusion $S^1 \hookrightarrow S^3$ sending $(x_0, x_1)$ to
$(x_0, x_1, 0, 0)$ over the basepoint $(1, 0, 0) \in S^2$ of `TauCeti.euclideanHopfMap`. -/
def euclideanComplexHopfFiber :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  firstBlockSphereMap 2 2

/-- Zeroth coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber x`. -/
@[simp, grind =]
theorem euclideanComplexHopfFiber_apply_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (euclideanComplexHopfFiber x : EuclideanSpace ℝ (Fin 4)) 0 = x.val 0 := by
  change (firstBlockSphereMap 2 2 x : EuclideanSpace ℝ (Fin (2 + 2))) 0 = x.val 0
  rw [coe_firstBlockSphereMap_apply]; rfl

/-- First coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber x`. -/
@[simp, grind =]
theorem euclideanComplexHopfFiber_apply_one (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (euclideanComplexHopfFiber x : EuclideanSpace ℝ (Fin 4)) 1 = x.val 1 := by
  change (firstBlockSphereMap 2 2 x : EuclideanSpace ℝ (Fin (2 + 2))) 1 = x.val 1
  rw [coe_firstBlockSphereMap_apply]; rfl

/-- Second coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber x`. -/
@[simp, grind =]
theorem euclideanComplexHopfFiber_apply_two (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (euclideanComplexHopfFiber x : EuclideanSpace ℝ (Fin 4)) 2 = 0 := by
  change (firstBlockSphereMap 2 2 x : EuclideanSpace ℝ (Fin (2 + 2))) 2 = 0
  rw [coe_firstBlockSphereMap_apply]; rfl

/-- Third coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber x`. -/
@[simp, grind =]
theorem euclideanComplexHopfFiber_apply_three (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (euclideanComplexHopfFiber x : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  change (firstBlockSphereMap 2 2 x : EuclideanSpace ℝ (Fin (2 + 2))) 3 = 0
  rw [coe_firstBlockSphereMap_apply]; rfl

/-- Coordinate vector formula for `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber`. -/
theorem euclideanComplexHopfFiber_def (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (euclideanComplexHopfFiber x : EuclideanSpace ℝ (Fin 4)) = !₂[x.val 0, x.val 1, 0, 0] := by
  ext i; fin_cases i <;> simp

/-- The complex Hopf fiber inclusion $S^1 \hookrightarrow S^3$ is a topological embedding. -/
theorem isEmbedding_euclideanComplexHopfFiber :
    Topology.IsEmbedding euclideanComplexHopfFiber :=
  (firstBlockLinearIsometry 2 2).isEmbedding_unitSphereMap

/-- Composing `TauCeti.euclideanHopfMap` with
`PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber` yields the constant map at
$(1, 0, 0) \in S^2$. -/
@[simp, grind =]
theorem euclideanHopfMap_comp_euclideanComplexHopfFiber :
    TauCeti.euclideanHopfMap.comp euclideanComplexHopfFiber =
      ContinuousMap.const _ ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  ext x : 1
  apply Subtype.ext
  have hx : (x.val 0) ^ 2 + (x.val 1) ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) x.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 x.property, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hz0 : (TauCeti.euclideanFin4EquivComplexFin2 (euclideanComplexHopfFiber x).val) 0 =
      (x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I := by simp
  have hz1 : (TauCeti.euclideanFin4EquivComplexFin2 (euclideanComplexHopfFiber x).val) 1 = 0 := by
    simp
  have hnorm0 : ‖(x.val 0 : ℂ) + (x.val 1 : ℂ) * Complex.I‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simpa [sq] using hx
  ext i; fin_cases i <;>
    simp [TauCeti.euclideanHopfMap_apply,
      LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, hz0, hz1, hnorm0]

/-- The image of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber` in $S^3$ is the
exact fiber of `TauCeti.euclideanHopfMap` over $(1, 0, 0) \in S^2$. -/
theorem range_euclideanComplexHopfFiber :
    Set.range euclideanComplexHopfFiber =
      TauCeti.euclideanHopfMap ⁻¹' {⟨EuclideanSpace.single 0 1, by simp⟩} := by
  ext y
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ContinuousMap.congr_fun euclideanHopfMap_comp_euclideanComplexHopfFiber x
  · set v := TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv y
    have hv_norm : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℂ) v.val).symm
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
    have hy0 : ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 = 1 := by
      have hc := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 3)) 0) hy
      simpa [TauCeti.euclideanHopfMap_apply, v] using hc
    have hv1_zero : v.val 1 = 0 :=
      norm_eq_zero.1 (by nlinarith [norm_nonneg (v.val 1)])
    have hy2 : y.val 2 = 0 := by
      have : (v.val 1).re = 0 := by rw [hv1_zero]; rfl
      simpa [v, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply] using this
    have hy3 : y.val 3 = 0 := by
      have : (v.val 1).im = 0 := by rw [hv1_zero]; rfl
      simpa [v, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply] using this
    let xVec : EuclideanSpace ℝ (Fin 2) := !₂[y.val 0, y.val 1]
    have hx_mem : xVec ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have hy_sq : (y.val 0) ^ 2 + (y.val 1) ^ 2 + (y.val 2) ^ 2 + (y.val 3) ^ 2 = 1 := by
        have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 ↦ ℝ) y.val).symm
        rw [Fin.sum_univ_four, mem_sphere_zero_iff_norm.1 y.property, one_pow] at h
        simpa [Real.norm_eq_abs, sq_abs, add_assoc] using h
      have hx_sq : ‖xVec‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change ‖y.val 0‖ ^ 2 + ‖y.val 1‖ ^ 2 = 1
        simp only [Real.norm_eq_abs, sq_abs]
        linarith [hy_sq, sq_eq_zero_iff.2 hy2, sq_eq_zero_iff.2 hy3]
      nlinarith [norm_nonneg xVec]
    refine ⟨⟨xVec, hx_mem⟩, Subtype.ext ?_⟩
    rw [euclideanComplexHopfFiber_def]
    ext i; fin_cases i <;> simp [xVec, hy2, hy3]

/-- The complex Hopf fiber inclusion $S^1 \hookrightarrow S^3$ is null-homotopic in $S^3$. -/
theorem nullhomotopic_euclideanComplexHopfFiber :
    euclideanComplexHopfFiber.Nullhomotopic :=
  nullhomotopic_firstBlockSphereMap 2 1

/-- The classical Hopf map $S(\mathbb{C}^2) \to S^2$ is surjective. -/
theorem surjective_classicalHopfMap : Function.Surjective TauCeti.classicalHopfMap :=
  fun x ↦ ⟨TauCeti.complexHopfSection x, TauCeti.classicalHopfMap_complexHopfSection x⟩

/-- The Euclidean complex Hopf map $S^3 \to S^2$ is surjective. -/
theorem surjective_euclideanHopfMap : Function.Surjective TauCeti.euclideanHopfMap :=
  fun x ↦ ⟨TauCeti.euclideanHopfSection x, TauCeti.euclideanHopfMap_euclideanHopfSection x⟩

end ComplexHopf

/-! ### 3. Quaternionic Hopf fibration ($S^3 \hookrightarrow S^7 \to S^4$) -/

section QuaternionicHopf

/-- Explicit $\mathbb{R}$-linear isometric equivalence identifying $\mathbb{R}^8$ with
$\mathbb{H}^2$ via its two four-coordinate quaternion blocks. -/
def euclideanFin8EquivQuatFin2 :
    EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ ℍ[ℝ]) :=
  euclideanDoubleEquivPiLp2 Quaternion.linearIsometryEquivTuple

/-- Coordinate formula for `PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2`. -/
theorem euclideanFin8EquivQuatFin2_def (x : EuclideanSpace ℝ (Fin 8)) :
    euclideanFin8EquivQuatFin2 x =
      !₂[Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i ↦ x (Fin.castAdd 4 i)),
        Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun i ↦ x (Fin.natAdd 4 i))] := by
  rfl

/-- Zeroth quaternion coordinate of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2 x`. -/
@[simp, grind =]
theorem euclideanFin8EquivQuatFin2_apply_zero (x : EuclideanSpace ℝ (Fin 8)) :
    euclideanFin8EquivQuatFin2 x 0 = ⟨x 0, x 1, x 2, x 3⟩ := by rfl

/-- First quaternion coordinate of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2 x`. -/
@[simp, grind =]
theorem euclideanFin8EquivQuatFin2_apply_one (x : EuclideanSpace ℝ (Fin 8)) :
    euclideanFin8EquivQuatFin2 x 1 = ⟨x 4, x 5, x 6, x 7⟩ := by rfl

/-- First four real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.symm v`. -/
@[simp, grind =]
theorem euclideanFin8EquivQuatFin2_symm_apply_castAdd
    (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ[ℝ])) (i : Fin 4) :
    euclideanFin8EquivQuatFin2.symm v (Fin.castAdd 4 i) =
      Quaternion.linearIsometryEquivTuple (v 0) i :=
  doubleJoinCoords_castAdd Quaternion.linearIsometryEquivTuple v i

/-- Last four real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2.symm v`. -/
@[simp, grind =]
theorem euclideanFin8EquivQuatFin2_symm_apply_natAdd
    (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ[ℝ])) (i : Fin 4) :
    euclideanFin8EquivQuatFin2.symm v (Fin.natAdd 4 i) =
      Quaternion.linearIsometryEquivTuple (v 1) i :=
  doubleJoinCoords_natAdd Quaternion.linearIsometryEquivTuple v i

/-- Equatorial fiber inclusion $S^3 \hookrightarrow S^7$ sending $(x_0, x_1, x_2, x_3)$ to
$(x_0, x_1, x_2, x_3, 0, 0, 0, 0)$. -/
def euclideanQuaternionicHopfFiber :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :=
  firstBlockSphereMap 4 4

/-- Coordinate formula for `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber`. -/
theorem euclideanQuaternionicHopfFiber_def (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanQuaternionicHopfFiber x : EuclideanSpace ℝ (Fin 8)) =
      WithLp.toLp 2 (fun j : Fin 8 ↦ if h : (j : ℕ) < 4 then x.val ⟨j, h⟩ else 0) := by
  exact coe_firstBlockSphereMap_apply 4 4 x

/-- First four real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber x`. -/
@[simp, grind =]
theorem euclideanQuaternionicHopfFiber_apply_castAdd
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4) :
    (euclideanQuaternionicHopfFiber x : EuclideanSpace ℝ (Fin 8)) (Fin.castAdd 4 i) = x.val i := by
  change (firstBlockSphereMap 4 4 x : EuclideanSpace ℝ (Fin (4 + 4))) (Fin.castAdd 4 i) = x.val i
  rw [coe_firstBlockSphereMap_apply, firstBlockLinearIsometry_apply_castAdd]

/-- Last four real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber x`. -/
@[simp, grind =]
theorem euclideanQuaternionicHopfFiber_apply_natAdd
    (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 4) :
    (euclideanQuaternionicHopfFiber x : EuclideanSpace ℝ (Fin 8)) (Fin.natAdd 4 i) = 0 := by
  change (firstBlockSphereMap 4 4 x : EuclideanSpace ℝ (Fin (4 + 4))) (Fin.natAdd 4 i) = 0
  rw [coe_firstBlockSphereMap_apply, firstBlockLinearIsometry_apply_natAdd]

/-- The explicit Euclidean quaternionic Hopf map $S^7 \subseteq \mathbb{R}^8 \to S^4 \subseteq
\mathbb{R}^5$, obtained by composing `TauCeti.quaternionicHopfMap` with
`PaperLib.AlgebraicTopology.Sphere.euclideanFin8EquivQuatFin2` on the unit spheres. -/
def euclideanQuaternionicHopfMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1, sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  TauCeti.quaternionicHopfMap.comp
    ⟨euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph,
      euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

/-- Definitional composition formula for
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap`. -/
theorem euclideanQuaternionicHopfMap_def :
    euclideanQuaternionicHopfMap =
      TauCeti.quaternionicHopfMap.comp
        ⟨euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph,
          euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩ := by rfl

/-- Pointwise evaluation of
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap` on $S^7$. -/
@[simp, grind =]
theorem euclideanQuaternionicHopfMap_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :
    euclideanQuaternionicHopfMap x =
      TauCeti.quaternionicHopfMap (euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv x) := by
  rfl

/-- The quaternionic Hopf fiber inclusion $S^3 \hookrightarrow S^7$ is a topological embedding. -/
theorem isEmbedding_euclideanQuaternionicHopfFiber :
    Topology.IsEmbedding euclideanQuaternionicHopfFiber :=
  (firstBlockLinearIsometry 4 4).isEmbedding_unitSphereMap

/-- Composing `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap` with
`PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber` yields the constant map at
$(1, 0, 0, 0, 0) \in S^4$. -/
@[simp, grind =]
theorem euclideanQuaternionicHopfMap_comp_euclideanQuaternionicHopfFiber :
    euclideanQuaternionicHopfMap.comp euclideanQuaternionicHopfFiber =
      ContinuousMap.const _ ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  ext x : 1
  apply Subtype.ext
  set v := euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv (euclideanQuaternionicHopfFiber x)
  have hv_coe : (v : PiLp 2 (fun _ : Fin 2 ↦ ℍ[ℝ])) =
      euclideanFin8EquivQuatFin2 (euclideanQuaternionicHopfFiber x).val :=
    euclideanFin8EquivQuatFin2.coe_unitSphereIsometryEquiv_apply _
  have hv1 : v.val 1 = 0 := by
    rw [hv_coe, euclideanFin8EquivQuatFin2_def]
    change Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 fun i : Fin 4 ↦ (euclideanQuaternionicHopfFiber x).val (Fin.natAdd 4 i)) = 0
    have hz : (WithLp.toLp 2 fun i : Fin 4 ↦
        (euclideanQuaternionicHopfFiber x).val (Fin.natAdd 4 i)) = 0 := by
      ext i; exact euclideanQuaternionicHopfFiber_apply_natAdd x i
    rw [hz, map_zero]
  have hv0_norm : ‖v.val 0‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ[ℝ]) v.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow, hv1, norm_zero] at h
    linarith
  change (TauCeti.quaternionicHopfMap v : EuclideanSpace ℝ (Fin 5)) = EuclideanSpace.single 0 1
  rw [TauCeti.quaternionicHopfMap_def, hv0_norm, hv1]
  ext i; fin_cases i <;> simp

/-- The image of `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber` in $S^7$ is
the exact fiber of `PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap` over
$(1, 0, 0, 0, 0) \in S^4$. -/
theorem range_euclideanQuaternionicHopfFiber :
    Set.range euclideanQuaternionicHopfFiber =
      euclideanQuaternionicHopfMap ⁻¹' {⟨EuclideanSpace.single 0 1, by simp⟩} := by
  ext y
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ContinuousMap.congr_fun
      euclideanQuaternionicHopfMap_comp_euclideanQuaternionicHopfFiber x
  · set v := euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv y
    have hv_norm : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℍ[ℝ]) v.val).symm
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
    have hy0 : ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 = 1 := by
      have hc := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 5)) 0) hy
      simpa [euclideanQuaternionicHopfMap_apply, v] using hc
    have hv1_zero : v.val 1 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.val 1)])
    have hv0_norm : ‖v.val 0‖ = 1 := by
      rw [hv1_zero, norm_zero] at hv_norm; nlinarith [norm_nonneg (v.val 0)]
    let xVec : EuclideanSpace ℝ (Fin 4) := Quaternion.linearIsometryEquivTuple (v.val 0)
    have hx_mem : xVec ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact hv0_norm
    refine ⟨⟨xVec, hx_mem⟩, Subtype.ext ?_⟩
    have hy_symm : y.val = euclideanFin8EquivQuatFin2.symm v.val := by
      simp [v, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    ext j
    refine @Fin.addCases 4 4 (fun j ↦
      (euclideanQuaternionicHopfFiber ⟨xVec, hx_mem⟩ : EuclideanSpace ℝ (Fin 8)) j = y.val j)
      (fun i ↦ ?_) (fun i ↦ ?_) j
    · rw [euclideanQuaternionicHopfFiber_apply_castAdd, hy_symm,
        euclideanFin8EquivQuatFin2_symm_apply_castAdd]
    · rw [euclideanQuaternionicHopfFiber_apply_natAdd, hy_symm,
        euclideanFin8EquivQuatFin2_symm_apply_natAdd, hv1_zero, map_zero]; rfl

/-- The quaternionic Hopf fiber inclusion $S^3 \hookrightarrow S^7$ is null-homotopic in $S^7$. -/
theorem nullhomotopic_euclideanQuaternionicHopfFiber :
    euclideanQuaternionicHopfFiber.Nullhomotopic :=
  nullhomotopic_firstBlockSphereMap 4 3

/-- The quaternionic Hopf map $S(\mathbb{H}^2) \to S^4$ is surjective. -/
theorem surjective_quaternionicHopfMap : Function.Surjective TauCeti.quaternionicHopfMap :=
  fun x ↦
    ⟨TauCeti.quaternionicHopfSection x, TauCeti.quaternionicHopfMap_quaternionicHopfSection x⟩

/-- The Euclidean quaternionic Hopf map $S^7 \to S^4$ is surjective. -/
theorem surjective_euclideanQuaternionicHopfMap :
    Function.Surjective euclideanQuaternionicHopfMap := fun x ↦
  ⟨euclideanFin8EquivQuatFin2.unitSphereIsometryEquiv.symm (TauCeti.quaternionicHopfSection x),
    by
      rw [euclideanQuaternionicHopfMap_apply, IsometryEquiv.apply_symm_apply,
        TauCeti.quaternionicHopfMap_quaternionicHopfSection]⟩

end QuaternionicHopf

/-! ### 4. Octonionic Hopf fibration ($S^7 \hookrightarrow S^{15} \to S^8$) -/

section OctonionicHopf

private lemma norm_one_divisionOctonionReal : ‖(1 : TauCeti.DivisionOctonionReal)‖ = 1 := by
  rw [TauCeti.CayleyDickson.norm_eq_sqrt_normSq, map_one, Real.sqrt_one]

private lemma one_ne_zero_divisionOctonionReal : (1 : TauCeti.DivisionOctonionReal) ≠ 0 :=
  fun h ↦ by
    have hn := congrArg norm h
    rw [norm_one_divisionOctonionReal, norm_zero] at hn
    exact one_ne_zero hn

private lemma norm_star_divisionOctonionReal (o : TauCeti.DivisionOctonionReal) :
    ‖star o‖ = ‖o‖ := by
  rw [TauCeti.CayleyDickson.norm_eq_sqrt_normSq, TauCeti.CayleyDickson.normSq_star,
    ← TauCeti.CayleyDickson.norm_eq_sqrt_normSq]

private def octonionicHopfVec
    (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 (Fin.cases (‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2)
    (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
      ((2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0)))).ofLp)

private lemma norm_octonionicHopfVec_sq
    (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) :
    ‖octonionicHopfVec v‖ ^ 2 = (‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
  have htail : (∑ i : Fin 8, ‖(octonionicHopfVec v).ofLp i.succ‖ ^ 2) =
      ‖(2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0))‖ ^ 2 := by
    change (∑ i : Fin 8, ‖(TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
      ((2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0)))).ofLp i‖ ^ 2) = _
    rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map]
  rw [htail]
  change ‖‖v.ofLp 0‖ ^ 2 - ‖v.ofLp 1‖ ^ 2‖ ^ 2 +
      ‖(2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0))‖ ^ 2 = _
  rw [Real.norm_eq_abs, sq_abs, norm_smul, Real.norm_ofNat, norm_mul,
    norm_star_divisionOctonionReal]
  ring

private lemma continuous_octonionicHopfVec : Continuous octonionicHopfVec := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 9 ↦ ℝ)).comp (continuous_pi fun j ↦ ?_)
  have c0 :
      Continuous (fun v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) ↦ v.ofLp 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) 0
  have c1 :
      Continuous (fun v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) ↦ v.ofLp 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) 1
  have cstar :
      Continuous (star : TauCeti.DivisionOctonionReal → TauCeti.DivisionOctonionReal) :=
    TauCeti.CayleyDickson.contDiff_star.continuous (n := 0)
  have csmul : Continuous (fun v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) ↦
      (2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0))) :=
    (continuous_const (y := (2 : ℝ))).smul (c1.mul (cstar.comp c0))
  have cprod : Continuous (fun v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) ↦
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        ((2 : ℝ) • (v.ofLp 1 * star (v.ofLp 0)))) :=
    TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.continuous.comp csmul
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · exact (c0.norm.pow 2).sub (c1.norm.pow 2)
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 8 ↦ ℝ) i).comp cprod

private lemma octonionicHopfVec_mem_sphere
    (v : sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1) :
    octonionicHopfVec v.val ∈ sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hv : ‖v.val.ofLp 0‖ ^ 2 + ‖v.val.ofLp 1‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) v.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
  have hsq : ‖octonionicHopfVec v.val‖ ^ 2 = 1 := by rw [norm_octonionicHopfVec_sq, hv, one_pow]
  nlinarith [norm_nonneg (octonionicHopfVec v.val)]

/-- The explicit quadratic octonionic Hopf map $S(\mathbb{O}^2) \to S^8 \subseteq \mathbb{R}^9$
sending a unit octonion pair $(o_0, o_1)$ to $(\lVert o_0 \rVert^2 - \lVert o_1 \rVert^2,
2(o_1 \overline{o_0}))$ via `TauCeti.DivisionOctonionReal.linearIsometryEquivTuple`. -/
def octonionicHopfMap :
    C(sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1,
      sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) where
  toFun v := ⟨octonionicHopfVec v.val, octonionicHopfVec_mem_sphere v⟩
  continuous_toFun := (continuous_octonionicHopfVec.comp continuous_subtypeVal).subtype_mk _

/-- Coordinate vector formula for `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap`. -/
theorem octonionicHopfMap_def
    (v : sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1) :
    (octonionicHopfMap v : EuclideanSpace ℝ (Fin 9)) =
      WithLp.toLp 2 (Fin.cases (‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2)
        (TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
          ((2 : ℝ) • (v.val 1 * star (v.val 0)))).ofLp) := by rfl

/-- Zeroth real coordinate of `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap v`. -/
@[simp, grind =]
theorem octonionicHopfMap_apply_zero
    (v : sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1) :
    (octonionicHopfMap v : EuclideanSpace ℝ (Fin 9)) 0 = ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 := by rfl

/-- Remaining eight real coordinates of `PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap v`
indexed by `Fin.succ i`. -/
@[simp, grind =]
theorem octonionicHopfMap_apply_succ
    (v : sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1) (i : Fin 8) :
    (octonionicHopfMap v : EuclideanSpace ℝ (Fin 9)) i.succ =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple
        ((2 : ℝ) • (v.val 1 * star (v.val 0))) i := by rfl

private def octSouthUnit :
    sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1 :=
  ⟨!₂[0, 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(!₂[(0 : TauCeti.DivisionOctonionReal), 1] :
        PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖(0 : TauCeti.DivisionOctonionReal)‖ ^ 2 + ‖(1 : TauCeti.DivisionOctonionReal)‖ ^ 2 = 1
      rw [norm_zero, norm_one_divisionOctonionReal]; norm_num
    nlinarith [norm_nonneg (!₂[(0 : TauCeti.DivisionOctonionReal), 1] :
      PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal))]⟩

private def octChartUnit (o : TauCeti.DivisionOctonionReal) :
    sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1 :=
  let w : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) := !₂[1, o]
  have hw : w ≠ 0 := fun h0 ↦
    one_ne_zero_divisionOctonionReal
      (congrArg (fun u : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) ↦ u 0) h0)
  ⟨NormedSpace.normalize w, mem_sphere_zero_iff_norm.2 (NormedSpace.norm_normalize hw)⟩

/-- Explicit stereographic unit-vector section $S^8 \to S(\mathbb{O}^2)$ of
`PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap`, sending $(-1, 0, \dots, 0)$ to $(0, 1)$ and
every $x = (x_0, x')$ with $x_0 \neq -1$ to the unit normalization of
$(1, (1 + x_0)^{-1} \Phi_{\mathbb{O}}^{-1}(x'))$. -/
def octonionicHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :
    sphere (0 : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) 1 := by
  classical
  exact if x.val 0 = -1 then octSouthUnit
    else octChartUnit ((1 + x.val 0)⁻¹ •
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i ↦ x.val i.succ))

/-- At the south pole $x_0 = -1$, `PaperLib.AlgebraicTopology.Sphere.octonionicHopfSection`
evaluates to $(0, 1)$. -/
theorem octonionicHopfSection_of_eq_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1}
    (hx : x.val 0 = -1) :
    (octonionicHopfSection x : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) = !₂[0, 1] :=
  by simp [octonionicHopfSection, octSouthUnit, hx]

/-- Away from $x_0 = -1$, `PaperLib.AlgebraicTopology.Sphere.octonionicHopfSection` evaluates to
the unit normalization of $(1, (1 + x_0)^{-1} \Phi_{\mathbb{O}}^{-1}(x'))$. -/
theorem octonionicHopfSection_of_ne_neg_one {x : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1}
    (hx : x.val 0 ≠ -1) :
    (octonionicHopfSection x : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) =
      NormedSpace.normalize !₂[1, (1 + x.val 0)⁻¹ •
        TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i ↦ x.val i.succ)] := by
  simp [octonionicHopfSection, octChartUnit, hx]

/-- Piecewise vector formula for `PaperLib.AlgebraicTopology.Sphere.octonionicHopfSection`. -/
theorem octonionicHopfSection_def (x : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :
    (octonionicHopfSection x : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) =
      if x.val 0 = -1 then !₂[0, 1]
      else NormedSpace.normalize !₂[1, (1 + x.val 0)⁻¹ •
        TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i ↦ x.val i.succ)] := by
  split_ifs with hx
  · exact octonionicHopfSection_of_eq_neg_one hx
  · exact octonionicHopfSection_of_ne_neg_one hx

/-- `PaperLib.AlgebraicTopology.Sphere.octonionicHopfSection` is a right inverse to
`PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap`. -/
@[simp, grind =]
theorem octonionicHopfMap_octonionicHopfSection (x : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :
    octonionicHopfMap (octonionicHopfSection x) = x := by
  let x' : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun i ↦ x.val i.succ
  have hx_norm : (x.val 0) ^ 2 + ‖x'‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 9 ↦ ℝ) x.val).symm
    rw [Fin.sum_univ_succ, mem_sphere_zero_iff_norm.1 x.property, one_pow] at h
    have htail : (∑ i : Fin 8, ‖x.val.ofLp i.succ‖ ^ 2) = ‖x'‖ ^ 2 :=
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 8 ↦ ℝ) x').symm
    rw [htail] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  by_cases hx0 : x.val 0 = -1
  · have hx'_zero : x' = 0 := by
      have hsq : ‖x'‖ ^ 2 = 0 := by rw [hx0] at hx_norm; linarith
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg x'])
    have hs : octonionicHopfSection x = octSouthUnit := by simp [octonionicHopfSection, hx0]
    rw [hs]; apply Subtype.ext; ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [octonionicHopfMap_apply_zero, hx0]
      change ‖(0 : TauCeti.DivisionOctonionReal)‖ ^ 2 -
          ‖(1 : TauCeti.DivisionOctonionReal)‖ ^ 2 = -1
      rw [norm_zero, norm_one_divisionOctonionReal]; norm_num
    · rw [octonionicHopfMap_apply_succ]
      have hxi : x.val i.succ = 0 := congrArg (fun u : EuclideanSpace ℝ (Fin 8) ↦ u i) hx'_zero
      have hz : ((2 : ℝ) • ((octSouthUnit.val 1) * star (octSouthUnit.val 0))) = 0 := by
        change (2 : ℝ) •
          ((1 : TauCeti.DivisionOctonionReal) * star (0 : TauCeti.DivisionOctonionReal)) = 0
        simp
      rw [hxi, hz, map_zero]; rfl
  · have h1x0_pos : 0 < 1 + x.val 0 := lt_of_le_of_ne (by nlinarith) (fun h ↦ hx0 (by linarith))
    set o : TauCeti.DivisionOctonionReal :=
      (1 + x.val 0)⁻¹ • TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm x'
    have hs : octonionicHopfSection x = octChartUnit o := by
      simp [octonionicHopfSection, hx0, o, x']
    rw [hs]
    let w : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) := !₂[1, o]
    have hw_norm_sq : ‖w‖ ^ 2 = 1 + ‖o‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖(1 : TauCeti.DivisionOctonionReal)‖ ^ 2 + ‖o‖ ^ 2 = 1 + ‖o‖ ^ 2
      rw [norm_one_divisionOctonionReal, one_pow]
    have ho_sq : ‖o‖ ^ 2 = (1 - x.val 0) / (1 + x.val 0) := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1x0_pos.le),
        LinearIsometryEquiv.norm_map, mul_pow]
      field_simp [h1x0_pos.ne']; linarith
    have hw_sq_val : ‖w‖ ^ 2 = 2 / (1 + x.val 0) := by
      rw [hw_norm_sq, ho_sq]; field_simp [h1x0_pos.ne']; ring
    have hu0 : (octChartUnit o).val 0 = ‖w‖⁻¹ • (1 : TauCeti.DivisionOctonionReal) := by
      simp [octChartUnit, NormedSpace.normalize, w]
    have hu1 : (octChartUnit o).val 1 = ‖w‖⁻¹ • o := by
      simp [octChartUnit, NormedSpace.normalize, w]
    have hprod : (2 : ℝ) • ((octChartUnit o).val 1 * star ((octChartUnit o).val 0)) =
        TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm x' := by
      rw [hu0, hu1, TauCeti.CayleyDickson.star_smul, star_one, smul_mul_assoc, mul_smul_comm,
        mul_one, smul_smul, smul_smul, mul_assoc, ← sq, inv_pow, hw_sq_val]
      have hscalar : 2 * (2 / (1 + x.val 0))⁻¹ = 1 + x.val 0 := by field_simp [h1x0_pos.ne']
      rw [hscalar, smul_inv_smul₀ h1x0_pos.ne']
    apply Subtype.ext; ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · rw [octonionicHopfMap_apply_zero, hu0, hu1, norm_smul, norm_smul,
        norm_one_divisionOctonionReal, mul_one,
        Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg w))]
      calc (‖w‖⁻¹) ^ 2 - (‖w‖⁻¹ * ‖o‖) ^ 2 = (1 - ‖o‖ ^ 2) * (‖w‖ ^ 2)⁻¹ := by ring
        _ = x.val 0 := by rw [ho_sq, hw_sq_val]; field_simp [h1x0_pos.ne']; ring
    · rw [octonionicHopfMap_apply_succ, hprod, LinearIsometryEquiv.apply_symm_apply]

/-- The octonionic Hopf map $S(\mathbb{O}^2) \to S^8$ is surjective. -/
theorem surjective_octonionicHopfMap : Function.Surjective octonionicHopfMap :=
  fun x ↦ ⟨octonionicHopfSection x, octonionicHopfMap_octonionicHopfSection x⟩

/-- Explicit $\mathbb{R}$-linear isometric equivalence identifying $\mathbb{R}^{16}$ with
$\mathbb{O}^2$ via its two eight-coordinate octonion blocks. -/
def euclideanFin16EquivOctonionFin2 :
    EuclideanSpace ℝ (Fin 16) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) :=
  euclideanDoubleEquivPiLp2 TauCeti.DivisionOctonionReal.linearIsometryEquivTuple

/-- Coordinate formula for `PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2`. -/
theorem euclideanFin16EquivOctonionFin2_def (x : EuclideanSpace ℝ (Fin 16)) :
    euclideanFin16EquivOctonionFin2 x =
      !₂[TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i ↦ x (Fin.castAdd 8 i)),
        TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
          (WithLp.toLp 2 fun i ↦ x (Fin.natAdd 8 i))] := by rfl

/-- Zeroth octonion coordinate of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2 x`. -/
@[simp, grind =]
theorem euclideanFin16EquivOctonionFin2_apply_zero (x : EuclideanSpace ℝ (Fin 16)) :
    euclideanFin16EquivOctonionFin2 x 0 =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun i ↦ x (Fin.castAdd 8 i)) := by rfl

/-- First octonion coordinate of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2 x`. -/
@[simp, grind =]
theorem euclideanFin16EquivOctonionFin2_apply_one (x : EuclideanSpace ℝ (Fin 16)) :
    euclideanFin16EquivOctonionFin2 x 1 =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple.symm
        (WithLp.toLp 2 fun i ↦ x (Fin.natAdd 8 i)) := by rfl

/-- First eight real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2.symm v`. -/
@[simp, grind =]
theorem euclideanFin16EquivOctonionFin2_symm_apply_castAdd
    (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) (i : Fin 8) :
    euclideanFin16EquivOctonionFin2.symm v (Fin.castAdd 8 i) =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple (v 0) i :=
  doubleJoinCoords_castAdd TauCeti.DivisionOctonionReal.linearIsometryEquivTuple v i

/-- Last eight real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2.symm v`. -/
@[simp, grind =]
theorem euclideanFin16EquivOctonionFin2_symm_apply_natAdd
    (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) (i : Fin 8) :
    euclideanFin16EquivOctonionFin2.symm v (Fin.natAdd 8 i) =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple (v 1) i :=
  doubleJoinCoords_natAdd TauCeti.DivisionOctonionReal.linearIsometryEquivTuple v i

/-- Equatorial fiber inclusion $S^7 \hookrightarrow S^{15}$ sending $(x_0, \dots, x_7)$ to
$(x_0, \dots, x_7, 0, \dots, 0)$. -/
def euclideanOctonionicHopfFiber :
    C(sphere (0 : EuclideanSpace ℝ (Fin 8)) 1, sphere (0 : EuclideanSpace ℝ (Fin 16)) 1) :=
  firstBlockSphereMap 8 8

/-- Coordinate formula for `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber`. -/
theorem euclideanOctonionicHopfFiber_def (x : sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :
    (euclideanOctonionicHopfFiber x : EuclideanSpace ℝ (Fin 16)) =
      WithLp.toLp 2 (fun j : Fin 16 ↦ if h : (j : ℕ) < 8 then x.val ⟨j, h⟩ else 0) := by
  exact coe_firstBlockSphereMap_apply 8 8 x

/-- First eight real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber x`. -/
@[simp, grind =]
theorem euclideanOctonionicHopfFiber_apply_castAdd
    (x : sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) (i : Fin 8) :
    (euclideanOctonionicHopfFiber x : EuclideanSpace ℝ (Fin 16)) (Fin.castAdd 8 i) = x.val i := by
  change (firstBlockSphereMap 8 8 x : EuclideanSpace ℝ (Fin (8 + 8))) (Fin.castAdd 8 i) = x.val i
  rw [coe_firstBlockSphereMap_apply, firstBlockLinearIsometry_apply_castAdd]

/-- Last eight real coordinates of
`PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber x`. -/
@[simp, grind =]
theorem euclideanOctonionicHopfFiber_apply_natAdd
    (x : sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) (i : Fin 8) :
    (euclideanOctonionicHopfFiber x : EuclideanSpace ℝ (Fin 16)) (Fin.natAdd 8 i) = 0 := by
  change (firstBlockSphereMap 8 8 x : EuclideanSpace ℝ (Fin (8 + 8))) (Fin.natAdd 8 i) = 0
  rw [coe_firstBlockSphereMap_apply, firstBlockLinearIsometry_apply_natAdd]

/-- The explicit Euclidean octonionic Hopf map $S^{15} \subseteq \mathbb{R}^{16} \to S^8
\subseteq \mathbb{R}^9$, obtained by composing
`PaperLib.AlgebraicTopology.Sphere.octonionicHopfMap` with
`PaperLib.AlgebraicTopology.Sphere.euclideanFin16EquivOctonionFin2` on the unit spheres. -/
def euclideanOctonionicHopfMap :
    C(sphere (0 : EuclideanSpace ℝ (Fin 16)) 1, sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :=
  octonionicHopfMap.comp
    ⟨euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph,
      euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩

/-- Definitional composition formula for
`PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap`. -/
theorem euclideanOctonionicHopfMap_def :
    euclideanOctonionicHopfMap =
      octonionicHopfMap.comp
        ⟨euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph,
          euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.toHomeomorph.continuous⟩ := by rfl

/-- Pointwise evaluation of
`PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap` on $S^{15}$. -/
@[simp, grind =]
theorem euclideanOctonionicHopfMap_apply (x : sphere (0 : EuclideanSpace ℝ (Fin 16)) 1) :
    euclideanOctonionicHopfMap x =
      octonionicHopfMap (euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv x) := by rfl

/-- The octonionic Hopf fiber inclusion $S^7 \hookrightarrow S^{15}$ is a topological embedding. -/
theorem isEmbedding_euclideanOctonionicHopfFiber :
    Topology.IsEmbedding euclideanOctonionicHopfFiber :=
  (firstBlockLinearIsometry 8 8).isEmbedding_unitSphereMap

/-- Composing `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap` with
`PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber` yields the constant map at
$(1, 0, \dots, 0) \in S^8$. -/
@[simp, grind =]
theorem euclideanOctonionicHopfMap_comp_euclideanOctonionicHopfFiber :
    euclideanOctonionicHopfMap.comp euclideanOctonionicHopfFiber =
      ContinuousMap.const _ ⟨EuclideanSpace.single 0 1, by simp⟩ := by
  ext x : 1
  apply Subtype.ext
  set v := euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv (euclideanOctonionicHopfFiber x)
  have hv_coe : (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) =
      euclideanFin16EquivOctonionFin2 (euclideanOctonionicHopfFiber x).val :=
    euclideanFin16EquivOctonionFin2.coe_unitSphereIsometryEquiv_apply _
  have hv1 : v.val 1 = 0 := by
    rw [hv_coe, euclideanFin16EquivOctonionFin2_apply_one]
    have hz : (WithLp.toLp 2 fun i : Fin 8 ↦
        (euclideanOctonionicHopfFiber x).val (Fin.natAdd 8 i)) = 0 := by
      ext i; exact euclideanOctonionicHopfFiber_apply_natAdd x i
    rw [hz, map_zero]
  have hv0_norm : ‖v.val 0‖ ^ 2 = 1 := by
    have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) v.val).symm
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow, hv1, norm_zero] at h
    linarith
  change (octonionicHopfMap v : EuclideanSpace ℝ (Fin 9)) = EuclideanSpace.single 0 1
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · rw [octonionicHopfMap_apply_zero, hv0_norm, hv1]; simp
  · rw [octonionicHopfMap_apply_succ, hv1]
    have hz : (2 : ℝ) • ((0 : TauCeti.DivisionOctonionReal) * star (v.val 0)) = 0 := by simp
    rw [hz, map_zero]; simp

/-- The image of `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber` in $S^{15}$ is
the exact fiber of `PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap` over
$(1, 0, \dots, 0) \in S^8$. -/
theorem range_euclideanOctonionicHopfFiber :
    Set.range euclideanOctonionicHopfFiber =
      euclideanOctonionicHopfMap ⁻¹' {⟨EuclideanSpace.single 0 1, by simp⟩} := by
  ext y
  simp only [Set.mem_range, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩
    exact ContinuousMap.congr_fun
      euclideanOctonionicHopfMap_comp_euclideanOctonionicHopfFiber x
  · set v := euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv y
    have hv_norm : ‖v.val 0‖ ^ 2 + ‖v.val 1‖ ^ 2 = 1 := by
      have h := (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal) v.val).symm
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.1 v.property, one_pow] at h; exact h
    have hy0 : ‖v.val 0‖ ^ 2 - ‖v.val 1‖ ^ 2 = 1 := by
      have hc := congrArg (fun u : sphere (0 : EuclideanSpace ℝ (Fin 9)) 1 ↦
        (u : EuclideanSpace ℝ (Fin 9)) 0) hy
      simpa [euclideanOctonionicHopfMap_apply, v] using hc
    have hv1_zero : v.val 1 = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (v.val 1)])
    have hv0_norm : ‖v.val 0‖ = 1 := by
      rw [hv1_zero, norm_zero] at hv_norm; nlinarith [norm_nonneg (v.val 0)]
    let xVec : EuclideanSpace ℝ (Fin 8) :=
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple (v.val 0)
    have hx_mem : xVec ∈ sphere (0 : EuclideanSpace ℝ (Fin 8)) 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact hv0_norm
    refine ⟨⟨xVec, hx_mem⟩, Subtype.ext ?_⟩
    have hy_symm : y.val = euclideanFin16EquivOctonionFin2.symm v.val := by
      simp [v, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
    ext j
    refine @Fin.addCases 8 8 (fun j ↦
      (euclideanOctonionicHopfFiber ⟨xVec, hx_mem⟩ : EuclideanSpace ℝ (Fin 16)) j = y.val j)
      (fun i ↦ ?_) (fun i ↦ ?_) j
    · rw [euclideanOctonionicHopfFiber_apply_castAdd, hy_symm,
        euclideanFin16EquivOctonionFin2_symm_apply_castAdd]
    · rw [euclideanOctonionicHopfFiber_apply_natAdd, hy_symm,
        euclideanFin16EquivOctonionFin2_symm_apply_natAdd, hv1_zero, map_zero]; rfl

/-- The octonionic Hopf fiber inclusion $S^7 \hookrightarrow S^{15}$ is null-homotopic in
$S^{15}$. -/
theorem nullhomotopic_euclideanOctonionicHopfFiber :
    euclideanOctonionicHopfFiber.Nullhomotopic :=
  nullhomotopic_firstBlockSphereMap 8 7

/-- The Euclidean octonionic Hopf map $S^{15} \to S^8$ is surjective. -/
theorem surjective_euclideanOctonionicHopfMap :
    Function.Surjective euclideanOctonionicHopfMap := fun x ↦
  ⟨euclideanFin16EquivOctonionFin2.unitSphereIsometryEquiv.symm (octonionicHopfSection x), by
    rw [euclideanOctonionicHopfMap_apply, IsometryEquiv.apply_symm_apply,
      octonionicHopfMap_octonionicHopfSection]⟩

end OctonionicHopf

/-! ### 5. Complex Hopf degree commutation for homotopy self-equivalences -/

section ComplexHopfCommutation

private def coordReflectSphere {n : ℕ} (i : Fin (n + 1)) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ⟨(ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection.toLinearIsometry.unitSphereMap,
    (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection.toLinearIsometry.continuous_unitSphereMap⟩

private lemma coordReflectSphere_apply {n : ℕ} (i : Fin (n + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) (j : Fin (n + 1)) :
    (coordReflectSphere i x : EuclideanSpace ℝ (Fin (n + 1))) j =
      if j = i then -x.val j else x.val j := by
  have hcoe : (coordReflectSphere i x : EuclideanSpace ℝ (Fin (n + 1))) =
      (ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection x.val :=
    ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection.toLinearIsometry).coe_unitSphereMap_apply x
  rw [hcoe, Submodule.reflection_orthogonal_apply, PiLp.neg_apply,
    EuclideanSpace.reflection_singleton_single_apply]
  split_ifs <;> simp

private lemma sphereDegree_coordReflectSphere {n : ℕ} (i : Fin (n + 1)) :
    (coordReflectSphere i).sphereDegree = -1 := by
  have hv : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by simp
  exact ContinuousMap.sphereDegree_reflection hv

/-- Coordinatewise complex-conjugation involution on $S^3 \subseteq \mathbb{R}^4$, sending
$(x_0, x_1, x_2, x_3)$ to $(x_0, -x_1, x_2, -x_3)$ (corresponding to $(z_0, z_1) \mapsto
(\overline{z_0}, \overline{z_1})$ on $S(\mathbb{C}^2)$). -/
def euclideanComplexHopfConj :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun x := ⟨!₂[x.val 0, -x.val 1, x.val 2, -x.val 3], by
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖!₂[x.val 0, -x.val 1, x.val 2, -x.val 3]‖ ^ 2 = ‖x.val‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [Real.norm_eq_abs, sq_abs]
    rw [mem_sphere_zero_iff_norm.1 x.property, one_pow] at hx
    nlinarith [norm_nonneg (!₂[x.val 0, -x.val 1, x.val 2, -x.val 3] : EuclideanSpace ℝ (Fin 4))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 0).comp continuous_subtypeVal
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 1).comp continuous_subtypeVal).neg
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 2).comp continuous_subtypeVal
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ ℝ) 3).comp continuous_subtypeVal).neg

/-- Coordinate vector formula for `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj`. -/
theorem euclideanComplexHopfConj_def (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanComplexHopfConj x : EuclideanSpace ℝ (Fin 4)) =
      !₂[x.val 0, -x.val 1, x.val 2, -x.val 3] := by rfl

/-- Zeroth coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj x`. -/
@[simp, grind =]
theorem euclideanComplexHopfConj_apply_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanComplexHopfConj x : EuclideanSpace ℝ (Fin 4)) 0 = x.val 0 := by rfl

/-- First coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj x`. -/
@[simp, grind =]
theorem euclideanComplexHopfConj_apply_one (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanComplexHopfConj x : EuclideanSpace ℝ (Fin 4)) 1 = -x.val 1 := by rfl

/-- Second coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj x`. -/
@[simp, grind =]
theorem euclideanComplexHopfConj_apply_two (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanComplexHopfConj x : EuclideanSpace ℝ (Fin 4)) 2 = x.val 2 := by rfl

/-- Third coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj x`. -/
@[simp, grind =]
theorem euclideanComplexHopfConj_apply_three (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (euclideanComplexHopfConj x : EuclideanSpace ℝ (Fin 4)) 3 = -x.val 3 := by rfl

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj` is an involution on $S^3$. -/
@[simp, grind =]
theorem euclideanComplexHopfConj_comp_self :
    euclideanComplexHopfConj.comp euclideanComplexHopfConj =
      ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  ext x : 1; apply Subtype.ext; ext i; fin_cases i <;> simp

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj` is orientation-preserving
(`sphereDegree = 1`), as the composition of two orthogonal coordinate reflections on $S^3$. -/
@[simp, grind =]
theorem sphereDegree_euclideanComplexHopfConj :
    euclideanComplexHopfConj.sphereDegree = 1 := by
  have hfac : euclideanComplexHopfConj =
      (coordReflectSphere (1 : Fin 4)).comp (coordReflectSphere (3 : Fin 4)) := by
    ext x : 1; apply Subtype.ext; ext i
    simp only [ContinuousMap.comp_apply, coordReflectSphere_apply]
    fin_cases i <;> simp
  rw [hfac, ContinuousMap.sphereDegree_comp, sphereDegree_coordReflectSphere,
    sphereDegree_coordReflectSphere]
  norm_num

/-- Reflection of $S^2 \subseteq \mathbb{R}^3$ across the equatorial plane $y_2 = 0$, sending
$(y_0, y_1, y_2)$ to $(y_0, y_1, -y_2)$. -/
def euclideanSphere2Reflect :
    C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) where
  toFun y := ⟨!₂[y.val 0, y.val 1, -y.val 2], by
    rw [mem_sphere_zero_iff_norm]
    have hy : ‖!₂[y.val 0, y.val 1, -y.val 2]‖ ^ 2 = ‖y.val‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [mem_sphere_zero_iff_norm.1 y.property, one_pow] at hy
    nlinarith [norm_nonneg (!₂[y.val 0, y.val 1, -y.val 2] : EuclideanSpace ℝ (Fin 3))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp continuous_subtypeVal
    · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).comp continuous_subtypeVal
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp continuous_subtypeVal).neg

/-- Coordinate vector formula for `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect`. -/
theorem euclideanSphere2Reflect_def (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (euclideanSphere2Reflect y : EuclideanSpace ℝ (Fin 3)) = !₂[y.val 0, y.val 1, -y.val 2] := by
        rfl

/-- Zeroth coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect y`. -/
@[simp, grind =]
theorem euclideanSphere2Reflect_apply_zero (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (euclideanSphere2Reflect y : EuclideanSpace ℝ (Fin 3)) 0 = y.val 0 := by rfl

/-- First coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect y`. -/
@[simp, grind =]
theorem euclideanSphere2Reflect_apply_one (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (euclideanSphere2Reflect y : EuclideanSpace ℝ (Fin 3)) 1 = y.val 1 := by rfl

/-- Second coordinate of `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect y`. -/
@[simp, grind =]
theorem euclideanSphere2Reflect_apply_two (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (euclideanSphere2Reflect y : EuclideanSpace ℝ (Fin 3)) 2 = -y.val 2 := by rfl

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect` is an involution on $S^2$. -/
@[simp, grind =]
theorem euclideanSphere2Reflect_comp_self :
    euclideanSphere2Reflect.comp euclideanSphere2Reflect =
      ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  ext y : 1; apply Subtype.ext; ext i; fin_cases i <;> simp

/-- `PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect` is orientation-reversing
(`sphereDegree = -1`). -/
@[simp, grind =]
theorem sphereDegree_euclideanSphere2Reflect :
    euclideanSphere2Reflect.sphereDegree = -1 := by
  have hfac : euclideanSphere2Reflect = coordReflectSphere (2 : Fin 3) := by
    ext y : 1; apply Subtype.ext; ext i
    simp only [coordReflectSphere_apply]
    fin_cases i <;> simp
  rw [hfac, sphereDegree_coordReflectSphere]

/-- Exact equivariance of `TauCeti.euclideanHopfMap` under complex conjugation: precomposing with
the degree-$1$ map `PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfConj` equals
postcomposing with the degree-$(-1)$ reflection
`PaperLib.AlgebraicTopology.Sphere.euclideanSphere2Reflect`. -/
theorem euclideanHopfMap_comp_euclideanComplexHopfConj :
    TauCeti.euclideanHopfMap.comp euclideanComplexHopfConj =
      euclideanSphere2Reflect.comp TauCeti.euclideanHopfMap := by
  ext x : 1
  apply Subtype.ext
  change (TauCeti.classicalHopfMap
      (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv
        (euclideanComplexHopfConj x)) :
      EuclideanSpace ℝ (Fin 3)) =
    (euclideanSphere2Reflect
      (TauCeti.classicalHopfMap
        (TauCeti.euclideanFin4EquivComplexFin2.unitSphereIsometryEquiv x)) :
      EuclideanSpace ℝ (Fin 3))
  rw [euclideanSphere2Reflect_def, TauCeti.classicalHopfMap_def]
  simp only [TauCeti.classicalHopfMap_apply_zero, TauCeti.classicalHopfMap_apply_one,
    TauCeti.classicalHopfMap_apply_two, LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply]
  have hz0 : TauCeti.euclideanFin4EquivComplexFin2 (euclideanComplexHopfConj x).val 0 =
      star (TauCeti.euclideanFin4EquivComplexFin2 x.val 0) := by simp
  have hz1 : TauCeti.euclideanFin4EquivComplexFin2 (euclideanComplexHopfConj x).val 1 =
      star (TauCeti.euclideanFin4EquivComplexFin2 x.val 1) := by simp
  rw [hz0, hz1, norm_star, norm_star]
  have hprod : star (star (TauCeti.euclideanFin4EquivComplexFin2 x.val 0)) *
      star (TauCeti.euclideanFin4EquivComplexFin2 x.val 1) =
      star (star (TauCeti.euclideanFin4EquivComplexFin2 x.val 0) *
        TauCeti.euclideanFin4EquivComplexFin2 x.val 1) := by rw [star_mul, mul_comm]
  rw [hprod, Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg]

private lemma not_homotopic_euclideanHopfMap_comp_of_sphereDegree_eq_neg_one
    {g : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hg : g.sphereDegree = -1) :
    ¬ (TauCeti.euclideanHopfMap.comp g).Homotopic TauCeti.euclideanHopfMap := by
  intro hhom
  let S₃ := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  let S₂ := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let N₃ := TauCeti.sphereNorthPole 3
  let y₀ : S₂ := TauCeti.euclideanHopfMap N₃
  let μ : C(S₃, S₃) := TauCeti.sphereDegreeMap 3 (-1)
  have hμg : μ.Homotopic g :=
    (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 3)).2
      ((TauCeti.sphereDegree_sphereDegreeMap (by decide : 1 ≤ 3) (-1)).trans hg.symm)
  have hμ_hom : (TauCeti.euclideanHopfMap.comp μ).Homotopic TauCeti.euclideanHopfMap :=
    ((ContinuousMap.Homotopic.refl TauCeti.euclideanHopfMap).comp hμg).trans hhom
  let ι₀ : π_ 3 S₃ N₃ := TauCeti.sphereFundamentalClass 2
  let c : π_ 3 S₃ N₃ := Additive.toMul ((-1 : ℤ) • Additive.ofMul ι₀)
  have hc_eq : c = ι₀⁻¹ := Additive.ofMul.injective (by simp [c])
  let p : Ω^ (Fin 3) S₃ N₃ := c.out
  let a : π_ 3 S₃ N₃ := ⟦p⟧
  have ha_eq : a = ι₀⁻¹ := (Quotient.out_eq c).trans hc_eq
  have hp_toSphere : GenLoop.toSphere p = μ := by
    dsimp only [μ, p, c, ι₀]
    rw [TauCeti.sphereDegreeMap_def, TauCeti.sphereFundamentalClass_def]
  have hmap_inv : HomotopyGroup.map TauCeti.euclideanHopfMap rfl a =
      TauCeti.euclideanHopfClass⁻¹ := by
    rw [ha_eq, ← TauCeti.sphere3ToSphere2PiMulEquiv_apply 0 N₃, map_inv,
      TauCeti.sphere3ToSphere2PiMulEquiv_sphereFundamentalClass]
  have hfree_left : HomotopyGroup.toFreeSphere (TauCeti.euclideanHopfClass⁻¹) =
      ContinuousMap.FreeHomotopySet.mk (TauCeti.euclideanHopfMap.comp μ) := by
    rw [← hmap_inv, HomotopyGroup.toFreeSphere_map, HomotopyGroup.toFreeSphere_mk,
      ContinuousMap.FreeHomotopySet.mapRight_mk, hp_toSphere]
  have hfree_right : HomotopyGroup.toFreeSphere TauCeti.euclideanHopfClass =
      ContinuousMap.FreeHomotopySet.mk TauCeti.euclideanHopfMap := by
    rw [TauCeti.euclideanHopfClass_def, HomotopyGroup.toFreeSphere_mk]
    have hgen : GenLoop.toSphere
        ((GenLoop.sphereEquiv 3 S₂ y₀).symm ⟨TauCeti.euclideanHopfMap, rfl⟩) =
        TauCeti.euclideanHopfMap :=
      (GenLoop.coe_sphereEquiv_apply _).symm.trans
        (congrArg Subtype.val ((GenLoop.sphereEquiv 3 S₂ y₀).apply_symm_apply _))
    rw [hgen]
  have hfree_eq : HomotopyGroup.toFreeSphere (TauCeti.euclideanHopfClass⁻¹) =
      HomotopyGroup.toFreeSphere TauCeti.euclideanHopfClass := by
    rw [hfree_left, hfree_right, ContinuousMap.FreeHomotopySet.mk_eq_mk_iff]
    exact hμ_hom
  have : Subsingleton (π_ 1 S₂ y₀) :=
    TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := 2) (by simp) (by simp) y₀
  have : Subsingleton (FundamentalGroup S₂ y₀) :=
    HomotopyGroup.pi1MulEquivFundamentalGroup.symm.toEquiv.subsingleton
  have hsimple : TopologicalSpace.IsNSimpleAt 3 S₂ y₀ :=
    TopologicalSpace.isSimpleAt_of_subsingleton_fundamentalGroup
  have hclass_eq : TauCeti.euclideanHopfClass⁻¹ = TauCeti.euclideanHopfClass :=
    (HomotopyGroup.injective_toFreeSphere_iff_isNSimpleAt.2 hsimple) hfree_eq
  let e := TauCeti.piThreeSphereTwoAddEquiv y₀
  have hu : IsUnit (e (Additive.ofMul TauCeti.euclideanHopfClass)) :=
    TauCeti.isUnit_piThreeSphereTwoAddEquiv_euclideanHopfClass
  have hneg : -e (Additive.ofMul TauCeti.euclideanHopfClass) =
      e (Additive.ofMul TauCeti.euclideanHopfClass) := by
    calc -e (Additive.ofMul TauCeti.euclideanHopfClass)
        = e (Additive.ofMul (TauCeti.euclideanHopfClass⁻¹)) := by rw [ofMul_inv, map_neg]
      _ = e (Additive.ofMul TauCeti.euclideanHopfClass) := by rw [hclass_eq]
  rcases Int.isUnit_iff.1 hu with h1 | hm1 <;> omega

/-- **Self-equivalence homotopy-commutation theorem for the complex Hopf fibration**: for any
continuous self-maps $f_1 \colon S^3 \to S^3$ and $f_2 \colon S^2 \to S^2$ of unit mapping degree
($\mathrm{deg}(f_1), \mathrm{deg}(f_2) \in \{\pm 1\}$), $\eta_{\mathbb{C}} \circ f_1$ is homotopic
to $f_2 \circ \eta_{\mathbb{C}}$ if and only if $\mathrm{deg}(f_1) = 1$ (for *both* signs
$\mathrm{deg}(f_2) = \pm 1$). -/
theorem euclideanHopfMap_homotopic_comp_iff_of_isUnit_sphereDegree
    {f₁ : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {f₂ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hf₁ : IsUnit f₁.sphereDegree) (hf₂ : IsUnit f₂.sphereDegree) :
    (TauCeti.euclideanHopfMap.comp f₁).Homotopic (f₂.comp TauCeti.euclideanHopfMap) ↔
      f₁.sphereDegree = 1 := by
  rcases Int.isUnit_iff.1 hf₁ with hd₁ | hd₁
  · refine ⟨fun _ ↦ hd₁, fun _ ↦ ?_⟩
    have hf₁_id : f₁.Homotopic (ContinuousMap.id _) :=
      (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 3)).2
        (hd₁.trans ContinuousMap.sphereDegree_id.symm)
    have hleft : (TauCeti.euclideanHopfMap.comp f₁).Homotopic TauCeti.euclideanHopfMap :=
      (ContinuousMap.Homotopic.refl TauCeti.euclideanHopfMap).comp hf₁_id
    rcases Int.isUnit_iff.1 hf₂ with hd₂ | hd₂
    · have hf₂_id : f₂.Homotopic (ContinuousMap.id _) :=
        (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 2)).2
          (hd₂.trans ContinuousMap.sphereDegree_id.symm)
      exact hleft.trans ((hf₂_id.comp (.refl TauCeti.euclideanHopfMap)).symm)
    · have hf₂_ref : f₂.Homotopic euclideanSphere2Reflect :=
        (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 2)).2
          (hd₂.trans sphereDegree_euclideanSphere2Reflect.symm)
      have hconj_id : euclideanComplexHopfConj.Homotopic (ContinuousMap.id _) :=
        (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 3)).2
          (sphereDegree_euclideanComplexHopfConj.trans ContinuousMap.sphereDegree_id.symm)
      have href_hopf : (euclideanSphere2Reflect.comp TauCeti.euclideanHopfMap).Homotopic
          TauCeti.euclideanHopfMap := by
        rw [← euclideanHopfMap_comp_euclideanComplexHopfConj]
        exact (ContinuousMap.Homotopic.refl TauCeti.euclideanHopfMap).comp hconj_id
      exact hleft.trans
        (href_hopf.symm.trans ((hf₂_ref.comp (.refl TauCeti.euclideanHopfMap)).symm))
  · refine ⟨fun h ↦ False.elim ?_, fun h1 ↦ by omega⟩
    rcases Int.isUnit_iff.1 hf₂ with hd₂ | hd₂
    · have hf₂_id : f₂.Homotopic (ContinuousMap.id _) :=
        (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 2)).2
          (hd₂.trans ContinuousMap.sphereDegree_id.symm)
      have hhom : (TauCeti.euclideanHopfMap.comp f₁).Homotopic TauCeti.euclideanHopfMap :=
        h.trans (hf₂_id.comp (.refl TauCeti.euclideanHopfMap))
      exact not_homotopic_euclideanHopfMap_comp_of_sphereDegree_eq_neg_one hd₁ hhom
    · have hf₂_ref : f₂.Homotopic euclideanSphere2Reflect :=
        (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by decide : 1 ≤ 2)).2
          (hd₂.trans sphereDegree_euclideanSphere2Reflect.symm)
      have hstep : (TauCeti.euclideanHopfMap.comp f₁).Homotopic
          (euclideanSphere2Reflect.comp TauCeti.euclideanHopfMap) :=
        h.trans (hf₂_ref.comp (.refl TauCeti.euclideanHopfMap))
      have hpost : (euclideanSphere2Reflect.comp (TauCeti.euclideanHopfMap.comp f₁)).Homotopic
          (euclideanSphere2Reflect.comp
            (euclideanSphere2Reflect.comp TauCeti.euclideanHopfMap)) :=
        (ContinuousMap.Homotopic.refl euclideanSphere2Reflect).comp hstep
      have hrew_l : euclideanSphere2Reflect.comp (TauCeti.euclideanHopfMap.comp f₁) =
          TauCeti.euclideanHopfMap.comp (euclideanComplexHopfConj.comp f₁) := by
        rw [← ContinuousMap.comp_assoc, ← euclideanHopfMap_comp_euclideanComplexHopfConj,
          ContinuousMap.comp_assoc]
      have hrew_r :
          euclideanSphere2Reflect.comp
            (euclideanSphere2Reflect.comp TauCeti.euclideanHopfMap) =
          TauCeti.euclideanHopfMap := by
        rw [← ContinuousMap.comp_assoc, euclideanSphere2Reflect_comp_self, ContinuousMap.id_comp]
      rw [hrew_l, hrew_r] at hpost
      have hdeg : (euclideanComplexHopfConj.comp f₁).sphereDegree = -1 := by
        rw [ContinuousMap.sphereDegree_comp, sphereDegree_euclideanComplexHopfConj, hd₁, one_mul]
      exact not_homotopic_euclideanHopfMap_comp_of_sphereDegree_eq_neg_one hdeg hpost

end ComplexHopfCommutation

/-! ### 6. General degree-zero and degree-one homotopy commutation on spheres -/

section SphereDegreeCommutation

/-- Any continuous map $g \colon S(E) \to S(F)$ between unit spheres of dimension $\ge 1$
($2 \le \dim_{\mathbb{R}} E, \dim_{\mathbb{R}} F$) commutes up to homotopy with any pair of
degree-$0$ self-maps $f_1 \colon S(E) \to S(E)$ and $f_2 \colon S(F) \to S(F)$. -/
theorem homotopic_comp_of_sphereDegree_eq_zero
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (hE : 2 ≤ Module.finrank ℝ E) (hF : 2 ≤ Module.finrank ℝ F)
    (g : C(sphere (0 : E) 1, sphere (0 : F) 1))
    {f₁ : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    {f₂ : C(sphere (0 : F) 1, sphere (0 : F) 1)}
    (hf₁ : f₁.sphereDegree = 0) (hf₂ : f₂.sphereDegree = 0) :
    (g.comp f₁).Homotopic (f₂.comp g) := by
  obtain ⟨c₁, hc₁⟩ := (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero hE).2 hf₁
  obtain ⟨c₂, hc₂⟩ := (ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero hF).2 hf₂
  have hl : (g.comp f₁).Homotopic (ContinuousMap.const _ (g c₁)) :=
    (ContinuousMap.Homotopic.refl g).comp hc₁
  have hr : (f₂.comp g).Homotopic (ContinuousMap.const _ c₂) := hc₂.comp (.refl g)
  have hrank : 1 < Module.rank ℝ F := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ F)
  have : PathConnectedSpace (sphere (0 : F) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  let γ := PathConnectedSpace.somePath (g c₁) c₂
  have hconst : (ContinuousMap.const (sphere (0 : E) 1) (g c₁)).Homotopic
      (ContinuousMap.const _ c₂) :=
    ⟨⟨⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩, fun _ ↦ γ.source, fun _ ↦ γ.target⟩⟩
  exact hl.trans (hconst.trans hr.symm)

/-- Any continuous map $g \colon S(E) \to S(F)$ between unit spheres of dimension $\ge 1$
($2 \le \dim_{\mathbb{R}} E, \dim_{\mathbb{R}} F$) commutes up to homotopy with any pair of
degree-$1$ self-maps $f_1 \colon S(E) \to S(E)$ and $f_2 \colon S(F) \to S(F)$. -/
theorem homotopic_comp_of_sphereDegree_eq_one
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
    (hE : 2 ≤ Module.finrank ℝ E) (hF : 2 ≤ Module.finrank ℝ F)
    (g : C(sphere (0 : E) 1, sphere (0 : F) 1))
    {f₁ : C(sphere (0 : E) 1, sphere (0 : E) 1)}
    {f₂ : C(sphere (0 : F) 1, sphere (0 : F) 1)}
    (hf₁ : f₁.sphereDegree = 1) (hf₂ : f₂.sphereDegree = 1) :
    (g.comp f₁).Homotopic (f₂.comp g) := by
  have hc₁ : f₁.Homotopic (ContinuousMap.id _) :=
    (ContinuousMap.homotopic_iff_sphereDegree_eq hE).2
      (hf₁.trans ContinuousMap.sphereDegree_id.symm)
  have hc₂ : f₂.Homotopic (ContinuousMap.id _) :=
    (ContinuousMap.homotopic_iff_sphereDegree_eq hF).2
      (hf₂.trans ContinuousMap.sphereDegree_id.symm)
  exact ((ContinuousMap.Homotopic.refl g).comp hc₁).trans (hc₂.comp (.refl g)).symm

end SphereDegreeCommutation

end PaperLib.AlgebraicTopology.Sphere

end
