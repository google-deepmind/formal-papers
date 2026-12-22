module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Optimization.Combinatorial.RobustNetworkDesign

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Polyhedron.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Alternative

/-!
# Robust Network Design: Polyhedrality and Strong Lagrange Duality

This module proves that the feasible capacity reservation sets under dynamic, static (oblivious),
and restricted-path routing are finite-dimensional matrix polyhedra for any finitely generated
demand polytope, and establishes primal attainment, strong Lagrange duality between minimum
congestion and the weighted-simplex linear reservation cost problem, exact cutting-plane
approximation bounds, and the duality transfer of static-vs-dynamic congestion gaps to linear
reservation costs.

## Main definitions

* `PaperLib.RobustNetwork.IsMatrixPolyhedron`: a finite matrix inequality system `{u | M *ᵥ u ≤ r}`.
* `PaperLib.RobustNetwork.minCongestion`, `PaperLib.RobustNetwork.minLinearCost`: minimum
  congestion and minimum linear reservation cost objectives.
* `PaperLib.RobustNetwork.congestionSimplex`: the weighted dual multiplier simplex
  `{lam ≥ 0 | ∑ e, lam e * c e = 1}`.

## Main results

* `PaperLib.RobustNetwork.isMatrixPolyhedron_dynCapSet_of_convexHull`,
  `PaperLib.RobustNetwork.isMatrixPolyhedron_statCapSet_of_convexHull`,
  `PaperLib.RobustNetwork.isMatrixPolyhedron_pathCapSet_of_convexHull`: polyhedrality of dynamic,
  static, and restricted-path feasible reservation sets.
* `PaperLib.RobustNetwork.exists_finite_convexHull_of_bounded_projection`: Weyl–Minkowski for
  bounded extended-formulation polyhedra.
* `PaperLib.RobustNetwork.exists_eq_minLinearCost`,
  `PaperLib.RobustNetwork.exists_eq_minCongestion`: primal attainment via Farkas' lemma.
* `PaperLib.RobustNetwork.exists_dual_eq_minCongestion`: strong Lagrange duality.
* `PaperLib.RobustNetwork.cutting_plane_approx_bounds`: exact approximation bounds for a
  cutting-plane fixed point under an approximate linear-cost oracle.
* `PaperLib.RobustNetwork.exists_linearCost_gap_of_congestion_gap`: duality transfer from a
  static-vs-dynamic congestion gap to strictly positive linear edge costs.

## References

* C. Chekuri, *Routing and network design with robustness to changing or uncertain traffic
  demands*, ACM SIGACT News 38(3) (2007), 106–129.
* W. Ben-Ameur and H. Kerivin, *Routing of uncertain traffic demands*, Optimization and
  Engineering 6(3) (2005), 283–313.
* M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1988.
-/

public section

namespace PaperLib

namespace RobustNetwork

open Finset Matrix
open scoped Pointwise

/-! ### 1. Polyhedrality of capacity sets via Fourier–Motzkin elimination -/

section Polyhedrality

variable {E : Type*} [Fintype E]

private lemma submatrix_id_mulVec {m k n : Type*} [Fintype n] (M : Matrix m n ℝ) (f : k → m)
    (u : n → ℝ) (i : k) : (M.submatrix f id *ᵥ u) i = (M *ᵥ u) (f i) := by
  simp [mulVec, dotProduct]

private lemma sum_ite_mul {H : Type*} [Fintype H] [DecidableEq H]
    (h : H) (g : E → ℝ) (f : H → E → ℝ) :
    (∑ h' : H, ∑ e : E, (if h' = h then g e else 0) * f h' e) = ∑ e : E, g e * f h e := by
  rw [Finset.sum_eq_single h]
  · simp
  · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
  · intro hm; exact (hm (Finset.mem_univ h)).elim

/-- A set `U ⊆ E → ℝ` is a finite-dimensional convex polyhedron cut out by a finite matrix
inequality `M *ᵥ u ≤ r`. -/
def IsMatrixPolyhedron (U : Set (E → ℝ)) : Prop :=
  ∃ (m : ℕ) (M : Matrix (Fin m) E ℝ) (r : Fin m → ℝ), U = {u | M *ᵥ u ≤ r}

theorem isMatrixPolyhedron_iff {U : Set (E → ℝ)} :
    IsMatrixPolyhedron U ↔
      ∃ (m : ℕ) (M : Matrix (Fin m) E ℝ) (r : Fin m → ℝ), U = {u | M *ᵥ u ≤ r} :=
  Iff.rfl

theorem IsMatrixPolyhedron.isClosed {U : Set (E → ℝ)} (hU : IsMatrixPolyhedron U) :
    IsClosed U := by
  obtain ⟨m, M, r, rfl⟩ := hU
  have heq : {u : E → ℝ | M *ᵥ u ≤ r} = ⋂ i : Fin m, {u : E → ℝ | (M *ᵥ u) i ≤ r i} := by
    ext u; simp [Pi.le_def]
  rw [heq]
  refine isClosed_iInter fun i => isClosed_le ?_ continuous_const
  simp only [mulVec, dotProduct]
  fun_prop

theorem IsMatrixPolyhedron.convex {U : Set (E → ℝ)} (hU : IsMatrixPolyhedron U) :
    Convex ℝ U := by
  obtain ⟨m, M, r, rfl⟩ := hU
  intro u hu v hv a b ha hb hab i
  have hlin : (M *ᵥ (a • u + b • v)) i = a * (M *ᵥ u) i + b * (M *ᵥ v) i := by
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hlin]
  calc a * (M *ᵥ u) i + b * (M *ᵥ v) i
      ≤ a * r i + b * r i := add_le_add (mul_le_mul_of_nonneg_left (hu i) ha)
        (mul_le_mul_of_nonneg_left (hv i) hb)
    _ = r i := by rw [← add_mul, hab, one_mul]

theorem IsMatrixPolyhedron.inter {U₁ U₂ : Set (E → ℝ)}
    (h₁ : IsMatrixPolyhedron U₁) (h₂ : IsMatrixPolyhedron U₂) :
    IsMatrixPolyhedron (U₁ ∩ U₂) := by
  obtain ⟨m₁, M₁, r₁, rfl⟩ := h₁
  obtain ⟨m₂, M₂, r₂, rfl⟩ := h₂
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  refine ⟨m₁ + m₂, (Matrix.fromRows M₁ M₂).submatrix e.symm id,
    (Sum.elim r₁ r₂) ∘ e.symm, ?_⟩
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.le_def,
    submatrix_id_mulVec, Function.comp_apply]
  constructor
  · intro ⟨h1, h2⟩ i
    rcases hi : e.symm i with i₁ | i₂
    · simpa [mulVec, dotProduct] using h1 i₁
    · simpa [mulVec, dotProduct] using h2 i₂
  · intro h
    constructor
    · intro i₁
      have := h (e (.inl i₁))
      simpa [mulVec, dotProduct] using this
    · intro i₂
      have := h (e (.inr i₂))
      simpa [mulVec, dotProduct] using this

theorem IsMatrixPolyhedron.iInter {ι : Type*} [Finite ι] {U : ι → Set (E → ℝ)}
    (hU : ∀ i, IsMatrixPolyhedron (U i)) : IsMatrixPolyhedron (⋂ i, U i) := by
  classical
  have := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι, IsMatrixPolyhedron (⋂ i ∈ s, U i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, Matrix.of fun i => i.elim0, Fin.elim0, ?_⟩
      ext u; simp
    | insert a s ha ih =>
      rw [Finset.set_biInter_insert]
      exact (hU a).inter ih
  simpa using hfin Finset.univ

/-- The nonnegative orthant `{u : E → ℝ | ∀ e, 0 ≤ u e}` is a matrix polyhedron. -/
theorem isMatrixPolyhedron_nonneg : IsMatrixPolyhedron {u : E → ℝ | ∀ e, 0 ≤ u e} := by
  classical
  let eq : E ≃ Fin (Fintype.card E) := Fintype.equivFin E
  refine ⟨Fintype.card E, -(1 : Matrix E E ℝ).submatrix eq.symm id, 0, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, neg_mulVec, neg_nonpos, Pi.le_def, submatrix_id_mulVec, one_mulVec]
  exact ⟨fun h i => h (eq.symm i), fun h e => by simpa using h (eq e)⟩

private lemma isConvexPolyhedron_of_matrixPolyhedron {ι : Type*} [Finite ι]
    (M : Matrix ι E ℝ) (r : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {u : E → ℝ | M *ᵥ u ≤ r} := by
  let g : ι → ((E → ℝ) →ᴬ[ℝ] ℝ) := fun i =>
    (LinearMap.toContinuousLinearMap
      ((LinearMap.proj i).comp (Matrix.mulVecLin M))).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (E → ℝ) (r i)
  convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
  ext u
  simp [g, Pi.le_def]

private lemma isMatrixPolyhedron_of_isConvexPolyhedron {U : Set (E → ℝ)}
    (hU : TauCeti.IsConvexPolyhedron U) : IsMatrixPolyhedron U := by
  classical
  obtain ⟨m, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hU
  let M : Matrix (Fin m) E ℝ := Matrix.of fun i e => (g i).linear (Pi.single e (1 : ℝ))
  let r : Fin m → ℝ := fun i => -(g i 0)
  refine ⟨m, M, r, ?_⟩
  ext u
  simp only [Set.mem_ofPred_eq, Pi.le_def]
  refine forall_congr' fun i => ?_
  have hu : u = ∑ e : E, u e • Pi.single e (1 : ℝ) := by
    ext e'; simp [Finset.sum_apply, Pi.single_apply]
  have hgu : g i u = (M *ᵥ u) i - r i := by
    have h1 : g i u = (g i).linear u + g i 0 := by
      have h0 := (g i).toAffineMap.map_vadd (0 : E → ℝ) u
      simpa only [vadd_eq_add, add_zero, ContinuousAffineMap.coe_toAffineMap] using h0
    rw [h1]
    conv_lhs => rw [hu]
    simp [M, r, mulVec, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm, sub_neg_eq_add]
  rw [hgu, sub_nonpos]

/-- Projection of a finite matrix inequality system `A x + B y ≤ b` onto `y` is a matrix
polyhedron (via Minkowski–Weyl). -/
theorem isMatrixPolyhedron_exists_add_mulVec_le {ι κ : Type*} [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix ι E ℝ) (b : ι → ℝ) :
    IsMatrixPolyhedron {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} := by
  classical
  let g : ι → (((κ → ℝ) × (E → ℝ)) →ᴬ[ℝ] ℝ) := fun i =>
    (LinearMap.toContinuousLinearMap
      (((LinearMap.proj i).comp (Matrix.mulVecLin A)).comp (LinearMap.fst ℝ (κ → ℝ) (E → ℝ)) +
        ((LinearMap.proj i).comp (Matrix.mulVecLin B)).comp
          (LinearMap.snd ℝ (κ → ℝ) (E → ℝ)))).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ ((κ → ℝ) × (E → ℝ)) (b i)
  have hS : TauCeti.IsConvexPolyhedron {p : (κ → ℝ) × (E → ℝ) | A *ᵥ p.1 + B *ᵥ p.2 ≤ b} := by
    convert TauCeti.isConvexPolyhedron_setOf_forall g using 1
    ext p
    simp [g, Pi.le_def]
  obtain ⟨P, D, hPD⟩ := TauCeti.isConvexPolyhedron_iff_convexHull_add_hull.mp hS
  let π : ((κ → ℝ) × (E → ℝ)) →ₗ[ℝ] (E → ℝ) := LinearMap.snd ℝ (κ → ℝ) (E → ℝ)
  have himg : {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} =
      convexHull ℝ ((P.image π : Finset (E → ℝ)) : Set (E → ℝ)) +
        (PointedCone.hull ℝ ((D.image π : Finset (E → ℝ)) : Set (E → ℝ)) : Set (E → ℝ)) := by
    have hproj : {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} =
        π '' {p : (κ → ℝ) × (E → ℝ) | A *ᵥ p.1 + B *ᵥ p.2 ≤ b} := by
      ext u; simp [π]
    have hadd : ∀ s t : Set ((κ → ℝ) × (E → ℝ)), π '' (s + t) = π '' s + π '' t :=
      fun _ _ => Set.image_add (m := π.toAddMonoidHom)
    rw [hproj, hPD, hadd, Finset.coe_image, Finset.coe_image]
    congr 1
    · exact π.toAffineMap.image_convexHull (P : Set _)
    · exact congrArg SetLike.coe (Submodule.map_span (π.restrictScalars NNReal) (D : Set _))
  exact isMatrixPolyhedron_of_isConvexPolyhedron
    (TauCeti.isConvexPolyhedron_iff_convexHull_add_hull.mpr ⟨P.image π, D.image π, himg⟩)

/-- Single-demand dynamic routability defines a matrix polyhedron. -/
theorem isMatrixPolyhedron_isDynRoutable {V H : Type*} [Finite V] [Fintype H] [DecidableEq V]
    (N : Network V E H) (d : H → ℝ) :
    IsMatrixPolyhedron {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsDynRoutable N u d} := by
  classical
  have := Fintype.ofFinite V
  let κ := (H × E) ⊕ (H × E)
  let ι := κ ⊕ (H × V) ⊕ (H × V) ⊕ E ⊕ E
  let A : Matrix ι κ ℝ := Matrix.of fun i j =>
    match i, j with
    | .inl j', j => if j' = j then -1 else 0
    | .inr (.inl ⟨h, v⟩), .inl ⟨h', e⟩ =>
        if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0) else 0
    | .inr (.inl ⟨h, v⟩), .inr ⟨h', e⟩ =>
        if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inl ⟨h', e⟩ =>
        if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inr ⟨h', e⟩ =>
        if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0) else 0
    | .inr (.inr (.inr (.inl e))), .inl ⟨_, e'⟩ => if e' = e then 1 else 0
    | .inr (.inr (.inr (.inl e))), .inr ⟨_, e'⟩ => if e' = e then 1 else 0
    | .inr (.inr (.inr (.inr _))), _ => 0
  let B : Matrix ι E ℝ := Matrix.of fun i e =>
    match i with
    | .inr (.inr (.inr (.inl e'))) => if e' = e then -1 else 0
    | .inr (.inr (.inr (.inr e'))) => if e' = e then -1 else 0
    | _ => 0
  let b : ι → ℝ := fun i =>
    match i with
    | .inl _ => 0
    | .inr (.inl ⟨h, v⟩) =>
        (if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0)
    | .inr (.inr (.inl ⟨h, v⟩)) =>
        -((if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0))
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr _))) => 0
  have hproj := isMatrixPolyhedron_exists_add_mulVec_le A B b
  have heq : {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsDynRoutable N u d} =
      {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} := by
    ext u
    simp only [Set.mem_ofPred_eq, isDynRoutable_iff]
    constructor
    · rintro ⟨hu0, f, hf⟩
      refine ⟨Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2), fun i => ?_⟩
      rcases i with (⟨h, e⟩ | ⟨h, e⟩) | ⟨h, v⟩ | ⟨h, v⟩ | e | e
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2) j) = -f.fwd h e := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have h2 : (∑ e' : E, (0 : ℝ) * u e') = 0 := by simp
        rw [h1, h2, add_zero]
        linarith [f.fwd_nonneg h e]
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2) j) = -f.bwd h e := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have h2 : (∑ e' : E, (0 : ℝ) * u e') = 0 := by simp
        rw [h1, h2, add_zero]
        linarith [f.bwd_nonneg h e]
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e : E,
            (if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0) else 0) * f.fwd h' e) +
          (∑ h' : H, ∑ e : E,
            (if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) else 0) * f.bwd h' e) =
          ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (f.fwd h e - f.bwd h e) := by
          rw [Finset.sum_eq_single h, Finset.sum_eq_single h]
          · simp only [↓reduceIte, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
          · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
          · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, f.conserve h v]
        simp
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e : E,
            (if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) else 0) * f.fwd h' e) +
          (∑ h' : H, ∑ e : E,
            (if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0) else 0) * f.bwd h' e) =
          -(∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (f.fwd h e - f.bwd h e)) := by
          rw [Finset.sum_eq_single h, Finset.sum_eq_single h]
          · simp only [↓reduceIte, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
          · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
          · intro h' _ hh'; exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, f.conserve h v]
        simp
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e' : E, (if e' = e then (1 : ℝ) else 0) * f.fwd h' e') +
          (∑ h' : H, ∑ e' : E, (if e' = e then (1 : ℝ) else 0) * f.bwd h' e') =
            f.edgeLoad e := by
          rw [RoutingFlow.edgeLoad_eq_sum]
          simp [Finset.sum_add_distrib]
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h1, h2]
        linarith [hf e]
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ j : κ, (0 : ℝ) *
            Sum.elim (fun p => f.fwd p.1 p.2) (fun p => f.bwd p.1 p.2) j) = 0 := by simp
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h1, h2, zero_add]
        linarith [hu0 e]
    · rintro ⟨x, hx⟩
      have hfwd_nn (h : H) (e : E) : 0 ≤ x (.inl (h, e)) := by
        have h0 := hx (.inl (.inl (h, e)))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply] at h0
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) * x j) =
            -x (.inl (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0
        simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
        linarith
      have hbwd_nn (h : H) (e : E) : 0 ≤ x (.inr (h, e)) := by
        have h0 := hx (.inl (.inr (h, e)))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply] at h0
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) * x j) =
            -x (.inr (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0
        simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
        linarith
      have hcon (h : H) (v : V) :
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (if N.commSrc h = v then d h else 0) - (if N.commDst h = v then d h else 0) := by
        have hle := hx (.inr (.inl (h, v)))
        have hge := hx (.inr (.inr (.inl (h, v))))
        dsimp only [κ] at hle hge
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
          add_zero] at hle hge
        rw [sum_ite_mul h (fun e => (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) (fun h' e => x (.inl (h', e))),
            sum_ite_mul h (fun e => -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0))) (fun h' e => x (.inr (h', e)))] at hle
        rw [sum_ite_mul h (fun e => -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0))) (fun h' e => x (.inl (h', e))),
            sum_ite_mul h (fun e => (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) (fun h' e => x (.inr (h', e)))] at hge
        have he1 : (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inl (h, e))) +
          (∑ e : E, -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        have he2 : -(∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (∑ e : E, -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inl (h, e))) +
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        linarith
      refine ⟨fun e => ?_, ⟨⟨fun h e => x (.inl (h, e)), fun h e => x (.inr (h, e)),
        hfwd_nn, hbwd_nn, hcon⟩, fun e => ?_⟩⟩
      · have h0 := hx (.inr (.inr (.inr (.inr e))))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at h0
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2] at h0
        linarith
      · have h0 := hx (.inr (.inr (.inr (.inl e))))
        dsimp only [κ] at h0
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
        have h1 : (∑ h' : H, ∑ e' : E, (if e' = e then (1 : ℝ) else 0) * x (.inl (h', e'))) +
          (∑ h' : H, ∑ e' : E, (if e' = e then (1 : ℝ) else 0) * x (.inr (h', e'))) =
            ∑ h' : H, (x (.inl (h', e)) + x (.inr (h', e))) := by
          simp [Finset.sum_add_distrib]
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h1, h2] at h0
        rw [RoutingFlow.edgeLoad_eq_sum]
        linarith
  exact heq.symm ▸ hproj

/-- **Polyhedrality of `dynCapSet`**: if `D` is the convex hull of a finite set `S`, then
`dynCapSet N D` is a matrix polyhedron. -/
theorem isMatrixPolyhedron_dynCapSet_of_convexHull {V H : Type*} [Finite V] [Fintype H]
    [DecidableEq V] (N : Network V E H) {S : Set (H → ℝ)} (hS : S.Finite) :
    IsMatrixPolyhedron (dynCapSet N (convexHull ℝ S)) := by
  have : Finite S := hS.to_subtype
  have heq : dynCapSet N (convexHull ℝ S) =
      {u : E → ℝ | ∀ e, 0 ≤ u e} ∩
        ⋂ d : S, {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsDynRoutable N u d.val} := by
    ext u
    rw [mem_dynCapSet_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨hu0, h⟩
      exact ⟨hu0, fun d hd => ⟨hu0, h d (subset_convexHull ℝ S hd)⟩⟩
    · rintro ⟨hu0, h⟩
      exact ⟨hu0, convexHull_min (fun s hs => (h s hs).2) (convex_isDynRoutable N u)⟩
  rw [heq]
  exact isMatrixPolyhedron_nonneg.inter
    (IsMatrixPolyhedron.iInter fun d => isMatrixPolyhedron_isDynRoutable N d.val)

/-- **Polyhedrality of `statCapSet`**: if `D` is the convex hull of a finite set `S`, then
`statCapSet N D` is a matrix polyhedron. -/
theorem isMatrixPolyhedron_statCapSet_of_convexHull {V H : Type*} [Finite V] [Fintype H]
    [DecidableEq V] (N : Network V E H) {S : Set (H → ℝ)} (hS : S.Finite) :
    IsMatrixPolyhedron (statCapSet N (convexHull ℝ S)) := by
  classical
  have := Fintype.ofFinite V
  have : Fintype S := hS.fintype
  let κ := (H × E) ⊕ (H × E)
  let ι := κ ⊕ (H × V) ⊕ (H × V) ⊕ (S × E) ⊕ E
  let A : Matrix ι κ ℝ := Matrix.of fun i j =>
    match i, j with
    | .inl j', j => if j' = j then -1 else 0
    | .inr (.inl ⟨h, v⟩), .inl ⟨h', e⟩ =>
        if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0) else 0
    | .inr (.inl ⟨h, v⟩), .inr ⟨h', e⟩ =>
        if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inl ⟨h', e⟩ =>
        if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0)) else 0
    | .inr (.inr (.inl ⟨h, v⟩)), .inr ⟨h', e⟩ =>
        if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
          (if N.edgeDst e = v then 1 else 0) else 0
    | .inr (.inr (.inr (.inl ⟨d, e⟩))), .inl ⟨h', e'⟩ => if e' = e then d.val h' else 0
    | .inr (.inr (.inr (.inl ⟨d, e⟩))), .inr ⟨h', e'⟩ => if e' = e then d.val h' else 0
    | .inr (.inr (.inr (.inr _))), _ => 0
  let B : Matrix ι E ℝ := Matrix.of fun i e =>
    match i with
    | .inr (.inr (.inr (.inl ⟨_, e'⟩))) => if e' = e then -1 else 0
    | .inr (.inr (.inr (.inr e'))) => if e' = e then -1 else 0
    | _ => 0
  let b : ι → ℝ := fun i =>
    match i with
    | .inl _ => 0
    | .inr (.inl ⟨h, v⟩) =>
        (if N.commSrc h = v then (1 : ℝ) else 0) - (if N.commDst h = v then 1 else 0)
    | .inr (.inr (.inl ⟨h, v⟩)) =>
        -((if N.commSrc h = v then (1 : ℝ) else 0) - (if N.commDst h = v then 1 else 0))
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr _))) => 0
  have hproj := isMatrixPolyhedron_exists_add_mulVec_le A B b
  have heq : statCapSet N (convexHull ℝ S) =
      {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} := by
    ext u
    rw [mem_statCapSet_iff]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu0, x, hx⟩
      refine ⟨Sum.elim (fun p => x.fwd p.1 p.2) (fun p => x.bwd p.1 p.2), fun i => ?_⟩
      rcases i with (⟨h, e⟩ | ⟨h, e⟩) | ⟨h, v⟩ | ⟨h, v⟩ | ⟨d, e⟩ | e
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => x.fwd p.1 p.2) (fun p => x.bwd p.1 p.2) j) = -x.fwd h e := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        linarith [x.fwd_nonneg h e]
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) *
            Sum.elim (fun p => x.fwd p.1 p.2) (fun p => x.bwd p.1 p.2) j) = -x.bwd h e := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        linarith [x.bwd_nonneg h e]
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e : E,
            (if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0) else 0) * x.fwd h' e) +
          (∑ h' : H, ∑ e : E,
            (if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) else 0) * x.bwd h' e) =
          ∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x.fwd h e - x.bwd h e) := by
          rw [Finset.sum_eq_single h, Finset.sum_eq_single h]
          · simp only [↓reduceIte, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
          · intro h' _ hh'
            exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
          · intro h' _ hh'
            exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, x.conserve h v]
        simp
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e : E,
            (if h' = h then -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) else 0) * x.fwd h' e) +
          (∑ h' : H, ∑ e : E,
            (if h' = h then (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0) else 0) * x.bwd h' e) =
          -(∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x.fwd h e - x.bwd h e)) := by
          rw [Finset.sum_eq_single h, Finset.sum_eq_single h]
          · simp only [↓reduceIte, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
          · intro h' _ hh'
            exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
          · intro h' _ hh'
            exact Finset.sum_eq_zero fun e _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, x.conserve h v]
        simp
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
        have h1 : (∑ h' : H, ∑ e' : E, (if e' = e then d.val h' else 0) * x.fwd h' e') +
          (∑ h' : H, ∑ e' : E, (if e' = e then d.val h' else 0) * x.bwd h' e') =
            ∑ h' : H, d.val h' * (x.fwd h' e + x.bwd h' e) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h' _ => by ring
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h1, h2]
        have hstat := (isStatRoutableBy_iff.mp (hx d.val (subset_convexHull ℝ S d.property))) e
        linarith
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2]
        linarith [hu0 e]
    · rintro ⟨x, hx⟩
      have hfwd_nn (h : H) (e : E) : 0 ≤ x (.inl (h, e)) := by
        have h0 := hx (.inl (.inl (h, e)))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply] at h0
        have h1 : (∑ j : κ, (if Sum.inl (h, e) = j then (-1 : ℝ) else 0) * x j) =
            -x (.inl (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inl (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0
        simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
        linarith
      have hbwd_nn (h : H) (e : E) : 0 ≤ x (.inr (h, e)) := by
        have h0 := hx (.inl (.inr (h, e)))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply] at h0
        have h1 : (∑ j : κ, (if Sum.inr (h, e) = j then (-1 : ℝ) else 0) * x j) =
            -x (.inr (h, e)) := by
          rw [Finset.sum_eq_single (Sum.inr (h, e))]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0
        simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
        linarith
      have hcon (h : H) (v : V) :
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (if N.commSrc h = v then (1 : ℝ) else 0) - (if N.commDst h = v then 1 else 0) := by
        have hle := hx (.inr (.inl (h, v)))
        have hge := hx (.inr (.inr (.inl (h, v))))
        dsimp only [κ] at hle hge
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero,
          add_zero] at hle hge
        rw [sum_ite_mul h (fun e => (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) (fun h' e => x (.inl (h', e))),
            sum_ite_mul h (fun e => -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0))) (fun h' e => x (.inr (h', e)))] at hle
        rw [sum_ite_mul h (fun e => -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0))) (fun h' e => x (.inl (h', e))),
            sum_ite_mul h (fun e => (if N.edgeSrc e = v then (1 : ℝ) else 0) -
              (if N.edgeDst e = v then 1 else 0)) (fun h' e => x (.inr (h', e)))] at hge
        have he1 : (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inl (h, e))) +
          (∑ e : E, -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        have he2 : -(∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * (x (.inl (h, e)) - x (.inr (h, e)))) =
          (∑ e : E, -((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inl (h, e))) +
          (∑ e : E, ((if N.edgeSrc e = v then (1 : ℝ) else 0) -
            (if N.edgeDst e = v then 1 else 0)) * x (.inr (h, e))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        linarith
      let tpl : StaticTemplate N :=
        ⟨fun h e => x (.inl (h, e)), fun h e => x (.inr (h, e)), hfwd_nn, hbwd_nn, hcon⟩
      have hconv : Convex ℝ {d : H → ℝ | IsStatRoutableBy N tpl u d} := by
        intro d₁ hd₁ d₂ hd₂ a b ha hb hab
        rw [Set.mem_ofPred_eq, isStatRoutableBy_iff] at hd₁ hd₂ ⊢
        intro e
        have hl : (∑ h : H, (a * d₁ h + b * d₂ h) * (tpl.fwd h e + tpl.bwd h e)) =
            a * (∑ h : H, d₁ h * (tpl.fwd h e + tpl.bwd h e)) +
            b * (∑ h : H, d₂ h * (tpl.fwd h e + tpl.bwd h e)) := by
          simp only [Finset.mul_sum]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h _ => by ring
        change (∑ h : H, (a * d₁ h + b * d₂ h) * (tpl.fwd h e + tpl.bwd h e)) ≤ u e
        rw [hl]
        calc a * (∑ h : H, d₁ h * (tpl.fwd h e + tpl.bwd h e)) +
              b * (∑ h : H, d₂ h * (tpl.fwd h e + tpl.bwd h e))
            ≤ a * u e + b * u e := add_le_add (mul_le_mul_of_nonneg_left (hd₁ e) ha)
              (mul_le_mul_of_nonneg_left (hd₂ e) hb)
          _ = u e := by rw [← add_mul, hab, one_mul]
      refine ⟨fun e => ?_, tpl,
        convexHull_min (fun d hd => isStatRoutableBy_iff.mpr fun e => ?_) hconv⟩
      · have h0 := hx (.inr (.inr (.inr (.inr e))))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at h0
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2] at h0
        linarith
      · have h0 := hx (.inr (.inr (.inr (.inl ⟨⟨d, hd⟩, e⟩))))
        dsimp only [κ] at h0
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sum_type, Fintype.sum_prod_type] at h0
        have h1 : (∑ h' : H, ∑ e' : E, (if e' = e then d h' else 0) * x (.inl (h', e'))) +
          (∑ h' : H, ∑ e' : E, (if e' = e then d h' else 0) * x (.inr (h', e'))) =
            ∑ h' : H, d h' * (tpl.fwd h' e + tpl.bwd h' e) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun h' _ => by dsimp [tpl]; ring
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h1, h2] at h0
        linarith
  exact heq.symm ▸ hproj

/-- Single-demand restricted-path routability defines a matrix polyhedron. -/
theorem isMatrixPolyhedron_isPathRoutable {V H : Type*} [Fintype H] [DecidableEq E]
    (N : Network V E H) (paths : H → List (List (E × Bool))) (d : H → ℝ) :
    IsMatrixPolyhedron {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsPathRoutable N paths u d} := by
  classical
  let κ := Sigma fun h : H => Fin (paths h).length
  let ι := κ ⊕ H ⊕ H ⊕ E ⊕ E
  let A : Matrix ι κ ℝ := Matrix.of fun i j =>
    match i, j with
    | .inl j', j => if j' = j then -1 else 0
    | .inr (.inl h), ⟨h', _⟩ => if h' = h then 1 else 0
    | .inr (.inr (.inl h)), ⟨h', _⟩ => if h' = h then -1 else 0
    | .inr (.inr (.inr (.inl e))), ⟨h', p⟩ => (pathEdgeCount ((paths h')[p]) e : ℝ)
    | .inr (.inr (.inr (.inr _))), _ => 0
  let B : Matrix ι E ℝ := Matrix.of fun i e =>
    match i with
    | .inr (.inr (.inr (.inl e'))) => if e' = e then -1 else 0
    | .inr (.inr (.inr (.inr e'))) => if e' = e then -1 else 0
    | _ => 0
  let b : ι → ℝ := fun i =>
    match i with
    | .inl _ => 0
    | .inr (.inl h) => d h
    | .inr (.inr (.inl h)) => -d h
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr _))) => 0
  have hproj := isMatrixPolyhedron_exists_add_mulVec_le A B b
  have heq : {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsPathRoutable N paths u d} =
      {u : E → ℝ | ∃ x : κ → ℝ, A *ᵥ x + B *ᵥ u ≤ b} := by
    ext u
    simp only [Set.mem_ofPred_eq, isPathRoutable_iff]
    constructor
    · rintro ⟨hu0, w, hw0, hwsum, hcap⟩
      refine ⟨fun j => w j.1 j.2, fun i => ?_⟩
      rcases i with j | h | h | e | e
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply]
        have h1 : (∑ k : κ, (if j = k then (-1 : ℝ) else 0) * w k.1 k.2) = -w j.1 j.2 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1]
        simp only [zero_mul, Finset.sum_const_zero, add_zero]
        linarith [hw0 j.1 j.2]
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sigma, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : (∑ h' : H, ∑ p : Fin (paths h').length,
            if h' = h then w h' p else 0) = ∑ p : Fin (paths h).length, w h p := by
          rw [Finset.sum_eq_single h]
          · simp
          · intro h' _ hh'; exact Finset.sum_eq_zero fun p _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, hwsum h]
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sigma, ite_mul, neg_one_mul, zero_mul, Finset.sum_const_zero, add_zero]
        have h1 : (∑ h' : H, ∑ p : Fin (paths h').length,
            if h' = h then -w h' p else 0) = -(∑ p : Fin (paths h).length, w h p) := by
          rw [Finset.sum_eq_single h]
          · simp [Finset.sum_neg_distrib]
          · intro h' _ hh'; exact Finset.sum_eq_zero fun p _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [h1, hwsum h]
      · dsimp only [κ]
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply, Fintype.sum_sigma]
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2]
        have h1 : (∑ h : H, ∑ p : Fin (paths h).length,
            (pathEdgeCount ((paths h)[p]) e : ℝ) * w h p) ≤ u e := by
          simpa only [mul_comm] using hcap e
        linarith
      · simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add]
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2]
        linarith [hu0 e]
    · rintro ⟨x, hx⟩
      refine ⟨fun e => ?_, fun h p => x ⟨h, p⟩, fun h p => ?_, fun h => ?_, fun e => ?_⟩
      · have h0 := hx (.inr (.inr (.inr (.inr e))))
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          zero_mul, Finset.sum_const_zero, zero_add] at h0
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2] at h0
        linarith
      · have h0 := hx (.inl ⟨h, p⟩)
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply] at h0
        have h1 : (∑ k : κ, (if (⟨h, p⟩ : κ) = k then (-1 : ℝ) else 0) * x k) = -x ⟨h, p⟩ := by
          rw [Finset.sum_eq_single ⟨h, p⟩]
          · simp
          · intro k _ hk; simp [hk.symm]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [h1] at h0
        simp only [zero_mul, Finset.sum_const_zero, add_zero] at h0
        linarith
      · have hle := hx (.inr (.inl h))
        have hge := hx (.inr (.inr (.inl h)))
        dsimp only [κ] at hle hge
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sigma, ite_mul, one_mul, neg_one_mul, zero_mul, Finset.sum_const_zero,
          add_zero] at hle hge
        have hl1 : (∑ h' : H, ∑ p : Fin (paths h').length,
            if h' = h then x ⟨h', p⟩ else 0) = ∑ p : Fin (paths h).length, x ⟨h, p⟩ := by
          rw [Finset.sum_eq_single h]
          · simp
          · intro h' _ hh'; exact Finset.sum_eq_zero fun p _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        have hg1 : (∑ h' : H, ∑ p : Fin (paths h').length,
            if h' = h then -x ⟨h', p⟩ else 0) = -(∑ p : Fin (paths h).length, x ⟨h, p⟩) := by
          rw [Finset.sum_eq_single h]
          · simp [Finset.sum_neg_distrib]
          · intro h' _ hh'; exact Finset.sum_eq_zero fun p _ => by simp [hh']
          · intro hm; exact (hm (Finset.mem_univ h)).elim
        rw [hl1] at hle
        rw [hg1] at hge
        linarith
      · have h0 := hx (.inr (.inr (.inr (.inl e))))
        dsimp only [κ] at h0
        simp only [Pi.add_apply, mulVec, dotProduct, A, B, b, Matrix.of_apply,
          Fintype.sum_sigma] at h0
        have h2 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * u e') = -u e := by simp
        rw [h2] at h0
        have h1 : (∑ h : H, ∑ p : Fin (paths h).length,
            x ⟨h, p⟩ * (pathEdgeCount ((paths h)[p]) e : ℝ)) =
          ∑ h : H, ∑ p : Fin (paths h).length,
            (pathEdgeCount ((paths h)[p]) e : ℝ) * x ⟨h, p⟩ := by
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun p _ => mul_comm _ _
        linarith
  exact heq.symm ▸ hproj

/-- **Polyhedrality of `pathCapSet`**: if `D` is the convex hull of a finite set `S`, then
`pathCapSet N paths D` is a matrix polyhedron. -/
theorem isMatrixPolyhedron_pathCapSet_of_convexHull {V H : Type*} [Fintype H]
    [DecidableEq E] (N : Network V E H) (paths : H → List (List (E × Bool)))
    {S : Set (H → ℝ)} (hS : S.Finite) :
    IsMatrixPolyhedron (pathCapSet N paths (convexHull ℝ S)) := by
  have : Finite S := hS.to_subtype
  have heq : pathCapSet N paths (convexHull ℝ S) =
      {u : E → ℝ | ∀ e, 0 ≤ u e} ∩
        ⋂ d : S, {u : E → ℝ | (∀ e, 0 ≤ u e) ∧ IsPathRoutable N paths u d.val} := by
    ext u
    rw [mem_pathCapSet_iff]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
    constructor
    · rintro ⟨hu0, h⟩
      exact ⟨hu0, fun d hd => ⟨hu0, h d (subset_convexHull ℝ S hd)⟩⟩
    · rintro ⟨hu0, h⟩
      exact ⟨hu0, convexHull_min (fun s hs => (h s hs).2) (convex_isPathRoutable N paths u)⟩
  rw [heq]
  exact isMatrixPolyhedron_nonneg.inter
    (IsMatrixPolyhedron.iInter fun d => isMatrixPolyhedron_isPathRoutable N paths d.val)

/-- Any bounded matrix polyhedron is the convex hull of a finite set (via Weyl–Minkowski). -/
theorem exists_finite_convexHull_of_bounded_matrixPolyhedron {H : Type*} [Fintype H]
    {m : ℕ} (M : Matrix (Fin m) H ℝ) (r : Fin m → ℝ)
    (hbdd : Bornology.IsBounded {d : H → ℝ | M *ᵥ d ≤ r}) :
    ∃ S : Set (H → ℝ), S.Finite ∧ {d : H → ℝ | M *ᵥ d ≤ r} = convexHull ℝ S := by
  obtain ⟨P, hP⟩ := TauCeti.isConvexPolyhedron_and_isBounded_iff_convexHull.mp
    ⟨isConvexPolyhedron_of_matrixPolyhedron M r, hbdd⟩
  exact ⟨(P : Set (H → ℝ)), P.finite_toSet, hP⟩

/-- Any bounded extended-formulation polyhedron `{d | ∃ ψ, A d + B ψ ≤ b}` is the convex hull of
a finite set of points. -/
theorem exists_finite_convexHull_of_bounded_projection {H K ι : Type*} [Fintype H] [Fintype K]
    [Finite ι] (A : Matrix ι H ℝ) (B : Matrix ι K ℝ) (b : ι → ℝ)
    (hbdd : Bornology.IsBounded {d : H → ℝ | ∃ ψ : K → ℝ, A *ᵥ d + B *ᵥ ψ ≤ b}) :
    ∃ S : Set (H → ℝ), S.Finite ∧
      {d : H → ℝ | ∃ ψ : K → ℝ, A *ᵥ d + B *ᵥ ψ ≤ b} = convexHull ℝ S := by
  have hpoly : IsMatrixPolyhedron {d : H → ℝ | ∃ ψ : K → ℝ, A *ᵥ d + B *ᵥ ψ ≤ b} := by
    simpa only [add_comm] using isMatrixPolyhedron_exists_add_mulVec_le B A b
  obtain ⟨m, M, r, hEq⟩ := hpoly
  rw [hEq] at hbdd ⊢
  exact exists_finite_convexHull_of_bounded_matrixPolyhedron M r hbdd

end Polyhedrality

/-! ### 2. Minimum congestion, linear cost, and strong Lagrange duality -/

section MinCongestion

variable {E : Type*}

/-- Minimum congestion `min { β ≥ 0 | ∃ u ∈ U, ∀ e, u e ≤ c e * β }` of capacity set `U` with
respect to positive edge capacities `c`. -/
noncomputable def minCongestion (c : E → ℝ) (U : Set (E → ℝ)) : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ u ∈ U, ∀ e, u e ≤ c e * β}

theorem minCongestion_eq_sInf (c : E → ℝ) (U : Set (E → ℝ)) :
    minCongestion c U = sInf {β : ℝ | 0 ≤ β ∧ ∃ u ∈ U, ∀ e, u e ≤ c e * β} := by rfl

@[simp]
theorem minCongestion_empty (c : E → ℝ) : minCongestion c ∅ = 0 := by
  simp [minCongestion]

theorem minCongestion_nonneg (c : E → ℝ) (U : Set (E → ℝ)) : 0 ≤ minCongestion c U :=
  Real.sInf_nonneg fun _ h => h.1

theorem minCongestion_le {c : E → ℝ} {U : Set (E → ℝ)} {β : ℝ} (hβ : 0 ≤ β)
    {u : E → ℝ} (hu : u ∈ U) (hle : ∀ e, u e ≤ c e * β) :
    minCongestion c U ≤ β :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hβ, u, hu, hle⟩

/-- Nonemptiness of the primal congestion set whenever `U` is nonempty and `c > 0`. -/
theorem primalCongestionSet_nonempty [Finite E] {c : E → ℝ} (hc : ∀ e, 0 < c e)
    {U : Set (E → ℝ)} (hUne : U.Nonempty) :
    {β : ℝ | 0 ≤ β ∧ ∃ u ∈ U, ∀ e, u e ≤ c e * β}.Nonempty := by
  have := Fintype.ofFinite E
  obtain ⟨u₀, hu₀⟩ := hUne
  by_cases hE : (Finset.univ : Finset E).Nonempty
  · refine ⟨max 0 (Finset.univ.sup' hE fun e => u₀ e / c e), le_max_left _ _, u₀, hu₀,
      fun e => ?_⟩
    have hle : u₀ e / c e ≤ max 0 (Finset.univ.sup' hE fun e => u₀ e / c e) :=
      (Finset.le_sup' (fun e => u₀ e / c e) (Finset.mem_univ e)).trans (le_max_right _ _)
    exact (div_le_iff₀ (hc e)).mp hle |>.trans_eq (mul_comm _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    refine ⟨0, le_rfl, u₀, hu₀, fun e => ?_⟩
    exact (Finset.notMem_empty e (hE ▸ Finset.mem_univ e)).elim

end MinCongestion

section Duality

variable {E : Type*} [Fintype E]

/-- Minimum linear reservation cost `min { ∑ e, lam e * u e | u ∈ U }` of capacity set `U`. -/
noncomputable def minLinearCost (lam : E → ℝ) (U : Set (E → ℝ)) : ℝ :=
  sInf ((fun u : E → ℝ => ∑ e : E, lam e * u e) '' U)

theorem minLinearCost_eq_sInf (lam : E → ℝ) (U : Set (E → ℝ)) :
    minLinearCost lam U = sInf ((fun u : E → ℝ => ∑ e : E, lam e * u e) '' U) := by rfl

@[simp]
theorem minLinearCost_empty (lam : E → ℝ) : minLinearCost lam ∅ = 0 := by
  simp [minLinearCost]

/-- The weighted dual multiplier simplex `{ lam ≥ 0 | ∑ e, lam e * c e = 1 }`. -/
def congestionSimplex (c : E → ℝ) : Set (E → ℝ) :=
  {lam | (∀ e, 0 ≤ lam e) ∧ (∑ e : E, lam e * c e) = 1}

theorem mem_congestionSimplex_iff {c lam : E → ℝ} :
    lam ∈ congestionSimplex c ↔ (∀ e, 0 ≤ lam e) ∧ (∑ e : E, lam e * c e) = 1 :=
  Iff.rfl

theorem minLinearCost_nonneg {lam : E → ℝ} (hlam : ∀ e, 0 ≤ lam e) {U : Set (E → ℝ)}
    (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e) : 0 ≤ minLinearCost lam U := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨u, hu, rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hlam e) (hU0 u hu e)

theorem minLinearCost_le {lam : E → ℝ} (hlam : ∀ e, 0 ≤ lam e) {U : Set (E → ℝ)}
    (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e) {u : E → ℝ} (hu : u ∈ U) :
    minLinearCost lam U ≤ ∑ e : E, lam e * u e := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  exact Finset.sum_nonneg fun e _ => mul_nonneg (hlam e) (hU0 v hv e)

/-- Concavity of `minLinearCost` with respect to nonnegative multiplier combinations. -/
theorem minLinearCost_convex_combo {lam₁ lam₂ : E → ℝ} (h₁ : ∀ e, 0 ≤ lam₁ e)
    (h₂ : ∀ e, 0 ≤ lam₂ e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {U : Set (E → ℝ)}
    (hUne : U.Nonempty) (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e) :
    a * minLinearCost lam₁ U + b * minLinearCost lam₂ U ≤
      minLinearCost (fun e => a * lam₁ e + b * lam₂ e) U := by
  refine le_csInf (hUne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  have hsplit : (∑ e : E, (a * lam₁ e + b * lam₂ e) * u e) =
      a * (∑ e : E, lam₁ e * u e) + b * (∑ e : E, lam₂ e * u e) := by
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsplit]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (minLinearCost_le h₁ hU0 hu) ha)
    (mul_le_mul_of_nonneg_left (minLinearCost_le h₂ hU0 hu) hb)

private lemma not_exists_mulVec_le_farkas {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (r : m → ℝ) (h : ¬∃ u : n → ℝ, M *ᵥ u ≤ r) :
    ∃ y : m → ℝ, 0 ≤ y ∧ y ᵥ* M = 0 ∧ y ⬝ᵥ r < 0 := by
  classical
  let a : Option m → (n → ℝ) × ℝ := fun o => o.elim (0, 1) fun i => (M i, r i)
  obtain ⟨w, F, hw, hsum, hF, hpos⟩ :=
    TauCeti.exists_nonneg_sum_smul_eq_zero_and_coeff_add_dual_pos_at (K := ℝ) a none
  rcases (hw none).lt_or_eq with hw0 | hw0
  · refine ⟨fun i => w (some i), fun i => hw (some i), ?_, ?_⟩
    · ext j
      have h1 := congrFun (congrArg Prod.fst hsum) j
      simpa [a, Fintype.sum_option, Prod.fst_sum, Finset.sum_apply, vecMul, dotProduct,
        mul_comm] using h1
    · have h2 := congrArg Prod.snd hsum
      simp only [a, Fintype.sum_option, Prod.snd_add, Prod.snd_sum, Prod.smul_snd,
        Option.elim_none, Option.elim_some, smul_eq_mul, mul_one, Prod.snd_zero] at h2
      simp only [Pi.zero_apply] at hw0
      change ∑ i : m, w (some i) * r i < 0
      linarith
  · exfalso
    have ht : 0 < F (0, 1) := by simpa [a, ← hw0] using hpos
    let u : n → ℝ := fun j => -(F (Pi.single j (1 : ℝ), 0)) / F (0, 1)
    refine h ⟨u, fun i => ?_⟩
    have hrep : (M i, r i) = (∑ j : n, M i j • (Pi.single j (1 : ℝ), (0 : ℝ))) +
        r i • ((0 : n → ℝ), (1 : ℝ)) := by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    have hFi : 0 ≤ F (M i, r i) := hF (some i)
    rw [hrep, map_add, map_sum, map_smul] at hFi
    have hsumF : (∑ j : n, F (M i j • (Pi.single j (1 : ℝ), (0 : ℝ)))) =
        -(F (0, 1) * (M *ᵥ u) i) := by
      simp only [map_smul, smul_eq_mul, mulVec, dotProduct, u, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [ht.ne']
    rw [hsumF, smul_eq_mul] at hFi
    nlinarith

/-- **Primal attainment for `minLinearCost`**: a nonnegative linear functional attains its minimum
on any nonempty matrix polyhedron in the nonnegative orthant (via Farkas' lemma). -/
theorem exists_eq_minLinearCost {lam : E → ℝ} (hlam : ∀ e, 0 ≤ lam e) {U : Set (E → ℝ)}
    (hUne : U.Nonempty) (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e) (hpoly : IsMatrixPolyhedron U) :
    ∃ u ∈ U, (∑ e : E, lam e * u e) = minLinearCost lam U := by
  classical
  obtain ⟨m, M, r, rfl⟩ := hpoly
  set vstar := minLinearCost lam {u | M *ᵥ u ≤ r}
  have hbdd : BddBelow ((fun u : E → ℝ => ∑ e : E, lam e * u e) '' {u | M *ᵥ u ≤ r}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.sum_nonneg fun e _ => mul_nonneg (hlam e) (hU0 u hu e)
  suffices h : ∃ u ∈ {u | M *ᵥ u ≤ r}, (∑ e : E, lam e * u e) ≤ vstar by
    obtain ⟨u, hu, hle⟩ := h
    exact ⟨u, hu, le_antisymm hle (csInf_le hbdd ⟨u, hu, rfl⟩)⟩
  by_contra hno
  let M' : Matrix (Fin m ⊕ Unit) E ℝ := Matrix.fromRows M (Matrix.of fun _ e => lam e)
  let r' : Fin m ⊕ Unit → ℝ := Sum.elim r (fun _ => vstar)
  have hinfeas : ¬∃ u : E → ℝ, M' *ᵥ u ≤ r' := by
    rintro ⟨u, hu⟩
    have hMu : M *ᵥ u ≤ r := fun i => hu (.inl i)
    have hlu : (∑ e : E, lam e * u e) ≤ vstar := by
      have := hu (.inr ())
      simpa [M', r', mulVec, dotProduct] using this
    exact hno ⟨u, hMu, hlu⟩
  obtain ⟨y, hy0, hyM', hyr'⟩ := not_exists_mulVec_le_farkas M' r' hinfeas
  let y₁ : Fin m → ℝ := fun i => y (.inl i)
  let t : ℝ := y (.inr ())
  have hy₁0 : 0 ≤ y₁ := fun i => hy0 (.inl i)
  have ht0 : 0 ≤ t := hy0 (.inr ())
  have hcol : y₁ ᵥ* M + t • lam = 0 := by
    ext e
    have h := congrFun hyM' e
    simpa [M', y₁, t, vecMul_fromRows, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      vecMul, dotProduct] using h
  have hrhs : y₁ ⬝ᵥ r + t * vstar < 0 := by
    simpa [r', y₁, t, sumElim_dotProduct_sumElim, dotProduct] using hyr'
  by_cases ht : t = 0
  · obtain ⟨u₀, hu₀⟩ := hUne
    have hyM : y₁ ᵥ* M = 0 := by simpa [ht] using hcol
    have hdot := dotProduct_le_dotProduct_of_nonneg_left hu₀ hy₁0
    rw [dotProduct_mulVec, hyM, zero_dotProduct] at hdot
    rw [ht, zero_mul, add_zero] at hrhs
    linarith
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    let δ : ℝ := (-(y₁ ⬝ᵥ r) - t * vstar) / t
    have hδ : 0 < δ := div_pos (by linarith) htpos
    have hlb : ∀ v ∈ ((fun u : E → ℝ => ∑ e : E, lam e * u e) '' {u | M *ᵥ u ≤ r}),
        vstar + δ ≤ v := by
      rintro _ ⟨u, hu, rfl⟩
      have hdot := dotProduct_le_dotProduct_of_nonneg_left hu hy₁0
      rw [dotProduct_mulVec] at hdot
      have hsum : (y₁ ᵥ* M) ⬝ᵥ u + t * (∑ e : E, lam e * u e) = 0 := by
        have hdot0 := congrArg (· ⬝ᵥ u) hcol
        rw [add_dotProduct, smul_dotProduct, zero_dotProduct] at hdot0
        simpa [dotProduct, smul_eq_mul] using hdot0
      have hkey : t * (vstar + δ) = -(y₁ ⬝ᵥ r) := by
        dsimp [δ]; field_simp [htpos.ne']; ring
      nlinarith
    have hcontra : vstar + δ ≤ vstar := le_csInf (hUne.image _) hlb
    linarith

/-- **Primal attainment for `minCongestion`**: on a nonempty matrix polyhedron with strictly
positive capacities `c`, `minCongestion c U` is attained. -/
theorem exists_eq_minCongestion {c : E → ℝ} (hc : ∀ e, 0 < c e) {U : Set (E → ℝ)}
    (hUne : U.Nonempty) (hpoly : IsMatrixPolyhedron U) :
    ∃ u ∈ U, ∀ e, u e ≤ c e * minCongestion c U := by
  classical
  have hne := primalCongestionSet_nonempty hc hUne
  obtain ⟨u₀, hu₀⟩ := hUne
  obtain ⟨m, M, r, rfl⟩ := hpoly
  set βstar := minCongestion c {u | M *ᵥ u ≤ r}
  by_contra hno
  let M' : Matrix (Fin m ⊕ E) E ℝ := Matrix.fromRows M (1 : Matrix E E ℝ)
  let r' : Fin m ⊕ E → ℝ := Sum.elim r (fun e => c e * βstar)
  have hinfeas : ¬∃ u : E → ℝ, M' *ᵥ u ≤ r' := by
    rintro ⟨u, hu⟩
    exact hno ⟨u, fun i => hu (.inl i), fun e => by simpa [M', r'] using hu (.inr e)⟩
  obtain ⟨y, hy0, hyM', hyr'⟩ := not_exists_mulVec_le_farkas M' r' hinfeas
  let y₁ : Fin m → ℝ := fun i => y (.inl i)
  let lam : E → ℝ := fun e => y (.inr e)
  have hy₁0 : 0 ≤ y₁ := fun i => hy0 (.inl i)
  have hlam0 : 0 ≤ lam := fun e => hy0 (.inr e)
  have hcol : y₁ ᵥ* M + lam = 0 := by
    ext e
    have h := congrFun hyM' e
    simpa [M', y₁, lam, vecMul_fromRows, vecMul_one, Pi.add_apply, Function.comp_def] using h
  have hrhs : y₁ ⬝ᵥ r + (∑ e : E, lam e * (c e * βstar)) < 0 := by
    simpa [r', y₁, lam, sumElim_dotProduct_sumElim, dotProduct] using hyr'
  have hlam_c : 0 ≤ ∑ e : E, lam e * c e :=
    Finset.sum_nonneg fun e _ => mul_nonneg (hlam0 e) (hc e).le
  have hsum_eq : (∑ e : E, lam e * (c e * βstar)) = (∑ e : E, lam e * c e) * βstar := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by ring
  rw [hsum_eq] at hrhs
  by_cases hlc : (∑ e : E, lam e * c e) = 0
  · have hdot := dotProduct_le_dotProduct_of_nonneg_left hu₀ hy₁0
    rw [dotProduct_mulVec] at hdot
    have hlam_zero : lam = 0 := by
      ext e
      have hterm : lam e * c e = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
          mul_nonneg (hlam0 e') (hc e').le).mp hlc e (Finset.mem_univ e)
      exact (mul_eq_zero.mp hterm).resolve_right (hc e).ne'
    have hyM : y₁ ᵥ* M = 0 := by simpa [hlam_zero] using hcol
    rw [hyM, zero_dotProduct] at hdot
    rw [hlc, zero_mul, add_zero] at hrhs
    linarith
  · have hlc_pos : 0 < ∑ e : E, lam e * c e := lt_of_le_of_ne hlam_c (Ne.symm hlc)
    let δ : ℝ := (-(y₁ ⬝ᵥ r) - (∑ e : E, lam e * c e) * βstar) / (∑ e : E, lam e * c e)
    have hδ : 0 < δ := div_pos (by linarith) hlc_pos
    have hlb : ∀ β ∈ {β : ℝ | 0 ≤ β ∧ ∃ u ∈ {u | M *ᵥ u ≤ r}, ∀ e, u e ≤ c e * β},
        βstar + δ ≤ β := by
      rintro β ⟨_, u, hu, huc⟩
      have hdot := dotProduct_le_dotProduct_of_nonneg_left hu hy₁0
      rw [dotProduct_mulVec] at hdot
      have hlam_u : (∑ e : E, lam e * u e) ≤ (∑ e : E, lam e * c e) * β := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun e _ => ?_
        have := mul_le_mul_of_nonneg_left (huc e) (hlam0 e)
        linarith
      have hsum : (y₁ ᵥ* M) ⬝ᵥ u + ∑ e : E, lam e * u e = 0 := by
        have hdot0 := congrArg (· ⬝ᵥ u) hcol
        rw [add_dotProduct, zero_dotProduct] at hdot0
        exact hdot0
      have hkey : (∑ e : E, lam e * c e) * (βstar + δ) = -(y₁ ⬝ᵥ r) := by
        dsimp [δ]; field_simp [hlc_pos.ne']; ring
      nlinarith
    have hcontra : βstar + δ ≤ βstar := le_csInf hne hlb
    linarith

/-- **Weak Lagrange duality**: every dual multiplier `lam ∈ congestionSimplex c` satisfies
`minLinearCost lam U ≤ minCongestion c U`. -/
theorem minLinearCost_le_minCongestion {c lam : E → ℝ} (hc : ∀ e, 0 < c e)
    (hlam : lam ∈ congestionSimplex c) {U : Set (E → ℝ)} (hUne : U.Nonempty)
    (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e) :
    minLinearCost lam U ≤ minCongestion c U := by
  refine le_csInf (primalCongestionSet_nonempty hc hUne) ?_
  rintro β ⟨_, u, hu, hle⟩
  calc minLinearCost lam U
      ≤ ∑ e : E, lam e * u e := minLinearCost_le hlam.1 hU0 hu
    _ ≤ ∑ e : E, lam e * (c e * β) :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hle e) (hlam.1 e)
    _ = (∑ e : E, lam e * c e) * β := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun e _ => by ring
    _ = β := by rw [hlam.2, one_mul]

/-- **Strong Lagrange duality**: for any nonempty matrix polyhedron `U` in the nonnegative orthant
on a nonempty edge set `E` with positive capacities `c`, there exists `lam ∈ congestionSimplex c`
such that `minLinearCost lam U = minCongestion c U`. -/
theorem exists_dual_eq_minCongestion [Nonempty E] {c : E → ℝ} (hc : ∀ e, 0 < c e)
    {U : Set (E → ℝ)} (hUne : U.Nonempty) (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e)
    (hpoly : IsMatrixPolyhedron U) :
    ∃ lam ∈ congestionSimplex c, minLinearCost lam U = minCongestion c U := by
  classical
  set βstar := minCongestion c U
  have hβ0 : 0 ≤ βstar := minCongestion_nonneg c U
  by_cases hβzero : βstar = 0
  · obtain ⟨e₀⟩ := ‹Nonempty E›
    let lam : E → ℝ := fun e => if e = e₀ then (c e₀)⁻¹ else 0
    have hlam : lam ∈ congestionSimplex c := by
      refine ⟨fun e => ?_, ?_⟩
      · by_cases he : e = e₀ <;> simp [lam, he, (hc e₀).le]
      · simp [lam, inv_mul_cancel₀ (hc e₀).ne']
    refine ⟨lam, hlam, le_antisymm
      (minLinearCost_le_minCongestion hc hlam hUne hU0) ?_⟩
    rw [hβzero]
    exact minLinearCost_nonneg hlam.1 hU0
  · have hβpos : 0 < βstar := lt_of_le_of_ne hβ0 (Ne.symm hβzero)
    obtain ⟨m, M, r, rfl⟩ := hpoly
    -- Dual LP system in `w = (y₁, lam) : Fin m ⊕ E → ℝ`:
    -- `-y₁ ≤ 0`, `-lam ≤ 0`, `y₁ ᵥ* M + lam = 0`, `∑ c e * lam e ≤ 1`, `y₁ ⬝ᵥ r ≤ -βstar`.
    let κ := Fin m ⊕ E
    let ρ := Fin m ⊕ E ⊕ E ⊕ E ⊕ Unit ⊕ Unit
    let D : Matrix ρ κ ℝ := Matrix.of fun i j =>
      match i, j with
      | .inl i', .inl i'' => if i' = i'' then -1 else 0
      | .inr (.inl e'), .inr e'' => if e' = e'' then -1 else 0
      | .inr (.inr (.inl e)), .inl i => M i e
      | .inr (.inr (.inl e)), .inr e' => if e = e' then 1 else 0
      | .inr (.inr (.inr (.inl e))), .inl i => -M i e
      | .inr (.inr (.inr (.inl e))), .inr e' => if e = e' then -1 else 0
      | .inr (.inr (.inr (.inr (.inl ())))), .inr e => c e
      | .inr (.inr (.inr (.inr (.inr ())))), .inl i => r i
      | _, _ => 0
    let s : ρ → ℝ := fun i =>
      match i with
      | .inr (.inr (.inr (.inr (.inl ())))) => 1
      | .inr (.inr (.inr (.inr (.inr ())))) => -βstar
      | _ => 0
    have hfeas : ∃ w : κ → ℝ, D *ᵥ w ≤ s := by
      by_contra hinfeas
      obtain ⟨z, hz0, hzD, hzs⟩ := not_exists_mulVec_le_farkas D s hinfeas
      let α₁ : Fin m → ℝ := fun i => z (.inl i)
      let α₂ : E → ℝ := fun e => z (.inr (.inl e))
      let uPos : E → ℝ := fun e => z (.inr (.inr (.inl e)))
      let uNeg : E → ℝ := fun e => z (.inr (.inr (.inr (.inl e))))
      let β : ℝ := z (.inr (.inr (.inr (.inr (.inl ())))))
      let t : ℝ := z (.inr (.inr (.inr (.inr (.inr ())))))
      let v : E → ℝ := fun e => uNeg e - uPos e
      have hα₁0 : ∀ i, 0 ≤ α₁ i := fun i => hz0 (.inl i)
      have hα₂0 : ∀ e, 0 ≤ α₂ e := fun e => hz0 (.inr (.inl e))
      have hβnn : 0 ≤ β := hz0 (.inr (.inr (.inr (.inr (.inl ())))))
      have hMv : ∀ i, (M *ᵥ v) i ≤ t * r i := by
        intro i
        have hcol := congrFun hzD (.inl i)
        dsimp only [κ, ρ] at hcol
        simp only [vecMul, dotProduct, D, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, Pi.zero_apply] at hcol
        have h1 : (∑ i' : Fin m, α₁ i' * (if i' = i then (-1 : ℝ) else 0)) = -α₁ i := by
          simp [α₁]
        have h2 : (∑ e : E, α₂ e * (0 : ℝ)) = 0 := by simp
        have h3 : (∑ e : E, uPos e * M i e) + (∑ e : E, uNeg e * -M i e) = -(M *ᵥ v) i := by
          simp only [mulVec, dotProduct, v, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun e _ => by ring
        have h4 : β * (0 : ℝ) = 0 := mul_zero β
        have hcol' : -α₁ i + (0 + (-(M *ᵥ v) i + t * r i)) = 0 := by
          dsimp only [α₁, α₂, uPos, uNeg, β, t] at h1 h2 h3 h4 ⊢
          rw [h1, h2, h4] at hcol
          linarith
        linarith [hα₁0 i]
      have hvc : ∀ e, v e ≤ c e * β := by
        intro e
        have hcol := congrFun hzD (.inr e)
        dsimp only [κ, ρ] at hcol
        simp only [vecMul, dotProduct, D, Matrix.of_apply, Fintype.sum_sum_type,
          Fintype.sum_unique, Pi.zero_apply] at hcol
        have h1 : (∑ i : Fin m, α₁ i * (0 : ℝ)) = 0 := by simp
        have h2 : (∑ e' : E, α₂ e' * (if e' = e then (-1 : ℝ) else 0)) = -α₂ e := by
          simp [α₂]
        have h3 : (∑ e' : E, uPos e' * (if e' = e then (1 : ℝ) else 0)) = uPos e := by
          simp [uPos]
        have h4 : (∑ e' : E, uNeg e' * (if e' = e then (-1 : ℝ) else 0)) = -uNeg e := by
          simp [uNeg]
        have h5 : t * (0 : ℝ) = 0 := mul_zero t
        have hcol' : 0 + (-α₂ e + (uPos e + (-uNeg e + (β * c e + 0)))) = 0 := by
          dsimp only [α₁, α₂, uPos, uNeg, β, t] at h1 h2 h3 h4 h5 ⊢
          rw [h1, h2, h3, h4, h5] at hcol
          exact hcol
        dsimp [v]
        linarith [hα₂0 e]
      have hlt : β < t * βstar := by
        dsimp only [ρ] at hzs
        simp only [dotProduct, s, Fintype.sum_sum_type, Fintype.sum_unique,
          mul_zero, Finset.sum_const_zero, zero_add, mul_one, mul_neg] at hzs
        dsimp only [β, t]
        linarith
      have htpos : 0 < t := by
        by_contra htle
        push Not at htle
        have : t * βstar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg htle hβ0
        linarith
      have hprimal : minCongestion c {u | M *ᵥ u ≤ r} ≤ β / t := by
        refine minCongestion_le (div_nonneg hβnn htpos.le) (u := t⁻¹ • v) ?_ ?_
        · intro i
          rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
          have := mul_le_mul_of_nonneg_left (hMv i) (inv_nonneg.mpr htpos.le)
          simpa [inv_mul_cancel_left₀ htpos.ne'] using this
        · intro e
          simp only [Pi.smul_apply, smul_eq_mul]
          have := mul_le_mul_of_nonneg_left (hvc e) (inv_nonneg.mpr htpos.le)
          calc t⁻¹ * v e ≤ t⁻¹ * (c e * β) := this
            _ = c e * (β / t) := by rw [div_eq_mul_inv]; ring
      have hlt' : β / t < βstar := (div_lt_iff₀ htpos).mpr (by linarith)
      linarith
    obtain ⟨w, hw⟩ := hfeas
    let y₁ : Fin m → ℝ := fun i => w (.inl i)
    let lam : E → ℝ := fun e => w (.inr e)
    have hy₁0 : 0 ≤ y₁ := fun i => by
      have h0 := hw (.inl i)
      dsimp only [κ] at h0
      simp only [mulVec, dotProduct, D, s, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero] at h0
      have h1 : (∑ i' : Fin m, (if i = i' then (-1 : ℝ) else 0) * y₁ i') = -y₁ i := by simp [y₁]
      dsimp only [y₁] at h1 ⊢
      rw [h1] at h0
      simp only [Pi.zero_apply]
      linarith
    have hlam0 : 0 ≤ lam := fun e => by
      have h0 := hw (.inr (.inl e))
      dsimp only [κ] at h0
      simp only [mulVec, dotProduct, D, s, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add] at h0
      have h1 : (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * lam e') = -lam e := by simp [lam]
      dsimp only [lam] at h1 ⊢
      rw [h1] at h0
      simp only [Pi.zero_apply]
      linarith
    have hyM_lam : y₁ ᵥ* M + lam = 0 := by
      ext e
      have hle := hw (.inr (.inr (.inl e)))
      have hge := hw (.inr (.inr (.inr (.inl e))))
      dsimp only [κ] at hle hge
      simp only [mulVec, dotProduct, D, s, Matrix.of_apply, Fintype.sum_sum_type] at hle hge
      have h1 : (∑ i : Fin m, M i e * y₁ i) + (∑ e' : E, (if e = e' then (1 : ℝ) else 0) * lam e') =
          (y₁ ᵥ* M) e + lam e := by
        simp [vecMul, dotProduct, mul_comm, y₁, lam]
      have h2 : (∑ i : Fin m, -M i e * y₁ i) +
          (∑ e' : E, (if e = e' then (-1 : ℝ) else 0) * lam e') = -((y₁ ᵥ* M) e + lam e) := by
        simp [vecMul, dotProduct, mul_comm, y₁, lam, Finset.sum_neg_distrib]
        ring
      dsimp only [y₁, lam] at h1 h2
      rw [h1] at hle
      rw [h2] at hge
      simp only [Pi.add_apply, Pi.zero_apply]
      linarith
    have hS_le : (∑ e : E, lam e * c e) ≤ 1 := by
      have h0 := hw (.inr (.inr (.inr (.inr (.inl ())))))
      dsimp only [κ] at h0
      simp only [mulVec, dotProduct, D, s, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, zero_add] at h0
      have h1 : (∑ e : E, c e * lam e) = ∑ e : E, lam e * c e :=
        Finset.sum_congr rfl fun e _ => mul_comm _ _
      dsimp only [lam] at h1 ⊢
      linarith
    have hyr_le : y₁ ⬝ᵥ r ≤ -βstar := by
      have h0 := hw (.inr (.inr (.inr (.inr (.inr ())))))
      dsimp only [κ] at h0
      simp only [mulVec, dotProduct, D, s, Matrix.of_apply, Fintype.sum_sum_type,
        zero_mul, Finset.sum_const_zero, add_zero] at h0
      have h1 : (∑ i : Fin m, r i * y₁ i) = y₁ ⬝ᵥ r :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      dsimp only [y₁] at h1 ⊢
      linarith
    set S : ℝ := ∑ e : E, lam e * c e
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun e _ => mul_nonneg (hlam0 e) (hc e).le
    have hS_pos : 0 < S := by
      by_contra hS0
      have hSeq : S = 0 := le_antisymm (not_lt.mp hS0) hS_nn
      have hlam_zero : lam = 0 := by
        ext e
        have hterm : lam e * c e = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun e' _ =>
            mul_nonneg (hlam0 e') (hc e').le).mp hSeq e (Finset.mem_univ e)
        exact (mul_eq_zero.mp hterm).resolve_right (hc e).ne'
      have hyM : y₁ ᵥ* M = 0 := by simpa [hlam_zero] using hyM_lam
      obtain ⟨u₀, hu₀⟩ := hUne
      have hdot := dotProduct_le_dotProduct_of_nonneg_left hu₀ hy₁0
      rw [dotProduct_mulVec, hyM, zero_dotProduct] at hdot
      linarith
    let lam' : E → ℝ := S⁻¹ • lam
    have hlam' : lam' ∈ congestionSimplex c := by
      refine ⟨fun e => mul_nonneg (inv_nonneg.mpr hS_pos.le) (hlam0 e), ?_⟩
      simp only [lam', Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS_pos.ne'
    refine ⟨lam', hlam', le_antisymm
      (minLinearCost_le_minCongestion hc hlam' hUne hU0) ?_⟩
    refine le_csInf (hUne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have hdot := dotProduct_le_dotProduct_of_nonneg_left hu hy₁0
    rw [dotProduct_mulVec] at hdot
    have hsum : (y₁ ᵥ* M) ⬝ᵥ u + ∑ e : E, lam e * u e = 0 := by
      have hdot0 := congrArg (· ⬝ᵥ u) hyM_lam
      rw [add_dotProduct, zero_dotProduct] at hdot0
      exact hdot0
    have hlam_u : βstar ≤ ∑ e : E, lam e * u e := by linarith
    have hS_inv : 1 ≤ S⁻¹ := (one_le_inv₀ hS_pos).mpr hS_le
    calc βstar = 1 * βstar := (one_mul _).symm
      _ ≤ S⁻¹ * (∑ e : E, lam e * u e) := mul_le_mul hS_inv hlam_u hβ0 (inv_nonneg.mpr hS_pos.le)
      _ = ∑ e : E, lam' e * u e := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by simp [lam', mul_assoc]

/-- **Exact cutting-plane approximation bounds** (Lemma 4.1 algebraic core): if `S ⊆ U` is a
collection of cutting-plane points, `(lamStar, βtilde)` satisfies the master LP optimality
bound over `S`, and an `α`-approximate linear-cost oracle returns `uAp` at `lamStar` with
`βtilde ≤ ∑ lamStar * uAp`, then `β* ≤ βtilde ≤ α * β*`. -/
theorem cutting_plane_approx_bounds [Nonempty E] {c : E → ℝ} (hc : ∀ e, 0 < c e)
    {U S : Set (E → ℝ)} (hUne : U.Nonempty) (hU0 : ∀ u ∈ U, ∀ e, 0 ≤ u e)
    (hpoly : IsMatrixPolyhedron U) (hSU : S ⊆ U)
    {α βtilde : ℝ} (hα : 0 ≤ α) {lamStar : E → ℝ} (hlamStar : lamStar ∈ congestionSimplex c)
    (hmaster : ∀ lam ∈ congestionSimplex c, ∀ β : ℝ,
      (∀ u ∈ S, β ≤ ∑ e : E, lam e * u e) → β ≤ βtilde)
    {uAp : E → ℝ} (huAp : (∑ e : E, lamStar e * uAp e) ≤ α * minLinearCost lamStar U)
    (hterm : βtilde ≤ ∑ e : E, lamStar e * uAp e) :
    minCongestion c U ≤ βtilde ∧ βtilde ≤ α * minCongestion c U := by
  constructor
  · obtain ⟨lamTrue, hlamTrue, hEq⟩ := exists_dual_eq_minCongestion hc hUne hU0 hpoly
    refine hmaster lamTrue hlamTrue (minCongestion c U) fun u hu => ?_
    rw [← hEq]
    exact minLinearCost_le hlamTrue.1 hU0 (hSU hu)
  · calc βtilde ≤ ∑ e : E, lamStar e * uAp e := hterm
      _ ≤ α * minLinearCost lamStar U := huAp
      _ ≤ α * minCongestion c U :=
          mul_le_mul_of_nonneg_left (minLinearCost_le_minCongestion hc hlamStar hUne hU0) hα

/-- **Duality transfer of static-vs-dynamic congestion gap to linear reservation costs**:
for any `0 < ε < 1/2`, if `Ustat` and `Udyn` are nonempty matrix polyhedra with
`0 < minCongestion c Udyn`, there exists a strictly positive cost vector `lam ∈ congestionSimplex c`
with `0 < minLinearCost lam Udyn` and
`minLinearCost lam Ustat / minLinearCost lam Udyn ≥
  (1 - 2 * ε) * (minCongestion c Ustat / minCongestion c Udyn)`. -/
theorem exists_linearCost_gap_of_congestion_gap [Nonempty E] {c : E → ℝ} (hc : ∀ e, 0 < c e)
    {Ustat Udyn : Set (E → ℝ)}
    (hstat_ne : Ustat.Nonempty) (hstat0 : ∀ u ∈ Ustat, ∀ e, 0 ≤ u e)
    (hstat_poly : IsMatrixPolyhedron Ustat)
    (hdyn_ne : Udyn.Nonempty) (hdyn0 : ∀ u ∈ Udyn, ∀ e, 0 ≤ u e)
    (hdyn_poly : IsMatrixPolyhedron Udyn)
    (hdyn_pos : 0 < minCongestion c Udyn)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∃ lam ∈ congestionSimplex c,
      (∀ e, 0 < lam e) ∧
      0 < minLinearCost lam Udyn ∧
      (1 - 2 * ε) * (minCongestion c Ustat / minCongestion c Udyn) ≤
        minLinearCost lam Ustat / minLinearCost lam Udyn := by
  obtain ⟨lam₀, hlam₀, hEq₀⟩ := exists_dual_eq_minCongestion hc hstat_ne hstat0 hstat_poly
  obtain ⟨lam₁, hlam₁, hEq₁⟩ := exists_dual_eq_minCongestion hc hdyn_ne hdyn0 hdyn_poly
  let C : ℝ := ∑ e : E, c e
  have hC : 0 < C := Finset.sum_pos (fun e _ => hc e) Finset.univ_nonempty
  let lamUnif : E → ℝ := fun _ => C⁻¹
  have hlamUnif : lamUnif ∈ congestionSimplex c := by
    refine ⟨fun _ => inv_nonneg.mpr hC.le, ?_⟩
    simp [lamUnif, ← Finset.mul_sum, C, inv_mul_cancel₀ hC.ne']
  let lam : E → ℝ := fun e => (1 - 2 * ε) * lam₀ e + ε * lam₁ e + ε * lamUnif e
  have hlam_mem : lam ∈ congestionSimplex c := by
    refine ⟨fun e => ?_, ?_⟩
    · have ha : 0 ≤ (1 - 2 * ε) * lam₀ e := mul_nonneg (by linarith) (hlam₀.1 e)
      have hb : 0 ≤ ε * lam₁ e := mul_nonneg hε0.le (hlam₁.1 e)
      have hc' : 0 ≤ ε * lamUnif e := mul_nonneg hε0.le (hlamUnif.1 e)
      linarith
    · calc ∑ e : E, lam e * c e
          = (1 - 2 * ε) * (∑ e : E, lam₀ e * c e) + ε * (∑ e : E, lam₁ e * c e) +
              ε * (∑ e : E, lamUnif e * c e) := by
            simp only [lam, Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun e _ => by ring
        _ = 1 := by rw [hlam₀.2, hlam₁.2, hlamUnif.2]; ring
  have hlam_pos : ∀ e, 0 < lam e := fun e => by
    have ha : 0 ≤ (1 - 2 * ε) * lam₀ e := mul_nonneg (by linarith) (hlam₀.1 e)
    have hb : 0 ≤ ε * lam₁ e := mul_nonneg hε0.le (hlam₁.1 e)
    have hc' : 0 < ε * lamUnif e := mul_pos hε0 (inv_pos.mpr hC)
    dsimp [lam]; linarith
  let lamMid : E → ℝ := fun e => (1 - 2 * ε) * lam₀ e + ε * lam₁ e
  have hlamMid_nn : ∀ e, 0 ≤ lamMid e := fun e =>
    add_nonneg (mul_nonneg (by linarith) (hlam₀.1 e)) (mul_nonneg hε0.le (hlam₁.1 e))
  have hdyn_lb : ε * minCongestion c Udyn ≤ minLinearCost lam Udyn := by
    have h1 := minLinearCost_convex_combo hlamMid_nn hlamUnif.1
      zero_le_one hε0.le hdyn_ne hdyn0
    have h2 := minLinearCost_convex_combo hlam₀.1 hlam₁.1
      (by linarith : 0 ≤ 1 - 2 * ε) hε0.le hdyn_ne hdyn0
    have h3 : 0 ≤ minLinearCost lam₀ Udyn := minLinearCost_nonneg hlam₀.1 hdyn0
    have h4 : 0 ≤ minLinearCost lamUnif Udyn := minLinearCost_nonneg hlamUnif.1 hdyn0
    have hlam_eq : (fun e => 1 * lamMid e + ε * lamUnif e) = lam := by
      ext e; simp [lam, lamMid]
    rw [hlam_eq, one_mul] at h1
    rw [hEq₁] at h2
    have h5 : (1 - 2 * ε) * minLinearCost lam₀ Udyn ≥ 0 := mul_nonneg (by linarith) h3
    have h6 : ε * minLinearCost lamUnif Udyn ≥ 0 := mul_nonneg hε0.le h4
    linarith
  have hdyn_pos_lam : 0 < minLinearCost lam Udyn :=
    lt_of_lt_of_le (mul_pos hε0 hdyn_pos) hdyn_lb
  have hdyn_ub : minLinearCost lam Udyn ≤ minCongestion c Udyn :=
    minLinearCost_le_minCongestion hc hlam_mem hdyn_ne hdyn0
  have hstat_lb : (1 - 2 * ε) * minCongestion c Ustat ≤ minLinearCost lam Ustat := by
    have h1 := minLinearCost_convex_combo hlamMid_nn hlamUnif.1
      zero_le_one hε0.le hstat_ne hstat0
    have h2 := minLinearCost_convex_combo hlam₀.1 hlam₁.1
      (by linarith : 0 ≤ 1 - 2 * ε) hε0.le hstat_ne hstat0
    have h3 : 0 ≤ minLinearCost lam₁ Ustat := minLinearCost_nonneg hlam₁.1 hstat0
    have h4 : 0 ≤ minLinearCost lamUnif Ustat := minLinearCost_nonneg hlamUnif.1 hstat0
    have hlam_eq : (fun e => 1 * lamMid e + ε * lamUnif e) = lam := by
      ext e; simp [lam, lamMid]
    rw [hlam_eq, one_mul] at h1
    rw [hEq₀] at h2
    have h5 : ε * minLinearCost lam₁ Ustat ≥ 0 := mul_nonneg hε0.le h3
    have h6 : ε * minLinearCost lamUnif Ustat ≥ 0 := mul_nonneg hε0.le h4
    linarith
  refine ⟨lam, hlam_mem, hlam_pos, hdyn_pos_lam, ?_⟩
  calc (1 - 2 * ε) * (minCongestion c Ustat / minCongestion c Udyn)
      = ((1 - 2 * ε) * minCongestion c Ustat) / minCongestion c Udyn := by ring
    _ ≤ minLinearCost lam Ustat / minCongestion c Udyn :=
        div_le_div_of_nonneg_right hstat_lb hdyn_pos.le
    _ ≤ minLinearCost lam Ustat / minLinearCost lam Udyn :=
        div_le_div_of_nonneg_left (minLinearCost_nonneg hlam_mem.1 hstat0) hdyn_pos_lam hdyn_ub

end Duality

end RobustNetwork

end PaperLib
