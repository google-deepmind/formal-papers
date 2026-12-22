module

public import PaperLib.Optimization.Benders.Basic
public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import TauCeti.Geometry.Convex.Cone.FiniteGeneration
public import TauCeti.Geometry.Convex.Cone.Slice

import PaperLib.Optimization.Benders.IntegerLShaped
import PaperLib.Optimization.IntegerProgramming.Farkas

/-!
# Polyhedral Dual Decomposition and Finite LP Benders Convergence

Polyhedral decomposition of inequality-form linear programming duals and finite convergence of
multi-scenario LP Benders decomposition with arbitrary master domains and monotone risk
aggregators:

1. **Inequality-form dual polyhedron and Farkas recession cone**: `ineqDualPolyhedron M c` and
   `farkasRecessionCone M`, proving convexity, `farkasRecessionCone M = ineqDualPolyhedron M 0`,
   and conic closure under addition and nonnegative scalar multiplication.
2. **Minkowski–Weyl decomposition of the dual polyhedron**: finite generator pools
   `ineqDualVertices M c` and `farkasRayPool M` (depending only on `M`) over any linearly ordered
   field `K`, constructed via homogenized half-space cutting and cone-slice normalization so that
   `PointedCone.hull K (farkasRayPool M) = farkasRecessionCone M` and
   `ineqDualPolyhedron M c = convexHull K (ineqDualVertices M c) + farkasRecessionCone M`.
3. **Finite-pool Farkas feasibility and vertex optimality cuts**: primal feasibility equivalences
   via `farkasRecessionCone M` and `farkasRayPool M`, dual attainment on `ineqDualVertices M c`
   with strong LP duality, and validity/exactness of dual Benders cuts for `lpRecourseVal`.
4. **Finite convergence of multi-scenario LP Benders decomposition**: violated ray/vertex cut
   dichotomy on `lpRecourseFeasibleDom M b`, iteration bound `≤ ∑ ω, ((R ω).card + (V ω).card)`,
   and global optimality of converged iterates for coordinatewise-monotone master aggregators.
5. **Two-dimensional LP Benders and Farkas witness**: explicit `Fin 2` witness on
   `Set.Icc (0 : ℝ) 2` certifying interior minimization at `1 / 2` and Farkas ray separation.

## Main declarations

- **Dual polyhedron & Farkas cone**: `ineqDualPolyhedron`, `ineqDualPolyhedron_def`,
  `mem_ineqDualPolyhedron_iff`, `convex_ineqDualPolyhedron`,
  `zero_mem_ineqDualPolyhedron_of_nonneg`, `farkasRecessionCone`, `farkasRecessionCone_def`,
  `mem_farkasRecessionCone_iff`, `farkasRecessionCone_eq_ineqDualPolyhedron_zero`,
  `zero_mem_farkasRecessionCone`, `add_mem_farkasRecessionCone`, `smul_mem_farkasRecessionCone`.
- **Minkowski–Weyl dual decomposition**: `homogenizedDualGenerators`,
  `homogenizedDualGenerators_def`, `ineqDualVertices`, `ineqDualVertices_def`, `farkasRayPool`,
  `farkasRayPool_def`, `ineqDualVertices_subset_ineqDualPolyhedron`,
  `farkasRayPool_subset_farkasRecessionCone`, `pointedCone_hull_farkasRayPool_eq`,
  `ineqDualPolyhedron_eq_convexHull_add_cone`, `ineqDualVertices_nonempty_of_nonempty`,
  `exists_finset_minkowski_weyl_ineqDualPolyhedron`.
- **Finite-pool Farkas & Benders LP cuts**: `exists_isIneqPrimalFeasible_iff_farkasRecessionCone`,
  `exists_isIneqPrimalFeasible_iff_farkasRayPool`,
  `not_exists_isIneqPrimalFeasible_iff_exists_farkasRayPool`,
  `exists_mem_ineqDualVertices_isIneqDualOptimal`, `lpRecourseVal`, `lpRecourseVal_def`,
  `lpRecourseVal_apply`, `exists_mem_ineqDualVertices_lpRecourseVal_eq`, `isBendersCut_ineqDual`,
  `ineqDual_cut_exact`.
- **Multi-scenario LP Benders finite convergence**: `lpRecourseFeasibleDom`,
  `lpRecourseFeasibleDom_def`, `mem_lpRecourseFeasibleDom_iff`, `lpBenders_violated_cut_dichotomy`,
  `lpBenders_finite_termination`, `lpBenders_finite_termination_canonical`,
  `lpBenders_global_optimality_of_monotone`, `lpBenders_global_optimality_cuts`.
- **Two-dimensional LP Benders witness**: `exists_nontrivial_polyhedral_lp_benders_witness`.

## References

* Monit Sharma, Hoong Chuin Lau, *Securing the Flow: Strategic Storage and Corridor Design for
  Maritime Energy Security under Chokepoint Disruptions*, arXiv:2605.11990 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Pointwise

namespace Optimization

open PaperLib.Optimization (IsBendersCut isBendersCut_iff)

/-! ### 1. Inequality-form dual polyhedron and Farkas recession cone -/

section DualPolyhedronBasic

variable {m n K : Type*} [Fintype m] [CommSemiring K] [PartialOrder K]

/-- The inequality-form dual polyhedron `{π : m → K | LinearProgramming.IsIneqDualFeasible M c π}`
consisting of nonnegative dual multipliers `π ≥ 0` satisfying `Mᵀ *ᵥ π ≤ c`. -/
def ineqDualPolyhedron (M : Matrix m n K) (c : n → K) : Set (m → K) :=
  {π | LinearProgramming.IsIneqDualFeasible M c π}

lemma ineqDualPolyhedron_def (M : Matrix m n K) (c : n → K) :
    ineqDualPolyhedron M c = {π | LinearProgramming.IsIneqDualFeasible M c π} := rfl

@[simp, grind =] lemma mem_ineqDualPolyhedron_iff {M : Matrix m n K} {c : n → K} {π : m → K} :
    π ∈ ineqDualPolyhedron M c ↔ LinearProgramming.IsIneqDualFeasible M c π := Iff.rfl

/-- When every primal cost coordinate is nonnegative (`0 ≤ c j`), the zero multiplier belongs to
`ineqDualPolyhedron M c`. -/
theorem zero_mem_ineqDualPolyhedron_of_nonneg {M : Matrix m n K} {c : n → K}
    (hc : ∀ j, 0 ≤ c j) :
    (0 : m → K) ∈ ineqDualPolyhedron M c := by
  rw [mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun j ↦ ?_, fun _ ↦ le_rfl⟩
  rw [Matrix.mulVec_zero, Pi.zero_apply]
  exact hc j

/-- The Farkas recession cone `{σ : m → K | (∀ j, (Mᵀ *ᵥ σ) j ≤ 0) ∧ ∀ i, 0 ≤ σ i}` associated
with the inequality-form constraint matrix `M`. -/
def farkasRecessionCone (M : Matrix m n K) : Set (m → K) :=
  {σ | (∀ j, (Mᵀ *ᵥ σ) j ≤ 0) ∧ ∀ i, 0 ≤ σ i}

lemma farkasRecessionCone_def (M : Matrix m n K) :
    farkasRecessionCone M = {σ | (∀ j, (Mᵀ *ᵥ σ) j ≤ 0) ∧ ∀ i, 0 ≤ σ i} := rfl

@[simp, grind =] lemma mem_farkasRecessionCone_iff {M : Matrix m n K} {σ : m → K} :
    σ ∈ farkasRecessionCone M ↔ (∀ j, (Mᵀ *ᵥ σ) j ≤ 0) ∧ ∀ i, 0 ≤ σ i := Iff.rfl

/-- The Farkas recession cone of `M` coincides with the inequality-form dual polyhedron at zero
cost `c = 0`. -/
theorem farkasRecessionCone_eq_ineqDualPolyhedron_zero (M : Matrix m n K) :
    farkasRecessionCone M = ineqDualPolyhedron M 0 := by
  ext σ
  simp [mem_farkasRecessionCone_iff, mem_ineqDualPolyhedron_iff,
    LinearProgramming.isIneqDualFeasible_iff]

/-- The zero vector belongs to `farkasRecessionCone M`. -/
theorem zero_mem_farkasRecessionCone (M : Matrix m n K) :
    (0 : m → K) ∈ farkasRecessionCone M := by
  rw [farkasRecessionCone_eq_ineqDualPolyhedron_zero]
  exact zero_mem_ineqDualPolyhedron_of_nonneg fun _ ↦ le_rfl

end DualPolyhedronBasic

section DualPolyhedronOrdered

variable {m n K : Type*} [Fintype m] [CommSemiring K] [PartialOrder K] [IsOrderedRing K]

/-- Over an ordered commutative semiring `K`, `ineqDualPolyhedron M c` is convex. -/
theorem convex_ineqDualPolyhedron (M : Matrix m n K) (c : n → K) :
    Convex K (ineqDualPolyhedron M c) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  rw [mem_ineqDualPolyhedron_iff] at h₁ h₂
  change a • π₁ + b • π₂ ∈ ineqDualPolyhedron M c
  rw [mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc
      a * (Mᵀ *ᵥ π₁) j + b * (Mᵀ *ᵥ π₂) j ≤ a * c j + b * c j :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁.le j) ha)
          (mul_le_mul_of_nonneg_left (h₂.le j) hb)
      _ = (a + b) * c j := (add_mul a b (c j)).symm
      _ = c j := by rw [hab, one_mul]
  · rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁.nonneg i)) (mul_nonneg hb (h₂.nonneg i))

/-- `farkasRecessionCone M` is closed under vector addition. -/
theorem add_mem_farkasRecessionCone {M : Matrix m n K} {σ₁ σ₂ : m → K}
    (h₁ : σ₁ ∈ farkasRecessionCone M) (h₂ : σ₂ ∈ farkasRecessionCone M) :
    σ₁ + σ₂ ∈ farkasRecessionCone M := by
  rw [mem_farkasRecessionCone_iff] at h₁ h₂ ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ add_nonneg (h₁.2 i) (h₂.2 i)⟩
  rw [Matrix.mulVec_add, Pi.add_apply]
  exact add_nonpos (h₁.1 j) (h₂.1 j)

/-- `farkasRecessionCone M` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_farkasRecessionCone {M : Matrix m n K} {a : K} {σ : m → K}
    (ha : 0 ≤ a) (hσ : σ ∈ farkasRecessionCone M) :
    a • σ ∈ farkasRecessionCone M := by
  rw [mem_farkasRecessionCone_iff] at hσ ⊢
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hσ.1 j)
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg ha (hσ.2 i)

end DualPolyhedronOrdered

/-! ### 2. Minkowski–Weyl decomposition of the dual polyhedron -/

section MinkowskiWeylDefs

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K]

/-- Finite generator pool in `(m → K) × K` for the homogenized inequality-form dual cone
`{(π, t) | 0 ≤ t ∧ (∀ i, 0 ≤ π i) ∧ ∀ j, (Mᵀ *ᵥ π) j ≤ t * c j}`, obtained by iteratively cutting
the signed standard basis of `(m → K) × K` with `Finset.halfspaceGenerators`. -/
noncomputable def homogenizedDualGenerators (M : Matrix m n K) (c : n → K) :
    Finset ((m → K) × K) := by
  classical
  exact (LinearMap.snd K (m → K) K ::
    ((Finset.univ : Finset m).toList.map
        (fun i ↦ (LinearMap.proj i).comp (LinearMap.fst K (m → K) K)) ++
      (Finset.univ : Finset n).toList.map
        (fun j ↦ c j • LinearMap.snd K (m → K) K -
          ∑ i : m, M i j • ((LinearMap.proj i).comp (LinearMap.fst K (m → K) K))))).foldr
    (fun f acc ↦ acc.halfspaceGenerators f)
    (((Finset.univ : Finset m).image fun i ↦ ((Pi.single i (1 : K) : m → K), (0 : K))) ∪
      ((Finset.univ : Finset m).image fun i ↦ (-(Pi.single i (1 : K) : m → K), (0 : K))) ∪
      {(0, 1), (0, -1)})

lemma homogenizedDualGenerators_def (M : Matrix m n K) (c : n → K) :
    homogenizedDualGenerators M c = (by
      classical
      exact (LinearMap.snd K (m → K) K ::
        ((Finset.univ : Finset m).toList.map
            (fun i ↦ (LinearMap.proj i).comp (LinearMap.fst K (m → K) K)) ++
          (Finset.univ : Finset n).toList.map
            (fun j ↦ c j • LinearMap.snd K (m → K) K -
              ∑ i : m, M i j • ((LinearMap.proj i).comp (LinearMap.fst K (m → K) K))))).foldr
        (fun f acc ↦ acc.halfspaceGenerators f)
        (((Finset.univ : Finset m).image fun i ↦ ((Pi.single i (1 : K) : m → K), (0 : K))) ∪
          ((Finset.univ : Finset m).image fun i ↦ (-(Pi.single i (1 : K) : m → K), (0 : K))) ∪
          {(0, 1), (0, -1)})) := rfl

/-- Finite vertex-generator pool of `ineqDualPolyhedron M c`, obtained as the normalized
height-one slice generators of `homogenizedDualGenerators M c`. -/
noncomputable def ineqDualVertices (M : Matrix m n K) (c : n → K) : Finset (m → K) :=
  (homogenizedDualGenerators M c).positiveSliceGenerators

lemma ineqDualVertices_def (M : Matrix m n K) (c : n → K) :
    ineqDualVertices M c = (homogenizedDualGenerators M c).positiveSliceGenerators := rfl

/-- Finite ray-generator pool of `farkasRecessionCone M` (depending only on `M`), obtained as the
height-zero slice generators of `homogenizedDualGenerators M 0`. -/
noncomputable def farkasRayPool (M : Matrix m n K) : Finset (m → K) :=
  (homogenizedDualGenerators M (0 : n → K)).zeroSliceGenerators

lemma farkasRayPool_def (M : Matrix m n K) :
    farkasRayPool M = (homogenizedDualGenerators M (0 : n → K)).zeroSliceGenerators := rfl

end MinkowskiWeylDefs

section MinkowskiWeylTheorems

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma mem_hull_foldr_halfspaceGenerators {V : Type*} [AddCommGroup V] [Module K V]
    (init : Finset V) (L : List (V →ₗ[K] K)) (x : V) :
    x ∈ PointedCone.hull K
        ((L.foldr (fun f acc ↦ acc.halfspaceGenerators f) init : Finset V) : Set V) ↔
      x ∈ PointedCone.hull K (init : Set V) ∧ ∀ f ∈ L, 0 ≤ f x := by
  induction L with
  | nil => simp
  | cons f tl ih =>
    simp only [List.foldr_cons, Finset.hull_halfspaceGenerators, Submodule.mem_inf, ih,
      PointedCone.mem_dual, Set.mem_singleton_iff, LinearMap.id_apply, forall_eq, List.mem_cons,
      forall_eq_or_imp]
    tauto

private lemma smul_mem_hull_of_signed {V : Type*} [AddCommGroup V] [Module K V]
    {s : Finset V} {v : V} (hv : v ∈ s) (hnv : -v ∈ s) (a : K) :
    a • v ∈ PointedCone.hull K (s : Set V) := by
  rcases le_or_gt 0 a with ha | ha
  · exact PointedCone.smul_mem _ ha (PointedCone.subset_hull hv)
  · rw [show a • v = (-a) • (-v) by rw [neg_smul, smul_neg, neg_neg]]
    exact PointedCone.smul_mem _ (neg_nonneg.mpr ha.le) (PointedCone.subset_hull hnv)

private lemma mem_hull_signedBasis (p : (m → K) × K) :
    p ∈ PointedCone.hull K ((by
      classical
      exact (((Finset.univ : Finset m).image fun i ↦ ((Pi.single i (1 : K) : m → K), (0 : K))) ∪
        ((Finset.univ : Finset m).image fun i ↦ (-(Pi.single i (1 : K) : m → K), (0 : K))) ∪
        {(0, 1), (0, -1)}) : Finset ((m → K) × K)) : Set ((m → K) × K)) := by
  classical
  let e : m → m → K := fun i ↦ Pi.single i (1 : K)
  let s : Finset ((m → K) × K) :=
    ((Finset.univ : Finset m).image fun i ↦ (e i, (0 : K))) ∪
      ((Finset.univ : Finset m).image fun i ↦ (-e i, (0 : K))) ∪ {(0, 1), (0, -1)}
  change p ∈ PointedCone.hull K (s : Set ((m → K) × K))
  have hSnd : ((0 : m → K), p.2) ∈ PointedCone.hull K (s : Set ((m → K) × K)) := by
    have hNeg : -((0 : m → K), (1 : K)) ∈ s := by
      rw [show -((0 : m → K), (1 : K)) = ((0 : m → K), (-1 : K)) by ext <;> simp]; simp [s]
    simpa using smul_mem_hull_of_signed (K := K) (by simp [s]) hNeg p.2
  have hFst : (p.1, (0 : K)) ∈ PointedCone.hull K (s : Set ((m → K) × K)) := by
    have hSum : ∑ i : m, p.1 i • (e i, (0 : K)) ∈ PointedCone.hull K (s : Set ((m → K) × K)) := by
      refine Submodule.sum_mem _ fun i _ ↦ smul_mem_hull_of_signed (K := K) ?_ ?_ (p.1 i)
      · simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inl ⟨i, rfl⟩)
      · rw [show -(e i, (0 : K)) = (-e i, (0 : K)) by ext <;> simp]
        simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        exact Or.inl (Or.inr ⟨i, rfl⟩)
    have hEq : (∑ i : m, p.1 i • (e i, (0 : K))) = (p.1, (0 : K)) := by
      ext k <;> simp [e, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rwa [hEq] at hSum
  simpa using (PointedCone.hull K (s : Set ((m → K) × K))).add_mem hFst hSnd

private lemma mem_hull_homogenizedDualGenerators_iff (M : Matrix m n K) (c : n → K)
    (p : (m → K) × K) :
    p ∈ PointedCone.hull K (homogenizedDualGenerators M c : Set ((m → K) × K)) ↔
      0 ≤ p.2 ∧ (∀ i, 0 ≤ p.1 i) ∧ ∀ j, (Mᵀ *ᵥ p.1) j ≤ p.2 * c j := by
  classical
  dsimp only [homogenizedDualGenerators]
  rw [mem_hull_foldr_halfspaceGenerators]
  refine ⟨fun ⟨_, hAll⟩ ↦ ⟨by simpa using hAll (LinearMap.snd K (m → K) K) (by simp),
    fun i ↦ by simpa using hAll ((LinearMap.proj i).comp (LinearMap.fst K (m → K) K)) (by simp),
    fun j ↦ ?_⟩, fun ⟨ht, hπ, hMul⟩ ↦ ⟨mem_hull_signedBasis p, fun f hf ↦ ?_⟩⟩
  · have hj := hAll (c j • LinearMap.snd K (m → K) K -
      ∑ i : m, M i j • ((LinearMap.proj i).comp (LinearMap.fst K (m → K) K))) (by simp)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, LinearMap.sum_apply,
      LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.fst_apply, Function.comp_apply,
      Function.eval, smul_eq_mul, sub_nonneg] at hj
    rw [show (Mᵀ *ᵥ p.1) j = ∑ i : m, M i j * p.1 i by simp [Matrix.mulVec, dotProduct],
      mul_comm p.2 (c j)]
    exact hj
  · simp only [List.mem_cons, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and] at hf
    rcases hf with rfl | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact ht
    · exact hπ i
    · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply,
        LinearMap.sum_apply, LinearMap.coe_comp, LinearMap.coe_proj, LinearMap.fst_apply,
        Function.comp_apply, Function.eval, smul_eq_mul, sub_nonneg]
      rw [show ∑ i : m, M i j * p.1 i = (Mᵀ *ᵥ p.1) j by simp [Matrix.mulVec, dotProduct],
        mul_comm (c j) p.2]
      exact hMul j

private lemma snd_nonneg_of_mem_homogenizedDualGenerators {M : Matrix m n K} {c : n → K}
    {z : (m → K) × K} (hz : z ∈ homogenizedDualGenerators M c) :
    0 ≤ z.2 :=
  ((mem_hull_homogenizedDualGenerators_iff M c z).mp (PointedCone.subset_hull hz)).1

private lemma hull_zeroSliceGenerators_homogenized_eq (M : Matrix m n K) (c : n → K) :
    (PointedCone.hull K ((homogenizedDualGenerators M c).zeroSliceGenerators : Set (m → K)) :
      Set (m → K)) = farkasRecessionCone M := by
  have hComap := Finset.comap_inl_hull_eq_hull_zeroSliceGenerators (homogenizedDualGenerators M c)
    fun _ hz ↦ snd_nonneg_of_mem_homogenizedDualGenerators hz
  ext σ
  have hMem : σ ∈ (PointedCone.hull K
      ((homogenizedDualGenerators M c).zeroSliceGenerators : Set (m → K)) : Set (m → K)) ↔
      (σ, (0 : K)) ∈ PointedCone.hull K (homogenizedDualGenerators M c : Set ((m → K) × K)) := by
    rw [SetLike.mem_coe, ← hComap]; rfl
  rw [hMem, mem_hull_homogenizedDualGenerators_iff, mem_farkasRecessionCone_iff]
  simp [and_comm]

/-- Every generator in `ineqDualVertices M c` belongs to `ineqDualPolyhedron M c`. -/
theorem ineqDualVertices_subset_ineqDualPolyhedron (M : Matrix m n K) (c : n → K) :
    (ineqDualVertices M c : Set (m → K)) ⊆ ineqDualPolyhedron M c := by
  intro v hv
  have hv1 := (mem_hull_homogenizedDualGenerators_iff M c (v, 1)).mp
    (Finset.mem_hull_one_of_mem_positiveSliceGenerators hv)
  rw [mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
  exact ⟨fun j ↦ by simpa using hv1.2.2 j, hv1.2.1⟩

/-- The pointed conic hull of the finite generator pool `farkasRayPool M` equals
`farkasRecessionCone M`. -/
theorem pointedCone_hull_farkasRayPool_eq (M : Matrix m n K) :
    (PointedCone.hull K (farkasRayPool M : Set (m → K)) : Set (m → K)) =
      farkasRecessionCone M :=
  hull_zeroSliceGenerators_homogenized_eq M 0

/-- Every generator in `farkasRayPool M` belongs to `farkasRecessionCone M`. -/
theorem farkasRayPool_subset_farkasRecessionCone (M : Matrix m n K) :
    (farkasRayPool M : Set (m → K)) ⊆ farkasRecessionCone M := by
  rw [← pointedCone_hull_farkasRayPool_eq]
  exact PointedCone.subset_hull

/-- **Minkowski–Weyl decomposition of the inequality-form dual polyhedron**: over any linearly
ordered field `K`, `ineqDualPolyhedron M c` decomposes as the Minkowski sum of the convex hull of
`ineqDualVertices M c` and the pointed cone generated by `farkasRayPool M`. -/
theorem ineqDualPolyhedron_eq_convexHull_add_cone (M : Matrix m n K) (c : n → K) :
    ineqDualPolyhedron M c =
      convexHull K (ineqDualVertices M c : Set (m → K)) +
        (PointedCone.hull K (farkasRayPool M : Set (m → K)) : Set (m → K)) := by
  have hSlice : {π : m → K | (π, (1 : K)) ∈
      PointedCone.hull K (homogenizedDualGenerators M c : Set ((m → K) × K))} =
      ineqDualPolyhedron M c := by
    ext π
    simp only [Set.mem_ofPred_eq, mem_hull_homogenizedDualGenerators_iff, zero_le_one, one_mul,
      true_and, mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff, and_comm]
  rw [← hSlice, Finset.setOf_prod_one_mem_hull_eq_convexHull_add (homogenizedDualGenerators M c)
    (fun _ hz ↦ snd_nonneg_of_mem_homogenizedDualGenerators hz),
    ineqDualVertices_def, hull_zeroSliceGenerators_homogenized_eq,
    pointedCone_hull_farkasRayPool_eq]

/-- Whenever `ineqDualPolyhedron M c` is nonempty, its finite vertex-generator pool
`ineqDualVertices M c` is nonempty. -/
theorem ineqDualVertices_nonempty_of_nonempty {M : Matrix m n K} {c : n → K}
    (h : (ineqDualPolyhedron M c).Nonempty) :
    (ineqDualVertices M c).Nonempty := by
  rw [ineqDualPolyhedron_eq_convexHull_add_cone] at h
  rcases h with ⟨_, ⟨q, hq, _, _, _⟩⟩
  exact Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨q, hq⟩)

end MinkowskiWeylTheorems

section MinkowskiWeylExistential

/-- Existential Minkowski–Weyl decomposition of the inequality-form dual polyhedron: for every
`M : Matrix m n K`, there exists a finite ray pool `R ⊆ farkasRecessionCone M` depending only on
`M` whose conic hull is `farkasRecessionCone M`, such that for every cost vector `c : n → K` there
exists a finite generator set `V ⊆ ineqDualPolyhedron M c` satisfying
`ineqDualPolyhedron M c = convexHull K V + PointedCone.hull K R` and nonemptiness preservation. -/
theorem exists_finset_minkowski_weyl_ineqDualPolyhedron {m n K : Type*}
    [Fintype m] [Finite n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : Matrix m n K) :
    ∃ R : Finset (m → K),
      (R : Set (m → K)) ⊆ farkasRecessionCone M ∧
      (PointedCone.hull K (R : Set (m → K)) : Set (m → K)) = farkasRecessionCone M ∧
      ∀ c : n → K, ∃ V : Finset (m → K),
        (V : Set (m → K)) ⊆ ineqDualPolyhedron M c ∧
        ineqDualPolyhedron M c =
          convexHull K (V : Set (m → K)) +
            (PointedCone.hull K (R : Set (m → K)) : Set (m → K)) ∧
        ((ineqDualPolyhedron M c).Nonempty → V.Nonempty) := by
  let _ : Fintype n := Fintype.ofFinite n
  exact ⟨farkasRayPool M, farkasRayPool_subset_farkasRecessionCone M,
    pointedCone_hull_farkasRayPool_eq M, fun c ↦
      ⟨ineqDualVertices M c, ineqDualVertices_subset_ineqDualPolyhedron M c,
        ineqDualPolyhedron_eq_convexHull_add_cone M c, ineqDualVertices_nonempty_of_nonempty⟩⟩

end MinkowskiWeylExistential

/-! ### 3. Finite-pool Farkas feasibility and vertex optimality cuts -/

section FinitePoolLPCuts

section OrderedFieldCuts

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Inequality-form Farkas characterization via `farkasRecessionCone`**: over any linearly
ordered field `K`, the primal system `M *ᵥ z ≥ b, z ≥ 0` is feasible if and only if `b ⬝ᵥ σ ≤ 0`
for every `σ ∈ farkasRecessionCone M`. -/
theorem exists_isIneqPrimalFeasible_iff_farkasRecessionCone (M : Matrix m n K) (b : m → K) :
    (∃ z : n → K, LinearProgramming.IsIneqPrimalFeasible M b z) ↔
      ∀ σ ∈ farkasRecessionCone M, b ⬝ᵥ σ ≤ 0 := by
  have hPrimal : (∃ z : n → K, LinearProgramming.IsIneqPrimalFeasible M b z) ↔
      ∃ z : n → K, 0 ≤ z ∧ (-M) *ᵥ z ≤ -b := exists_congr fun z ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff, and_comm]
    refine and_congr Iff.rfl ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
    · rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply]; exact neg_le_neg (h i)
    · have hi := h i; rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply] at hi
      exact neg_le_neg_iff.mp hi
  rw [hPrimal, (-M).exists_nonneg_mulVec_le_iff (-b)]
  refine ⟨fun h σ hσ ↦ ?_, fun h σ hσ0 hMσ ↦ ?_⟩
  · rw [mem_farkasRecessionCone_iff] at hσ
    have hDot := h σ hσ.2 fun j ↦ by
      rw [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.neg_apply]; exact neg_nonneg.mpr (hσ.1 j)
    rwa [neg_dotProduct, neg_nonneg] at hDot
  · rw [neg_dotProduct, neg_nonneg]
    exact h σ (mem_farkasRecessionCone_iff.mpr ⟨fun j ↦ by
      have hj := hMσ j; rwa [Matrix.transpose_neg, Matrix.neg_mulVec, Pi.zero_apply, Pi.neg_apply,
        neg_nonneg] at hj, hσ0⟩)

/-- **Finite-pool Farkas characterization**: over any linearly ordered field `K`, the primal system
`M *ᵥ z ≥ b, z ≥ 0` is feasible if and only if `b ⬝ᵥ r ≤ 0` for every ray generator
`r ∈ farkasRayPool M`. -/
theorem exists_isIneqPrimalFeasible_iff_farkasRayPool (M : Matrix m n K) (b : m → K) :
    (∃ z : n → K, LinearProgramming.IsIneqPrimalFeasible M b z) ↔
      ∀ r ∈ farkasRayPool M, b ⬝ᵥ r ≤ 0 := by
  rw [exists_isIneqPrimalFeasible_iff_farkasRecessionCone]
  refine ⟨fun h r hr ↦ h r (farkasRayPool_subset_farkasRecessionCone M hr), fun h σ hσ ↦ ?_⟩
  rw [← pointedCone_hull_farkasRayPool_eq, SetLike.mem_coe] at hσ
  obtain ⟨c, -, rfl⟩ := Submodule.mem_span_finset.mp hσ
  have hSum : b ⬝ᵥ ∑ r ∈ farkasRayPool M, c r • r =
      ∑ r ∈ farkasRayPool M, (c r : K) * (b ⬝ᵥ r) := by
    simp only [← Nonneg.coe_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [hSum]
  exact Finset.sum_nonpos fun r hr ↦ mul_nonpos_of_nonneg_of_nonpos (c r).val_nonneg (h r hr)

/-- **Finite-pool Farkas infeasibility certificate**: the primal system `M *ᵥ z ≥ b, z ≥ 0` is
infeasible if and only if some generator `r ∈ farkasRayPool M` satisfies `0 < b ⬝ᵥ r`. -/
theorem not_exists_isIneqPrimalFeasible_iff_exists_farkasRayPool (M : Matrix m n K) (b : m → K) :
    (¬ ∃ z : n → K, LinearProgramming.IsIneqPrimalFeasible M b z) ↔
      ∃ r ∈ farkasRayPool M, 0 < b ⬝ᵥ r := by
  rw [exists_isIneqPrimalFeasible_iff_farkasRayPool]
  push Not
  rfl

/-- **Finite-generator dual attainment and strong duality**: if `ineqDualPolyhedron M c` is
nonempty and the primal LP is feasible at `b`, then some generator `v ∈ ineqDualVertices M c` is
dual optimal and some `z : n → K` is primal optimal with `c ⬝ᵥ z = b ⬝ᵥ v`. -/
theorem exists_mem_ineqDualVertices_isIneqDualOptimal {M : Matrix m n K} {b : m → K} {c : n → K}
    (hDual : (ineqDualPolyhedron M c).Nonempty)
    (hPrimal : ∃ z : n → K, LinearProgramming.IsIneqPrimalFeasible M b z) :
    ∃ v ∈ ineqDualVertices M c, ∃ z : n → K,
      LinearProgramming.IsIneqDualOptimal M b c v ∧
      LinearProgramming.IsIneqPrimalOptimal M b c z ∧
      c ⬝ᵥ z = b ⬝ᵥ v := by
  have hVne : (ineqDualVertices M c).Nonempty := ineqDualVertices_nonempty_of_nonempty hDual
  obtain ⟨v, hv, hvMax⟩ := Finset.exists_max_image (ineqDualVertices M c) (fun u ↦ b ⬝ᵥ u) hVne
  have hvFeas : LinearProgramming.IsIneqDualFeasible M c v :=
    mem_ineqDualPolyhedron_iff.mp (ineqDualVertices_subset_ineqDualPolyhedron M c hv)
  have hConvHalf : Convex K {u : m → K | b ⬝ᵥ u ≤ b ⬝ᵥ v} := by
    intro u₁ hu₁ u₂ hu₂ a₁ a₂ ha₁ ha₂ hab
    rw [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
    calc
      a₁ * (b ⬝ᵥ u₁) + a₂ * (b ⬝ᵥ u₂) ≤ a₁ * (b ⬝ᵥ v) + a₂ * (b ⬝ᵥ v) :=
        add_le_add (mul_le_mul_of_nonneg_left hu₁ ha₁) (mul_le_mul_of_nonneg_left hu₂ ha₂)
      _ = (a₁ + a₂) * (b ⬝ᵥ v) := (add_mul a₁ a₂ (b ⬝ᵥ v)).symm
      _ = b ⬝ᵥ v := by rw [hab, one_mul]
  have hvOpt : LinearProgramming.IsIneqDualOptimal M b c v := by
    rw [LinearProgramming.isIneqDualOptimal_iff]
    refine ⟨hvFeas, fun π hπ ↦ ?_⟩
    have hπMem : π ∈ ineqDualPolyhedron M c := mem_ineqDualPolyhedron_iff.mpr hπ
    rw [ineqDualPolyhedron_eq_convexHull_add_cone] at hπMem
    rcases Set.mem_add.mp hπMem with ⟨q, hq, σ, hσ, rfl⟩
    have hqLe : b ⬝ᵥ q ≤ b ⬝ᵥ v :=
      convexHull_min (fun u hu ↦ hvMax u hu) hConvHalf hq
    rw [pointedCone_hull_farkasRayPool_eq] at hσ
    have hσLe : b ⬝ᵥ σ ≤ 0 :=
      (exists_isIneqPrimalFeasible_iff_farkasRecessionCone M b).mp hPrimal σ hσ
    rw [dotProduct_add]
    exact (add_le_add hqLe hσLe).trans_eq (add_zero _)
  obtain ⟨z, y, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      hPrimal ⟨v, hvFeas⟩
  have hyEq : b ⬝ᵥ y = b ⬝ᵥ v :=
    le_antisymm (hvOpt.dotProduct_le hyOpt.isIneqDualFeasible)
      (hyOpt.dotProduct_le hvOpt.isIneqDualFeasible)
  exact ⟨v, hv, z, hvOpt, hzOpt, hEq.trans hyEq⟩

end OrderedFieldCuts

section RealLPCuts

/-- Optimal value `sInf ((c ⬝ᵥ ·) '' {z | IsIneqPrimalFeasible M b z})` of an inequality-form
recourse linear program over `ℝ`. -/
noncomputable def lpRecourseVal {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ) : ℝ :=
  sInf ((c ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsIneqPrimalFeasible M b z})

lemma lpRecourseVal_def {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ) :
    lpRecourseVal M c b =
      sInf ((c ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsIneqPrimalFeasible M b z}) := rfl

@[simp, grind =] lemma lpRecourseVal_apply {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (c : n → ℝ) (b : m → ℝ) :
    lpRecourseVal M c b =
      sInf ((c ⬝ᵥ ·) '' {z : n → ℝ | LinearProgramming.IsIneqPrimalFeasible M b z}) := rfl

/-- Over `ℝ`, whenever `ineqDualPolyhedron M c` is nonempty and the primal LP is feasible at `b`,
some finite-pool generator `v ∈ ineqDualVertices M c` is dual optimal and attains
`lpRecourseVal M c b = b ⬝ᵥ v`. -/
theorem exists_mem_ineqDualVertices_lpRecourseVal_eq {m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {b : m → ℝ} {c : n → ℝ}
    (hDual : (ineqDualPolyhedron M c).Nonempty)
    (hPrimal : ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M b z) :
    ∃ v ∈ ineqDualVertices M c,
      LinearProgramming.IsIneqDualOptimal M b c v ∧ lpRecourseVal M c b = b ⬝ᵥ v := by
  obtain ⟨v, hv, z, hvOpt, hzOpt, hEq⟩ :=
    exists_mem_ineqDualVertices_isIneqDualOptimal hDual hPrimal
  exact ⟨v, hv, hvOpt, (lpRecourseVal_apply M c b).trans (hzOpt.dotProduct_eq_sInf.symm.trans hEq)⟩

/-- Any dual-feasible multiplier `π ∈ ineqDualPolyhedron M c` induces a valid Benders optimality
cut `x ↦ b x ⬝ᵥ π` for `x ↦ lpRecourseVal M c (b x)` on any master domain `P` where the recourse
LP is primal feasible. -/
theorem isBendersCut_ineqDual {X m n : Type*} [Fintype m] [Fintype n]
    {P : Set X} {M : Matrix m n ℝ} {c : n → ℝ} {b : X → m → ℝ} {π : m → ℝ}
    (hπ : π ∈ ineqDualPolyhedron M c)
    (hPrimal : ∀ x ∈ P, ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M (b x) z) :
    IsBendersCut P (fun x ↦ lpRecourseVal M c (b x)) (fun x ↦ b x ⬝ᵥ π) := by
  rw [isBendersCut_iff]
  intro x hx
  rcases hPrimal x hx with ⟨z₀, hz₀⟩
  rw [lpRecourseVal_apply]
  refine le_csInf ⟨c ⬝ᵥ z₀, z₀, hz₀, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  exact LinearProgramming.ineq_weak_duality hz (mem_ineqDualPolyhedron_iff.mp hπ)

/-- When `π` is dual optimal at `b x₀` and the recourse LP is primal feasible at `b x₀`, the dual
Benders cut `x ↦ b x ⬝ᵥ π` is exact at `x₀`. -/
theorem ineqDual_cut_exact {X m n : Type*} [Fintype m] [Fintype n]
    {M : Matrix m n ℝ} {c : n → ℝ} {b : X → m → ℝ} {x₀ : X} {π : m → ℝ}
    (hOpt : LinearProgramming.IsIneqDualOptimal M (b x₀) c π)
    (hPrimal : ∃ z : n → ℝ, LinearProgramming.IsIneqPrimalFeasible M (b x₀) z) :
    b x₀ ⬝ᵥ π = lpRecourseVal M c (b x₀) := by
  obtain ⟨z, y, hzOpt, hyOpt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      hPrimal ⟨π, hOpt.isIneqDualFeasible⟩
  have hπy : b x₀ ⬝ᵥ π = b x₀ ⬝ᵥ y :=
    le_antisymm (hyOpt.dotProduct_le hOpt.isIneqDualFeasible)
      (hOpt.dotProduct_le hyOpt.isIneqDualFeasible)
  rw [lpRecourseVal_apply, ← hzOpt.dotProduct_eq_sInf, hEq, hπy]

end RealLPCuts

end FinitePoolLPCuts

/-! ### 4. Finite convergence of multi-scenario LP Benders decomposition -/

section MultiScenarioLPBenders

/-- The multi-scenario recourse-feasible master domain consisting of decisions `x : X` for which
every scenario subproblem `(M ω) *ᵥ z ≥ b ω x, z ≥ 0` admits a feasible recourse vector. -/
def lpRecourseFeasibleDom {X Ω : Type*} {m n : Ω → Type*} [∀ ω, Fintype (n ω)]
    (M : ∀ ω, Matrix (m ω) (n ω) ℝ) (b : ∀ ω, X → m ω → ℝ) : Set X :=
  {x | ∀ ω, ∃ z : n ω → ℝ, LinearProgramming.IsIneqPrimalFeasible (M ω) (b ω x) z}

lemma lpRecourseFeasibleDom_def {X Ω : Type*} {m n : Ω → Type*} [∀ ω, Fintype (n ω)]
    (M : ∀ ω, Matrix (m ω) (n ω) ℝ) (b : ∀ ω, X → m ω → ℝ) :
    lpRecourseFeasibleDom M b =
      {x | ∀ ω, ∃ z : n ω → ℝ, LinearProgramming.IsIneqPrimalFeasible (M ω) (b ω x) z} := rfl

@[simp, grind =] lemma mem_lpRecourseFeasibleDom_iff {X Ω : Type*} {m n : Ω → Type*}
    [∀ ω, Fintype (n ω)] {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {x : X} :
    x ∈ lpRecourseFeasibleDom M b ↔
      ∀ ω, ∃ z : n ω → ℝ, LinearProgramming.IsIneqPrimalFeasible (M ω) (b ω x) z := Iff.rfl

/-- **Violated-cut dichotomy for multi-scenario LP Benders decomposition**: if every scenario dual
polyhedron is nonempty and a master candidate `(x, φ)` fails the convergence condition
`x ∈ lpRecourseFeasibleDom M b ∧ ∀ ω, lpRecourseVal (M ω) (c ω) (b ω x) ≤ φ ω`, then either some
scenario Farkas ray in `farkasRayPool (M ω)` separates `x`, or `x ∈ lpRecourseFeasibleDom M b` and
some scenario dual generator in `ineqDualVertices (M ω) (c ω)` strictly violates `φ ω` while
attaining `lpRecourseVal (M ω) (c ω) (b ω x)`. -/
theorem lpBenders_violated_cut_dichotomy {X Ω : Type*} {m n : Ω → Type*}
    [∀ ω, Fintype (m ω)] [∀ ω, Fintype (n ω)]
    {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {c : ∀ ω, n ω → ℝ}
    (hDual : ∀ ω, (ineqDualPolyhedron (M ω) (c ω)).Nonempty)
    {x : X} {φ : Ω → ℝ}
    (hNotConv : ¬ (x ∈ lpRecourseFeasibleDom M b ∧
      ∀ ω, lpRecourseVal (M ω) (c ω) (b ω x) ≤ φ ω)) :
    (∃ ω, ∃ r ∈ farkasRayPool (M ω), 0 < b ω x ⬝ᵥ r) ∨
      (x ∈ lpRecourseFeasibleDom M b ∧
        ∃ ω, ∃ v ∈ ineqDualVertices (M ω) (c ω),
          φ ω < b ω x ⬝ᵥ v ∧ b ω x ⬝ᵥ v = lpRecourseVal (M ω) (c ω) (b ω x)) := by
  by_cases hx : x ∈ lpRecourseFeasibleDom M b
  · right
    have hNotLe : ¬ ∀ ω, lpRecourseVal (M ω) (c ω) (b ω x) ≤ φ ω := fun hAll ↦ hNotConv ⟨hx, hAll⟩
    push Not at hNotLe
    rcases hNotLe with ⟨ω, hLt⟩
    obtain ⟨v, hv, -, hVal⟩ :=
      exists_mem_ineqDualVertices_lpRecourseVal_eq (hDual ω)
        ((mem_lpRecourseFeasibleDom_iff.mp hx) ω)
    exact ⟨hx, ω, v, hv, hVal ▸ hLt, hVal.symm⟩
  · left
    rw [mem_lpRecourseFeasibleDom_iff] at hx
    rcases not_forall.mp hx with ⟨ω, hInfeas⟩
    obtain ⟨r, hr, hPos⟩ :=
      (not_exists_isIneqPrimalFeasible_iff_exists_farkasRayPool (M ω) (b ω x)).mp hInfeas
    exact ⟨ω, r, hr, hPos⟩

/-- **Finite iteration bound for multi-scenario LP Benders loops**: if at every non-converged step
`t`, an iterate sequence `(x t, φ t)` adds either a violated ray cut from `R ω` enforced on all
future steps `s > t` or a violated vertex cut from `V ω` enforced on all future steps `s > t`, then
the set of non-converged steps is finite of cardinality at most `∑ ω, ((R ω).card + (V ω).card)`,
and some step `T ≤ ∑ ω, ((R ω).card + (V ω).card)` satisfies the convergence condition. -/
theorem lpBenders_finite_termination {X Ω : Type*} {m n : Ω → Type*}
    [Fintype Ω] [∀ ω, Fintype (m ω)] [∀ ω, Fintype (n ω)]
    {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {c : ∀ ω, n ω → ℝ}
    (R V : ∀ ω, Finset (m ω → ℝ))
    {x : ℕ → X} {φ : ℕ → Ω → ℝ}
    (hStep : ∀ t,
      ¬ (x t ∈ lpRecourseFeasibleDom M b ∧
          ∀ ω, lpRecourseVal (M ω) (c ω) (b ω (x t)) ≤ φ t ω) →
        (∃ ω, ∃ r ∈ R ω, 0 < b ω (x t) ⬝ᵥ r ∧ ∀ s > t, b ω (x s) ⬝ᵥ r ≤ 0) ∨
        (∃ ω, ∃ v ∈ V ω, φ t ω < b ω (x t) ⬝ᵥ v ∧ ∀ s > t, b ω (x s) ⬝ᵥ v ≤ φ s ω)) :
    let D : ℕ → Prop := fun t ↦
      x t ∈ lpRecourseFeasibleDom M b ∧
        ∀ ω, lpRecourseVal (M ω) (c ω) (b ω (x t)) ≤ φ t ω
    {t : ℕ | ¬ D t}.Finite ∧
      {t : ℕ | ¬ D t}.ncard ≤ ∑ ω : Ω, ((R ω).card + (V ω).card) ∧
      ∃ T ≤ ∑ ω : Ω, ((R ω).card + (V ω).card), D T := by
  classical
  intro D
  by_cases hAll : ∀ t, D t
  · rw [show {t : ℕ | ¬ D t} = ∅ by ext t; simp [hAll t]]
    exact ⟨Set.finite_empty, by simp, 0, Nat.zero_le _, hAll 0⟩
  · push Not at hAll
    rcases hAll with ⟨t₀, ht₀⟩
    let γ := (Σ ω : Ω, m ω → ℝ) ⊕ (Σ ω : Ω, m ω → ℝ)
    let pool : Finset γ :=
      ((Finset.univ : Finset Ω).sigma R).disjSum ((Finset.univ : Finset Ω).sigma V)
    let eval : γ → X × (Ω → ℝ) → ℝ := fun g p ↦ match g with
      | Sum.inl ⟨ω, r⟩ => b ω p.1 ⬝ᵥ r
      | Sum.inr ⟨ω, v⟩ => b ω p.1 ⬝ᵥ v - p.2 ω
    have hCodeEx : ∀ t, ¬ D t →
        ∃ g ∈ (pool : Set γ), 0 < eval g (x t, φ t) ∧ ∀ s, t < s → eval g (x s, φ s) ≤ 0 := by
      intro t ht
      rcases hStep t ht with ⟨ω, r, hr, hPos, hFut⟩ | ⟨ω, v, hv, hLt, hFut⟩
      · exact ⟨Sum.inl ⟨ω, r⟩,
          Finset.inl_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ ω, hr⟩),
          hPos, fun s hs ↦ hFut s hs⟩
      · exact ⟨Sum.inr ⟨ω, v⟩,
          Finset.inr_mem_disjSum.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ ω, hv⟩),
          sub_pos.mpr hLt, fun s hs ↦ sub_nonpos.mpr (hFut s hs)⟩
    let g₀ : γ := (hCodeEx t₀ ht₀).choose
    let cutAt : ℕ → γ := fun t ↦ if ht : ¬ D t then (hCodeEx t ht).choose else g₀
    have hCut : ∀ s t, s < t → ¬ D s → eval (cutAt s) (x t, φ t) ≤ 0 := fun s t hst hs ↦ by
      simp only [cutAt, hs]
      exact (hCodeEx s hs).choose_spec.2.2 t hst
    have hViol : ∀ t, ¬ D t → cutAt t ∈ (pool : Set γ) ∧ 0 < eval (cutAt t) (x t, φ t) :=
      fun t ht ↦ by
        simp only [cutAt, ht]
        exact ⟨(hCodeEx t ht).choose_spec.1, (hCodeEx t ht).choose_spec.2.1⟩
    obtain ⟨-, hFin, hNcard, hTerm⟩ := cuttingPlane_finite_termination pool.finite_toSet eval
      (fun t ↦ (x t, φ t)) (fun _ ↦ 0) cutAt D hCut hViol
    have hPoolCard : (pool : Set γ).ncard = ∑ ω : Ω, ((R ω).card + (V ω).card) := by
      rw [Set.ncard_coe_finset, Finset.card_disjSum, Finset.card_sigma, Finset.card_sigma,
        ← Finset.sum_add_distrib]
    rw [hPoolCard] at hNcard hTerm
    exact ⟨hFin, hNcard, hTerm⟩

/-- Canonical specialization of `lpBenders_finite_termination` to the Minkowski–Weyl pools
`farkasRayPool (M ω)` and `ineqDualVertices (M ω) (c ω)`. -/
theorem lpBenders_finite_termination_canonical {X Ω : Type*} {m n : Ω → Type*}
    [Fintype Ω] [∀ ω, Fintype (m ω)] [∀ ω, Fintype (n ω)]
    {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {c : ∀ ω, n ω → ℝ}
    {x : ℕ → X} {φ : ℕ → Ω → ℝ}
    (hStep : ∀ t,
      ¬ (x t ∈ lpRecourseFeasibleDom M b ∧
          ∀ ω, lpRecourseVal (M ω) (c ω) (b ω (x t)) ≤ φ t ω) →
        (∃ ω, ∃ r ∈ farkasRayPool (M ω),
          0 < b ω (x t) ⬝ᵥ r ∧ ∀ s > t, b ω (x s) ⬝ᵥ r ≤ 0) ∨
        (∃ ω, ∃ v ∈ ineqDualVertices (M ω) (c ω),
          φ t ω < b ω (x t) ⬝ᵥ v ∧ ∀ s > t, b ω (x s) ⬝ᵥ v ≤ φ s ω)) :
    let D : ℕ → Prop := fun t ↦
      x t ∈ lpRecourseFeasibleDom M b ∧
        ∀ ω, lpRecourseVal (M ω) (c ω) (b ω (x t)) ≤ φ t ω
    {t : ℕ | ¬ D t}.Finite ∧
      {t : ℕ | ¬ D t}.ncard ≤
        ∑ ω : Ω, ((farkasRayPool (M ω)).card + (ineqDualVertices (M ω) (c ω)).card) ∧
      ∃ T ≤ ∑ ω : Ω, ((farkasRayPool (M ω)).card + (ineqDualVertices (M ω) (c ω)).card), D T :=
  lpBenders_finite_termination
    (fun ω ↦ farkasRayPool (M ω)) (fun ω ↦ ineqDualVertices (M ω) (c ω)) hStep

/-- **Global optimality of converged LP Benders iterates under monotone risk aggregation**: if
`F : X → (Ω → ℝ) → ℝ` is coordinatewise monotone in its recourse argument, `masterSet` contains
`(x, ω ↦ lpRecourseVal (M ω) (c ω) (b ω x))` for every `x ∈ P ∩ lpRecourseFeasibleDom M b`, and a
converged iterate `(xT, φT)` minimizes `p ↦ F p.1 p.2` over `masterSet`, then `xT` globally
minimizes `x ↦ F x (ω ↦ lpRecourseVal (M ω) (c ω) (b ω x))` over `P ∩ lpRecourseFeasibleDom M b`
with zero master gap. -/
theorem lpBenders_global_optimality_of_monotone {X Ω : Type*} {m n : Ω → Type*}
    [∀ ω, Fintype (n ω)]
    {P : Set X} {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {c : ∀ ω, n ω → ℝ}
    {F : X → (Ω → ℝ) → ℝ} {masterSet : Set (X × (Ω → ℝ))} {xT : X} {φT : Ω → ℝ}
    (hMono : ∀ x (φ₁ φ₂ : Ω → ℝ), (∀ ω, φ₁ ω ≤ φ₂ ω) → F x φ₁ ≤ F x φ₂)
    (hRelax : ∀ x ∈ P ∩ lpRecourseFeasibleDom M b,
      (x, fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω x)) ∈ masterSet)
    (hMin : IsMinOn (fun p : X × (Ω → ℝ) ↦ F p.1 p.2) masterSet (xT, φT))
    (hxT : xT ∈ P ∩ lpRecourseFeasibleDom M b)
    (hConv : ∀ ω, lpRecourseVal (M ω) (c ω) (b ω xT) ≤ φT ω) :
    IsMinOn (fun x ↦ F x (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω x)))
        (P ∩ lpRecourseFeasibleDom M b) xT ∧
      F xT (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω xT)) = F xT φT := by
  have hLePhi : F xT (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω xT)) ≤ F xT φT :=
    hMono xT _ φT hConv
  have hPhiLe : ∀ x ∈ P ∩ lpRecourseFeasibleDom M b,
      F xT φT ≤ F x (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω x)) :=
    fun x hx ↦ isMinOn_iff.mp hMin _ (hRelax x hx)
  refine ⟨isMinOn_iff.mpr fun x hx ↦ hLePhi.trans (hPhiLe x hx),
    le_antisymm hLePhi (hPhiLe xT hxT)⟩

/-- Cut-relaxation specialization of `lpBenders_global_optimality_of_monotone`: when the master
relaxation is cut out inside `P × (Ω → ℝ)` by valid Farkas recession rays `R ω` and valid dual
multipliers `V ω`, any converged master minimizer `(xT, φT)` globally minimizes the true monotone
recourse objective over `P ∩ lpRecourseFeasibleDom M b` with exact objective value. -/
theorem lpBenders_global_optimality_cuts {X Ω : Type*} {m n : Ω → Type*}
    [∀ ω, Fintype (m ω)] [∀ ω, Fintype (n ω)]
    {P : Set X} {M : ∀ ω, Matrix (m ω) (n ω) ℝ} {b : ∀ ω, X → m ω → ℝ} {c : ∀ ω, n ω → ℝ}
    {R V : ∀ ω, Set (m ω → ℝ)} {F : X → (Ω → ℝ) → ℝ} {xT : X} {φT : Ω → ℝ}
    (hR : ∀ ω, R ω ⊆ farkasRecessionCone (M ω))
    (hV : ∀ ω, V ω ⊆ ineqDualPolyhedron (M ω) (c ω))
    (hMono : ∀ x (φ₁ φ₂ : Ω → ℝ), (∀ ω, φ₁ ω ≤ φ₂ ω) → F x φ₁ ≤ F x φ₂)
    (hMin : IsMinOn (fun p : X × (Ω → ℝ) ↦ F p.1 p.2)
      {p | p.1 ∈ P ∧ (∀ ω, ∀ r ∈ R ω, b ω p.1 ⬝ᵥ r ≤ 0) ∧
        ∀ ω, ∀ v ∈ V ω, b ω p.1 ⬝ᵥ v ≤ p.2 ω} (xT, φT))
    (hxT : xT ∈ P ∩ lpRecourseFeasibleDom M b)
    (hConv : ∀ ω, lpRecourseVal (M ω) (c ω) (b ω xT) ≤ φT ω) :
    IsMinOn (fun x ↦ F x (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω x)))
        (P ∩ lpRecourseFeasibleDom M b) xT ∧
      F xT (fun ω ↦ lpRecourseVal (M ω) (c ω) (b ω xT)) = F xT φT := by
  refine lpBenders_global_optimality_of_monotone hMono (fun x hx ↦ ?_) hMin hxT hConv
  refine ⟨hx.1, fun ω r hr ↦ ?_, fun ω v hv ↦ ?_⟩
  · exact (exists_isIneqPrimalFeasible_iff_farkasRecessionCone (M ω) (b ω x)).mp
      ((mem_lpRecourseFeasibleDom_iff.mp hx.2) ω) r (hR ω hr)
  · have hCut := isBendersCut_ineqDual (P := lpRecourseFeasibleDom M b) (b := b ω) (hV ω hv)
      fun y hy ↦ (mem_lpRecourseFeasibleDom_iff.mp hy) ω
    exact isBendersCut_iff.mp hCut x hx.2

end MultiScenarioLPBenders

/-! ### 5. Two-dimensional continuous LP Benders and Farkas separation witness -/

section Witness

/-- Concrete two-dimensional LP Benders and Farkas separation witness on `Fin 2` over the
continuous master interval `P = Set.Icc (0 : ℝ) 2`:
1. For `M z ≥ (x, 1 - x), z ≥ 0` with cost `c = (1, 1)`, dual vertices `v₁ = (0, 1)` (optimal at
   `x = 0` with value `1`) and `v₂ = (1, 0)` (optimal at `x = 2` with value `2`) induce valid
   Benders cuts `1 - x ≤ φ` and `x ≤ φ` that jointly certify the exact interior continuous
   minimizer `x* = 1 / 2` with `lpRecourseVal M c (b (1 / 2)) = 1 / 2`.
2. For the contradictory constraint matrix `M'` imposing `z₀ + z₁ ≥ x` and `-(z₀ + z₁) ≥ 0`, a
   single Farkas ray separates every `x > 0` as primal infeasible while `x = 0` remains feasible. -/
theorem exists_nontrivial_polyhedral_lp_benders_witness :
    let P : Set ℝ := Set.Icc (0 : ℝ) 2
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 1 else 0
    let b : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then x else 1 - x
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let v₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
    let v₂ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let M' : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let b' : ℝ → Fin 2 → ℝ := fun x i ↦ if i = 0 then x else 0
    v₁ ∈ ineqDualPolyhedron M c ∧
      v₂ ∈ ineqDualPolyhedron M c ∧
      LinearProgramming.IsIneqDualOptimal M (b 0) c v₁ ∧
      lpRecourseVal M c (b 0) = 1 ∧
      LinearProgramming.IsIneqDualOptimal M (b 2) c v₂ ∧
      lpRecourseVal M c (b 2) = 2 ∧
      IsBendersCut P (fun x ↦ lpRecourseVal M c (b x)) (fun x ↦ b x ⬝ᵥ v₁) ∧
      IsBendersCut P (fun x ↦ lpRecourseVal M c (b x)) (fun x ↦ b x ⬝ᵥ v₂) ∧
      lpRecourseVal M c (b (1 / 2)) = 1 / 2 ∧
      IsMinOn (fun x ↦ lpRecourseVal M c (b x)) P (1 / 2) ∧
      (∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M' (b' 0) z) ∧
      (∀ x : ℝ, 0 < x →
        (∃ r ∈ farkasRayPool M', 0 < b' x ⬝ᵥ r) ∧
          ¬ ∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M' (b' x) z) := by
  intro P M b c v₁ v₂ M' b'
  have hv₁Mem : v₁ ∈ ineqDualPolyhedron M c := by
    rw [mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [M, c, v₁, Matrix.mulVec, dotProduct],
      fun i ↦ by fin_cases i <;> norm_num [v₁]⟩
  have hv₂Mem : v₂ ∈ ineqDualPolyhedron M c := by
    rw [mem_ineqDualPolyhedron_iff, LinearProgramming.isIneqDualFeasible_iff]
    exact ⟨fun j ↦ by fin_cases j <;> norm_num [M, c, v₂, Matrix.mulVec, dotProduct],
      fun i ↦ by fin_cases i <;> norm_num [v₂]⟩
  have hFeas (x z₀ : ℝ) (h0 : x ≤ z₀) (h1 : 1 - x ≤ z₀) (hz₀ : 0 ≤ z₀) :
      LinearProgramming.IsIneqPrimalFeasible M (b x) (fun j ↦ if j = 0 then z₀ else 0) :=
    LinearProgramming.isIneqPrimalFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [M, b, Matrix.mulVec, dotProduct] <;> linarith,
        fun j ↦ by fin_cases j <;> simp [hz₀]⟩
  have hPrimalP : ∀ x ∈ P, ∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M (b x) z :=
    fun x hx ↦ ⟨_, hFeas x 2 hx.2 (by linarith [hx.1]) (by norm_num)⟩
  have hz0 := hFeas 0 1 zero_le_one (by norm_num) zero_le_one
  have hv₁Opt : LinearProgramming.IsIneqDualOptimal M (b 0) c v₁ :=
    LinearProgramming.isIneqDualOptimal_iff.mpr ⟨mem_ineqDualPolyhedron_iff.mp hv₁Mem, fun π hπ ↦
      (LinearProgramming.ineq_weak_duality hz0 hπ).trans_eq (by norm_num [c, b, v₁, dotProduct])⟩
  have hVal0 : lpRecourseVal M c (b 0) = 1 := by
    rw [← ineqDual_cut_exact (b := b) hv₁Opt ⟨_, hz0⟩]; norm_num [b, v₁, dotProduct]
  have hz2 := hFeas 2 2 le_rfl (by norm_num) (by norm_num)
  have hv₂Opt : LinearProgramming.IsIneqDualOptimal M (b 2) c v₂ :=
    LinearProgramming.isIneqDualOptimal_iff.mpr ⟨mem_ineqDualPolyhedron_iff.mp hv₂Mem, fun π hπ ↦
      (LinearProgramming.ineq_weak_duality hz2 hπ).trans_eq (by norm_num [c, b, v₂, dotProduct])⟩
  have hVal2 : lpRecourseVal M c (b 2) = 2 := by
    rw [← ineqDual_cut_exact (b := b) hv₂Opt ⟨_, hz2⟩]; norm_num [b, v₂, dotProduct]
  have hCut₁ := isBendersCut_ineqDual hv₁Mem hPrimalP
  have hCut₂ := isBendersCut_ineqDual hv₂Mem hPrimalP
  have hzHalf := hFeas (1 / 2) (1 / 2) le_rfl (by norm_num) (by norm_num)
  have hValHalf : lpRecourseVal M c (b (1 / 2)) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hBdd : BddBelow
          ((c ⬝ᵥ ·) '' {z | LinearProgramming.IsIneqPrimalFeasible M (b (1 / 2)) z}) :=
        ⟨b (1 / 2) ⬝ᵥ v₂, by
          rintro _ ⟨z, hz, rfl⟩
          exact LinearProgramming.ineq_weak_duality hz (mem_ineqDualPolyhedron_iff.mp hv₂Mem)⟩
      rw [lpRecourseVal_apply]
      exact (csInf_le hBdd ⟨_, hzHalf, rfl⟩).trans_eq (by norm_num [c, dotProduct])
    · have hGe := isBendersCut_iff.mp hCut₂ (1 / 2) ⟨by norm_num, by norm_num⟩
      have hCutVal : b (1 / 2) ⬝ᵥ v₂ = 1 / 2 := by norm_num [b, v₂, dotProduct]
      linarith
  have hMinHalf : IsMinOn (fun x ↦ lpRecourseVal M c (b x)) P (1 / 2) :=
    isMinOn_iff.mpr fun x hx ↦ by
      have hc1 := isBendersCut_iff.mp hCut₁ x hx; have hc2 := isBendersCut_iff.mp hCut₂ x hx
      have he1 : b x ⬝ᵥ v₁ = 1 - x := by simp [b, v₁, dotProduct]
      have he2 : b x ⬝ᵥ v₂ = x := by simp [b, v₂, dotProduct]
      rw [hValHalf]; linarith
  have hFeas0' : ∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M' (b' 0) z :=
    ⟨0, LinearProgramming.isIneqPrimalFeasible_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [M', b', Matrix.mulVec_zero], fun _ ↦ le_rfl⟩⟩
  have hInfeas' : ∀ x : ℝ, 0 < x → (∃ r ∈ farkasRayPool M', 0 < b' x ⬝ᵥ r) ∧
      ¬ ∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M' (b' x) z := fun x hx ↦ by
    have hNot : ¬ ∃ z : Fin 2 → ℝ, LinearProgramming.IsIneqPrimalFeasible M' (b' x) z := by
      rw [exists_isIneqPrimalFeasible_iff_farkasRecessionCone]; intro hAll
      have hRayMem : (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ farkasRecessionCone M' :=
        mem_farkasRecessionCone_iff.mpr
          ⟨fun j ↦ by fin_cases j <;> norm_num [M', Matrix.mulVec, dotProduct], fun _ ↦ zero_le_one⟩
      have hLe := hAll _ hRayMem
      have hDot : b' x ⬝ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = x := by simp [b', dotProduct]
      linarith
    exact ⟨(not_exists_isIneqPrimalFeasible_iff_exists_farkasRayPool M' (b' x)).mp hNot, hNot⟩
  exact ⟨hv₁Mem, hv₂Mem, hv₁Opt, hVal0, hv₂Opt, hVal2, hCut₁, hCut₂, hValHalf, hMinHalf, hFeas0',
    hInfeas'⟩

end Witness

end Optimization
