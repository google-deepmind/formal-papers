module

public import PaperLib.Dynamics.NilfactorGowers.MalcevHaar
public import PaperLib.Dynamics.NilfactorGowers.MalcevPoly

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Geometry.Lie.Exponential.Derivative.Formula
import TauCeti.Geometry.Lie.Exponential.LocalInverse

/-!
# Lie-Group to Coordinate Malcev Bridge

Connects adapted Malcev bases on filtered nilmanifolds `(G / Γ, F, X)` directly to the algebraic
coordinate Malcev calculus:

* `QuotientGroup.malcevStructConst`: Lie-bracket structure constants
  `c i j r = X.repr ⁅X i, X j⁆ r`.
* `QuotientGroup.lieExp_bchCoord`, `QuotientGroup.lieExp_malcevToExp`,
  `QuotientGroup.malcevCoordInv_malcevMul`, `QuotientGroup.malcevCoordInv_malcevInv`: global
  Baker–Campbell–Hausdorff multiplication and second-kind coordinate laws via the exponential
  differential ODE.
* `QuotientGroup.exists_isCoordMalcev_of_hasMalcevComplexityAtMost`: extracts the graded
  coordinate Malcev structure `IsCoordMalcev s d Q deg c` and filtration characterization.
* `QuotientGroup.malcevPsi`, `QuotientGroup.continuous_malcevPsi`,
  `QuotientGroup.isPolySeq_iff_isCoordPolySeq`: continuous inverse Malcev coordinates and exact
  equivalence between group and coordinate polynomial sequences.
* `QuotientGroup.isCoordHorizChar_of_isMalcevCharFreq`, `QuotientGroup.coordHorizChar`: exact
  bijection between Lie-group horizontal characters and coordinate horizontal characters.
* `QuotientGroup.norm_coset_pullback_malcevMul_sub_le`,
  `QuotientGroup.integral_quotient_eq_unitCubeMeasure`: global left-translation Lipschitz pullback
  and Fubini Haar-integral transfer to `unitCubeMeasure d`.
-/

@[expose] public section

open AddCircle Filter MeasureTheory Metric Set Topology Manifold
open scoped ContDiff Manifold Real ENNReal Topology

namespace QuotientGroup

/-! ### Section 1: Structure Constants and Global Baker–Campbell–Hausdorff Law -/

private lemma basis_repr_sum_smul {ι R M : Type*} [Fintype ι] [Semiring R] [AddCommMonoid M]
    [Module R M] (B : Module.Basis ι R M) (f : ι → R) (r : ι) :
    B.repr (∑ i : ι, f i • B i) r = f r := by
  classical
  have hsum : ∀ (s : Finset ι) (g : ι → ι →₀ R), (∑ i ∈ s, g i) r = ∑ i ∈ s, g i r := by
    intro s g
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]
  rw [map_sum, hsum, Finset.sum_eq_single r]
  · simp [map_smul, B.repr_self]
  · intro i _ hi; simp [map_smul, B.repr_self, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lie-bracket structure constants $c_{i,j}^r$ of a basis $\mathcal{X}$ of left-invariant
derivations: $[X_i, X_j] = \sum_r c_{i,j}^r X_r$. -/
noncomputable def malcevStructConst {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (i j r : Fin d) : ℝ :=
  X.repr ⁅X i, X j⁆ r

lemma malcevStructConst_def {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (i j r : Fin d) :
    malcevStructConst X i j r = X.repr ⁅X i, X j⁆ r := rfl

theorem malcevStructConst_skew {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (i j r : Fin d) :
    malcevStructConst X i j r = -malcevStructConst X j i r := by
  rw [malcevStructConst_def, malcevStructConst_def, ← lie_skew (X j) (X i), map_neg,
    neg_apply, neg_neg]

private lemma lie_sum_smul_eq_adCoord {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (u v : Fin d → ℝ) :
    ⁅∑ i : Fin d, u i • X i, ∑ j : Fin d, v j • X j⁆ =
      ∑ r : Fin d, adCoord (malcevStructConst X) u v r • X r := by
  classical
  have hsum_l (s : Finset (Fin d)) (f : Fin d → LeftInvariantDerivation (𝓡 d) G)
      (w : LeftInvariantDerivation (𝓡 d) G) :
      ⁅∑ i ∈ s, f i, w⁆ = ∑ i ∈ s, ⁅f i, w⁆ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_lie, ih, Finset.sum_insert ha]
  have hsum_r (s : Finset (Fin d)) (w : LeftInvariantDerivation (𝓡 d) G)
      (f : Fin d → LeftInvariantDerivation (𝓡 d) G) :
      ⁅w, ∑ j ∈ s, f j⁆ = ∑ j ∈ s, ⁅w, f j⁆ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, lie_add, ih, Finset.sum_insert ha]
  rw [hsum_l]
  simp_rw [hsum_r, smul_lie, lie_smul]
  have hterm (i j : Fin d) :
      u i • v j • ⁅X i, X j⁆ =
        ∑ r : Fin d, (malcevStructConst X i j r * u i * v j) • X r := by
    conv_lhs => rw [← X.sum_repr ⁅X i, X j⁆]
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul, malcevStructConst_def]
    congr 1; ring
  simp_rw [hterm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [adCoord_def, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply]

private lemma ad_pow_sum_smul_eq_iterAdCoord {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (u v : Fin d → ℝ) :
    let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    let adU : LeftInvariantDerivation (𝓡 d) G →L[ℝ] LeftInvariantDerivation (𝓡 d) G :=
      LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (∑ i : Fin d, u i • X i))
    ∀ k : ℕ, (adU ^ k) (∑ r : Fin d, v r • X r) =
      ∑ r : Fin d, ((adCoord (malcevStructConst X) u)^[k] v r) • X r := by
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    exact lie_sum_smul_eq_adCoord X u _

private lemma oneSubExpNegDivSelf_ad_apply {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (u v : Fin d → ℝ) :
    let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
      finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
    oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
        (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (∑ i : Fin d, u i • X i)))
        (∑ r : Fin d, v r • X r) =
      ∑ r : Fin d, (∑ k ∈ Finset.range d,
        ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          ((adCoord (malcevStructConst X) u)^[k] v r)) • X r := by
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  dsimp only
  set adU : LeftInvariantDerivation (𝓡 d) G →L[ℝ] LeftInvariantDerivation (𝓡 d) G :=
    LinearMap.toContinuousLinearMap
      (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (∑ i : Fin d, u i • X i))
  have hnil : ∀ k : ℕ, d ≤ k → (-adU) ^ k = 0 := fun k hk ↦ by
    ext w
    rw [show (-adU) ^ k = (-1 : ℝ) ^ k • adU ^ k by
        rw [show -adU = (-1 : ℝ) • adU by simp, smul_pow]]
    rw [smul_apply, zero_apply]
    have hw : w = ∑ r : Fin d, X.repr w r • X r := (X.sum_repr w).symm
    conv_lhs => rw [hw]
    rw [ad_pow_sum_smul_eq_iterAdCoord X u (fun r ↦ X.repr w r) k,
      iterAdCoord_eq_zero_of_ge_dim hstrict u _ hk]
    simp
  rw [oneSubExpNegDivSelf_eq_tsum, tsum_eq_sum (s := Finset.range d) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk; rw [hnil k hk, smul_zero]]
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hterm (k : ℕ) :
      ((((k + 1).factorial : ℝ)⁻¹ • (-adU) ^ k) (∑ r : Fin d, v r • X r)) =
        ∑ r : Fin d, (((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) *
          ((adCoord (malcevStructConst X) u)^[k] v r)) • X r := by
    rw [show (-adU) ^ k = (-1 : ℝ) ^ k • adU ^ k by
        rw [show -adU = (-1 : ℝ) • adU by simp, smul_pow]]
    rw [smul_apply, smul_apply,
      ad_pow_sum_smul_eq_iterAdCoord X u v k, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_smul]

/-- **Global Baker–Campbell–Hausdorff law** for a strictly upper-triangular basis of left-invariant
derivations on a finite-dimensional Lie group:
$\exp(\sum_r (x *_{\mathrm{BCH}} y)_r X_r) = \exp(\sum_r x_r X_r) \exp(\sum_r y_r X_r)$. -/
theorem lieExp_bchCoord {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (x y : Fin d → ℝ) :
    lieExp (I := 𝓡 d) (∑ r : Fin d, bchCoord (malcevStructConst X) x y r • X r) =
      lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) *
        lieExp (I := 𝓡 d) (∑ r : Fin d, y r • X r) := by
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  let _ : LieGroup (𝓡 d) (minSmoothness ℝ 3) G := LieGroup.minSmoothness_of_isRCLikeNormedField
  set c := malcevStructConst X
  let Z : Fin d → Polynomial ℝ := bchPoly c x y
  let z : ℝ → LeftInvariantDerivation (𝓡 d) G := fun t ↦ ∑ r : Fin d, (Z r).eval t • X r
  let z' : ℝ → LeftInvariantDerivation (𝓡 d) G :=
    fun t ↦ ∑ r : Fin d, (Z r).derivative.eval t • X r
  let Y_alg : LeftInvariantDerivation (𝓡 d) G := ∑ r : Fin d, y r • X r
  let vY : GroupLieAlgebra (𝓡 d) G :=
    leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 d) (G := G)
      BoundarylessManifold.isInteriorPoint Y_alg
  let γ : ℝ → G := fun t ↦ lieExp (I := 𝓡 d) (z t)
  have hcurve : γ = mulInvariantIntegralCurve (I := 𝓡 d) (G := G) vY
      (lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r)) := by
    refine eq_mulInvariantIntegralCurve vY _ ?_ fun t ↦ ?_
    · change lieExp (I := 𝓡 d) (∑ r : Fin d, (bchPoly c x y r).eval 0 • X r) = _
      simp_rw [bchPoly_eval_zero]
    · have hz_deriv : HasDerivAt z (z' t) t := by
        simpa only [z, z'] using HasDerivAt.fun_sum fun r _ ↦
          (Polynomial.hasDerivAt (Z r) t).smul_const (X r)
      have hz_mf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, LeftInvariantDerivation (𝓡 d) G) z t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (z' t)) :=
        hasMFDerivAt_iff_hasFDerivAt.mpr hz_deriv.hasFDerivAt
      have hexp_mf := LeftInvariantDerivation.hasMFDerivAt_lieExp (I := 𝓡 d) (G := G) (z t)
      have hcomp := HasMFDerivAt.comp t hexp_mf hz_mf
      have hode_t : oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
          (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (z t))) (z' t) = Y_alg := by
        rw [oneSubExpNegDivSelf_ad_apply X hstrict]
        refine Finset.sum_congr rfl fun r _ ↦ congrArg (· • X r) ?_
        have hode := congrArg (fun p : Polynomial ℝ ↦ p.eval t) (bchPoly_ode hstrict x y r)
        rw [Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hode
        rw [← hode]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Algebra.algebraMap_self, RingHom.id_apply, eval_iterAdPoly]
        rfl
      refine (show _ = (1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField vY (γ t)) from
        ContinuousLinearMap.ext_ring ?_) ▸ hcomp
      change mfderiv (𝓡 d) (𝓡 d) (fun x ↦ lieExp (I := 𝓡 d) (z t) * x) 1
        (leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 d) (G := G)
          BoundarylessManifold.isInteriorPoint
          (oneSubExpNegDivSelf ℝ (LinearMap.toContinuousLinearMap
            (LieAlgebra.ad ℝ (LeftInvariantDerivation (𝓡 d) G) (z t)))
            ((1 : ℝ) • z' t))) =
        (1 : ℝ) • mulInvariantVectorField vY (γ t)
      rw [one_smul, one_smul, hode_t]
      exact (GroupLieAlgebra.mulInvariantVectorField_apply vY (lieExp (I := 𝓡 d) (z t))).symm
  have h1 := congrFun hcurve 1
  rw [mulInvariantIntegralCurve_eq_const_mul] at h1
  change lieExp (I := 𝓡 d) (∑ r : Fin d, (bchPoly c x y r).eval 1 • X r) =
    lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) *
      mulInvariantIntegralCurve (I := 𝓡 d) (G := G) vY 1 1 at h1
  rw [← mulInvariantExp_eq_mulInvariantIntegralCurve, ← lieExp_eq_mulInvariantExp] at h1
  exact h1

/-- Second-kind Malcev coordinates convert via `malcevToExp` into first-kind exponential
coordinates. -/
theorem lieExp_malcevToExp {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (t : Fin d → ℝ) :
    malcevCoordInv X t =
      lieExp (I := 𝓡 d) (∑ r : Fin d, malcevToExp (malcevStructConst X) t r • X r) := by
  classical
  let f : Fin d → G := fun r ↦ lieExp (I := 𝓡 d) (t r • X r)
  have haux : ∀ m : ℕ, m ≤ d →
      ((List.ofFn f).take m).prod =
        lieExp (I := 𝓡 d) (∑ r : Fin d, malcevToExpAux (malcevStructConst X) t m r • X r) := by
    intro m hm
    induction m with
    | zero => simp [malcevToExpAux_zero]
    | succ m ih =>
      have hlt : m < d := Nat.lt_of_succ_le hm
      have htake : (List.ofFn f).take (m + 1) = (List.ofFn f).take m ++ [f ⟨m, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt]), List.getElem_ofFn]
      rw [htake, List.prod_append, List.prod_singleton, ih (Nat.le_of_succ_le hm)]
      simp only [malcevToExpAux_succ, hlt, ↓reduceDIte]
      rw [lieExp_bchCoord X hstrict]
      congr 1
      have hsingle : ∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) ⟨m, hlt⟩ (t ⟨m, hlt⟩) r • X r =
          t ⟨m, hlt⟩ • X ⟨m, hlt⟩ := by
        rw [Finset.sum_eq_single ⟨m, hlt⟩]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle]
  have hfull := haux d le_rfl
  rw [List.take_of_length_le (by simp)] at hfull
  exact hfull

/-- Group multiplication in second-kind Malcev coordinates equals `malcevMul`. -/
theorem malcevCoordInv_malcevMul {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (t u : Fin d → ℝ) :
    malcevCoordInv X (malcevMul (malcevStructConst X) t u) =
      malcevCoordInv X t * malcevCoordInv X u := by
  rw [lieExp_malcevToExp X hstrict, malcevMul_def, malcevToExp_expToMalcev hstrict,
    lieExp_bchCoord X hstrict, ← lieExp_malcevToExp X hstrict, ← lieExp_malcevToExp X hstrict]

/-- Group inversion in second-kind Malcev coordinates equals `malcevInv`. -/
theorem malcevCoordInv_malcevInv {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (t : Fin d → ℝ) :
    malcevCoordInv X (malcevInv (malcevStructConst X) t) = (malcevCoordInv X t)⁻¹ := by
  rw [lieExp_malcevToExp X hstrict, malcevInv_def, malcevToExp_expToMalcev hstrict,
    lieExp_malcevToExp X hstrict, ← lieExp_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ by simp

/-- Global BCH associativity follows immediately from injectivity of `lieExp`. -/
theorem bchCoord_assoc_of_lieExp_inj {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (hinj : Function.Injective (lieExp (I := 𝓡 d) (G := G)))
    (x y z : Fin d → ℝ) :
    bchCoord (malcevStructConst X) (bchCoord (malcevStructConst X) x y) z =
      bchCoord (malcevStructConst X) x (bchCoord (malcevStructConst X) y z) := by
  have heq : lieExp (I := 𝓡 d) (∑ r : Fin d,
        bchCoord (malcevStructConst X) (bchCoord (malcevStructConst X) x y) z r • X r) =
      lieExp (I := 𝓡 d) (∑ r : Fin d,
        bchCoord (malcevStructConst X) x (bchCoord (malcevStructConst X) y z) r • X r) := by
    rw [lieExp_bchCoord X hstrict, lieExp_bchCoord X hstrict, mul_assoc,
      ← lieExp_bchCoord X hstrict, ← lieExp_bchCoord X hstrict]
  have halg := hinj heq
  funext r
  have hrepr := congrArg (fun v ↦ X.repr v r) halg
  simpa only [basis_repr_sum_smul] using hrepr

/-! ### Section 2: Extracting `IsCoordMalcev` from `HasMalcevComplexityAtMost` -/

private lemma mem_malcevTailSpan_iff {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [ContMDiffMul (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (j : ℕ) (v : LeftInvariantDerivation (𝓡 d) G) :
    v ∈ malcevTailSpan X j ↔ ∀ r : Fin d, r.val < j → X.repr v r = 0 := by
  constructor
  · intro hv
    rw [malcevTailSpan_def] at hv
    refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy r hr ↦ by
        rw [map_add, add_apply, hx r hr, hy r hr, add_zero])
      (fun a x _ hx r hr ↦ by rw [map_smul, smul_apply, hx r hr, smul_zero]) hv
    rintro _ ⟨r', hr', rfl⟩ r hr
    have hne : r' ≠ r := fun h ↦ by subst h; omega
    simp [X.repr_self, hne]
  · intro hv
    rw [← X.sum_repr v]
    refine Submodule.sum_mem _ fun r _ ↦ ?_
    by_cases hr : j ≤ r.val
    · exact Submodule.smul_mem _ _ (basis_mem_malcevTailSpan X hr)
    · rw [hv r (not_le.mp hr), zero_smul]; exact Submodule.zero_mem _

private lemma lieExp_commPoly_eq {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (i j : Fin d) (t : ℝ) :
    let c := malcevStructConst X
    let ei : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X
    let ej : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X
    let commP := bchCoord c (bchCoord c ei ej) (bchCoord c (-ei) (-ej))
    lieExp (I := 𝓡 d) (t • X i) * lieExp (I := 𝓡 d) (t • X j) *
        (lieExp (I := 𝓡 d) (t • X i))⁻¹ * (lieExp (I := 𝓡 d) (t • X j))⁻¹ =
      lieExp (I := 𝓡 d) (∑ r : Fin d, (commP r).eval t • X r) := by
  classical
  dsimp only
  set c := malcevStructConst X
  have haeval (p : Polynomial ℝ) : Polynomial.aeval t p = p.eval t := by
    rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
  have hev_bch (U V : Fin d → Polynomial ℝ) (r : Fin d) :
      (bchCoord c U V r).eval t =
        bchCoord c (fun a ↦ (U a).eval t) (fun b ↦ (V b).eval t) r := by
    have h := map_bchCoord (Polynomial.aeval t) hstrict U V r
    simpa only [Function.comp_def, haeval] using h
  have hsingle (a : Fin d) (s : ℝ) :
      ∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) a s r • X r = s • X a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hev_ei :
      (fun a ↦ (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X a).eval t) =
        Pi.single (M := fun _ : Fin d ↦ ℝ) i t :=
    funext fun a ↦ by by_cases ha : a = i <;> simp [ha]
  have hev_ej :
      (fun a ↦ (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X a).eval t) =
        Pi.single (M := fun _ : Fin d ↦ ℝ) j t :=
    funext fun a ↦ by by_cases ha : a = j <;> simp [ha]
  have hev_nei :
      (fun a ↦ ((-Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X) a).eval t) =
        Pi.single (M := fun _ : Fin d ↦ ℝ) i (-t) :=
    funext fun a ↦ by by_cases ha : a = i <;> simp [ha]
  have hev_nej :
      (fun a ↦ ((-Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X) a).eval t) =
        Pi.single (M := fun _ : Fin d ↦ ℝ) j (-t) :=
    funext fun a ↦ by by_cases ha : a = j <;> simp [ha]
  simp_rw [hev_bch, hev_ei, hev_ej, hev_nei, hev_nej]
  rw [lieExp_bchCoord X hstrict, lieExp_bchCoord X hstrict, lieExp_bchCoord X hstrict,
    hsingle i t, hsingle j t, hsingle i (-t), hsingle j (-t),
    neg_smul, neg_smul, lieExp_neg, lieExp_neg, mul_assoc]

/-- Every adapted Malcev basis of complexity $\le Q$ yields an exact coordinate Malcev structure
`IsCoordMalcev s d Q deg (malcevStructConst X)` matching the filtration $F_i$ for all
$i \le s + 1$. -/
theorem exists_isCoordMalcev_of_hasMalcevComplexityAtMost
    {s d : ℕ} {Q : ℝ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q) :
    ∃ deg : Fin d → ℕ, IsCoordMalcev s d Q deg (malcevStructConst X) ∧
      ∀ i ≤ s + 1, ∀ x : Fin d → ℝ,
        lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) ∈ F i ↔ ∀ r : Fin d, deg r < i → x r = 0 := by
  classical
  have hX := hcomp.1
  have hs : 1 ≤ s := hX.1
  have hd : 1 ≤ d := hX.2.1
  have hQ2 : 2 ≤ Q := hcomp.2.1
  have hdQ : (d : ℝ) ≤ Q := hcomp.2.2.1
  have hfilt : Group.IsFiltration F := hX.2.2.2.2.1
  have hdegF : Group.HasFiltrationDegree F s := hX.2.2.2.2.2.1
  have hadapt := hX.2.2.2.2.2.2.2.2.2.2.2.1
  have hbij_exp := hX.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0 :=
    fun i j r h ↦ (hcomp.2.2.2 i j r).1 h
  let dimF : ℕ → ℕ := fun i ↦
    if h : i ≤ s + 1 then Classical.choose (hadapt i h) else 0
  have hdim_le (i : ℕ) (hi : i ≤ s + 1) : dimF i ≤ d := by
    simp only [dimF, hi, ↓reduceDIte]; exact (Classical.choose_spec (hadapt i hi)).1
  have hdim_eq (i : ℕ) (hi : i ≤ s + 1) :
      (F i : Set G) = lieExp (I := 𝓡 d) '' (malcevTailSpan X (d - dimF i) : Set _) := by
    simp only [dimF, hi, ↓reduceDIte]; exact (Classical.choose_spec (hadapt i hi)).2
  have hmem_Fi (i : ℕ) (hi : i ≤ s + 1) (x : Fin d → ℝ) :
      lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) ∈ F i ↔
        ∀ r : Fin d, r.val < d - dimF i → x r = 0 := by
    rw [← SetLike.mem_coe, hdim_eq i hi]
    constructor
    · rintro ⟨v, hv, hveq⟩
      have hveq' : v = ∑ r : Fin d, x r • X r := hbij_exp.1 hveq
      subst hveq'
      intro r hr
      have h0 := (mem_malcevTailSpan_iff X (d - dimF i) _).mp hv r hr
      rwa [basis_repr_sum_smul] at h0
    · intro hx
      refine ⟨∑ r : Fin d, x r • X r, ?_, rfl⟩
      rw [SetLike.mem_coe, mem_malcevTailSpan_iff]
      intro r hr
      rw [basis_repr_sum_smul]
      exact hx r hr
  have hdim0 : d - dimF 0 = 0 := by
    have h0 : lieExp (I := 𝓡 d) (∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ)
        ⟨0, hd⟩ (1 : ℝ) r • X r) ∈ F 0 := by
      rw [(Group.isFiltration_iff F).mp hfilt |>.1]; trivial
    have h1 := (hmem_Fi 0 (by omega) _).mp h0 ⟨0, hd⟩
    by_contra hne
    have hlt : (⟨0, hd⟩ : Fin d).val < d - dimF 0 := by dsimp only; omega
    have := h1 hlt
    simp at this
  have hdim1 : d - dimF 1 = 0 := by
    have h1 : lieExp (I := 𝓡 d) (∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ)
        ⟨0, hd⟩ (1 : ℝ) r • X r) ∈ F 1 := by
      rw [(Group.isFiltration_iff F).mp hfilt |>.2.1]; trivial
    have h2 := (hmem_Fi 1 (by omega) _).mp h1 ⟨0, hd⟩
    by_contra hne
    have hlt : (⟨0, hd⟩ : Fin d).val < d - dimF 1 := by dsimp only; omega
    have := h2 hlt
    simp at this
  have hdim_top : d - dimF (s + 1) = d := by
    by_contra hne
    have hlt : d - dimF (s + 1) < d := lt_of_le_of_ne (Nat.sub_le d _) hne
    let r0 : Fin d := ⟨d - dimF (s + 1), hlt⟩
    have hmem : lieExp (I := 𝓡 d) (∑ r : Fin d,
        Pi.single (M := fun _ : Fin d ↦ ℝ) r0 (1 : ℝ) r • X r) ∈ F (s + 1) := by
      rw [hmem_Fi (s + 1) le_rfl]
      intro r hr
      have hne' : r ≠ r0 := fun h ↦ by subst h; exact lt_irrefl _ hr
      simp [Pi.single_eq_of_ne hne']
    rw [(Group.hasFiltrationDegree_iff F s).mp hdegF, Subgroup.mem_bot] at hmem
    have hzero : (∑ r : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) r0 (1 : ℝ) r • X r) = 0 :=
      hbij_exp.1 (by rw [hmem, lieExp_zero])
    have h1 := congrArg (fun v ↦ X.repr v r0) hzero
    rw [basis_repr_sum_smul, map_zero] at h1
    simp at h1
  have hdim_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ s + 1) : d - dimF i ≤ d - dimF j := by
    by_contra hgt
    push Not at hgt
    have hlt : d - dimF j < d := lt_of_lt_of_le hgt (Nat.sub_le d _)
    let r0 : Fin d := ⟨d - dimF j, hlt⟩
    have hmemj : lieExp (I := 𝓡 d) (∑ r : Fin d,
        Pi.single (M := fun _ : Fin d ↦ ℝ) r0 (1 : ℝ) r • X r) ∈ F j := by
      rw [hmem_Fi j hj]
      intro r hr
      have hne' : r ≠ r0 := fun h ↦ by subst h; exact lt_irrefl _ hr
      simp [Pi.single_eq_of_ne hne']
    have hmemi := (Group.isFiltration_iff F).mp hfilt |>.2.2.1 hij hmemj
    have h1 := (hmem_Fi i (hij.trans hj) _).mp hmemi r0 hgt
    simp at h1
  let deg : Fin d → ℕ := fun r ↦
    (Finset.Icc 1 s).sup fun i ↦ if d - dimF i ≤ r.val then i else 0
  have hdeg_bounds (r : Fin d) : 1 ≤ deg r ∧ deg r ≤ s := by
    refine ⟨?_, Finset.sup_le fun i hi ↦ ?_⟩
    · have hmem1 : 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
      have hle := Finset.le_sup (f := fun i ↦ if d - dimF i ≤ r.val then i else 0) hmem1
      simp only [hdim1, Nat.zero_le, ↓reduceIte] at hle
      exact hle
    · split_ifs
      · exact (Finset.mem_Icc.mp hi).2
      · omega
  have hdeg_lt_iff (i : ℕ) (hi : i ≤ s + 1) (r : Fin d) : deg r < i ↔ r.val < d - dimF i := by
    cases i with
    | zero =>
      rw [hdim0]; simp only [Nat.not_lt_zero]
    | succ i' =>
      by_cases his : i' + 1 = s + 1
      · rw [his, hdim_top]
        exact ⟨fun _ ↦ r.isLt, fun _ ↦ Nat.lt_succ_of_le (hdeg_bounds r).2⟩
      · have hi_le : i' + 1 ≤ s := by omega
        constructor
        · intro hlt
          by_contra hge
          push Not at hge
          have hmem : i' + 1 ∈ Finset.Icc 1 s := Finset.mem_Icc.mpr ⟨by omega, hi_le⟩
          have hle := Finset.le_sup (f := fun k ↦ if d - dimF k ≤ r.val then k else 0) hmem
          simp only [hge, ↓reduceIte] at hle
          change i' + 1 ≤ deg r at hle
          omega
        · intro hrlt
          suffices deg r ≤ i' by omega
          refine Finset.sup_le fun k hk ↦ ?_
          by_cases hk_le : k ≤ i'
          · split_ifs <;> omega
          · have hik : i' + 1 ≤ k := by omega
            have hmono := hdim_mono hik ((Finset.mem_Icc.mp hk).2.trans (Nat.le_succ s))
            have hnot : ¬ d - dimF k ≤ r.val := by omega
            simp [hnot]
  have hdeg_mono : Monotone deg := fun r₁ r₂ h12 ↦
    Finset.sup_le fun i hi ↦ by
      refine le_trans ?_ (Finset.le_sup (f := fun k ↦ if d - dimF k ≤ r₂.val then k else 0) hi)
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans h12) h2
      · exact Nat.zero_le _
      · exact le_rfl
  have hfilt_deg (i : ℕ) (hi : i ≤ s + 1) (x : Fin d → ℝ) :
      lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) ∈ F i ↔ ∀ r : Fin d, deg r < i → x r = 0 := by
    rw [hmem_Fi i hi]
    exact ⟨fun h r hr ↦ h r ((hdeg_lt_iff i hi r).mp hr),
      fun h r hr ↦ h r ((hdeg_lt_iff i hi r).mpr hr)⟩
  have hgraded : ∀ i j r : Fin d, malcevStructConst X i j r ≠ 0 → deg i + deg j ≤ deg r := by
    intro i j r hne
    set a := deg i; set b := deg j; set k := min (a + b) (s + 1)
    have ha_le : a ≤ s + 1 := (hdeg_bounds i).2.trans (Nat.le_succ s)
    have hb_le : b ≤ s + 1 := (hdeg_bounds j).2.trans (Nat.le_succ s)
    have hk_le : k ≤ s + 1 := min_le_right _ _
    let ei : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X
    let ej : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X
    let commP := bchCoord (malcevStructConst X) (bchCoord (malcevStructConst X) ei ej)
      (bchCoord (malcevStructConst X) (-ei) (-ej))
    have hcomm_mem (t : ℝ) :
        lieExp (I := 𝓡 d) (∑ m : Fin d, (commP m).eval t • X m) ∈ F k := by
      rw [← lieExp_commPoly_eq X hstrict i j t]
      have hti : lieExp (I := 𝓡 d) (t • X i) ∈ F a := by
        have hsingle : t • X i = ∑ m : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) i t m • X m := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle, hfilt_deg a ha_le]
        intro m hm
        have hmi : m ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hm
        simp [Pi.single_eq_of_ne hmi]
      have htj : lieExp (I := 𝓡 d) (t • X j) ∈ F b := by
        have hsingle : t • X j = ∑ m : Fin d, Pi.single (M := fun _ : Fin d ↦ ℝ) j t m • X m := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro b _ hb; simp [Pi.single_eq_of_ne hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsingle, hfilt_deg b hb_le]
        intro m hm
        have hmj : m ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hm
        simp [Pi.single_eq_of_ne hmj]
      have hmem_ab : lieExp (I := 𝓡 d) (t • X i) * lieExp (I := 𝓡 d) (t • X j) *
          (lieExp (I := 𝓡 d) (t • X i))⁻¹ * (lieExp (I := 𝓡 d) (t • X j))⁻¹ ∈ F (a + b) :=
        Subgroup.commutator_le.mp ((Group.isFiltration_iff F).mp hfilt |>.2.2.2 a b) _ hti _ htj
      exact (Group.isFiltration_iff F).mp hfilt |>.2.2.1 (min_le_left _ _) hmem_ab
    have hnot_lt : ¬ deg r < k := by
      intro hlt
      have heval0 : ∀ t : ℝ, (commP r).eval t = 0 := fun t ↦
        (hfilt_deg k hk_le _).mp (hcomm_mem t) r hlt
      have hpoly0 : commP r = 0 := Polynomial.funext fun t ↦ by rw [heval0 t, Polynomial.eval_zero]
      have hc0 : malcevStructConst X i j r = 0 := by
        rw [← bchCoord_comm_coeff_two hstrict (malcevStructConst_skew X) i j r]
        change (commP r).coeff 2 = 0
        rw [hpoly0, Polynomial.coeff_zero]
      exact hne hc0
    have hkle : k ≤ deg r := not_lt.mp hnot_lt
    have hdeg_lt_s1 : deg r < s + 1 := Nat.lt_succ_of_le (hdeg_bounds r).2
    dsimp only [k] at hkle
    omega
  refine ⟨deg, ⟨hs, hd, hQ2, hdQ, hdeg_bounds, hdeg_mono, hstrict, malcevStructConst_skew X,
    hgraded, fun i j r ↦ ?_, bchCoord_assoc_of_lieExp_inj X hstrict hbij_exp.1⟩, hfilt_deg⟩
  by_cases hr : r ≤ max i j
  · exact ⟨0, by simp [hstrict i j r hr], by simp; linarith, by simp; linarith⟩
  · exact (hcomp.2.2.2 i j r).2 (not_le.mp hr)

/-! ### Section 3: Inverse Malcev Coordinates, Continuity, and Polynomial Sequences -/

/-- Inverse Malcev coordinate map $\psi_{\mathcal{X}} : G \to \mathbb{R}^d$ associated with an
adapted Malcev basis $\mathcal{X}$. -/
noncomputable def malcevPsi {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (g : G) : Fin d → ℝ :=
  (Equiv.ofBijective (malcevCoordInv X) hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm g

@[simp] theorem malcevPsi_malcevCoordInv {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (t : Fin d → ℝ) :
    malcevPsi hX (malcevCoordInv X t) = t :=
  (Equiv.ofBijective (malcevCoordInv X) hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).symm_apply_apply t

@[simp] theorem malcevCoordInv_malcevPsi {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (g : G) :
    malcevCoordInv X (malcevPsi hX g) = g :=
  (Equiv.ofBijective (malcevCoordInv X) hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1).apply_symm_apply g

@[simp] theorem malcevPsi_one {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) :
    malcevPsi hX 1 = 0 := by
  rw [← malcevCoordInv_zero X, malcevPsi_malcevCoordInv hX]

theorem malcevPsi_mul {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0) (x y : G) :
    malcevPsi hX (x * y) = malcevMul (malcevStructConst X) (malcevPsi hX x) (malcevPsi hX y) := by
  conv_lhs => rw [← malcevCoordInv_malcevPsi hX x, ← malcevCoordInv_malcevPsi hX y,
    ← malcevCoordInv_malcevMul X hstrict]
  exact malcevPsi_malcevCoordInv hX _

theorem malcevPsi_inv {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0) (x : G) :
    malcevPsi hX x⁻¹ = malcevInv (malcevStructConst X) (malcevPsi hX x) := by
  conv_lhs => rw [← malcevCoordInv_malcevPsi hX x, ← malcevCoordInv_malcevInv X hstrict]
  exact malcevPsi_malcevCoordInv hX _

theorem malcevPsi_mem_lattice_iff {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (g : G) :
    g ∈ Γ ↔ ∀ r : Fin d, ∃ z : ℤ, malcevPsi hX g r = (z : ℝ) := by
  rw [← SetLike.mem_coe, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩ r
    rw [malcevPsi_malcevCoordInv hX]; exact ⟨k r, rfl⟩
  · intro hk
    choose k hk using hk
    refine ⟨fun r ↦ (k r : ℝ), ⟨k, rfl⟩, ?_⟩
    rw [show (fun r : Fin d ↦ (k r : ℝ)) = malcevPsi hX g from funext fun r ↦ (hk r).symm]
    exact malcevCoordInv_malcevPsi hX g

/-- The second-kind coordinate parametrization `malcevCoordInv X : (Fin d → ℝ) → G` is
continuous. -/
theorem continuous_malcevCoordInv {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    Continuous (malcevCoordInv X) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hexp : Continuous (lieExp (I := 𝓡 d) (G := G)) := (contMDiff_lieExp (I := 𝓡 d)).continuous
  have hprod : ∀ (n : ℕ) (fs : Fin n → (Fin d → ℝ) → G),
      (∀ i, Continuous (fs i)) → Continuous (fun t ↦ (List.ofFn fun i ↦ fs i t).prod) := by
    intro n
    induction n with
    | zero => intro _ _; simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
    | succ n ih =>
      intro fs hfs
      simp_rw [List.ofFn_succ, List.prod_cons]
      exact (hfs 0).mul (ih (fun i ↦ fs i.succ) fun i ↦ hfs i.succ)
  refine hprod d (fun r t ↦ lieExp (I := 𝓡 d) (t r • X r)) fun r ↦ ?_
  exact hexp.comp ((continuous_apply r).smul continuous_const)

/-- The inverse Malcev coordinate map `malcevPsi hX : G → (Fin d → ℝ)` is continuous everywhere
on $G$ (proved from local smoothness of `lieLog` at $1$ and global BCH left translation). -/
theorem continuous_malcevPsi {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0) :
    Continuous (malcevPsi hX) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : BoundarylessManifold (𝓡 d) G := ContMDiffMul.boundarylessManifold
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have hbij_exp := hX.2.2.2.2.2.2.2.2.2.2.2.2.1
  let eExp := Equiv.ofBijective (lieExp (I := 𝓡 d) (G := G)) hbij_exp
  let eCoord : G → Fin d → ℝ := fun g r ↦ X.repr (eExp.symm g) r
  have he_mul (x y : G) :
      eCoord (x * y) = bchCoord (malcevStructConst X) (eCoord x) (eCoord y) := by
    have hx : lieExp (I := 𝓡 d) (∑ r : Fin d, eCoord x r • X r) = x := by
      rw [show (∑ r : Fin d, eCoord x r • X r) = eExp.symm x from X.sum_repr _]
      exact eExp.apply_symm_apply x
    have hy : lieExp (I := 𝓡 d) (∑ r : Fin d, eCoord y r • X r) = y := by
      rw [show (∑ r : Fin d, eCoord y r • X r) = eExp.symm y from X.sum_repr _]
      exact eExp.apply_symm_apply y
    have hxy : eExp.symm (x * y) =
        ∑ r : Fin d, bchCoord (malcevStructConst X) (eCoord x) (eCoord y) r • X r :=
      hbij_exp.1 <| by
        rw [show lieExp (I := 𝓡 d) (eExp.symm (x * y)) = x * y from eExp.apply_symm_apply _,
          lieExp_bchCoord X hstrict, hx, hy]
    funext r
    dsimp only [eCoord]
    rw [hxy, basis_repr_sum_smul]
  have he_cont_one : ContinuousAt eCoord (1 : G) := by
    have hlog_eq : eExp.symm =ᶠ[𝓝 (1 : G)] lieLog (I := 𝓡 d) (G := G) := by
      filter_upwards [eventually_lieExp_lieLog (I := 𝓡 d) (G := G)] with g hg
      exact hbij_exp.1 (by rw [show lieExp (I := 𝓡 d) (eExp.symm g) = g from
        eExp.apply_symm_apply g, hg])
    have hlog_cont : ContinuousAt (lieLog (I := 𝓡 d) (G := G)) (1 : G) :=
      (contMDiffAt_lieLog_one (I := 𝓡 d) (G := G)).continuousAt
    have heExp_cont : ContinuousAt eExp.symm (1 : G) := hlog_cont.congr hlog_eq.symm
    exact continuousAt_pi.mpr fun r ↦
      ((X.coord r).continuous_of_finiteDimensional.continuousAt).comp heExp_cont
  have he_cont : Continuous eCoord := continuous_iff_continuousAt.mpr fun g₀ ↦ by
    have heq : eCoord = fun g ↦
        bchCoord (malcevStructConst X) (eCoord g₀) (eCoord (g₀⁻¹ * g)) := funext fun g ↦ by
      rw [← he_mul g₀ (g₀⁻¹ * g), mul_inv_cancel_left]
    rw [heq]
    have hcont_bch : Continuous fun v : Fin d → ℝ ↦
        bchCoord (malcevStructConst X) (eCoord g₀) v :=
      (continuous_bchCoord (malcevStructConst X)).comp (continuous_const.prodMk continuous_id)
    have hshift : ContinuousAt (fun g : G ↦ g₀⁻¹ * g) g₀ :=
      (continuous_const.mul continuous_id).continuousAt
    have hshift1 : g₀⁻¹ * g₀ = 1 := inv_mul_cancel g₀
    exact hcont_bch.continuousAt.comp (he_cont_one.comp_of_eq hshift hshift1)
  have hpsi_eq : malcevPsi hX = fun g ↦ expToMalcev (malcevStructConst X) (eCoord g) :=
    funext fun g ↦ by
      have hg : malcevCoordInv X (expToMalcev (malcevStructConst X) (eCoord g)) = g := by
        rw [lieExp_malcevToExp X hstrict, malcevToExp_expToMalcev hstrict,
          show (∑ r : Fin d, eCoord g r • X r) = eExp.symm g from X.sum_repr _]
        exact eExp.apply_symm_apply g
      conv_lhs => rw [← hg, malcevPsi_malcevCoordInv hX]
  rw [hpsi_eq]
  exact (continuous_expToMalcev (malcevStructConst X)).comp he_cont

/-- Homeomorphism $G \simeq_t \mathbb{R}^d$ given by second-kind Malcev coordinates. -/
noncomputable def malcevHomeomorph {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0) :
    G ≃ₜ (Fin d → ℝ) where
  toFun := malcevPsi hX
  invFun := malcevCoordInv X
  left_inv := malcevCoordInv_malcevPsi hX
  right_inv := malcevPsi_malcevCoordInv hX
  continuous_toFun := continuous_malcevPsi hX hstrict
  continuous_invFun := continuous_malcevCoordInv X

private lemma zero_lt_iff_malcevToExp_zero_lt {d : ℕ} {deg : Fin d → ℕ}
    {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hgr : ∀ i j r : Fin d, c i j r ≠ 0 → deg i + deg j ≤ deg r)
    (k : ℕ) (v : Fin d → ℝ) :
    (∀ r : Fin d, deg r < k → v r = 0) ↔
    (∀ r : Fin d, deg r < k → malcevToExp c v r = 0) := by
  constructor
  · intro hv r hr
    have h1 := hasWeightedDeg_malcevToExp hgr (d₀ := k)
      (U := fun a ↦ Polynomial.C (v a))
      (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hv a ha]; simp, by simp⟩) r
    have hev := map_malcevToExp (Polynomial.aeval (0 : ℝ)) hstrict
      (fun a ↦ Polynomial.C (v a)) r
    simp only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hev
    rw [← hev, h1.1 hr, map_zero]
  · intro hv r hr
    have h1 := hasWeightedDeg_expToMalcev hgr (d₀ := k)
      (U := fun a ↦ Polynomial.C (malcevToExp c v a))
      (fun a ↦ ⟨fun ha ↦ by dsimp only; rw [hv a ha]; simp, by simp⟩) r
    have hev := map_expToMalcev (Polynomial.aeval (0 : ℝ)) hstrict
      (fun a ↦ Polynomial.C (malcevToExp c v a)) r
    simp only [Function.comp_def, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply] at hev
    rw [expToMalcev_malcevToExp hstrict] at hev
    rw [← hev, h1.1 hr, map_zero]

/-- Exact equivalence between Lie-group polynomial sequences `Group.IsPolySeq F g` and coordinate
polynomial sequences `IsCoordPolySeq deg (malcevStructConst X) (malcevPsi hX ∘ g)`. -/
theorem isPolySeq_iff_isCoordPolySeq {s d : ℕ} {Q : ℝ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q)
    {deg : Fin d → ℕ} (hcm : IsCoordMalcev s d Q deg (malcevStructConst X))
    (hfilt : ∀ i ≤ s + 1, ∀ x : Fin d → ℝ,
      lieExp (I := 𝓡 d) (∑ r : Fin d, x r • X r) ∈ F i ↔ ∀ r : Fin d, deg r < i → x r = 0)
    (g : ℤ → G) :
    Group.IsPolySeq F g ↔ IsCoordPolySeq deg (malcevStructConst X) (malcevPsi hcomp.1 ∘ g) := by
  have hX := hcomp.1
  have hstrict := hcm.strict
  have hiter : ∀ (hs : List ℤ) (u : ℤ → G) (n : ℤ),
      malcevPsi hX (Group.iterDiscreteMulDeriv hs u n) =
        iterCoordDeriv (malcevStructConst X) hs (malcevPsi hX ∘ u) n := by
    intro hs
    induction hs with
    | nil => intro u n; rw [Group.iterDiscreteMulDeriv_nil, iterCoordDeriv_nil]; rfl
    | cons step hs ih =>
      intro u n
      rw [Group.iterDiscreteMulDeriv_cons, iterCoordDeriv_cons, ih]
      congr 1; funext m
      rw [Function.comp_apply, Group.discreteMulDeriv_apply, malcevPsi_mul hX hstrict,
        malcevPsi_inv hX hstrict]
      rfl
  have hmem (k : ℕ) (w : G) :
      w ∈ F k ↔ ∀ r : Fin d, deg r < k → malcevPsi hX w r = 0 := by
    by_cases hk : k ≤ s + 1
    · conv_lhs => rw [← malcevCoordInv_malcevPsi hX w, lieExp_malcevToExp X hstrict]
      rw [hfilt k hk, ← zero_lt_iff_malcevToExp_zero_lt hstrict hcm.graded]
    · have hFk : F k = ⊥ := le_bot_iff.mp <|
        ((Group.isFiltration_iff F).mp hX.2.2.2.2.1 |>.2.2.1 (show s + 1 ≤ k by omega)).trans
          (le_of_eq ((Group.hasFiltrationDegree_iff F s).mp hX.2.2.2.2.2.1))
      rw [hFk, Subgroup.mem_bot]
      constructor
      · rintro rfl r _; rw [malcevPsi_one]; rfl
      · intro hw
        have h0 : malcevPsi hX w = 0 := funext fun r ↦
          hw r (lt_of_le_of_lt (hcm.2.2.2.2.1 r).2 (by omega))
        rw [← malcevCoordInv_malcevPsi hX w, h0, malcevCoordInv_zero]
  rw [Group.isPolySeq_iff, isCoordPolySeq_iff_iterCoordDeriv hcm]
  constructor
  · intro hg hs n r hr
    rw [← hiter hs g n]
    exact (hmem hs.length _).mp (hg hs n) r hr
  · intro hg hs n
    rw [hmem hs.length]
    intro r hr; rw [hiter hs g n]; exact hg hs n r hr

/-! ### Section 4: Horizontal Character Bijection and Lipschitz Pullback -/

private lemma malcevToExpAux_coeff_zero_one_two {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    {V : Fin d → Polynomial ℝ} (hV0 : ∀ a, (V a).coeff 0 = 0) (hV1 : ∀ a, (V a).coeff 1 = 0) :
    ∀ m : ℕ, (∀ r : Fin d, (malcevToExpAux c V m r).coeff 0 = 0) ∧
      (∀ r : Fin d, (malcevToExpAux c V m r).coeff 1 = 0) ∧
      (∀ r : Fin d, (malcevToExpAux c V m r).coeff 2 = if r.val < m then (V r).coeff 2 else 0)
  | 0 => ⟨fun _ ↦ by simp [malcevToExpAux_zero], fun _ ↦ by simp [malcevToExpAux_zero],
      fun _ ↦ by simp [malcevToExpAux_zero]⟩
  | m + 1 => by
    obtain ⟨ih0, ih1, ih2⟩ := malcevToExpAux_coeff_zero_one_two hstrict hskew hV0 hV1 m
    by_cases hm : m < d
    · have hs0 : ∀ a,
          (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) ⟨m, hm⟩ (V ⟨m, hm⟩) a).coeff 0 = 0 :=
        fun a ↦ by by_cases ha : a = ⟨m, hm⟩ <;> simp [ha, hV0]
      have hs1 : ∀ a,
          (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) ⟨m, hm⟩ (V ⟨m, hm⟩) a).coeff 1 = 0 :=
        fun a ↦ by by_cases ha : a = ⟨m, hm⟩ <;> simp [ha, hV1]
      have hb := bchCoord_coeff_zero_one_two hstrict hskew ih0 hs0
      refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]; exact hb.1 r
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]; rw [hb.2.1 r, ih1 r, hs1 r, add_zero]
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]
        rw [hb.2.2 r, ih2 r]
        have had0 : adCoord c (fun i ↦ (malcevToExpAux c V m i).coeff 1)
            (fun j ↦ (Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) ⟨m, hm⟩ (V ⟨m, hm⟩) j).coeff 1)
            r = 0 := by
          rw [adCoord_def]; exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            rw [ih1 i, mul_zero, zero_mul]
        rw [had0, mul_zero, add_zero]
        by_cases hlt : r.val < m
        · have hne : r ≠ ⟨m, hm⟩ := fun h ↦ by subst h; exact lt_irrefl _ hlt
          simp [hlt, Nat.lt_succ_of_lt hlt, Pi.single_eq_of_ne hne]
        · by_cases heq : r.val = m
          · have hreq : r = ⟨m, hm⟩ := Fin.ext heq
            subst hreq; simp
          · have hne : r ≠ ⟨m, hm⟩ := fun h ↦ heq (congrArg Fin.val h)
            have hnot : ¬ r.val < m + 1 := by omega
            simp [hlt, hnot, Pi.single_eq_of_ne hne]
    · refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]; exact ih0 r
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]; exact ih1 r
      · simp only [malcevToExpAux_succ, hm, ↓reduceDIte]
        rw [ih2 r]
        have hr1 : r.val < m := lt_of_lt_of_le r.isLt (not_lt.mp hm)
        simp [hr1, Nat.lt_succ_of_lt hr1]

private lemma expToMalcev_coeff_two {d : ℕ} {c : Fin d → Fin d → Fin d → ℝ}
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → c i j r = 0)
    (hskew : ∀ i j r : Fin d, c i j r = -c j i r)
    {U : Fin d → Polynomial ℝ} (hU0 : ∀ a, (U a).coeff 0 = 0) (hU1 : ∀ a, (U a).coeff 1 = 0) :
    ∀ r : Fin d, (expToMalcev c U r).coeff 0 = 0 ∧ (expToMalcev c U r).coeff 1 = 0 ∧
      (expToMalcev c U r).coeff 2 = (U r).coeff 2 := by
  have haux : ∀ m : ℕ, (∀ r : Fin d, (expToMalcevAux c U m r).coeff 0 = 0) ∧
      (∀ r : Fin d, (expToMalcevAux c U m r).coeff 1 = 0) ∧
      (∀ r : Fin d, (expToMalcevAux c U m r).coeff 2 = if r.val < m then (U r).coeff 2 else 0) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ ↦ by simp [expToMalcevAux_zero], fun _ ↦ by simp [expToMalcevAux_zero],
        fun _ ↦ by simp [expToMalcevAux_zero]⟩
    | succ m ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hmt := malcevToExpAux_coeff_zero_one_two hstrict hskew ih0 ih1 m
      refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · simp only [expToMalcevAux_succ]
        split_ifs
        · exact ih0 r
        · rw [Polynomial.coeff_sub, hU0 r, hmt.1 r, sub_zero]
        · exact Polynomial.coeff_zero _
      · simp only [expToMalcevAux_succ]
        split_ifs
        · exact ih1 r
        · rw [Polynomial.coeff_sub, hU1 r, hmt.2.1 r, sub_zero]
        · exact Polynomial.coeff_zero _
      · simp only [expToMalcevAux_succ]
        by_cases hlt : r.val < m
        · have hlt1 : r.val < m + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt1, ↓reduceIte, ih2 r]
        · by_cases heq : r.val = m
          · have hlt1 : r.val < m + 1 := by omega
            simp only [hlt, hlt1, ↓reduceIte]
            rw [show (if r.val = m then U r - malcevToExpAux c (expToMalcevAux c U m) m r else 0) =
                U r - malcevToExpAux c (expToMalcevAux c U m) m r from by simp [heq],
              Polynomial.coeff_sub, hmt.2.2 r]
            simp only [hlt, ↓reduceIte, sub_zero]
          · have hnot : ¬ r.val < m + 1 := by omega
            simp only [hlt, heq, hnot, ↓reduceIte, Polynomial.coeff_zero]
  intro r
  obtain ⟨h0, h1, h2⟩ := haux d
  exact ⟨h0 r, h1 r, by simp only [expToMalcev_def, h2 r, r.isLt, ↓reduceIte]⟩

private lemma poly_eq_zero_of_eval_int_of_eval_zero {P : Polynomial ℝ}
    (h0 : P.eval 0 = 0) (hint : ∀ t : ℝ, ∃ m : ℤ, P.eval t = (m : ℝ)) : P = 0 := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Polynomial.eval_zero]
  by_contra hne
  have hcont : Continuous fun s : ℝ ↦ P.eval s := P.continuous
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨m, hm⟩ := hint t
    have hm1 : (m : ℝ) ≤ -1 := by
      have : m < 0 := by exact_mod_cast (show (m : ℝ) < 0 by linarith)
      exact_mod_cast (by omega : m ≤ -1)
    rcases le_or_gt 0 t with ht0 | ht0
    · have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (P.eval t) (P.eval 0) := ⟨by linarith, by linarith⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0 hcont.continuousOn hmem
      obtain ⟨k, hk⟩ := hint s
      have : 2 * k = -1 := Int.cast_injective (show ((2 * k : ℤ) : ℝ) = (-1 : ℤ) by
        push_cast; linarith)
      omega
    · have hmem : (-1 / 2 : ℝ) ∈ Set.Icc (P.eval t) (P.eval 0) := ⟨by linarith, by linarith⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0.le hcont.continuousOn hmem
      obtain ⟨k, hk⟩ := hint s
      have : 2 * k = -1 := Int.cast_injective (show ((2 * k : ℤ) : ℝ) = (-1 : ℤ) by
        push_cast; linarith)
      omega
  · obtain ⟨m, hm⟩ := hint t
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
      have : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
      exact_mod_cast (by omega : 1 ≤ m)
    rcases le_or_gt 0 t with ht0 | ht0
    · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (P.eval 0) (P.eval t) := ⟨by linarith, by linarith⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc ht0 hcont.continuousOn hmem
      obtain ⟨k, hk⟩ := hint s
      have : 2 * k = 1 := Int.cast_injective (show ((2 * k : ℤ) : ℝ) = (1 : ℤ) by
        push_cast; linarith)
      omega
    · have hmem : (1 / 2 : ℝ) ∈ Set.Icc (P.eval 0) (P.eval t) := ⟨by linarith, by linarith⟩
      obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht0.le hcont.continuousOn hmem
      obtain ⟨k, hk⟩ := hint s
      have : 2 * k = 1 := Int.cast_injective (show ((2 * k : ℤ) : ℝ) = (1 : ℤ) by
        push_cast; linarith)
      omega

/-- Every horizontal character on $(G, \Gamma)$ has Malcev frequency vector satisfying
`IsCoordHorizChar (malcevStructConst X) k`. -/
theorem isCoordHorizChar_of_isMalcevCharFreq {s d : ℕ} {Q : ℝ} {G : Type*} [Group G]
    [MetricSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q) {η : G → AddCircle (1 : ℝ)}
    (hη : IsHorizontalCharacter Γ η) {k : Fin d → ℤ} (hk : IsMalcevCharFreq X η k) :
    IsCoordHorizChar (malcevStructConst X) k := by
  classical
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0 :=
    fun i j r h ↦ (hcomp.2.2.2 i j r).1 h
  have hskew := malcevStructConst_skew X
  intro i j
  set c := malcevStructConst X
  let ei : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) i Polynomial.X
  let ej : Fin d → Polynomial ℝ := Pi.single (M := fun _ : Fin d ↦ Polynomial ℝ) j Polynomial.X
  let commP := bchCoord c (bchCoord c ei ej) (bchCoord c (-ei) (-ej))
  have hei0 : ∀ a, (ei a).coeff 0 = 0 := fun a ↦ by by_cases ha : a = i <;> simp [ei, ha]
  have hej0 : ∀ a, (ej a).coeff 0 = 0 := fun a ↦ by by_cases ha : a = j <;> simp [ej, ha]
  have hnei0 : ∀ a, ((-ei) a).coeff 0 = 0 := fun a ↦ by simp [hei0 a]
  have hnej0 : ∀ a, ((-ej) a).coeff 0 = 0 := fun a ↦ by simp [hej0 a]
  have hb1 := bchCoord_coeff_zero_one_two hstrict hskew hei0 hej0
  have hb2 := bchCoord_coeff_zero_one_two hstrict hskew hnei0 hnej0
  have hb3 := bchCoord_coeff_zero_one_two hstrict hskew hb1.1 hb2.1
  have hcomm0 : ∀ r, (commP r).coeff 0 = 0 := hb3.1
  have hcomm1 : ∀ r, (commP r).coeff 1 = 0 := fun r ↦ by
    rw [hb3.2.1 r, hb1.2.1 r, hb2.2.1 r]; simp; ring
  have hcomm2 : ∀ r, (commP r).coeff 2 = c i j r := bchCoord_comm_coeff_two hstrict hskew i j
  have hexp := expToMalcev_coeff_two hstrict hskew hcomm0 hcomm1
  let P : Polynomial ℝ := ∑ r : Fin d, Polynomial.C (k r : ℝ) * expToMalcev c commP r
  have hP0 : P.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun r _ ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, (hexp r).1, mul_zero]
  have hPint : ∀ t : ℝ, ∃ m : ℤ, P.eval t = (m : ℝ) := fun t ↦ by
    have hcomm_mem : lieExp (I := 𝓡 d) (t • X i) * lieExp (I := 𝓡 d) (t • X j) *
        (lieExp (I := 𝓡 d) (t • X i))⁻¹ * (lieExp (I := 𝓡 d) (t • X j))⁻¹ ∈
        ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hη0 : η (lieExp (I := 𝓡 d) (∑ r : Fin d, (commP r).eval t • X r)) = 0 := by
      rw [← lieExp_commPoly_eq X hstrict i j t]
      exact hη.map_commutator_eq_zero hcomm_mem
    have hmk : (QuotientAddGroup.mk (P.eval t) : AddCircle (1 : ℝ)) = 0 := by
      have haeval (p : Polynomial ℝ) : Polynomial.aeval t p = p.eval t := by
        rw [Polynomial.aeval_def, Algebra.algebraMap_self]; rfl
      have hev_exp : (fun r ↦ (expToMalcev c commP r).eval t) =
          expToMalcev c (fun r ↦ (commP r).eval t) := funext fun r ↦ by
        have h := map_expToMalcev (Polynomial.aeval t) hstrict commP r
        simpa only [Function.comp_def, haeval] using h
      have hPeval : P.eval t =
          ∑ r : Fin d, (k r : ℝ) * expToMalcev c (fun a ↦ (commP a).eval t) r := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C]
        rw [congrFun hev_exp r]
      rw [hPeval, ← hk (expToMalcev c (fun a ↦ (commP a).eval t)),
        lieExp_malcevToExp X hstrict, malcevToExp_expToMalcev hstrict, hη0]
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff] at hmk
    obtain ⟨m, hm⟩ := hmk
    exact ⟨m, by simpa [zsmul_eq_mul] using hm.symm⟩
  have hPzero : P = 0 := poly_eq_zero_of_eval_int_of_eval_zero hP0 hPint
  have hc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hPzero
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hc2
  rw [← hc2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, (hexp r).2.2, hcomm2 r]

/-- Horizontal character on $G$ induced by a coordinate horizontal character vector $k \in
\mathbb{Z}^d$. -/
noncomputable def coordHorizChar {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (k : Fin d → ℤ) (g : G) : AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk (∑ r : Fin d, (k r : ℝ) * malcevPsi hX g r)

@[simp] theorem coordHorizChar_malcevCoordInv {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (k : Fin d → ℤ) (t : Fin d → ℝ) :
    coordHorizChar hX k (malcevCoordInv X t) = (∑ r : Fin d, (k r : ℝ) * t r : ℝ) := by
  simp [coordHorizChar, malcevPsi_malcevCoordInv hX]

theorem isMalcevCharFreq_coordHorizChar {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (k : Fin d → ℤ) :
    IsMalcevCharFreq X (coordHorizChar hX k) k :=
  fun t ↦ coordHorizChar_malcevCoordInv hX k t

theorem isHorizontalCharacter_coordHorizChar {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    {k : Fin d → ℤ} (hk : IsCoordHorizChar (malcevStructConst X) k) :
    IsHorizontalCharacter Γ (coordHorizChar hX k) := by
  refine ⟨?_, fun x y ↦ ?_, fun γ hγ ↦ ?_⟩
  · exact continuous_quotient_mk'.comp (continuous_finsetSum _ fun r _ ↦
      continuous_const.mul ((continuous_apply r).comp (continuous_malcevPsi hX hstrict)))
  · simp only [coordHorizChar, malcevPsi_mul hX hstrict, ← QuotientAddGroup.mk_add]
    congr 1
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
      sum_mul_malcevMul_of_isCoordHorizChar hstrict hk (malcevPsi hX x) (malcevPsi hX y)
  · have hmem := (malcevPsi_mem_lattice_iff hX γ).mp hγ
    choose m hm using hmem
    rw [coordHorizChar, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    refine ⟨∑ r : Fin d, k r * m r, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_sum, Int.cast_mul, hm]

theorem malcevCharModulus_coordHorizChar {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (k : Fin d → ℤ) :
    malcevCharModulus X (coordHorizChar hX k) = Finset.univ.sup fun r : Fin d ↦ (k r).natAbs :=
  malcevCharModulus_of_isMalcevCharFreq (isMalcevCharFreq_coordHorizChar hX k)

/-- Pullback of any coset observable on $G / \Gamma$ to second-kind Malcev coordinates is
right-$\mathbb{Z}^d$-periodic under `malcevMul`. -/
theorem coset_pullback_right_periodic {s d : ℕ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X)
    (hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0)
    (Φ : G ⧸ Γ → ℂ) (t : Fin d → ℝ) (γ : Fin d → ℤ) :
    Φ (QuotientGroup.mk (malcevCoordInv X
        (malcevMul (malcevStructConst X) t (fun r ↦ (γ r : ℝ))))) =
      Φ (QuotientGroup.mk (malcevCoordInv X t)) := by
  congr 1
  rw [malcevCoordInv_malcevMul X hstrict, QuotientGroup.eq]
  have hmem : malcevCoordInv X (fun r ↦ (γ r : ℝ)) ∈ Γ := (malcevIntEquiv hX γ).property
  simpa [mul_assoc] using Γ.inv_mem hmem

private lemma dist_list_prod_one_le {G : Type*} [Group G] [MetricSpace G]
    (hinv : ∀ x y z : G, dist (x * z) (y * z) = dist x y) :
    ∀ l : List G, dist l.prod 1 ≤ (l.map fun g ↦ dist g 1).sum
  | [] => by simp
  | g :: l => by
    rw [List.prod_cons, List.map_cons, List.sum_cons]
    calc dist (g * l.prod) 1
      _ ≤ dist (g * l.prod) (1 * l.prod) + dist (1 * l.prod) 1 := dist_triangle _ _ _
      _ = dist g 1 + dist l.prod 1 := by rw [hinv g 1 l.prod, one_mul]
      _ ≤ dist g 1 + (l.map fun x ↦ dist x 1).sum := by gcongr; exact dist_list_prod_one_le hinv l

/-- **Global left-translation Lipschitz pullback**: pulling back any `IsCosetLipschitz Γ Φ`
observable along `malcevCoordInv X` is unconditionally globally Lipschitz with respect to left
`malcevMul`-translation, with exact constant `cosetLipNorm Γ Φ`. -/
theorem norm_coset_pullback_malcevMul_sub_le
    {s d : ℕ} {Q : ℝ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q)
    {Φ : G ⧸ Γ → ℂ} (hΦ : IsCosetLipschitz Γ Φ) (ε x : Fin d → ℝ) :
    ‖Φ (QuotientGroup.mk (malcevCoordInv X (malcevMul (malcevStructConst X) ε x))) -
      Φ (QuotientGroup.mk (malcevCoordInv X x))‖ ≤
      cosetLipNorm Γ Φ * ∑ r : Fin d, |ε r| := by
  have hX := hcomp.1
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0 :=
    fun i j r h ↦ (hcomp.2.2.2 i j r).1 h
  have hinv := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlip1 := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  have _ : Γ.IsNilmanifoldLattice s := hX.2.2.2.2.2.2.2.1
  have
    hΓ_closed
    : IsClosed (Γ : Set G) := _root_.Subgroup.IsUniformLattice.isClosed Γ
  have hdist : dist (malcevCoordInv X (malcevMul (malcevStructConst X) ε x))
      (malcevCoordInv X x) ≤ ∑ r : Fin d, |ε r| := by
    rw [malcevCoordInv_malcevMul X hstrict]
    calc dist (malcevCoordInv X ε * malcevCoordInv X x) (malcevCoordInv X x)
      _ = dist (malcevCoordInv X ε * malcevCoordInv X x) (1 * malcevCoordInv X x) := by
          rw [one_mul]
      _ = dist (malcevCoordInv X ε) 1 := hinv _ _ _
      _ ≤ ∑ r : Fin d, |ε r| := by
          rw [malcevCoordInv_def]
          refine (dist_list_prod_one_le hinv _).trans ?_
          rw [List.map_ofFn, List.sum_ofFn]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          simpa using hlip1 r (ε r) 0
  rw [← dist_eq_norm]
  refine (dist_le_cosetLipNorm_mul_cosetDist hinv hΓ_closed hΦ _ _).trans ?_
  exact mul_le_mul_of_nonneg_left ((cosetDist_le_dist Γ _ _).trans hdist)
    (cosetLipNorm_nonneg Γ Φ)

/-! ### Section 5: Fubini Haar Integral Transfer to `unitCubeMeasure d` -/

/-- For any continuous observable $\Phi : G / \Gamma \to \mathbb{C}$, the $G$-invariant probability
Haar integral on $G / \Gamma$ equals the Lebesgue integral over the fundamental unit cube
$[0, 1]^d$ in second-kind Malcev coordinates. -/
theorem integral_quotient_eq_unitCubeMeasure
    {s d : ℕ} {Q : ℝ} {G : Type*} [Group G] [MetricSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]
    {F : ℕ → Subgroup G} {Γ : Subgroup G}
    [MeasurableSpace (G ⧸ Γ)] [BorelSpace (G ⧸ Γ)]
    {μ : Measure (G ⧸ Γ)} [IsProbabilityMeasure μ] [SMulInvariantMeasure G (G ⧸ Γ) μ]
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hcomp : HasMalcevComplexityAtMost s F Γ X Q)
    {Φ : G ⧸ Γ → ℂ} (hΦ : Continuous Φ) :
    ∫ u, Φ u ∂μ = ∫ t, Φ (QuotientGroup.mk (malcevCoordInv X t)) ∂unitCubeMeasure d := by
  have hX := hcomp.1
  have hstrict : ∀ i j r : Fin d, r ≤ max i j → malcevStructConst X i j r = 0 :=
    fun i j r h ↦ (hcomp.2.2.2 i j r).1 h
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (𝓡 d) ∞
  let _ : Γ.IsNilmanifoldLattice s := hX.2.2.2.2.2.2.2.1
  let
    _ :
    CompactSpace
    (G ⧸
    Γ) :=
    (_root_.Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient Γ).2
  let _ : SecondCountableTopology G :=
    (malcevHomeomorph hX hstrict).isInducing.secondCountableTopology
  let _ : BorelSpace ((G ⧸ Γ) × (Fin d → ℝ)) := Prod.borelSpace
  let Ψ : G ⧸ Γ → (Fin d → ℝ) → ℂ := fun u t ↦ Φ (malcevCoordInv X t • u)
  have hΨ_cont : Continuous (Function.uncurry Ψ) :=
    hΦ.comp (((continuous_malcevCoordInv X).comp continuous_snd).smul continuous_fst)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn
  have hΨ_int : Integrable (Function.uncurry Ψ) (μ.prod (unitCubeMeasure d)) :=
    Integrable.of_bound hΨ_cont.aestronglyMeasurable M
      (ae_of_all _ fun p ↦ hM (malcevCoordInv X p.2 • p.1) (Set.mem_univ _))
  have hswap := integral_integral_swap hΨ_int
  have hL : ∫ u, (∫ t, Ψ u t ∂unitCubeMeasure d) ∂μ =
      ∫ t, Φ (QuotientGroup.mk (malcevCoordInv X t)) ∂unitCubeMeasure d := by
    have hinner (u : G ⧸ Γ) :
        ∫ t, Ψ u t ∂unitCubeMeasure d =
          ∫ t, Φ (QuotientGroup.mk (malcevCoordInv X t)) ∂unitCubeMeasure d := by
      obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective u
      let a : Fin d → ℝ := malcevPsi hX g₀
      have hfun : (fun t : Fin d → ℝ ↦ Ψ (QuotientGroup.mk g₀) t) =
          fun t ↦ Φ (QuotientGroup.mk (malcevCoordInv X
            (malcevMul (malcevStructConst X) t a))) := funext fun t ↦ by
        change Φ (QuotientGroup.mk (malcevCoordInv X t * g₀)) = _
        rw [malcevCoordInv_malcevMul X hstrict, malcevCoordInv_malcevPsi hX]
      rw [hfun]
      exact integral_unitCubeMeasure_malcevMul_right hstrict
        (coset_pullback_right_periodic hX hstrict Φ)
        (hΦ.comp
          (continuous_quotient_mk'.comp (continuous_malcevCoordInv X))).aestronglyMeasurable a
    simp_rw [hinner]
    rw [integral_const]; simp [Measure.real]
  have hR : ∫ t, (∫ u, Ψ u t ∂μ) ∂unitCubeMeasure d = ∫ u, Φ u ∂μ := by
    have hinner (t : Fin d → ℝ) : ∫ u, Ψ u t ∂μ = ∫ u, Φ u ∂μ :=
      (measurePreserving_smul (malcevCoordInv X t) μ).integral_comp
        (Homeomorph.smul (malcevCoordInv X t)).measurableEmbedding Φ
    simp_rw [hinner]
    rw [integral_const]; simp [Measure.real]
  rw [hL, hR] at hswap
  exact hswap.symm

end QuotientGroup
