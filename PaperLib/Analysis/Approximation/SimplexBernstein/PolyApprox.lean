module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.MvPolynomial.Sphere

import PaperLib.Analysis.Approximation.Jackson.Direct
import PaperLib.Analysis.Fourier.Summability.Convergence
import PaperLib.Analysis.Normed.BestApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Best Uniform Polynomial Approximation on Compact Euclidean Subsets and Bernstein's Estimate

Best uniform polynomial approximation on compact subsets `S : Set (EuclideanSpace ℝ ι)` via
`MvPolynomial.polyRestrictionSubmodule` and `MvPolynomial.bestPolyError`:

1. Standard Euclidean simplex `stdSimplexEuclidean m`, compactness, nonemptiness, and the
   surjective coordinate-squaring map `sqMap m` from the Euclidean unit sphere.
2. Evaluation-restriction algebra homomorphism `evalOnSet S` (bridging to `MvPolynomial.sphereEval`
   and `TauCeti.polynomialsDegLE`), finite-dimensionality, and attainment via
   `Submodule.isProximinal_of_finiteDimensional`.
3. Pullback inequalities (`bestPolyError_comp_polyMap_le`), two-sided approximation sandwich and
   power-law decay equivalence (`bestPolyError_sandwich`, `bestPolyError_rate_iff_of_sandwich`),
   and the exact sphere–simplex square-lift identity (`bestPolyError_sphere_comp_sqMap`).
4. Univariate interval best approximation (`polySubmoduleIcc`, `bestPolyErrorIcc`), the bridge to
   `stdSimplexEuclidean 1`, exact identities for `√t` and `|t - 1/2|` on `[0, 1]`, Bernstein's
   1914 `Θ(1/k)` bounds for `|u|` on `[-1, 1]`, and nontrivial witnesses (`bestPolyError_const`,
   `bestPolyErrorIcc_neg_one_one_zero_abs`).

## Main declarations

* `stdSimplexEuclidean`, `isCompact_stdSimplexEuclidean`, `nonempty_stdSimplexEuclidean`,
  `compactSpace_stdSimplexEuclidean`, `sqMap`, `sqMap_surjective`.
* `evalOnSet`, `polyRestrictionSubmodule`, `mem_polyRestrictionSubmodule_iff`,
  `polyRestrictionSubmodule_mono`, `const_mem_polyRestrictionSubmodule`,
  `mul_mem_polyRestrictionSubmodule`, `instFiniteDimensionalPolyRestrictionSubmodule`.
* `bestPolyError`, `exists_bestPolyApprox`, `bestPolyError_comp_polyMap_le`,
  `bestPolyError_sandwich`, `bestPolyError_rate_iff_of_sandwich`,
  `bestPolyError_sphere_comp_sqMap`.
* `evalOnIcc`, `polySubmoduleIcc`, `bestPolyErrorIcc`, `simplexOneToIcc`, `iccToSimplexOne`,
  `bestPolyError_stdSimplexEuclidean_one_eq`, `sqrtMap`, `absMap`, `absSubHalfMap`,
  `bestPolyErrorIcc_zero_one_sqrt_eq`, `bestPolyErrorIcc_zero_one_abs_sub_half_eq`,
  `bestPolyErrorIcc_neg_one_one_abs_bounds`, `bestPolyError_const`,
  `bestPolyErrorIcc_neg_one_one_zero_abs`.

## References

* Jessica Taylor, *Dice enterprises and polynomial approximation: uniform query tails*,
  arXiv:2610.38964 (2026) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Polynomial Set Topology
open scoped BigOperators Finset Real

namespace MvPolynomial

/-! ### 1. Standard Euclidean Simplex and Spherical Square-Lift Map -/

/-- The standard `m`-simplex in `EuclideanSpace ℝ (Fin (m + 1))`. -/
def stdSimplexEuclidean (m : ℕ) : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Definitional equation for `MvPolynomial.stdSimplexEuclidean`. -/
theorem stdSimplexEuclidean_def (m : ℕ) :
    stdSimplexEuclidean m = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1} := by rfl

@[simp, grind =]
theorem mem_stdSimplexEuclidean_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin (m + 1))} :
    x ∈ stdSimplexEuclidean m ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 := by rfl

/-- The standard Euclidean simplex `stdSimplexEuclidean m` is closed. -/
theorem isClosed_stdSimplexEuclidean (m : ℕ) : IsClosed (stdSimplexEuclidean m) := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x i} := by
    rw [show {x : EuclideanSpace ℝ (Fin (m + 1)) | ∀ i, 0 ≤ x i} =
        ⋂ i : Fin (m + 1), {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x i} by ext; simp]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ ∑ i, x i) := by
    have : ∀ i : Fin (m + 1), Continuous (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i) :=
      fun i ↦ PiLp.continuous_apply 2 _ i
    fun_prop
  exact h1.inter (isClosed_eq hsum continuous_const)

/-- The standard Euclidean simplex `stdSimplexEuclidean m` is compact. -/
theorem isCompact_stdSimplexEuclidean (m : ℕ) : IsCompact (stdSimplexEuclidean m) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).of_isClosed_subset
    (isClosed_stdSimplexEuclidean m) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i, (x i) ^ 2 ≤ ∑ i, x i := Finset.sum_le_sum fun i _ ↦ by
          have := Finset.single_le_sum (f := fun j ↦ x j) (fun j _ ↦ hx.1 j) (Finset.mem_univ i)
          nlinarith [hx.1 i, hx.2]
      _ = 1 := hx.2
  nlinarith [norm_nonneg x]

/-- The standard Euclidean simplex `stdSimplexEuclidean m` is nonempty. -/
theorem nonempty_stdSimplexEuclidean (m : ℕ) : (stdSimplexEuclidean m).Nonempty :=
  ⟨WithLp.toLp 2 (Pi.single (0 : Fin (m + 1)) (1 : ℝ)),
    fun i ↦ by by_cases hi : i = 0 <;> simp [hi], by simp⟩

/-- Compactness typeclass instance for `stdSimplexEuclidean m`. -/
instance compactSpace_stdSimplexEuclidean (m : ℕ) : CompactSpace (stdSimplexEuclidean m) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplexEuclidean m)

/-- The coordinate-squaring map `u ↦ (u_0^2, ..., u_m^2)` from the Euclidean unit sphere to
`stdSimplexEuclidean m`. -/
def sqMap (m : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, stdSimplexEuclidean m) :=
  ⟨fun u ↦ ⟨WithLp.toLp 2 (fun i ↦ (u.val i) ^ 2), fun _ ↦ sq_nonneg _, by
      have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
      simpa [hu] using (EuclideanSpace.real_norm_sq_eq u.val).symm⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal).pow 2)) _⟩

@[simp, grind =]
theorem sqMap_apply (m : ℕ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (i : Fin (m + 1)) : (sqMap m u).val i = (u.val i) ^ 2 := by rfl

/-- The coordinate-squaring map `sqMap m` is surjective onto `stdSimplexEuclidean m`. -/
theorem sqMap_surjective (m : ℕ) : Function.Surjective (sqMap m) := fun x ↦ by
  let u : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (fun i ↦ Real.sqrt (x.val i))
  have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (x.property.1 i)).trans x.property.2
    nlinarith [norm_nonneg u]
  refine ⟨⟨u, hu⟩, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
  rw [sqMap_apply]; exact Real.sq_sqrt (x.property.1 i)

/-! ### 2. Polynomial Restriction Submodules on Subsets of Euclidean Space -/

section RestrictionSubmodule

variable {ι : Type*}

/-- Evaluation and restriction of a multivariate polynomial to `S ⊆ EuclideanSpace ℝ ι`. -/
def evalOnSet (S : Set (EuclideanSpace ℝ ι)) : MvPolynomial ι ℝ →ₐ[ℝ] C(S, ℝ) :=
  aeval fun i : ι ↦
    (⟨fun x : S ↦ x.val i, (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal⟩ : C(S, ℝ))

/-- Definitional equation for `MvPolynomial.evalOnSet`. -/
theorem evalOnSet_def (S : Set (EuclideanSpace ℝ ι)) :
    evalOnSet S = aeval fun i : ι ↦
      (⟨fun x : S ↦ x.val i, (PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal⟩ :
        C(S, ℝ)) := by rfl

@[simp, grind =]
theorem evalOnSet_apply (S : Set (EuclideanSpace ℝ ι)) (p : MvPolynomial ι ℝ) (x : S) :
    evalOnSet S p x = MvPolynomial.eval (fun i ↦ x.val i) p := by
  rw [evalOnSet_def, ← ContinuousMap.evalAlgHom_apply ℝ ℝ x, comp_aeval_apply]
  simp [ContinuousMap.evalAlgHom_apply, aeval_eq_eval]

/-- On the Euclidean unit sphere, `evalOnSet` coincides with `MvPolynomial.sphereEval`. -/
theorem evalOnSet_sphere_eq_sphereEval [Fintype ι] (p : MvPolynomial ι ℝ) :
    evalOnSet (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) p = sphereEval p := by
  ext x; simp [evalOnSet_apply, sphereEval_apply]

/-- The subspace of `C(S, ℝ)` formed by restrictions of multivariate polynomials of total degree
at most `k`. -/
def polyRestrictionSubmodule (S : Set (EuclideanSpace ℝ ι)) (k : ℕ) : Submodule ℝ C(S, ℝ) :=
  (restrictTotalDegree ι ℝ k).map (evalOnSet S).toLinearMap

/-- Definitional equation for `MvPolynomial.polyRestrictionSubmodule`. -/
theorem polyRestrictionSubmodule_def (S : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    polyRestrictionSubmodule S k =
      (restrictTotalDegree ι ℝ k).map (evalOnSet S).toLinearMap := by rfl

/-- Membership characterization for `polyRestrictionSubmodule S k`. -/
theorem mem_polyRestrictionSubmodule_iff {S : Set (EuclideanSpace ℝ ι)} {k : ℕ} {f : C(S, ℝ)} :
    f ∈ polyRestrictionSubmodule S k ↔
      ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ k ∧ evalOnSet S p = f := by
  simp only [polyRestrictionSubmodule_def, Submodule.mem_map, mem_restrictTotalDegree,
    AlgHom.toLinearMap_apply]

/-- Bridge between `polyRestrictionSubmodule S k` and `TauCeti.polynomialsDegLE ι k`. -/
theorem mem_polyRestrictionSubmodule_iff_exists_polynomialsDegLE {S : Set (EuclideanSpace ℝ ι)}
    {k : ℕ} {f : C(S, ℝ)} :
    f ∈ polyRestrictionSubmodule S k ↔
      ∃ g ∈ TauCeti.polynomialsDegLE ι k, ∀ x : S, g x.val = f x := by
  rw [mem_polyRestrictionSubmodule_iff]
  refine ⟨fun ⟨p, hp, hpf⟩ ↦ ⟨TauCeti.polynomialEvalₗ ι p,
      (TauCeti.mem_polynomialsDegLE_iff ι).2 ⟨p, hp, rfl⟩,
      fun x ↦ by rw [← hpf]; simp [evalOnSet_apply, TauCeti.polynomialEvalₗ_apply]⟩,
    fun ⟨g, hg, hgx⟩ ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff ι).1 hg
  exact ⟨p, hp, ContinuousMap.ext fun x ↦ by simpa [evalOnSet_apply] using hgx x⟩

/-- Monotonicity of `polyRestrictionSubmodule S` in the degree bound `k`. -/
theorem polyRestrictionSubmodule_mono (S : Set (EuclideanSpace ℝ ι)) :
    Monotone (polyRestrictionSubmodule S) :=
  fun _ _ h ↦ Submodule.map_mono (restrictTotalDegree_mono ι ℝ h)

/-- Every constant continuous function belongs to `polyRestrictionSubmodule S k`. -/
@[simp]
theorem const_mem_polyRestrictionSubmodule (S : Set (EuclideanSpace ℝ ι)) (k : ℕ) (c : ℝ) :
    ContinuousMap.const S c ∈ polyRestrictionSubmodule S k :=
  mem_polyRestrictionSubmodule_iff.mpr ⟨C c, by simp, ContinuousMap.ext fun _ ↦ by simp⟩

/-- Pointwise multiplication maps `polyRestrictionSubmodule S k₁ × polyRestrictionSubmodule S k₂`
into `polyRestrictionSubmodule S (k₁ + k₂)`. -/
theorem mul_mem_polyRestrictionSubmodule {S : Set (EuclideanSpace ℝ ι)} {k₁ k₂ : ℕ}
    {f g : C(S, ℝ)} (hf : f ∈ polyRestrictionSubmodule S k₁)
    (hg : g ∈ polyRestrictionSubmodule S k₂) :
    f * g ∈ polyRestrictionSubmodule S (k₁ + k₂) := by
  rw [mem_polyRestrictionSubmodule_iff] at hf hg ⊢
  obtain ⟨p, hp, rfl⟩ := hf; obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p * q, (totalDegree_mul p q).trans (Nat.add_le_add hp hq), by simp⟩

/-- `polyRestrictionSubmodule S k` is finite-dimensional whenever `ι` is finite. -/
instance instFiniteDimensionalPolyRestrictionSubmodule [Finite ι]
    (S : Set (EuclideanSpace ℝ ι)) (k : ℕ) :
    FiniteDimensional ℝ (polyRestrictionSubmodule S k) :=
  inferInstanceAs (Module.Finite ℝ ((restrictTotalDegree ι ℝ k).map (evalOnSet S).toLinearMap))

end RestrictionSubmodule

/-! ### 3. Best Uniform Polynomial Approximation Error, Sandwich, and Sphere–Simplex Lift -/

section BestPolyError

variable {ι : Type*}

/-- Best uniform approximation error of `f : C(S, ℝ)` by polynomials of total degree at most `k`
on a compact subset `S : Set (EuclideanSpace ℝ ι)`. -/
def bestPolyError (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ) (f : C(S, ℝ)) : ℝ :=
  Metric.infDist f (polyRestrictionSubmodule S k : Set C(S, ℝ))

/-- Definitional equation for `MvPolynomial.bestPolyError`. -/
theorem bestPolyError_def (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ) (f : C(S, ℝ)) :
    bestPolyError S k f = Metric.infDist f (polyRestrictionSubmodule S k : Set C(S, ℝ)) := by rfl

/-- Nonnegativity `0 ≤ bestPolyError S k f`. -/
theorem bestPolyError_nonneg (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ)
    (f : C(S, ℝ)) : 0 ≤ bestPolyError S k f := Metric.infDist_nonneg

/-- `bestPolyError S k f` is antitone in the degree bound `k`. -/
theorem bestPolyError_antitone (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (f : C(S, ℝ)) :
    Antitone (fun k : ℕ ↦ bestPolyError S k f) := fun _ _ h ↦
  Metric.infDist_le_infDist_of_subset (polyRestrictionSubmodule_mono S h)
    ⟨0, (polyRestrictionSubmodule S _).zero_mem⟩

/-- Any `P ∈ polyRestrictionSubmodule S k` bounds `bestPolyError S k f` by `‖f - P‖`. -/
theorem bestPolyError_le_of_mem {S : Set (EuclideanSpace ℝ ι)} [CompactSpace S] {k : ℕ}
    (f : C(S, ℝ)) {P : C(S, ℝ)} (hP : P ∈ polyRestrictionSubmodule S k) :
    bestPolyError S k f ≤ ‖f - P‖ := by
  simpa only [bestPolyError_def, dist_eq_norm] using Metric.infDist_le_dist_of_mem hP

/-- Trivial norm bound `bestPolyError S k f ≤ ‖f‖`. -/
theorem bestPolyError_le_norm (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ)
    (f : C(S, ℝ)) : bestPolyError S k f ≤ ‖f‖ := by
  simpa using bestPolyError_le_of_mem f (polyRestrictionSubmodule S k).zero_mem

/-- Every `f ∈ polyRestrictionSubmodule S k` has zero best polynomial approximation error. -/
theorem bestPolyError_eq_zero_of_mem {S : Set (EuclideanSpace ℝ ι)} [CompactSpace S] {k : ℕ}
    {f : C(S, ℝ)} (hf : f ∈ polyRestrictionSubmodule S k) : bestPolyError S k f = 0 :=
  Metric.infDist_zero_of_mem hf

/-- Constant functions have zero best polynomial approximation error in every degree. -/
@[simp]
theorem bestPolyError_const (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ) (c : ℝ) :
    bestPolyError S k (ContinuousMap.const S c) = 0 :=
  bestPolyError_eq_zero_of_mem (const_mem_polyRestrictionSubmodule S k c)

/-- Translation invariance of `bestPolyError S k` along `polyRestrictionSubmodule S k`. -/
theorem bestPolyError_sub_eq_of_mem {S : Set (EuclideanSpace ℝ ι)} [CompactSpace S] {k : ℕ}
    (f : C(S, ℝ)) {P : C(S, ℝ)} (hP : P ∈ polyRestrictionSubmodule S k) :
    bestPolyError S k (f - P) = bestPolyError S k f := by
  have hne : (polyRestrictionSubmodule S k : Set C(S, ℝ)).Nonempty :=
    ⟨0, (polyRestrictionSubmodule S k).zero_mem⟩
  refine le_antisymm ((Metric.le_infDist hne).mpr fun Q hQ ↦ ?_)
    ((Metric.le_infDist hne).mpr fun R hR ↦ ?_)
  · rw [dist_eq_norm]
    exact (bestPolyError_le_of_mem (f - P) (Submodule.sub_mem _ hQ hP)).trans_eq
      (by rw [sub_sub_sub_cancel_right])
  · rw [dist_eq_norm]
    exact (bestPolyError_le_of_mem f (Submodule.add_mem _ hR hP)).trans_eq
      (by rw [sub_add_eq_sub_sub, sub_right_comm])

/-- Subadditivity of `bestPolyError S k` in the approximated function. -/
theorem bestPolyError_add_le (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ)
    (f g : C(S, ℝ)) : bestPolyError S k (f + g) ≤ bestPolyError S k f + bestPolyError S k g := by
  have hne : (polyRestrictionSubmodule S k : Set C(S, ℝ)).Nonempty :=
    ⟨0, (polyRestrictionSubmodule S k).zero_mem⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨P, hP, hPd⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (bestPolyError S k f) (half_pos hε))
  obtain ⟨Q, hQ, hQd⟩ := (Metric.infDist_lt_iff hne).mp
    (lt_add_of_pos_right (bestPolyError S k g) (half_pos hε))
  rw [dist_eq_norm] at hPd hQd
  have htri : ‖f + g - (P + Q)‖ ≤ ‖f - P‖ + ‖g - Q‖ := by
    rw [show f + g - (P + Q) = (f - P) + (g - Q) by abel]; exact norm_add_le _ _
  linarith [bestPolyError_le_of_mem (f + g) (Submodule.add_mem _ hP hQ)]

/-- Positive homogeneity `bestPolyError S k (c • f) = |c| * bestPolyError S k f`. -/
theorem bestPolyError_smul (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ)
    (c : ℝ) (f : C(S, ℝ)) : bestPolyError S k (c • f) = |c| * bestPolyError S k f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [bestPolyError_eq_zero_of_mem (polyRestrictionSubmodule S k).zero_mem]
  have hne : (polyRestrictionSubmodule S k : Set C(S, ℝ)).Nonempty :=
    ⟨0, (polyRestrictionSubmodule S k).zero_mem⟩
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hc_pos]
    refine (Metric.le_infDist hne).mpr fun P hP ↦ ?_
    rw [div_le_iff₀' hc_pos, dist_eq_norm]
    exact (bestPolyError_le_of_mem (c • f) (Submodule.smul_mem _ c hP)).trans_eq
      (by rw [← smul_sub, norm_smul, Real.norm_eq_abs])
  · refine (Metric.le_infDist hne).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]
    calc |c| * bestPolyError S k f
        ≤ |c| * ‖f - c⁻¹ • Q‖ := mul_le_mul_of_nonneg_left
          (bestPolyError_le_of_mem f (Submodule.smul_mem _ c⁻¹ hQ)) hc_pos.le
      _ = ‖c • f - Q‖ := by rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ hc]

/-- Triangle inequality for differences:
`bestPolyError S k (f - g) ≤ bestPolyError S k f + bestPolyError S k g`. -/
theorem bestPolyError_sub_le (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S] (k : ℕ)
    (f g : C(S, ℝ)) : bestPolyError S k (f - g) ≤ bestPolyError S k f + bestPolyError S k g := by
  rw [sub_eq_add_neg]
  refine (bestPolyError_add_le S k f (-g)).trans_eq ?_
  rw [show bestPolyError S k (-g) = bestPolyError S k g by
    simpa using bestPolyError_smul S k (-1) g]

/-- **Existence of best uniform polynomial approximants** on compact subsets `S` of
finite-dimensional Euclidean space. -/
theorem exists_bestPolyApprox [Finite ι] (S : Set (EuclideanSpace ℝ ι)) [CompactSpace S]
    (k : ℕ) (f : C(S, ℝ)) : ∃ P ∈ polyRestrictionSubmodule S k, ‖f - P‖ = bestPolyError S k f := by
  obtain ⟨P, hP⟩ := Submodule.isProximinal_of_finiteDimensional (polyRestrictionSubmodule S k) f
  rw [NormedSpace.mem_metricProjSet_iff, dist_eq_norm, ← bestPolyError_def] at hP
  exact ⟨P, hP.1, hP.2⟩

private lemma totalDegree_aeval_le {ι₁ ι₂ : Type*} {d k : ℕ}
    {q : ι₂ → MvPolynomial ι₁ ℝ} (hq : ∀ i, (q i).totalDegree ≤ d)
    {p : MvPolynomial ι₂ ℝ} (hp : p.totalDegree ≤ k) :
    (MvPolynomial.aeval q p).totalDegree ≤ d * k := by
  classical
  rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hs_deg : s.sum (fun _ e ↦ e) ≤ k := (le_totalDegree hs).trans hp
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support, (q i ^ s i).totalDegree
      ≤ ∑ i ∈ s.support, s i * (q i).totalDegree := Finset.sum_le_sum fun i _ ↦ totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * d := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hq i)
    _ = (∑ i ∈ s.support, s i) * d := (Finset.sum_mul _ _ _).symm
    _ ≤ k * d := Nat.mul_le_mul_right d hs_deg
    _ = d * k := Nat.mul_comm k d

private lemma comp_mem_polyRestrictionSubmodule {ι₁ ι₂ : Type*}
    {S₁ : Set (EuclideanSpace ℝ ι₁)} {S₂ : Set (EuclideanSpace ℝ ι₂)}
    {T : C(S₁, S₂)} {d k : ℕ}
    (hT : ∀ i : ι₂, (⟨fun x : S₁ ↦ (T x).val i,
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp T.continuous)⟩ : C(S₁, ℝ)) ∈
      polyRestrictionSubmodule S₁ d)
    {Q : C(S₂, ℝ)} (hQ : Q ∈ polyRestrictionSubmodule S₂ k) :
    Q.comp T ∈ polyRestrictionSubmodule S₁ (d * k) := by
  have hq_ex (i : ι₂) : ∃ q : MvPolynomial ι₁ ℝ, q.totalDegree ≤ d ∧
      ∀ x : S₁, evalOnSet S₁ q x = (T x).val i := by
    obtain ⟨q, hq, hqe⟩ := mem_polyRestrictionSubmodule_iff.mp (hT i)
    exact ⟨q, hq, fun x ↦ by simpa using congrArg (fun F : C(S₁, ℝ) ↦ F x) hqe⟩
  choose q hq_deg hq_eval using hq_ex
  obtain ⟨p, hp_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hQ
  refine mem_polyRestrictionSubmodule_iff.mpr
    ⟨MvPolynomial.aeval q p, totalDegree_aeval_le hq_deg hp_deg, ContinuousMap.ext fun x ↦ ?_⟩
  rw [ContinuousMap.comp_apply, evalOnSet_apply, evalOnSet_apply, ← aeval_eq_eval,
    ← aeval_eq_eval, comp_aeval_apply]
  congr 2; funext i; simpa [evalOnSet_apply, aeval_eq_eval] using hq_eval i x

/-- **Polynomial map pullback inequality**: if `T : C(S₁, S₂)` has coordinatewise polynomial degree
at most `d`, then `bestPolyError S₁ (d * k) (f.comp T) ≤ bestPolyError S₂ k f`. -/
theorem bestPolyError_comp_polyMap_le {ι₁ ι₂ : Type*}
    {S₁ : Set (EuclideanSpace ℝ ι₁)} {S₂ : Set (EuclideanSpace ℝ ι₂)}
    [CompactSpace S₁] [CompactSpace S₂] (T : C(S₁, S₂)) {d : ℕ}
    (hT : ∀ i : ι₂, (⟨fun x : S₁ ↦ (T x).val i,
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp T.continuous)⟩ : C(S₁, ℝ)) ∈
      polyRestrictionSubmodule S₁ d)
    (k : ℕ) (f : C(S₂, ℝ)) : bestPolyError S₁ (d * k) (f.comp T) ≤ bestPolyError S₂ k f := by
  refine (Metric.le_infDist ⟨0, (polyRestrictionSubmodule S₂ k).zero_mem⟩).mpr fun Q hQ ↦ ?_
  rw [dist_eq_norm]
  refine (bestPolyError_le_of_mem (f.comp T) (comp_mem_polyRestrictionSubmodule hT hQ)).trans ?_
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun x ↦ by
    simpa only [sub_apply, ContinuousMap.comp_apply] using
      (f - Q).norm_coe_le_norm (T x)

/-- **Two-sided polynomial approximation sandwich**: if `μ : C(S, K)` has coordinatewise degree
at most `1` and admits a coordinatewise degree-`≤ ℓ` section `τ : C(K, S)` with
`μ.comp τ = ContinuousMap.id K`, then
`bestPolyError K (ℓ * k) f ≤ bestPolyError S k (f.comp μ) ≤ bestPolyError K k f`. -/
theorem bestPolyError_sandwich {ι₁ ι₂ : Type*}
    {S : Set (EuclideanSpace ℝ ι₁)} {K : Set (EuclideanSpace ℝ ι₂)}
    [CompactSpace S] [CompactSpace K] (μ : C(S, K)) (τ : C(K, S)) {ℓ : ℕ}
    (hμ : ∀ i : ι₂, (⟨fun x : S ↦ (μ x).val i,
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp μ.continuous)⟩ : C(S, ℝ)) ∈
      polyRestrictionSubmodule S 1)
    (hτ : ∀ j : ι₁, (⟨fun y : K ↦ (τ y).val j,
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtypeVal.comp τ.continuous)⟩ : C(K, ℝ)) ∈
      polyRestrictionSubmodule K ℓ)
    (hsec : μ.comp τ = ContinuousMap.id K) (k : ℕ) (f : C(K, ℝ)) :
    bestPolyError K (ℓ * k) f ≤ bestPolyError S k (f.comp μ) ∧
      bestPolyError S k (f.comp μ) ≤ bestPolyError K k f := by
  refine ⟨?_, by simpa only [one_mul] using bestPolyError_comp_polyMap_le μ hμ k f⟩
  have hcomp : (f.comp μ).comp τ = f := by rw [ContinuousMap.comp_assoc, hsec]; rfl
  simpa only [hcomp] using bestPolyError_comp_polyMap_le τ hτ k (f.comp μ)

/-- **Power-law rate equivalence across an approximation sandwich** (`1 ≤ ℓ`, `0 < β`). -/
theorem bestPolyError_rate_iff_of_sandwich {ι₁ ι₂ : Type*}
    {S : Set (EuclideanSpace ℝ ι₁)} {K : Set (EuclideanSpace ℝ ι₂)}
    [CompactSpace S] [CompactSpace K] (μ : C(S, K)) (τ : C(K, S)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hμ : ∀ i : ι₂, (⟨fun x : S ↦ (μ x).val i,
      (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp μ.continuous)⟩ : C(S, ℝ)) ∈
      polyRestrictionSubmodule S 1)
    (hτ : ∀ j : ι₁, (⟨fun y : K ↦ (τ y).val j,
      (PiLp.continuous_apply 2 _ j).comp (continuous_subtypeVal.comp τ.continuous)⟩ : C(K, ℝ)) ∈
      polyRestrictionSubmodule K ℓ)
    (hsec : μ.comp τ = ContinuousMap.id K) {β : ℝ} (hβ : 0 < β) (f : C(K, ℝ)) :
    (∃ C > 0, ∀ k ≥ 1, bestPolyError K k f ≤ C * (k : ℝ) ^ (-β)) ↔
      (∃ C > 0, ∀ k ≥ 1, bestPolyError S k (f.comp μ) ≤ C * (k : ℝ) ^ (-β)) := by
  refine ⟨fun ⟨C, hC, hK⟩ ↦ ⟨C, hC, fun k hk ↦
      (bestPolyError_sandwich μ τ hμ hτ hsec k f).2.trans (hK k hk)⟩, fun ⟨C, hC, hS⟩ ↦ ?_⟩
  have hℓ_pos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  let C' : ℝ := max (C * (2 * (ℓ : ℝ)) ^ β) (‖f‖ * (ℓ : ℝ) ^ β)
  refine ⟨C', lt_of_lt_of_le (by positivity) (le_max_left _ _), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hkl : k < ℓ
  · have hrpow := Real.rpow_le_rpow_of_nonpos hk_pos (by exact_mod_cast hkl.le : (k : ℝ) ≤ ℓ)
      (neg_nonpos.mpr hβ.le)
    have hone : 1 ≤ (ℓ : ℝ) ^ β * (k : ℝ) ^ (-β) := by
      rw [← Real.rpow_zero (ℓ : ℝ), ← add_neg_cancel β, Real.rpow_add hℓ_pos]
      exact mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hℓ_pos.le _)
    calc bestPolyError K k f ≤ ‖f‖ := bestPolyError_le_norm K k f
      _ ≤ ‖f‖ * ((ℓ : ℝ) ^ β * (k : ℝ) ^ (-β)) := le_mul_of_one_le_right (norm_nonneg f) hone
      _ = (‖f‖ * (ℓ : ℝ) ^ β) * (k : ℝ) ^ (-β) := by ring
      _ ≤ C' * (k : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk_pos.le _)
  · push Not at hkl; set q : ℕ := k / ℓ
    have hq : 1 ≤ q := Nat.div_pos hkl hℓ
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
    have h2ℓ_pos : (0 : ℝ) < 2 * (ℓ : ℝ) := by positivity
    have hk_le_2ℓq : (k : ℝ) ≤ (2 * (ℓ : ℝ)) * (q : ℝ) := by
      have h1 : k < ℓ * q + ℓ := by
        simpa [q, Nat.mul_comm] using Nat.lt_div_mul_add (a := k) (b := ℓ) hℓ
      exact_mod_cast (by nlinarith : k ≤ 2 * ℓ * q)
    have hrpow := Real.rpow_le_rpow_of_nonpos hk_pos hk_le_2ℓq (neg_nonpos.mpr hβ.le)
    rw [Real.mul_rpow h2ℓ_pos.le hq_pos.le] at hrpow
    have hq_rpow : (q : ℝ) ^ (-β) ≤ (2 * (ℓ : ℝ)) ^ β * (k : ℝ) ^ (-β) := by
      calc (q : ℝ) ^ (-β)
          = (2 * (ℓ : ℝ)) ^ β * ((2 * (ℓ : ℝ)) ^ (-β) * (q : ℝ) ^ (-β)) := by
            rw [← mul_assoc, ← Real.rpow_add h2ℓ_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 * (ℓ : ℝ)) ^ β * (k : ℝ) ^ (-β) :=
            mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg h2ℓ_pos.le _)
    calc bestPolyError K k f
        ≤ bestPolyError K (ℓ * q) f := bestPolyError_antitone K f (Nat.mul_div_le k ℓ)
      _ ≤ bestPolyError S q (f.comp μ) := (bestPolyError_sandwich μ τ hμ hτ hsec q f).1
      _ ≤ C * (q : ℝ) ^ (-β) := hS q hq
      _ ≤ (C * (2 * (ℓ : ℝ)) ^ β) * (k : ℝ) ^ (-β) := by
          linarith [mul_le_mul_of_nonneg_left hq_rpow hC.le]
      _ ≤ C' * (k : ℝ) ^ (-β) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _)

private def boolSign (b : Bool) : ℝ := if b then 1 else -1

private lemma boolSign_sq (b : Bool) : (boolSign b) ^ 2 = 1 := by cases b <;> norm_num [boolSign]

private lemma sum_prod_boolSign_pow (m : ℕ) (s : Fin (m + 1) →₀ ℕ) :
    ∑ ε : Fin (m + 1) → Bool, ∏ i : Fin (m + 1), (boolSign (ε i)) ^ (s i) =
      if ∀ i, Even (s i) then (2 : ℝ) ^ (m + 1) else 0 := by
  classical
  rw [(Fintype.prod_sum fun i b ↦ (boolSign b) ^ (s i)).symm]
  have hterm (i : Fin (m + 1)) :
      ∑ b : Bool, (boolSign b) ^ (s i) = if Even (s i) then 2 else 0 := by
    rw [Fintype.sum_bool]; simp only [boolSign, ↓reduceIte, Bool.false_eq_true, one_pow]
    split_ifs with he
    · rw [he.neg_one_pow]; norm_num
    · rw [(Nat.not_even_iff_odd.mp he).neg_one_pow]; norm_num
  simp_rw [hterm]
  split_ifs with hall
  · simp [hall]
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **Square-lift identity**: best degree-`d` uniform polynomial approximation of `f ∘ sqMap m` on
the Euclidean unit sphere equals best degree-`(d / 2)` approximation of `f` on
`stdSimplexEuclidean m`. -/
theorem bestPolyError_sphere_comp_sqMap (m d : ℕ) (f : C(stdSimplexEuclidean m, ℝ)) :
    bestPolyError (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) d (f.comp (sqMap m)) =
      bestPolyError (stdSimplexEuclidean m) (d / 2) f := by
  classical
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1
  refine le_antisymm ?_ ?_
  · have hsq_deg : ∀ i : Fin (m + 1), (⟨fun u ↦ (sqMap m u).val i,
        (PiLp.continuous_apply 2 _ i).comp (continuous_subtypeVal.comp (sqMap m).continuous)⟩ :
        C(S, ℝ)) ∈ polyRestrictionSubmodule S 2 := fun i ↦
      mem_polyRestrictionSubmodule_iff.mpr ⟨(X i) ^ 2, (totalDegree_pow _ _).trans (by simp),
        ContinuousMap.ext fun u ↦ by simp [evalOnSet_apply, sqMap_apply]⟩
    exact (bestPolyError_antitone S _ (Nat.mul_div_le d 2)).trans
      (bestPolyError_comp_polyMap_le (sqMap m) hsq_deg (d / 2) f)
  · refine (Metric.le_infDist ⟨0, (polyRestrictionSubmodule S d).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]
    obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hQ
    let p : MvPolynomial (Fin (m + 1)) ℝ :=
      ∑ s ∈ q.support.filter (fun s ↦ ∀ i, Even (s i)),
        monomial (s.mapRange (· / 2) (by simp)) (q.coeff s)
    have hp_deg : p.totalDegree ≤ d / 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
      rw [Finset.mem_filter] at hs; refine (totalDegree_monomial_le _ _).trans ?_
      have hsd : ∑ i : Fin (m + 1), s i ≤ d := by
        have hle := (le_totalDegree hs.1).trans hq_deg
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      have h2 : 2 * ∑ i : Fin (m + 1), s i / 2 = ∑ i : Fin (m + 1), s i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.mul_div_cancel' (even_iff_two_dvd.mp (hs.2 i))
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; simp only [id_eq, Finsupp.mapRange_apply]; omega
    let flip : (Fin (m + 1) → Bool) → S → S := fun ε u ↦
      ⟨WithLp.toLp 2 (fun i ↦ boolSign (ε i) * u.val i), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(WithLp.toLp 2 (fun i ↦ boolSign (ε i) * u.val i) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 = 1 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          have hterm : ∑ i : Fin (m + 1), (boolSign (ε i) * u.val i) ^ 2 =
              ∑ i : Fin (m + 1), (u.val i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, boolSign_sq, one_mul]
          simpa [mem_sphere_zero_iff_norm.mp u.property, hterm] using
            (EuclideanSpace.real_norm_sq_eq u.val).symm
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ boolSign (ε i) * u.val i) :
          EuclideanSpace ℝ (Fin (m + 1)))]⟩
    have hflip_sq (ε : Fin (m + 1) → Bool) (u : S) : sqMap m (flip ε u) = sqMap m u :=
      Subtype.ext (PiLp.ext fun i ↦ by simp [sqMap_apply, flip, mul_pow, boolSign_sq])
    have havg (u : S) : evalOnSet (stdSimplexEuclidean m) p (sqMap m u) =
        ((2 : ℝ) ^ (m + 1))⁻¹ * ∑ ε : Fin (m + 1) → Bool, evalOnSet S q (flip ε u) := by
      have hq_flip (ε : Fin (m + 1) → Bool) : evalOnSet S q (flip ε u) =
          ∑ s ∈ q.support, (q.coeff s * ∏ i : Fin (m + 1), (u.val i) ^ (s i)) *
            ∏ i : Fin (m + 1), (boolSign (ε i)) ^ (s i) := by
        rw [evalOnSet_apply]; conv_lhs => rw [q.as_sum]
        rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        simp only [flip, mul_pow, Finset.prod_mul_distrib]; ring
      simp_rw [hq_flip]; rw [Finset.sum_comm]
      have hinner : ∀ s ∈ q.support,
          ∑ ε : Fin (m + 1) → Bool, (q.coeff s * ∏ i : Fin (m + 1), (u.val i) ^ (s i)) *
              ∏ i : Fin (m + 1), (boolSign (ε i)) ^ (s i) =
            if ∀ i, Even (s i) then
              (2 : ℝ) ^ (m + 1) * (q.coeff s * ∏ i : Fin (m + 1), ((sqMap m u).val i) ^ (s i / 2))
            else 0 := fun s _ ↦ by
        rw [← Finset.mul_sum, sum_prod_boolSign_pow]; split_ifs with hall
        · have hpow : ∏ i : Fin (m + 1), (u.val i) ^ (s i) =
              ∏ i : Fin (m + 1), ((sqMap m u).val i) ^ (s i / 2) :=
            Finset.prod_congr rfl fun i _ ↦ by
              rw [sqMap_apply, ← pow_mul, Nat.mul_div_cancel' (even_iff_two_dvd.mp (hall i))]
          rw [hpow]; ring
        · simp
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, ← Finset.mul_sum,
        inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero), evalOnSet_apply, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; simp
    refine (bestPolyError_le_of_mem f
      (mem_polyRestrictionSubmodule_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro x; obtain ⟨u, rfl⟩ := sqMap_surjective m x
    have hcard : (Fintype.card (Fin (m + 1) → Bool) : ℝ) = (2 : ℝ) ^ (m + 1) := by simp
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hdiff : (f - evalOnSet (stdSimplexEuclidean m) p) (sqMap m u) =
        ((2 : ℝ) ^ (m + 1))⁻¹ * ∑ ε : Fin (m + 1) → Bool,
          (f.comp (sqMap m) - evalOnSet S q) (flip ε u) := by
      rw [sub_apply, havg u]
      simp_rw [sub_apply, ContinuousMap.comp_apply, hflip_sq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        mul_sub, inv_mul_cancel_left₀ h2pos.ne']
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr h2pos.le)]
    calc ((2 : ℝ) ^ (m + 1))⁻¹ *
          |∑ ε : Fin (m + 1) → Bool, (f.comp (sqMap m) - evalOnSet S q) (flip ε u)|
        ≤ ((2 : ℝ) ^ (m + 1))⁻¹ *
          ∑ ε : Fin (m + 1) → Bool, |(f.comp (sqMap m) - evalOnSet S q) (flip ε u)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr h2pos.le)
      _ ≤ ((2 : ℝ) ^ (m + 1))⁻¹ *
          ∑ _ε : Fin (m + 1) → Bool, ‖f.comp (sqMap m) - evalOnSet S q‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ ↦ by
            simpa [Real.norm_eq_abs] using (f.comp (sqMap m) - evalOnSet S q).norm_coe_le_norm
              (flip ε u)) (inv_nonneg.mpr h2pos.le)
      _ = ‖f.comp (sqMap m) - evalOnSet S q‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
            inv_mul_cancel_left₀ h2pos.ne']

end BestPolyError

/-! ### 4. Univariate Best Approximation on Compact Intervals and Bernstein's 1914 Estimate -/

section IntervalApproximation

/-- Evaluation and restriction of a univariate real polynomial to `Set.Icc a b`. -/
def evalOnIcc (a b : ℝ) : ℝ[X] →ₐ[ℝ] C(Set.Icc a b, ℝ) :=
  Polynomial.aeval (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.Icc a b, ℝ))

/-- Definitional equation for `MvPolynomial.evalOnIcc`. -/
theorem evalOnIcc_def (a b : ℝ) :
    evalOnIcc a b =
      Polynomial.aeval (⟨Subtype.val, continuous_subtypeVal⟩ : C(Set.Icc a b, ℝ)) := by rfl

@[simp, grind =]
theorem evalOnIcc_apply (a b : ℝ) (p : ℝ[X]) (x : Set.Icc a b) :
    evalOnIcc a b p x = p.eval x.val := by
  rw [evalOnIcc_def, ← ContinuousMap.evalAlgHom_apply ℝ ℝ x, ← Polynomial.aeval_algHom_apply]
  simp [ContinuousMap.evalAlgHom_apply, Polynomial.aeval_def]

/-- Subspace of `C(Set.Icc a b, ℝ)` of univariate real polynomials of degree at most `k`. -/
def polySubmoduleIcc (a b : ℝ) (k : ℕ) : Submodule ℝ C(Set.Icc a b, ℝ) :=
  (Polynomial.degreeLE ℝ k).map (evalOnIcc a b).toLinearMap

/-- Definitional equation for `MvPolynomial.polySubmoduleIcc`. -/
theorem polySubmoduleIcc_def (a b : ℝ) (k : ℕ) :
    polySubmoduleIcc a b k = (Polynomial.degreeLE ℝ k).map (evalOnIcc a b).toLinearMap := by rfl

/-- Membership characterization for `polySubmoduleIcc a b k` via `Polynomial.natDegree`. -/
theorem mem_polySubmoduleIcc_iff {a b : ℝ} {k : ℕ} {f : C(Set.Icc a b, ℝ)} :
    f ∈ polySubmoduleIcc a b k ↔ ∃ p : ℝ[X], p.natDegree ≤ k ∧ evalOnIcc a b p = f := by
  simp only [polySubmoduleIcc_def, Submodule.mem_map, Polynomial.mem_degreeLE,
    AlgHom.toLinearMap_apply, Polynomial.natDegree_le_iff_degree_le]

/-- Monotonicity of `polySubmoduleIcc a b` in the degree bound `k`. -/
theorem polySubmoduleIcc_mono (a b : ℝ) : Monotone (polySubmoduleIcc a b) :=
  fun _ _ h ↦ Submodule.map_mono (Polynomial.degreeLE_mono (WithBot.coe_le_coe.mpr h))

/-- Every constant function belongs to `polySubmoduleIcc a b k`. -/
@[simp]
theorem const_mem_polySubmoduleIcc (a b : ℝ) (k : ℕ) (c : ℝ) :
    ContinuousMap.const (Set.Icc a b) c ∈ polySubmoduleIcc a b k :=
  mem_polySubmoduleIcc_iff.mpr ⟨Polynomial.C c, by simp, ContinuousMap.ext fun _ ↦ by simp⟩

/-- `polySubmoduleIcc a b k` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPolySubmoduleIcc (a b : ℝ) (k : ℕ) :
    FiniteDimensional ℝ (polySubmoduleIcc a b k) := by
  have : Module.Finite ℝ (Polynomial.degreeLE ℝ k) := by
    rw [Polynomial.degreeLE_eq_span_X_pow]
    exact Module.Finite.span_of_finite ℝ (Finset.finite_toSet _)
  exact inferInstanceAs
    (Module.Finite ℝ ((Polynomial.degreeLE ℝ k).map (evalOnIcc a b).toLinearMap))

/-- Best uniform approximation error of `f : C(Set.Icc a b, ℝ)` by univariate real polynomials of
degree at most `k`. -/
def bestPolyErrorIcc (a b : ℝ) (k : ℕ) (f : C(Set.Icc a b, ℝ)) : ℝ :=
  Metric.infDist f (polySubmoduleIcc a b k : Set C(Set.Icc a b, ℝ))

/-- Definitional equation for `MvPolynomial.bestPolyErrorIcc`. -/
theorem bestPolyErrorIcc_def (a b : ℝ) (k : ℕ) (f : C(Set.Icc a b, ℝ)) :
    bestPolyErrorIcc a b k f =
      Metric.infDist f (polySubmoduleIcc a b k : Set C(Set.Icc a b, ℝ)) := by rfl

/-- Nonnegativity `0 ≤ bestPolyErrorIcc a b k f`. -/
theorem bestPolyErrorIcc_nonneg (a b : ℝ) (k : ℕ) (f : C(Set.Icc a b, ℝ)) :
    0 ≤ bestPolyErrorIcc a b k f := Metric.infDist_nonneg

/-- `bestPolyErrorIcc a b k f` is antitone in the degree bound `k`. -/
theorem bestPolyErrorIcc_antitone (a b : ℝ) (f : C(Set.Icc a b, ℝ)) :
    Antitone (fun k : ℕ ↦ bestPolyErrorIcc a b k f) := fun _ _ h ↦
  Metric.infDist_le_infDist_of_subset (polySubmoduleIcc_mono a b h)
    ⟨0, (polySubmoduleIcc a b _).zero_mem⟩

/-- Any `P ∈ polySubmoduleIcc a b k` bounds `bestPolyErrorIcc a b k f` by `‖f - P‖`. -/
theorem bestPolyErrorIcc_le_of_mem {a b : ℝ} {k : ℕ} (f : C(Set.Icc a b, ℝ))
    {P : C(Set.Icc a b, ℝ)} (hP : P ∈ polySubmoduleIcc a b k) :
    bestPolyErrorIcc a b k f ≤ ‖f - P‖ := by
  simpa only [bestPolyErrorIcc_def, dist_eq_norm] using Metric.infDist_le_dist_of_mem hP

/-- Every `f ∈ polySubmoduleIcc a b k` has zero best polynomial approximation error. -/
theorem bestPolyErrorIcc_eq_zero_of_mem {a b : ℝ} {k : ℕ} {f : C(Set.Icc a b, ℝ)}
    (hf : f ∈ polySubmoduleIcc a b k) : bestPolyErrorIcc a b k f = 0 :=
  Metric.infDist_zero_of_mem hf

/-- Existence of a best univariate polynomial approximant on `Set.Icc a b`. -/
theorem exists_bestPolyApproxIcc (a b : ℝ) (k : ℕ) (f : C(Set.Icc a b, ℝ)) :
    ∃ P ∈ polySubmoduleIcc a b k, ‖f - P‖ = bestPolyErrorIcc a b k f := by
  obtain ⟨P, hP⟩ := Submodule.isProximinal_of_finiteDimensional (polySubmoduleIcc a b k) f
  rw [NormedSpace.mem_metricProjSet_iff, dist_eq_norm, ← bestPolyErrorIcc_def] at hP
  exact ⟨P, hP.1, hP.2⟩

/-- Projection `x ↦ x 1` from `stdSimplexEuclidean 1` onto `Set.Icc 0 1`. -/
def simplexOneToIcc : C(stdSimplexEuclidean 1, Set.Icc (0 : ℝ) 1) :=
  ⟨fun x ↦ ⟨x.val 1, x.property.1 1, by
      have hsum := x.property.2; rw [Fin.sum_univ_two] at hsum; linarith [x.property.1 0]⟩,
    Continuous.subtype_mk ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal) _⟩

@[simp, grind =]
theorem simplexOneToIcc_apply (x : stdSimplexEuclidean 1) : (simplexOneToIcc x).val = x.val 1 :=
    by rfl

/-- Embedding `t ↦ (1 - t, t)` from `Set.Icc 0 1` onto `stdSimplexEuclidean 1`. -/
def iccToSimplexOne : C(Set.Icc (0 : ℝ) 1, stdSimplexEuclidean 1) :=
  ⟨fun t ↦ ⟨WithLp.toLp 2 ![1 - t.val, t.val], fun i ↦ by
      fin_cases i
      · simp [sub_nonneg.mpr t.property.2]
      · simp [t.property.1], by simp [Fin.sum_univ_two]⟩,
    Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const.sub continuous_subtypeVal
      · exact continuous_subtypeVal)) _⟩

@[simp, grind =]
theorem iccToSimplexOne_apply (t : Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    (iccToSimplexOne t).val i = ![1 - t.val, t.val] i := by rfl

private lemma natDegree_mvAeval_le {k : ℕ} {q : Fin 2 → ℝ[X]} (hq : ∀ i, (q i).natDegree ≤ 1)
    {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree ≤ k) :
    (MvPolynomial.aeval q p).natDegree ≤ k := by
  classical
  rw [p.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  dsimp only [Function.comp_apply]
  have hs_deg : s.sum (fun _ e ↦ e) ≤ k := (le_totalDegree hs).trans hp
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, (q i ^ s i).natDegree
      ≤ ∑ i ∈ s.support, s i * (q i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i * 1 := Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hq i)
    _ = s.sum (fun _ e ↦ e) := by simp [Finsupp.sum]
    _ ≤ k := hs_deg

/-- **Simplex–interval bridge**: best degree-`k` polynomial approximation on `stdSimplexEuclidean 1`
coincides with univariate degree-`k` approximation on `Set.Icc 0 1` via `x ↦ x 1`. -/
theorem bestPolyError_stdSimplexEuclidean_one_eq (k : ℕ) (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    bestPolyError (stdSimplexEuclidean 1) k (f.comp simplexOneToIcc) =
      bestPolyErrorIcc 0 1 k f := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, (polySubmoduleIcc 0 1 k).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hQ
    let P : MvPolynomial (Fin 2) ℝ := Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p
    have hP_deg : P.totalDegree ≤ k := by
      have hP_sum : P = ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * (X (1 : Fin 2)) ^ i := by
        simp only [P, Polynomial.aeval_def,
          Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp_deg), algebraMap_eq]
      rw [hP_sum]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_pow _ _).trans (by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)])
    have hP_eval : evalOnSet (stdSimplexEuclidean 1) P = (evalOnIcc 0 1 p).comp simplexOneToIcc :=
      ContinuousMap.ext fun x ↦ by
        rw [evalOnSet_apply, ContinuousMap.comp_apply, evalOnIcc_apply, simplexOneToIcc_apply,
          ← aeval_eq_eval, show P = Polynomial.aeval (MvPolynomial.X (1 : Fin 2)) p from rfl,
          ← Polynomial.aeval_algHom_apply]
        simp [Polynomial.aeval_def]
    refine (bestPolyError_le_of_mem (f.comp simplexOneToIcc)
      (mem_polyRestrictionSubmodule_iff.mpr ⟨P, hP_deg, rfl⟩)).trans ?_
    rw [hP_eval, ContinuousMap.norm_le _ (norm_nonneg _)]
    exact fun x ↦ by
      simpa only [sub_apply, ContinuousMap.comp_apply] using
        (f - evalOnIcc 0 1 p).norm_coe_le_norm (simplexOneToIcc x)
  · refine (Metric.le_infDist
      ⟨0, (polyRestrictionSubmodule (stdSimplexEuclidean 1) k).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]; obtain ⟨q, hq_deg, rfl⟩ := mem_polyRestrictionSubmodule_iff.mp hQ
    let lin : Fin 2 → ℝ[X] := ![1 - Polynomial.X, Polynomial.X]
    have hlin_deg : ∀ i : Fin 2, (lin i).natDegree ≤ 1 := fun i ↦ by
      fin_cases i
      · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
      · simp [lin]
    let p : ℝ[X] := MvPolynomial.aeval lin q
    have hp_eval (t : Set.Icc (0 : ℝ) 1) :
        evalOnIcc 0 1 p t = evalOnSet (stdSimplexEuclidean 1) q (iccToSimplexOne t) := by
      rw [evalOnIcc_apply, evalOnSet_apply, ← aeval_eq_eval,
        show p.eval t.val = Polynomial.aeval t.val p from by simp [Polynomial.aeval_def],
        show p = MvPolynomial.aeval lin q from rfl, comp_aeval_apply]
      congr 2; funext i; fin_cases i <;> simp [lin, iccToSimplexOne_apply]
    refine (bestPolyErrorIcc_le_of_mem f
      (mem_polySubmoduleIcc_iff.mpr ⟨p, natDegree_mvAeval_le hlin_deg hq_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t
    have hcomp : simplexOneToIcc (iccToSimplexOne t) = t := Subtype.ext (by simp)
    simpa only [sub_apply, ContinuousMap.comp_apply, hcomp, ← hp_eval t] using
      (f.comp simplexOneToIcc - evalOnSet (stdSimplexEuclidean 1) q).norm_coe_le_norm
        (iccToSimplexOne t)

/-- The continuous map `t ↦ √t` on `Set.Icc 0 1`. -/
def sqrtMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ Real.sqrt t.val, Real.continuous_sqrt.comp continuous_subtypeVal⟩

@[simp, grind =] theorem sqrtMap_apply (t : Set.Icc (0 : ℝ) 1) : sqrtMap t = Real.sqrt t.val :=
    by rfl

/-- The continuous map `u ↦ |u|` on `Set.Icc (-1) 1`. -/
def absMap : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun u ↦ |u.val|, continuous_abs.comp continuous_subtypeVal⟩

@[simp, grind =] theorem absMap_apply (u : Set.Icc (-1 : ℝ) 1) : absMap u = |u.val| := by rfl

/-- The continuous map `t ↦ |t - 1 / 2|` on `Set.Icc 0 1`. -/
def absSubHalfMap : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun t ↦ |t.val - 1 / 2|, (continuous_subtypeVal.sub continuous_const).abs⟩

@[simp, grind =]
theorem absSubHalfMap_apply (t : Set.Icc (0 : ℝ) 1) : absSubHalfMap t = |t.val - 1 / 2| := by rfl

/-- Nontrivial witness: the best degree-`0` uniform polynomial approximation error to `|u|` on
`[-1, 1]` equals `1 / 2`. -/
theorem bestPolyErrorIcc_neg_one_one_zero_abs : bestPolyErrorIcc (-1) 1 0 absMap = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine (bestPolyErrorIcc_le_of_mem absMap
      (const_mem_polySubmoduleIcc (-1) 1 0 (1 / 2))).trans ?_
    rw [ContinuousMap.norm_le _ (by norm_num)]
    intro u
    rw [sub_apply, absMap_apply, ContinuousMap.const_apply, Real.norm_eq_abs, abs_le]
    have habs : |u.val| ≤ 1 := abs_le.mpr u.property
    exact ⟨by linarith [abs_nonneg u.val], by linarith⟩
  · refine (Metric.le_infDist ⟨0, (polySubmoduleIcc (-1) 1 0).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]; obtain ⟨p, hp0, rfl⟩ := mem_polySubmoduleIcc_iff.mp hQ
    set c : ℝ := p.coeff 0
    have hpC : p = Polynomial.C c :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp0)
    have h0 := (absMap - evalOnIcc (-1) 1 p).norm_coe_le_norm ⟨0, by norm_num, by norm_num⟩
    have h1 := (absMap - evalOnIcc (-1) 1 p).norm_coe_le_norm ⟨1, by norm_num, by norm_num⟩
    rw [hpC] at h0 h1 ⊢
    simp only [sub_apply, absMap_apply, evalOnIcc_apply, Polynomial.eval_C,
      abs_zero, abs_one, zero_sub, Real.norm_eq_abs, abs_neg] at h0 h1
    have htri := abs_add_le (1 - c) c; rw [sub_add_cancel, abs_one] at htri; linarith

private lemma coeff_comp_neg_X_real (r : ℝ[X]) (n : ℕ) :
    (r.comp (-Polynomial.X)).coeff n = (-1 : ℝ) ^ n * r.coeff n := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]; ring
  | monomial m a =>
    rw [Polynomial.monomial_comp, show (-Polynomial.X : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) *
        Polynomial.X ^ m by rw [neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← Polynomial.C_neg,
          ← map_pow],
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs with h
    · subst h; ring
    · ring

/-- **Square-root / absolute-value identity**: best degree-`k` uniform approximation of `√t` on
`[0, 1]` equals best degree-`(2 * k)` uniform approximation of `|u|` on `[-1, 1]`. -/
theorem bestPolyErrorIcc_zero_one_sqrt_eq (k : ℕ) :
    bestPolyErrorIcc 0 1 k sqrtMap = bestPolyErrorIcc (-1) 1 (2 * k) absMap := by
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, (polySubmoduleIcc (-1) 1 (2 * k)).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [dist_eq_norm]; obtain ⟨q, hq_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hQ
    let qEven : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (q + q.comp (-Polynomial.X))
    have hqEven_deg : qEven.natDegree ≤ 2 * k :=
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_add_le _ _).trans
          (max_le hq_deg (Polynomial.natDegree_comp.trans_le (by simpa using hq_deg))))
    let p : ℝ[X] :=
      ∑ j ∈ Finset.range (k + 1), Polynomial.C (qEven.coeff (2 * j)) * Polynomial.X ^ j
    have hp_deg : p.natDegree ≤ k :=
      (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_pow]
          exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    have hqEven_odd (j : ℕ) : qEven.coeff (2 * j + 1) = 0 := by
      have hneg : qEven.comp (-Polynomial.X) = qEven := by
        simp only [qEven, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.add_comp,
          Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg,
          Polynomial.comp_X, add_comm]
      have hcoeff := congrArg (fun r : ℝ[X] ↦ r.coeff (2 * j + 1)) hneg
      rw [coeff_comp_neg_X_real, show (-1 : ℝ) ^ (2 * j + 1) = -1 by simp [pow_succ],
        neg_one_mul] at hcoeff; linarith
    have hsplit (u : ℝ) : ∀ n : ℕ, ∑ i ∈ Finset.range (2 * n + 1), qEven.coeff i * u ^ i =
        ∑ j ∈ Finset.range (n + 1), qEven.coeff (2 * j) * (u ^ 2) ^ j := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, hqEven_odd n, zero_mul, add_zero]
        conv_rhs => rw [Finset.sum_range_succ]
        rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega, ← pow_mul]
    have hp_sq (u : ℝ) : p.eval (u ^ 2) = qEven.eval u := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hqEven_deg), hsplit u k]
      simp [p, Polynomial.eval_finsetSum]
    refine (bestPolyErrorIcc_le_of_mem sqrtMap
      (mem_polySubmoduleIcc_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro t; set u : ℝ := Real.sqrt t.val
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [Real.sqrt_nonneg t.val], Real.sqrt_le_one.mpr t.property.2⟩
    have h1 := (absMap - evalOnIcc (-1) 1 q).norm_coe_le_norm ⟨u, hu_mem⟩
    have h2 := (absMap - evalOnIcc (-1) 1 q).norm_coe_le_norm
      ⟨-u, by linarith [hu_mem.2], by linarith [hu_mem.1]⟩
    simp only [sub_apply, absMap_apply, evalOnIcc_apply, Real.norm_eq_abs,
      abs_neg] at h1 h2
    rw [abs_of_nonneg (Real.sqrt_nonneg t.val)] at h1 h2
    rw [sub_apply, sqrtMap_apply, evalOnIcc_apply, Real.norm_eq_abs,
      show p.eval t.val = qEven.eval u by rw [← Real.sq_sqrt t.property.1, hp_sq u],
      show Real.sqrt t.val - qEven.eval u = ((u - q.eval u) + (u - q.eval (-u))) / 2 by
        simp [qEven, u, Polynomial.eval_comp]; ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_add_le (u - q.eval u) (u - q.eval (-u))]
  · refine (Metric.le_infDist ⟨0, (polySubmoduleIcc 0 1 k).zero_mem⟩).mpr fun P hP ↦ ?_
    rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hP
    let q : ℝ[X] := p.comp (Polynomial.X ^ 2)
    have hq_deg : q.natDegree ≤ 2 * k :=
      Polynomial.natDegree_comp.trans_le (by rw [Polynomial.natDegree_X_pow]; linarith)
    refine (bestPolyErrorIcc_le_of_mem absMap
      (mem_polySubmoduleIcc_iff.mpr ⟨q, hq_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro u
    simpa [sub_apply, sqrtMap_apply, absMap_apply, evalOnIcc_apply, q,
      Polynomial.eval_comp, Real.sqrt_sq_eq_abs] using
      (sqrtMap - evalOnIcc 0 1 p).norm_coe_le_norm
        ⟨u.val ^ 2, sq_nonneg _, by nlinarith [u.property.1, u.property.2]⟩

/-- **Affine rescaling identity**: best degree-`k` uniform approximation of `|t - 1 / 2|` on
`[0, 1]` equals `(1 / 2) * bestPolyErrorIcc (-1) 1 k absMap`. -/
theorem bestPolyErrorIcc_zero_one_abs_sub_half_eq (k : ℕ) :
    bestPolyErrorIcc 0 1 k absSubHalfMap = (1 / 2) * bestPolyErrorIcc (-1) 1 k absMap := by
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (Metric.le_infDist ⟨0, (polySubmoduleIcc (-1) 1 k).zero_mem⟩).mpr fun Q hQ ↦ ?_
    rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 1 / 2), dist_eq_norm]
    obtain ⟨q, hq_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hQ
    let p : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * q.comp (Polynomial.C 2 * Polynomial.X - 1)
    have hp_deg : p.natDegree ≤ k := Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]
      have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (max_le
          (Polynomial.natDegree_mul_le.trans (by simp)) (by simp))
      exact Polynomial.natDegree_comp.trans_le (by nlinarith))
    refine (bestPolyErrorIcc_le_of_mem absSubHalfMap
      (mem_polySubmoduleIcc_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hpt := (absMap - evalOnIcc (-1) 1 q).norm_coe_le_norm
      ⟨2 * t.val - 1, by linarith [t.property.1], by linarith [t.property.2]⟩
    simp only [sub_apply, absMap_apply, evalOnIcc_apply, Real.norm_eq_abs] at hpt
    rw [sub_apply, absSubHalfMap_apply, evalOnIcc_apply, Real.norm_eq_abs]
    have habs : |t.val - 1 / 2| = (1 / 2) * |2 * t.val - 1| := by
      rw [show t.val - 1 / 2 = (1 / 2) * (2 * t.val - 1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpe : p.eval t.val = (1 / 2) * q.eval (2 * t.val - 1) := by simp [p, Polynomial.eval_comp]
    rw [habs, hpe, show (1 / 2) * |2 * t.val - 1| - (1 / 2) * q.eval (2 * t.val - 1) =
        (1 / 2) * (|2 * t.val - 1| - q.eval (2 * t.val - 1)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact mul_le_mul_of_nonneg_left hpt (by norm_num)
  · refine (Metric.le_infDist ⟨0, (polySubmoduleIcc 0 1 k).zero_mem⟩).mpr fun P hP ↦ ?_
    rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hP
    let q : ℝ[X] := Polynomial.C 2 * p.comp (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1))
    have hq_deg : q.natDegree ≤ k := Polynomial.natDegree_mul_le.trans (by
      rw [Polynomial.natDegree_C, zero_add]
      have hlin : (Polynomial.C (1 / 2 : ℝ) * (Polynomial.X + 1)).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_add_le _ _).trans (by simp))
      exact Polynomial.natDegree_comp.trans_le (by nlinarith))
    have hbound : ‖absMap - evalOnIcc (-1) 1 q‖ ≤ 2 * ‖absSubHalfMap - evalOnIcc 0 1 p‖ := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro u
      have hpt := (absSubHalfMap - evalOnIcc 0 1 p).norm_coe_le_norm
        ⟨(u.val + 1) / 2, by linarith [u.property.1], by linarith [u.property.2]⟩
      simp only [sub_apply, absSubHalfMap_apply, evalOnIcc_apply,
        Real.norm_eq_abs] at hpt
      rw [sub_apply, absMap_apply, evalOnIcc_apply, Real.norm_eq_abs]
      have habs : |(u.val + 1) / 2 - 1 / 2| = (1 / 2) * |u.val| := by
        rw [show (u.val + 1) / 2 - 1 / 2 = (1 / 2) * u.val by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hqe : q.eval u.val = 2 * p.eval ((u.val + 1) / 2) := by
        have harg : (1 / 2 : ℝ) * (u.val + 1) = (u.val + 1) / 2 := by ring
        simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, harg]
      rw [hqe, show |u.val| - 2 * p.eval ((u.val + 1) / 2) =
          2 * (|(u.val + 1) / 2 - 1 / 2| - p.eval ((u.val + 1) / 2)) by linarith,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left hpt (by norm_num)
    linarith [bestPolyErrorIcc_le_of_mem absMap (mem_polySubmoduleIcc_iff.mpr ⟨q, hq_deg, rfl⟩)]

/-! #### Auxiliary Trigonometric and Fejér-Shift Lemmas for Bernstein's 1914 Theorem -/

private lemma fourier_two_pi_arg (j : ℤ) (u : ℝ) :
    2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) * (u : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      (((j : ℝ) * u : ℝ) : ℂ) * Complex.I := by
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [hpi]; push_cast; ring

private lemma bestPolyErrorIcc_neg_one_one_abs_upper (k : ℕ) (hk : 1 ≤ k) :
    bestPolyErrorIcc (-1) 1 k absMap ≤ (2 + Real.sqrt 2) * (2 * Real.pi) / k := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hper : Function.Periodic (fun θ : ℝ ↦ ((|Real.cos θ| : ℝ) : ℂ)) (2 * Real.pi) := fun θ ↦ by
    simp [Real.cos_add_two_pi]
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic _ hper (Complex.continuous_ofReal.comp Real.continuous_cos.abs)
  have hlip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ v
    change dist (g (a : AddCircle (2 * Real.pi))) (g (b : AddCircle (2 * Real.pi))) ≤
      1 * dist (a : AddCircle (2 * Real.pi)) (b : AddCircle (2 * Real.pi))
    rw [one_mul, AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe, dist_eq_norm,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, dist_eq_norm,
      ← AddCircle.coe_sub, AddCircle.norm_eq]
    set n : ℤ := round ((2 * Real.pi)⁻¹ * (a - b))
    have hcos_eq : Real.cos a = Real.cos (a - n * (2 * Real.pi)) := by
      simpa [mul_comm] using (Real.cos_sub_int_mul_two_pi a n).symm
    calc |(|Real.cos a| - |Real.cos b|)|
        = |(|Real.cos (a - n * (2 * Real.pi))| - |Real.cos b|)| := by rw [hcos_eq]
      _ ≤ |Real.cos (a - n * (2 * Real.pi)) - Real.cos b| := abs_abs_sub_abs_le_abs_sub _ _
      _ ≤ |(a - n * (2 * Real.pi)) - b| := by
          have hl := Real.lipschitzWith_cos.dist_le_mul (a - n * (2 * Real.pi)) b
          simpa [Real.dist_eq, sub_sub, add_comm] using hl
      _ = |a - b - n * (2 * Real.pi)| := by ring_nf
  have htrig := AddCircle.bestTrigError_le_of_lipschitzWith k hlip
  obtain ⟨Q, hQ_mem, hQ_dist⟩ := AddCircle.exists_mem_trigPolySubspace_norm_sub_eq k g
  let c : Finset.Icc (-(k : ℤ)) k → ℂ :=
    (AddCircle.trigPolyBasis (T := 2 * Real.pi) k).repr ⟨Q, hQ_mem⟩
  have hQ_eq : Q = ∑ j : Finset.Icc (-(k : ℤ)) k, c j • AddCircle.fourier (T :=
      2 * Real.pi) j.val := by
    simpa [c] using (congrArg Subtype.val
      ((AddCircle.trigPolyBasis (T := 2 * Real.pi) k).sum_repr ⟨Q, hQ_mem⟩)).symm
  let p : ℝ[X] := ∑ j : Finset.Icc (-(k : ℤ)) k,
    Polynomial.C (c j).re * Polynomial.Chebyshev.T ℝ j.val.natAbs
  have hp_deg : p.natDegree ≤ k :=
    (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦
      Polynomial.natDegree_mul_le.trans (by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.Chebyshev.natDegree_T ℝ j.val.natAbs).trans_le
          (by have := Finset.mem_Icc.mp j.property; omega)))
  have hp_cos (θ : ℝ) : p.eval (Real.cos θ) =
      ((Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 := by
    rw [hQ_eq]
    simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.Chebyshev.T_real_cos, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib, Complex.re_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp_cos (z : ℂ) : Complex.exp (z * Complex.I) + Complex.exp (-(z * Complex.I)) =
        2 * Complex.cos z := by rw [Complex.cos, neg_mul]; ring
    rw [AddCircle.fourier_coe_apply, AddCircle.fourier_coe_apply, fourier_two_pi_arg,
        fourier_two_pi_arg,
      show (((j.val : ℝ) * -θ : ℝ) : ℂ) * Complex.I = -((((j.val : ℝ) * θ : ℝ) : ℂ) * Complex.I) by
        push_cast; ring,
      ← mul_add, hexp_cos, ← Complex.ofReal_cos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hcos_abs : Real.cos (((j.val.natAbs : ℤ) : ℝ) * θ) = Real.cos ((j.val : ℝ) * θ) := by
      rcases Int.natAbs_eq j.val with h | h
      · conv_rhs => rw [h]
      · have hcast : (j.val : ℝ) = -(((j.val.natAbs : ℤ) : ℝ)) := by exact_mod_cast h
        rw [hcast, neg_mul, Real.cos_neg]
    rw [hcos_abs]; ring
  have hle : bestPolyErrorIcc (-1) 1 k absMap ≤ AddCircle.bestTrigError k g := by
    refine (bestPolyErrorIcc_le_of_mem absMap
      (mem_polySubmoduleIcc_iff.mpr ⟨p, hp_deg, rfl⟩)).trans ?_
    rw [← hQ_dist, ContinuousMap.norm_le _ (norm_nonneg _)]
    intro u; set θ : ℝ := Real.arccos u.val
    rw [sub_apply, absMap_apply, evalOnIcc_apply, Real.norm_eq_abs,
      ← Real.cos_arccos u.property.1 u.property.2, hp_cos θ]
    have hpt (t : ℝ) : |(g (t : AddCircle (2 * Real.pi)) - Q (t : AddCircle (2 * Real.pi))).re| ≤
        ‖g - Q‖ := (Complex.abs_re_le_norm _).trans ((g - Q).norm_coe_le_norm _)
    have hre1 : (g (θ : AddCircle (2 * Real.pi))).re = |Real.cos θ| := by
      dsimp only [g]; rw [AddCircle.liftPeriodic_coe]; simp
    have hre2 : (g ((-θ : ℝ) : AddCircle (2 * Real.pi))).re = |Real.cos θ| := by
      dsimp only [g]; rw [AddCircle.liftPeriodic_coe]; simp [Real.cos_neg]
    rw [show |Real.cos θ| -
          (Q (θ : AddCircle (2 * Real.pi)) + Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re / 2 =
          ((g (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))).re +
            (g ((-θ : ℝ) : AddCircle (2 * Real.pi)) -
              Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re) / 2 by
        simp only [Complex.sub_re, Complex.add_re, hre1, hre2]; ring,
      abs_div, show |(2 : ℝ)| = 2 by norm_num]
    linarith [abs_add_le
      (g (θ : AddCircle (2 * Real.pi)) - Q (θ : AddCircle (2 * Real.pi))).re
      (g ((-θ : ℝ) : AddCircle (2 * Real.pi)) - Q ((-θ : ℝ) : AddCircle (2 * Real.pi))).re,
      hpt θ, hpt (-θ)]
  refine hle.trans (htrig.trans ?_)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [NNReal.coe_one, mul_one]
  exact div_le_div_of_nonneg_left (by positivity) hk_pos (by linarith)

private lemma hasDerivAt_sin_mul_div (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t) / a) (Real.cos (a * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (Real.cos (a * x) * (a * 1)) x :=
    (Real.hasDerivAt_sin (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  convert hd.div_const a using 1; field_simp [ha]

private lemma integral_cos_int_mul_two_pi {a : ℤ} (ha : a ≠ 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((a : ℝ) * θ) = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_sin_mul_div (a : ℝ) (Int.cast_ne_zero.mpr ha) x)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    show (a : ℝ) * (2 * Real.pi) = ((2 * a : ℤ) : ℝ) * Real.pi by push_cast; ring,
    Real.sin_int_mul_pi]; simp

private lemma integral_cos_pow_mul_cos_eq_zero {r N : ℕ} (hrN : r < N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ r * Real.cos ((N : ℝ) * θ) = 0 := by
  induction r generalizing N with
  | zero => simpa using integral_cos_int_mul_two_pi (a := (N : ℤ)) (by omega)
  | succ r ih =>
    have hsplit : (fun θ : ℝ ↦ (Real.cos θ) ^ (r + 1) * Real.cos ((N : ℝ) * θ)) =
        fun θ ↦ (1 / 2 : ℝ) * ((Real.cos θ) ^ r * Real.cos (((N + 1 : ℕ) : ℝ) * θ)) +
          (1 / 2 : ℝ) * ((Real.cos θ) ^ r * Real.cos (((N - 1 : ℕ) : ℝ) * θ)) := by
      ext θ; have h1N : 1 ≤ N := by omega
      have hprod : Real.cos θ * Real.cos ((N : ℝ) * θ) =
          (Real.cos (((N + 1 : ℕ) : ℝ) * θ) + Real.cos (((N - 1 : ℕ) : ℝ) * θ)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub h1N, Nat.cast_one]
        have hadd := Real.cos_add ((N : ℝ) * θ) θ; have hsub := Real.cos_sub ((N : ℝ) * θ) θ
        rw [show (N : ℝ) * θ + θ = ((N : ℝ) + 1) * θ by ring] at hadd
        rw [show (N : ℝ) * θ - θ = ((N : ℝ) - 1) * θ by ring] at hsub; linarith
      rw [pow_succ, mul_assoc, hprod]; ring
    rw [hsplit, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      ih (by omega), ih (by omega)]; ring

private lemma integral_eval_cos_mul_cos_eq_zero {p : ℝ[X]} {N : ℕ} (hp : p.natDegree < N) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Real.cos θ) * Real.cos ((N : ℝ) * θ) = 0 := by
  rw [show (fun θ : ℝ ↦ p.eval (Real.cos θ) * Real.cos ((N : ℝ) * θ)) =
      fun θ ↦ ∑ r ∈ Finset.range (p.natDegree + 1),
        p.coeff r * ((Real.cos θ) ^ r * Real.cos ((N : ℝ) * θ)) by
      ext θ; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hlt : r < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hp
  rw [intervalIntegral.integral_const_mul, integral_cos_pow_mul_cos_eq_zero hlt, mul_zero]

private lemma integral_abs_cos_mul_cos_two_mul {n : ℕ} (hn : 1 ≤ n) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * Real.cos (2 * (n : ℝ) * θ) =
      4 * (-1 : ℝ) ^ (n - 1) / (4 * (n : ℝ) ^ 2 - 1) := by
  let f : ℝ → ℝ := fun θ ↦ |Real.cos θ| * Real.cos (2 * (n : ℝ) * θ)
  have hf_cont : Continuous f := by fun_prop
  have hf_per : Function.Periodic f Real.pi := fun θ ↦ by
    simp only [f, Real.cos_add_pi, abs_neg]
    rw [show 2 * (n : ℝ) * (θ + Real.pi) = 2 * (n : ℝ) * θ + (n : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
  have hdouble : ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ =
      2 * ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ := by
    rw [show (2 * Real.pi : ℝ) = Real.pi + Real.pi by ring,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable 0 Real.pi) (hf_cont.intervalIntegrable Real.pi _),
      show ∫ θ in Real.pi..(Real.pi + Real.pi), f θ = ∫ θ in (0 : ℝ)..Real.pi, f θ by
        simpa using hf_per.intervalIntegral_add_eq Real.pi 0,
      show ∫ θ in (0 : ℝ)..Real.pi, f θ = ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ by
        have := hf_per.intervalIntegral_add_eq (-(Real.pi / 2)) 0
        rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring, zero_add] at this; exact this.symm]
    ring
  have hcongr : ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), f θ =
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2),
        (Real.cos ((2 * (n : ℝ) + 1) * θ) + Real.cos ((2 * (n : ℝ) - 1) * θ)) / 2 := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    simp only [f, abs_of_nonneg (Real.cos_nonneg_of_mem_Icc hθ)]
    have hadd := Real.cos_add (2 * (n : ℝ) * θ) θ; have hsub := Real.cos_sub (2 * (n : ℝ) * θ) θ
    rw [show 2 * (n : ℝ) * θ + θ = (2 * (n : ℝ) + 1) * θ by ring] at hadd
    rw [show 2 * (n : ℝ) * θ - θ = (2 * (n : ℝ) - 1) * θ by ring] at hsub; linarith
  have hint_cos (a : ℝ) (ha : a ≠ 0) :
      ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cos (a * θ) =
        2 * Real.sin (a * (Real.pi / 2)) / a := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_sin_mul_div a ha x)
        (Continuous.intervalIntegrable (by fun_prop) _ _), mul_neg, Real.sin_neg]; ring
  have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsign : (-1 : ℝ) ^ n = -((-1 : ℝ) ^ (n - 1)) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    ring
  rw [hdouble, hcongr, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    hint_cos _ h1, hint_cos _ h2,
    show Real.sin ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = (-1 : ℝ) ^ n by
      rw [show (2 * (n : ℝ) + 1) * (Real.pi / 2) = (n : ℝ) * Real.pi + Real.pi / 2 by ring,
        Real.sin_add_pi_div_two, Real.cos_nat_mul_pi],
    show Real.sin ((2 * (n : ℝ) - 1) * (Real.pi / 2)) = (-1 : ℝ) ^ (n - 1) by
      rw [show (2 * (n : ℝ) - 1) * (Real.pi / 2) =
          ((n - 1 : ℕ) : ℝ) * Real.pi + Real.pi / 2 by rw [Nat.cast_sub hn, Nat.cast_one]; ring,
        Real.sin_add_pi_div_two, Real.cos_nat_mul_pi],
    hsign, show 4 * (n : ℝ) ^ 2 - 1 = (2 * (n : ℝ) + 1) * (2 * (n : ℝ) - 1) by ring]
  field_simp [h1, h2]; ring

private lemma fejer_two_pi_re_eq (m : ℕ) (u : ℝ) :
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (u : AddCircle (2 * Real.pi))).re =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 - |(j : ℝ)| / m) * Real.cos ((j : ℝ) * u) := by
  simp only [AddCircle.circleFejerKernel_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddCircle.fourier_coe_apply, fourier_two_pi_arg, Complex.exp_mul_I, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul,
    sub_self, add_zero]

private lemma fejer_shift_expand (M m : ℕ) (θ : ℝ) :
    Real.cos (2 * (M : ℝ) * θ) *
        (AddCircle.circleFejerKernel (T := 2 * Real.pi) m
          ((2 * θ + Real.pi : ℝ) : AddCircle (2 * Real.pi))).re =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ) := by
  rw [fejer_two_pi_re_eq, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Ioo (-(m : ℤ)) m,
      Real.cos (2 * (M : ℝ) * θ) *
        ((1 - |(j : ℝ)| / m) * Real.cos ((j : ℝ) * (2 * θ + Real.pi))) =
      (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) +
      (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) := fun j _ ↦ by
    have hshift : Real.cos ((j : ℝ) * (2 * θ + Real.pi)) =
        (-1 : ℝ) ^ j * Real.cos (2 * (j : ℝ) * θ) := by
      rw [show (j : ℝ) * (2 * θ + Real.pi) = 2 * (j : ℝ) * θ + (j : ℝ) * Real.pi by ring,
        Real.cos_add_int_mul_pi, mul_comm]
    have hprod : Real.cos (2 * (M : ℝ) * θ) * Real.cos (2 * (j : ℝ) * θ) =
        (Real.cos (2 * ((M : ℤ) + j : ℝ) * θ) + Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) / 2 := by
      have hadd := Real.cos_add (2 * (M : ℝ) * θ) (2 * (j : ℝ) * θ)
      have hsub := Real.cos_sub (2 * (M : ℝ) * θ) (2 * (j : ℝ) * θ)
      rw [show 2 * (M : ℝ) * θ + 2 * (j : ℝ) * θ = 2 * ((M : ℤ) + j : ℝ) * θ by push_cast; ring]
        at hadd
      rw [show 2 * (M : ℝ) * θ - 2 * (j : ℝ) * θ = 2 * ((M : ℤ) - j : ℝ) * θ by push_cast; ring]
        at hsub; linarith
    rw [hshift]; linear_combination (1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j * hprod
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hsym : ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) - j : ℝ) * θ)) =
      ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 / 2 : ℝ) * ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j *
        Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) := by
    refine Finset.sum_nbij (fun j ↦ -j) (fun j hj ↦ by simp only [Finset.mem_Ioo] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h) (fun j hj ↦ by
        rw [Finset.mem_coe, Finset.mem_Ioo] at hj
        exact ⟨-j, Finset.mem_coe.mpr (Finset.mem_Ioo.mpr (by omega)), neg_neg j⟩) fun j _ ↦ by
      simp only [Int.cast_neg, abs_neg, zpow_neg, ← inv_zpow, inv_neg, inv_one, ← sub_eq_add_neg]
  rw [hsym, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma bestPolyErrorIcc_neg_one_one_abs_lower (k : ℕ) (hk : 1 ≤ k) :
    (1 / (16 * Real.pi)) / k ≤ bestPolyErrorIcc (-1) 1 k absMap := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  refine (Metric.le_infDist ⟨0, (polySubmoduleIcc (-1) 1 k).zero_mem⟩).mpr fun Q hQ ↦ ?_
  rw [dist_eq_norm]; obtain ⟨p, hp_deg, rfl⟩ := mem_polySubmoduleIcc_iff.mp hQ
  set M : ℕ := k + 1; set m : ℕ := k / 2 + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 (k / 2)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  let F : ℝ → ℝ := fun u ↦
    (AddCircle.circleFejerKernel (T := 2 * Real.pi) m (u : AddCircle (2 * Real.pi))).re
  have hF_nn (u : ℝ) : 0 ≤ F u := AddCircle.circleFejerKernel_re_nonneg m _
  let ψ : ℝ → ℝ := fun θ ↦ Real.cos (2 * (M : ℝ) * θ) * F (2 * θ + Real.pi)
  have hfreq : ∀ j ∈ Finset.Ioo (-(m : ℤ)) m,
      ∃ n : ℕ, 1 ≤ n ∧ k < 2 * n ∧ n ≤ 2 * k ∧ ((M : ℤ) + j : ℝ) = n ∧
        (-1 : ℝ) ^ j * (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ (M - 1) := fun j hj ↦ by
    rw [Finset.mem_Ioo] at hj
    refine ⟨((M : ℤ) + j).toNat, by omega, by omega, by omega,
      by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ (M : ℤ) + j)).symm, ?_⟩
    have hparity : (j + (((M : ℤ) + j).toNat - 1 : ℕ) : ℤ) = (M - 1 : ℕ) + 2 * j := by omega
    rw [← zpow_natCast (-1 : ℝ) (((M : ℤ) + j).toNat - 1),
      ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hparity,
      zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_mul]; norm_num
  have horth : ∫ θ in (0 : ℝ)..(2 * Real.pi), p.eval (Real.cos θ) * ψ θ = 0 := by
    rw [show (fun θ : ℝ ↦ p.eval (Real.cos θ) * ψ θ) = fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j) *
          (p.eval (Real.cos θ) * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) by
        ext θ; rw [show ψ θ = _ from fejer_shift_expand M m θ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨n, _, hk2n, _, hMn, _⟩ := hfreq j hj
    rw [intervalIntegral.integral_const_mul,
      show (fun θ : ℝ ↦ p.eval (Real.cos θ) * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) =
          fun θ ↦ p.eval (Real.cos θ) * Real.cos (((2 * n : ℕ) : ℝ) * θ) by
        ext θ; rw [hMn]; push_cast; ring_nf,
      integral_eval_cos_mul_cos_eq_zero (lt_of_le_of_lt hp_deg hk2n), mul_zero]
  have hF_int : ∫ θ in (0 : ℝ)..(2 * Real.pi), F (2 * θ + Real.pi) = 2 * Real.pi := by
    rw [show (fun θ : ℝ ↦ F (2 * θ + Real.pi)) = fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
        (1 - |(j : ℝ)| / m) * ((-1 : ℝ) ^ j * Real.cos (((2 * j : ℤ) : ℝ) * θ)) by
        ext θ; rw [show F _ = _ from fejer_two_pi_re_eq m _]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (j : ℝ) * (2 * θ + Real.pi) = 2 * (j : ℝ) * θ + (j : ℝ) * Real.pi by ring,
          Real.cos_add_int_mul_pi, mul_comm]; push_cast; ring_nf,
      intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp
    · intro j _ hj0
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_int_mul_two_pi (by omega : (2 * j : ℤ) ≠ 0), mul_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩) h0
  have hupper : |∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * ψ θ| ≤
      2 * Real.pi * ‖absMap - evalOnIcc (-1) 1 p‖ := by
    have hsub : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * ψ θ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| - p.eval (Real.cos θ)) * ψ θ := by
      rw [show (fun θ : ℝ ↦ (|Real.cos θ| - p.eval (Real.cos θ)) * ψ θ) =
          fun θ ↦ |Real.cos θ| * ψ θ - p.eval (Real.cos θ) * ψ θ by ext; ring,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _), horth, sub_zero]
    rw [hsub]
    calc |∫ θ in (0 : ℝ)..(2 * Real.pi), (|Real.cos θ| - p.eval (Real.cos θ)) * ψ θ|
        ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), |(|Real.cos θ| - p.eval (Real.cos θ)) * ψ θ| :=
          intervalIntegral.abs_integral_le_integral_abs (by positivity)
      _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖absMap - evalOnIcc (-1) 1 p‖ * F (2 * θ + Real.pi) := by
          refine intervalIntegral.integral_mono_on (by positivity)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
          rw [abs_mul]
          have h1 : |(|Real.cos θ| - p.eval (Real.cos θ))| ≤ ‖absMap - evalOnIcc (-1) 1 p‖ := by
            simpa [sub_apply, absMap_apply, evalOnIcc_apply, Real.norm_eq_abs] using
              (absMap - evalOnIcc (-1) 1 p).norm_coe_le_norm
                ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
          have h2 : |ψ θ| ≤ F (2 * θ + Real.pi) := by
            rw [show ψ θ = Real.cos (2 * (M : ℝ) * θ) * F (2 * θ + Real.pi) from rfl,
              abs_mul, abs_of_nonneg (hF_nn _)]
            exact mul_le_of_le_one_left (hF_nn _) (Real.abs_cos_le_one _)
          exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      _ = 2 * Real.pi * ‖absMap - evalOnIcc (-1) 1 p‖ := by
          rw [intervalIntegral.integral_const_mul, hF_int]; ring
  have hw_nn (j : ℤ) (hj : j ∈ Finset.Ioo (-(m : ℤ)) m) : 0 ≤ 1 - |(j : ℝ)| / m := by
    rw [Finset.mem_Ioo] at hj
    exact sub_nonneg.mpr ((div_le_one hm_pos).mpr
      (abs_le.mpr ⟨by exact_mod_cast hj.1.le, by exact_mod_cast hj.2.le⟩))
  have hlower : 1 / (8 * (k : ℝ)) ≤ |∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * ψ θ| := by
    have heval : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| * ψ θ =
        (-1 : ℝ) ^ (M - 1) * ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
          (1 - |(j : ℝ)| / m) * (4 / (4 * ((M : ℤ) + j : ℝ) ^ 2 - 1)) := by
      rw [show (fun θ : ℝ ↦ |Real.cos θ| * ψ θ) = fun θ ↦ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
          ((1 - |(j : ℝ)| / m) * (-1 : ℝ) ^ j) *
            (|Real.cos θ| * Real.cos (2 * ((M : ℤ) + j : ℝ) * θ)) by
          ext θ; rw [show ψ θ = _ from fejer_shift_expand M m θ, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
        intervalIntegral.integral_finsetSum fun _ _ ↦
          Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      obtain ⟨n, hn1, _, _, hMn, hsign⟩ := hfreq j hj
      rw [intervalIntegral.integral_const_mul, hMn, integral_abs_cos_mul_cos_two_mul hn1]
      linear_combination (1 - |(j : ℝ)| / m) * (4 / (4 * (n : ℝ) ^ 2 - 1)) * hsign
    rw [heval, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Finset.sum_nonneg fun j hj ↦ by
        obtain ⟨n, hn1, _, _, hMn, _⟩ := hfreq j hj
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        rw [hMn]; exact mul_nonneg (hw_nn j hj) (div_nonneg (by norm_num) (by nlinarith)))]
    have hweights : ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 - |(j : ℝ)| / m) = m := by
      have h0 := congrArg Complex.re (AddCircle.circleFejerKernel_zero_right (T := 2 * Real.pi) m)
      rw [AddCircle.circleFejerKernel_def] at h0
      simpa only [AddCircle.fourier_eval_zero, mul_one, ← Complex.ofReal_sum, Complex.ofReal_re,
        Complex.natCast_re] using h0
    have hm_ge : (k : ℝ) / 2 ≤ m := by
      have : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show k ≤ 2 * m by omega)
      linarith
    calc 1 / (8 * (k : ℝ))
        = ((k : ℝ) / 2) * (4 / (16 * (k : ℝ) ^ 2)) := by field_simp [hk_pos.ne']; ring
      _ ≤ (m : ℝ) * (4 / (16 * (k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ = ∑ j ∈ Finset.Ioo (-(m : ℤ)) m, (1 - |(j : ℝ)| / m) * (4 / (16 * (k : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul, hweights]
      _ ≤ ∑ j ∈ Finset.Ioo (-(m : ℤ)) m,
            (1 - |(j : ℝ)| / m) * (4 / (4 * ((M : ℤ) + j : ℝ) ^ 2 - 1)) :=
          Finset.sum_le_sum fun j hj ↦ by
            obtain ⟨n, hn1, _, hn2k, hMn, _⟩ := hfreq j hj
            have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
            have h2 : (n : ℝ) ≤ 2 * k := by exact_mod_cast hn2k
            rw [hMn]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)) (hw_nn j hj)
  have hpi : 0 < 2 * Real.pi := by positivity
  calc (1 / (16 * Real.pi)) / k
      = (1 / (8 * (k : ℝ))) / (2 * Real.pi) := by field_simp [hk_pos.ne', hpi.ne']; ring
    _ ≤ ‖absMap - evalOnIcc (-1) 1 p‖ := (div_le_iff₀' hpi).mpr (hlower.trans hupper)

/-- **Bernstein's 1914 `Θ(1/k)` estimate**: there exist absolute positive constants `c₁, c₂ > 0`
such that for every degree `k ≥ 1`,
`c₁ / k ≤ bestPolyErrorIcc (-1) 1 k absMap ≤ c₂ / k`. -/
theorem bestPolyErrorIcc_neg_one_one_abs_bounds :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₁ / k ≤ bestPolyErrorIcc (-1) 1 k absMap ∧
        bestPolyErrorIcc (-1) 1 k absMap ≤ c₂ / k :=
  ⟨1 / (16 * Real.pi), by positivity, (2 + Real.sqrt 2) * (2 * Real.pi), by positivity,
    fun k hk ↦ ⟨bestPolyErrorIcc_neg_one_one_abs_lower k hk,
      bestPolyErrorIcc_neg_one_one_abs_upper k hk⟩⟩

end IntervalApproximation

end MvPolynomial
