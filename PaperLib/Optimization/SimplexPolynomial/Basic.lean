module

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic

/-!
# Symmetric Tensor Polynomials on Scaled Simplices, Quadratic Equality Penalties, and Dynamic Range

Foundational theory for polynomial optimization over scaled simplices, reservoir-bin bounded integer
encodings, linear-equality quadratic penalty Hamiltonians, and guarded coefficient dynamic range in
decibels:

1. **Scaled `R`-simplices and reservoir-bin integer encoding**: geometry of
   `scaledSimplex ι R = {x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = R}` (bridging compactness from
   `PaperLib.Optimization.SimplexMixture.isCompact_isProbDist` and `ProbabilityTheory.IsProbDist`),
   Weierstrass existence of global extrema, and exact embedding of bounded natural vectors
   `y : ι → ℕ` into `scaledSimplex (ι ⊕ Unit) R` via `photonLift` and `photonDecode`.
2. **Symmetric order-`r` tensor forms, symmetrization, and simplex degree-lifting**: permutation
   symmetry (`IsSymmTensor`), multilinear diagonal evaluation (`evalTensorForm`), canonical
   factorial symmetrization (`symmetrizeTensor`) with exact diagonal evaluation invariance
   (`evalTensorForm_symmetrizeTensor`), inhomogeneous degree-`d` polynomials (`evalPolyUpTo`), and
   exact simplex degree-lifting (`liftTensorSucc`, `liftTensorCast`, `homogenizePolyUpTo`).
3. **Linear-equality quadratic penalty Hamiltonians**: squared residual penalty (`linEqPenalty`),
   penalized linear-objective Hamiltonian (`penalizedHamiltonian`), exact QUBO objective expansion
   (`penalizedHamiltonian_eq_quboObj`), integer residual unit gap
   (`one_le_linEqPenalty_of_int_mulVec_ne`), and exact penalty ground-state equivalence above
   `(c ⬝ᵥ yStar - L) / δ` (`feasible_of_penalizedHamiltonian_le`,
   `isMinOn_penalizedHamiltonian_iff`) together with its integer-lattice specialization (`δ = 1`).
4. **Guarded coefficient dynamic range in decibels**: `coeffDynamicRatio` and `dynamicRangeDb` via
   `Real.logb 10`, unconditional positivity and nonnegativity, subset monotonicity, strict inflation
   under new minimum or maximum nonzero magnitudes, nonzero scale invariance, and rational bounds
   `2 < Real.logb 10 200 < 7 / 3` and `23 < dynamicRangeDb {1, 200} < 70 / 3`.
5. **Nontrivial binary witnesses and threshold sharpness**: explicit non-symmetric bilinear tensor
   witness on `Fin 2` and razor-sharp penalty-threshold counterexample on `{0, 1}^2` showing
   infeasible global minimizers for every `α < 2` and feasible global optimality for every `α > 2`.

## Main declarations

- `scaledSimplex`, `scaledSimplex_one_eq_isProbDist`, `convex_scaledSimplex`,
  `isCompact_scaledSimplex`, `isClosed_scaledSimplex`, `exists_isMinOn_scaledSimplex`,
  `photonLift`, `photonDecode`, `photonLift_mem_scaledSimplex_iff`.
- `IsSymmTensor`, `evalTensorForm`, `symmetrizeTensor`, `evalTensorForm_symmetrizeTensor`,
  `evalPolyUpTo`, `exists_isMinOn_evalPolyUpTo_scaledSimplex`, `liftTensorSucc`,
  `evalTensorForm_liftTensorSucc`, `liftTensorCast`, `homogenizePolyUpTo`,
  `evalTensorForm_homogenizePolyUpTo`.
- `linEqPenalty`, `penalizedHamiltonian`, `penalizedHamiltonian_eq_quboObj`,
  `one_le_linEqPenalty_of_int_mulVec_ne`, `feasible_of_penalizedHamiltonian_le`,
  `isMinOn_penalizedHamiltonian_iff`, `isMinOn_int_penalizedHamiltonian_iff`.
- `coeffDynamicRatio`, `dynamicRangeDb`, `coeffDynamicRatio_mono`, `dynamicRangeDb_mono`,
  `dynamicRangeDb_lt_of_abs_lt_min`, `dynamicRangeDb_image_mul`, `logb_ten_twoHundred_bounds`,
  `dynamicRangeDb_pair_one_twoHundred`, `upperTriTensor`, `exists_not_isSymmTensor_fin_two`,
  `exists_sharp_penalty_threshold_fin_two`.

## References

* Amiratabak Bahengam, Mohammad-Ali Miri, R. Joseph Rupert, Wesley Dyk, Hao Chen,
  *Quantum-Assisted Space Logistics Mission Planning*, arXiv:2501.05046 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix ProbabilityTheory
open scoped BigOperators

namespace Optimization.SimplexPolynomial

/-! ### Scaled `R`-simplices and geometry -/

section ScaledSimplex

variable {ι : Type*}

/-- The scaled `R`-simplex `{x : ι → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = R}` on a finite type `ι`. -/
def scaledSimplex (ι : Type*) [Fintype ι] (R : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = R}

lemma scaledSimplex_def (ι : Type*) [Fintype ι] (R : ℝ) :
    scaledSimplex ι R = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = R} := rfl

@[simp, grind =] lemma mem_scaledSimplex_iff [Fintype ι] {R : ℝ} {x : ι → ℝ} :
    x ∈ scaledSimplex ι R ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = R := Iff.rfl

/-- Every coordinate of `x ∈ scaledSimplex ι R` is nonnegative. -/
theorem coord_nonneg_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) (i : ι) : 0 ≤ x i := hx.1 i

/-- The coordinates of `x ∈ scaledSimplex ι R` sum to `R`. -/
theorem sum_eq_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) : ∑ i, x i = R := hx.2

/-- Whenever `scaledSimplex ι R` contains an element, the scale parameter satisfies `0 ≤ R`. -/
theorem nonneg_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) : 0 ≤ R := by
  rw [← hx.2]; exact Finset.sum_nonneg fun i _ ↦ hx.1 i

/-- Every coordinate of `x ∈ scaledSimplex ι R` is bounded above by `R`. -/
theorem coord_le_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) (i : ι) : x i ≤ R := by
  rw [← hx.2]; exact Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)

/-- Every coordinate of `x ∈ scaledSimplex ι R` lies in `Set.Icc 0 R`. -/
theorem coord_mem_Icc_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) (i : ι) : x i ∈ Set.Icc 0 R :=
  ⟨coord_nonneg_of_mem_scaledSimplex hx i, coord_le_of_mem_scaledSimplex hx i⟩

/-- At unit scale `R = 1`, `scaledSimplex ι 1` coincides with `{p : ι → ℝ | IsProbDist p}`. -/
theorem scaledSimplex_one_eq_isProbDist [Fintype ι] :
    scaledSimplex ι 1 = {p : ι → ℝ | IsProbDist p} := by ext p; simp

/-- At zero scale `R = 0`, `scaledSimplex ι 0` collapses to `{0}`. -/
theorem scaledSimplex_zero_eq_singleton [Fintype ι] : scaledSimplex ι 0 = {0} := by
  ext x; simp only [mem_scaledSimplex_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hx0, hsum⟩ ↦ funext fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx0 j).mp hsum i (Finset.mem_univ i), ?_⟩
  rintro rfl; exact ⟨fun _ ↦ le_rfl, Finset.sum_const_zero⟩

/-- For any negative scale `R < 0`, `scaledSimplex ι R` is empty. -/
theorem scaledSimplex_eq_empty_of_neg [Fintype ι] {R : ℝ} (hR : R < 0) :
    scaledSimplex ι R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ not_le_of_gt hR (nonneg_of_mem_scaledSimplex hx)

/-- Over an empty index type `ι`, `scaledSimplex ι R` is empty whenever `R ≠ 0`. -/
theorem scaledSimplex_eq_empty_of_isEmpty [Fintype ι] [IsEmpty ι] {R : ℝ} (hR : R ≠ 0) :
    scaledSimplex ι R = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hx ↦ hR (by simpa using hx.2.symm)

/-- Over a nonempty finite index type `ι`, `scaledSimplex ι R` is nonempty iff `0 ≤ R`. -/
theorem nonempty_scaledSimplex_iff [Fintype ι] [Nonempty ι] {R : ℝ} :
    (scaledSimplex ι R).Nonempty ↔ 0 ≤ R := by
  refine ⟨fun ⟨_, hx⟩ ↦ nonneg_of_mem_scaledSimplex hx, fun hR ↦ ?_⟩
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨fun i ↦ if i = i₀ then R else 0, fun i ↦ by dsimp only; split_ifs <;> linarith, by simp⟩

/-- Nonnegative scalar multiplication maps `scaledSimplex ι R` into `scaledSimplex ι (c * R)`. -/
theorem smul_mem_scaledSimplex [Fintype ι] {c R : ℝ} {x : ι → ℝ}
    (hc : 0 ≤ c) (hx : x ∈ scaledSimplex ι R) : c • x ∈ scaledSimplex ι (c * R) := by
  refine ⟨fun i ↦ mul_nonneg hc (hx.1 i), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hx.2]

/-- For `0 < R`, `scaledSimplex ι R` is `(R • ·) '' {p : ι → ℝ | IsProbDist p}`. -/
theorem scaledSimplex_eq_image_smul [Fintype ι] {R : ℝ} (hR : 0 < R) :
    scaledSimplex ι R = (fun p : ι → ℝ ↦ R • p) '' {p : ι → ℝ | IsProbDist p} := by
  rw [← scaledSimplex_one_eq_isProbDist]; ext x; constructor
  · intro hx
    refine ⟨R⁻¹ • x, ?_, by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
    have hmem := smul_mem_scaledSimplex (inv_nonneg.mpr hR.le) hx
    rwa [inv_mul_cancel₀ hR.ne'] at hmem
  · rintro ⟨p, hp, rfl⟩
    have hmem := smul_mem_scaledSimplex hR.le hp
    rwa [mul_one] at hmem

/-- For every `R : ℝ`, `scaledSimplex ι R` is convex over `ℝ`. -/
theorem convex_scaledSimplex [Fintype ι] {R : ℝ} : Convex ℝ (scaledSimplex ι R) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2]
  rw [← add_mul, hab, one_mul]

/-- For every `R : ℝ`, `scaledSimplex ι R` is compact in `ι → ℝ`. -/
theorem isCompact_scaledSimplex [Fintype ι] {R : ℝ} : IsCompact (scaledSimplex ι R) := by
  rcases lt_trichotomy R 0 with hneg | rfl | hpos
  · rw [scaledSimplex_eq_empty_of_neg hneg]; exact isCompact_empty
  · rw [scaledSimplex_zero_eq_singleton]; exact isCompact_singleton
  · rw [scaledSimplex_eq_image_smul hpos]
    exact PaperLib.Optimization.SimplexMixture.isCompact_isProbDist.image (continuous_const_smul R)

/-- For every `R : ℝ`, `scaledSimplex ι R` is closed in `ι → ℝ`. -/
theorem isClosed_scaledSimplex [Fintype ι] {R : ℝ} : IsClosed (scaledSimplex ι R) :=
  isCompact_scaledSimplex.isClosed

/-- Weierstrass global minimum theorem on `scaledSimplex ι R` for `0 ≤ R` and nonempty `ι`. -/
theorem exists_isMinOn_scaledSimplex [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 ≤ R)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (scaledSimplex ι R)) :
    ∃ x ∈ scaledSimplex ι R, IsMinOn f (scaledSimplex ι R) x :=
  isCompact_scaledSimplex.exists_isMinOn (nonempty_scaledSimplex_iff.mpr hR) hf

/-- Weierstrass global maximum theorem on `scaledSimplex ι R` for `0 ≤ R` and nonempty `ι`. -/
theorem exists_isMaxOn_scaledSimplex [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 ≤ R)
    {f : (ι → ℝ) → ℝ} (hf : ContinuousOn f (scaledSimplex ι R)) :
    ∃ x ∈ scaledSimplex ι R, IsMaxOn f (scaledSimplex ι R) x :=
  isCompact_scaledSimplex.exists_isMaxOn (nonempty_scaledSimplex_iff.mpr hR) hf

end ScaledSimplex

/-! ### Reservoir-bin encoding of bounded natural vectors into `scaledSimplex` -/

section ReservoirEncoding

variable {ι : Type*}

/-- Reservoir-bin lift of `y : ι → ℕ` into `(ι ⊕ Unit) → ℝ` with total coordinate sum `R`, routing
the slack `R - ∑ i, (y i : ℝ)` into the reservoir bin `Sum.inr ()`. -/
def photonLift [Fintype ι] (R : ℝ) (y : ι → ℕ) : ι ⊕ Unit → ℝ
  | Sum.inl i => (y i : ℝ)
  | Sum.inr () => R - ∑ i : ι, (y i : ℝ)

lemma photonLift_def [Fintype ι] (R : ℝ) (y : ι → ℕ) :
    photonLift R y = fun z ↦ match z with
      | Sum.inl i => (y i : ℝ)
      | Sum.inr () => R - ∑ i : ι, (y i : ℝ) := rfl

@[simp, grind =] lemma photonLift_inl [Fintype ι] (R : ℝ) (y : ι → ℕ) (i : ι) :
    photonLift R y (Sum.inl i) = (y i : ℝ) := rfl

@[simp, grind =] lemma photonLift_inr [Fintype ι] (R : ℝ) (y : ι → ℕ) (u : Unit) :
    photonLift R y (Sum.inr u) = R - ∑ i : ι, (y i : ℝ) := by rcases u with ⟨⟩; rfl

/-- Coordinate projection decoding the primary `ι`-modes from `(ι ⊕ Unit) → ℝ`. -/
def photonDecode (p : ι ⊕ Unit → ℝ) (i : ι) : ℝ := p (Sum.inl i)

lemma photonDecode_def (p : ι ⊕ Unit → ℝ) : photonDecode p = fun i ↦ p (Sum.inl i) := rfl

@[simp, grind =] lemma photonDecode_apply (p : ι ⊕ Unit → ℝ) (i : ι) :
    photonDecode p i = p (Sum.inl i) := rfl

/-- `photonDecode` recovers the exact real-cast occupation vector of `photonLift R y`. -/
@[simp] theorem photonDecode_photonLift [Fintype ι] (R : ℝ) (y : ι → ℕ) :
    photonDecode (photonLift R y) = fun i ↦ (y i : ℝ) := by ext i; simp

/-- `photonLift R` is injective on `ι → ℕ` for every budget `R : ℝ`. -/
theorem photonLift_injective [Fintype ι] (R : ℝ) :
    Function.Injective (photonLift (ι := ι) R) := by
  intro y₁ y₂ h; ext i
  have hi := congr_fun (congr_arg photonDecode h) i
  simp only [photonDecode_photonLift] at hi
  exact Nat.cast_injective hi

/-- The coordinates of `photonLift R y` across `ι ⊕ Unit` always sum to `R`. -/
theorem sum_photonLift [Fintype ι] (R : ℝ) (y : ι → ℕ) :
    ∑ z : ι ⊕ Unit, photonLift R y z = R := by simp

/-- `photonLift R y` belongs to `scaledSimplex (ι ⊕ Unit) R` iff `∑ i, (y i : ℝ) ≤ R`. -/
theorem photonLift_mem_scaledSimplex_iff [Fintype ι] {R : ℝ} {y : ι → ℕ} :
    photonLift R y ∈ scaledSimplex (ι ⊕ Unit) R ↔ ∑ i : ι, (y i : ℝ) ≤ R := by
  rw [mem_scaledSimplex_iff, sum_photonLift]
  simp only [and_true, Sum.forall, photonLift_inl, Nat.cast_nonneg, implies_true, photonLift_inr,
    forall_const, sub_nonneg, true_and]

/-- Any `p ∈ scaledSimplex (ι ⊕ Unit) R` whose `ι`-coordinates match `y` equals `photonLift R y`. -/
theorem eq_photonLift_of_mem_scaledSimplex [Fintype ι] {R : ℝ} {p : ι ⊕ Unit → ℝ} {y : ι → ℕ}
    (hp : p ∈ scaledSimplex (ι ⊕ Unit) R) (hdec : ∀ i, photonDecode p i = (y i : ℝ)) :
    p = photonLift R y := by
  have hsum : (∑ i : ι, p (Sum.inl i)) + p (Sum.inr ()) = R := by
    simpa [Fintype.sum_sum_type] using hp.2
  have hsum_y : ∑ i : ι, p (Sum.inl i) = ∑ i : ι, (y i : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ hdec i
  ext z; rcases z with i | ⟨⟩
  · simpa using hdec i
  · simp only [photonLift_inr]; linarith

end ReservoirEncoding

/-! ### Symmetric order-`r` tensor forms, symmetrization, and simplex degree-lifting -/

section SymmetricTensorForms

variable {r s d : ℕ} {ι : Type*}

/-- An order-`r` tensor `T : (Fin r → ι) → ℝ` is symmetric if permuting multi-index positions by any
`σ : Equiv.Perm (Fin r)` leaves `T` invariant. -/
def IsSymmTensor (T : (Fin r → ι) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin r)) (idx : Fin r → ι), T (idx ∘ σ) = T idx

lemma isSymmTensor_def (T : (Fin r → ι) → ℝ) :
    IsSymmTensor T = ∀ (σ : Equiv.Perm (Fin r)) (idx : Fin r → ι), T (idx ∘ σ) = T idx := rfl

@[simp, grind =] lemma isSymmTensor_iff {T : (Fin r → ι) → ℝ} :
    IsSymmTensor T ↔ ∀ (σ : Equiv.Perm (Fin r)) (idx : Fin r → ι), T (idx ∘ σ) = T idx := Iff.rfl

/-- The zero order-`r` tensor is symmetric. -/
theorem isSymmTensor_zero : IsSymmTensor (0 : (Fin r → ι) → ℝ) := fun _ _ ↦ rfl

/-- Pointwise sum of two symmetric order-`r` tensors is symmetric. -/
theorem IsSymmTensor.add {T₁ T₂ : (Fin r → ι) → ℝ}
    (h₁ : IsSymmTensor T₁) (h₂ : IsSymmTensor T₂) : IsSymmTensor (T₁ + T₂) :=
  fun σ idx ↦ by simp [h₁ σ idx, h₂ σ idx]

/-- Scalar multiple of a symmetric order-`r` tensor is symmetric. -/
theorem IsSymmTensor.smul {T : (Fin r → ι) → ℝ} (c : ℝ) (hT : IsSymmTensor T) :
    IsSymmTensor (c • T) :=
  fun σ idx ↦ by simp [hT σ idx]

/-- Homogeneous order-`r` multilinear diagonal evaluation
`∑ idx : Fin r → ι, T idx * ∏ k : Fin r, x (idx k)`. -/
def evalTensorForm [Fintype ι] (T : (Fin r → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ idx : Fin r → ι, T idx * ∏ k : Fin r, x (idx k)

lemma evalTensorForm_def [Fintype ι] (T : (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm T x = ∑ idx : Fin r → ι, T idx * ∏ k : Fin r, x (idx k) := rfl

@[simp, grind =] lemma evalTensorForm_apply [Fintype ι] (T : (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm T x = ∑ idx : Fin r → ι, T idx * ∏ k : Fin r, x (idx k) := rfl

/-- Evaluating the zero order-`r` tensor yields `0`. -/
theorem evalTensorForm_zero_tensor [Fintype ι] (x : ι → ℝ) :
    evalTensorForm (0 : (Fin r → ι) → ℝ) x = 0 := by simp

/-- `evalTensorForm` is additive in the tensor argument `T`. -/
theorem evalTensorForm_add [Fintype ι] (T₁ T₂ : (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm (T₁ + T₂) x = evalTensorForm T₁ x + evalTensorForm T₂ x := by
  simp only [evalTensorForm_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- `evalTensorForm` commutes with constant multiplication of tensor entries. -/
theorem evalTensorForm_const_mul [Fintype ι] (c : ℝ) (T : (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm (fun idx ↦ c * T idx) x = c * evalTensorForm T x := by
  simp only [evalTensorForm_apply, mul_assoc, ← Finset.mul_sum]

/-- `evalTensorForm` commutes with finite sums of order-`r` tensors. -/
theorem evalTensorForm_sum {α : Type*} [Fintype ι] (s : Finset α)
    (F : α → (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm (∑ a ∈ s, F a) x = ∑ a ∈ s, evalTensorForm (F a) x := by
  simp only [evalTensorForm_apply, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

/-- Homogeneous degree-`r` scaling law `evalTensorForm T (c • x) = c ^ r * evalTensorForm T x`. -/
theorem evalTensorForm_smul [Fintype ι] (T : (Fin r → ι) → ℝ) (c : ℝ) (x : ι → ℝ) :
    evalTensorForm T (c • x) = c ^ r * evalTensorForm T x := by
  simp only [evalTensorForm_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun idx _ ↦ by ring

/-- Every homogeneous tensor form `evalTensorForm T` is continuous on `ι → ℝ`. -/
theorem continuous_evalTensorForm [Fintype ι] (T : (Fin r → ι) → ℝ) :
    Continuous (evalTensorForm T) :=
  continuous_finsetSum _ fun idx _ ↦
    continuous_const.mul (continuous_finsetProd _ fun k _ ↦ continuous_apply (idx k))

/-- Canonical factorial symmetrization `((r.factorial : ℝ))⁻¹ * ∑ σ : Perm (Fin r), T (idx ∘ σ)`
of an order-`r` tensor `T`. -/
noncomputable def symmetrizeTensor (T : (Fin r → ι) → ℝ) (idx : Fin r → ι) : ℝ :=
  ((r.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin r), T (idx ∘ σ)

lemma symmetrizeTensor_def (T : (Fin r → ι) → ℝ) :
    symmetrizeTensor T =
      fun idx ↦ ((r.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin r), T (idx ∘ σ) := rfl

@[simp, grind =] lemma symmetrizeTensor_apply (T : (Fin r → ι) → ℝ) (idx : Fin r → ι) :
    symmetrizeTensor T idx =
      ((r.factorial : ℝ))⁻¹ * ∑ σ : Equiv.Perm (Fin r), T (idx ∘ σ) := rfl

/-- `symmetrizeTensor T` is symmetric for every order-`r` tensor `T`. -/
theorem isSymmTensor_symmetrizeTensor (T : (Fin r → ι) → ℝ) :
    IsSymmTensor (symmetrizeTensor T) := by
  intro τ idx; simp only [symmetrizeTensor_apply]; congr 1
  have hcomp : ∀ σ : Equiv.Perm (Fin r), (idx ∘ τ) ∘ σ = idx ∘ (τ * σ) := fun _ ↦ rfl
  simp_rw [hcomp]
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun ρ ↦ T (idx ∘ ρ)

/-- `symmetrizeTensor` fixes every tensor that is already symmetric. -/
theorem IsSymmTensor.symmetrizeTensor_eq {T : (Fin r → ι) → ℝ} (hT : IsSymmTensor T) :
    symmetrizeTensor T = T := by
  ext idx; rw [symmetrizeTensor_apply]
  have hsum : (∑ σ : Equiv.Perm (Fin r), T (idx ∘ σ)) = (r.factorial : ℝ) * T idx := by
    simp [hT _ idx, Fintype.card_perm, Fintype.card_fin]
  have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- **Exact Diagonal Symmetrization Invariance**: symmetrizing an order-`r` tensor preserves its
diagonal polynomial evaluation identically on `ι → ℝ`. -/
theorem evalTensorForm_symmetrizeTensor [Fintype ι] (T : (Fin r → ι) → ℝ) (x : ι → ℝ) :
    evalTensorForm (symmetrizeTensor T) x = evalTensorForm T x := by
  have hterm : ∀ σ : Equiv.Perm (Fin r),
      (∑ idx : Fin r → ι, T (idx ∘ σ) * ∏ k : Fin r, x (idx k)) = evalTensorForm T x := by
    intro σ
    have hsum_eq : (∑ idx : Fin r → ι, T (idx ∘ σ) * ∏ k : Fin r, x (idx k)) =
        ∑ idx : Fin r → ι, T (idx ∘ σ) * ∏ k : Fin r, x ((idx ∘ σ) k) :=
      Finset.sum_congr rfl fun idx _ ↦ by rw [← Equiv.prod_comp σ fun k ↦ x (idx k)]; rfl
    rw [hsum_eq]
    let e : (Fin r → ι) ≃ (Fin r → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
    have he : ∀ idx : Fin r → ι,
        T (idx ∘ σ) * (∏ k : Fin r, x ((idx ∘ σ) k)) =
          (fun idx' ↦ T idx' * ∏ k : Fin r, x (idx' k)) (e idx) := fun _ ↦ rfl
    simp_rw [he]
    exact Equiv.sum_comp e fun idx' ↦ T idx' * ∏ k : Fin r, x (idx' k)
  calc
    evalTensorForm (symmetrizeTensor T) x
        = ((r.factorial : ℝ))⁻¹ *
            ∑ σ : Equiv.Perm (Fin r), ∑ idx : Fin r → ι, T (idx ∘ σ) * ∏ k : Fin r, x (idx k) := by
      rw [evalTensorForm_def]
      simp_rw [symmetrizeTensor_apply, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ((r.factorial : ℝ))⁻¹ * ((r.factorial : ℝ) * evalTensorForm T x) := by
      simp [hterm, Fintype.card_perm, Fintype.card_fin]
    _ = evalTensorForm T x := by
      have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Inhomogeneous degree-`d` polynomial (with zero constant offset) given by summing homogeneous
tensor forms of degrees `1, …, d`. -/
def evalPolyUpTo [Fintype ι] (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ m : Fin d, evalTensorForm (coeff m) x

lemma evalPolyUpTo_def [Fintype ι] (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) (x : ι → ℝ) :
    evalPolyUpTo coeff x = ∑ m : Fin d, evalTensorForm (coeff m) x := rfl

@[simp, grind =] lemma evalPolyUpTo_apply [Fintype ι]
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) (x : ι → ℝ) :
    evalPolyUpTo coeff x =
      ∑ m : Fin d, ∑ idx : Fin (m.val + 1) →
          ι, coeff m idx * ∏ k : Fin (m.val + 1), x (idx k) := rfl

/-- Componentwise tensor symmetrization preserves `evalPolyUpTo` identically. -/
theorem evalPolyUpTo_symmetrizeTensor [Fintype ι]
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) (x : ι → ℝ) :
    evalPolyUpTo (fun m ↦ symmetrizeTensor (coeff m)) x = evalPolyUpTo coeff x := by
  simp only [evalPolyUpTo_def]
  exact Finset.sum_congr rfl fun m _ ↦ evalTensorForm_symmetrizeTensor (coeff m) x

/-- Every polynomial `evalPolyUpTo coeff` is continuous on `ι → ℝ`. -/
theorem continuous_evalPolyUpTo [Fintype ι] (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) :
    Continuous (evalPolyUpTo coeff) := by
  rw [funext (evalPolyUpTo_def coeff)]
  exact continuous_finsetSum _ fun m _ ↦ continuous_evalTensorForm (coeff m)

/-- Every degree-`d` polynomial `evalPolyUpTo coeff` attains a global minimum on
`scaledSimplex ι R` whenever `ι` is nonempty and `0 ≤ R`. -/
theorem exists_isMinOn_evalPolyUpTo_scaledSimplex [Fintype ι] [Nonempty ι] {R : ℝ} (hR : 0 ≤ R)
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) :
    ∃ x ∈ scaledSimplex ι R, IsMinOn (evalPolyUpTo coeff) (scaledSimplex ι R) x :=
  exists_isMinOn_scaledSimplex hR (continuous_evalPolyUpTo coeff).continuousOn

/-- One-step simplex degree lift of an order-`r` tensor `T` to order `r + 1` via multiplication by
`R⁻¹ * ∑ i, x i = 1` along the final tensor axis. -/
noncomputable def liftTensorSucc (R : ℝ) (T : (Fin r → ι) → ℝ) (idx : Fin (r + 1) → ι) : ℝ :=
  R⁻¹ * T (idx ∘ Fin.castSucc)

lemma liftTensorSucc_def (R : ℝ) (T : (Fin r → ι) → ℝ) :
    liftTensorSucc R T = fun idx ↦ R⁻¹ * T (idx ∘ Fin.castSucc) := rfl

@[simp, grind =] lemma liftTensorSucc_apply (R : ℝ) (T : (Fin r → ι) → ℝ)
    (idx : Fin (r + 1) → ι) :
    liftTensorSucc R T idx = R⁻¹ * T (idx ∘ Fin.castSucc) := rfl

/-- On the affine hyperplane `∑ i, x i = R` with `R ≠ 0`, `liftTensorSucc R T` evaluates to the
exact same polynomial value as `T`. -/
theorem evalTensorForm_liftTensorSucc_of_sum_eq [Fintype ι] {R : ℝ} (hR : R ≠ 0)
    (T : (Fin r → ι) → ℝ) {x : ι → ℝ} (hsum : ∑ i, x i = R) :
    evalTensorForm (liftTensorSucc R T) x = evalTensorForm T x := by
  rw [evalTensorForm_def, evalTensorForm_def]
  let e : (ι × (Fin r → ι)) ≃ (Fin (r + 1) → ι) := Fin.snocEquiv fun _ : Fin (r + 1) ↦ ι
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun idx₀ _ ↦ ?_
  have hinner : ∀ i : ι,
      liftTensorSucc R T (e (i, idx₀)) * (∏ k : Fin (r + 1), x (e (i, idx₀) k)) =
        (R⁻¹ * (T idx₀ * ∏ k : Fin r, x (idx₀ k))) * x i := by
    intro i
    have hcast : e (i, idx₀) ∘ Fin.castSucc = idx₀ := by ext k; simp [e]
    rw [liftTensorSucc_apply, hcast, Fin.prod_univ_castSucc]
    simp only [e, Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]; ring
  simp_rw [hinner, ← Finset.mul_sum, hsum]
  rw [mul_comm (R⁻¹), mul_assoc, inv_mul_cancel₀ hR, mul_one]

/-- On `scaledSimplex ι R` with `R ≠ 0`, `liftTensorSucc R T` evaluates identically to `T`. -/
theorem evalTensorForm_liftTensorSucc [Fintype ι] {R : ℝ} (hR : R ≠ 0)
    (T : (Fin r → ι) → ℝ) {x : ι → ℝ} (hx : x ∈ scaledSimplex ι R) :
    evalTensorForm (liftTensorSucc R T) x = evalTensorForm T x :=
  evalTensorForm_liftTensorSucc_of_sum_eq hR T hx.2

/-- Multi-step simplex lift of an order-`r` tensor `T` to order `s` (`r ≤ s`) at scale `R`. -/
noncomputable def liftTensorCast (hrs : r ≤ s) (R : ℝ) (T : (Fin r → ι) → ℝ)
    (idx : Fin s → ι) : ℝ :=
  (R ^ (s - r))⁻¹ * T (idx ∘ Fin.castLE hrs)

lemma liftTensorCast_def (hrs : r ≤ s) (R : ℝ) (T : (Fin r → ι) → ℝ) :
    liftTensorCast hrs R T = fun idx ↦ (R ^ (s - r))⁻¹ * T (idx ∘ Fin.castLE hrs) := rfl

@[simp, grind =] lemma liftTensorCast_apply (hrs : r ≤ s) (R : ℝ) (T : (Fin r → ι) → ℝ)
    (idx : Fin s → ι) :
    liftTensorCast hrs R T idx = (R ^ (s - r))⁻¹ * T (idx ∘ Fin.castLE hrs) := rfl

/-- On `scaledSimplex ι R` with `R ≠ 0`, `liftTensorCast hrs R T` evaluates identically to `T`. -/
theorem evalTensorForm_liftTensorCast [Fintype ι] (hrs : r ≤ s) {R : ℝ} (hR : R ≠ 0)
    (T : (Fin r → ι) → ℝ) {x : ι → ℝ} (hx : x ∈ scaledSimplex ι R) :
    evalTensorForm (liftTensorCast hrs R T) x = evalTensorForm T x := by
  induction s, hrs using Nat.le_induction with
  | base =>
    have hid : liftTensorCast (le_refl r) R T = T := by ext idx; simp
    rw [hid]
  | succ k hrek ih =>
    have hstep : liftTensorCast (Nat.le_succ_of_le hrek) R T =
        liftTensorSucc R (liftTensorCast hrek R T) := by
      ext idx
      have hsub : k + 1 - r = (k - r) + 1 := Nat.succ_sub hrek
      have hcast : idx ∘ Fin.castLE (Nat.le_succ_of_le hrek) =
          (idx ∘ Fin.castSucc) ∘ Fin.castLE hrek := rfl
      rw [liftTensorCast_apply, liftTensorSucc_apply, liftTensorCast_apply, hsub, hcast, pow_succ,
        mul_inv]; ring
    rw [hstep, evalTensorForm_liftTensorSucc hR _ hx, ih]

/-- Canonical homogenization of an inhomogeneous degree-`d` polynomial `coeff` into a single
symmetric order-`d` tensor on `scaledSimplex ι R`. -/
noncomputable def homogenizePolyUpTo (R : ℝ)
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) : (Fin d → ι) → ℝ :=
  symmetrizeTensor (∑ m : Fin d, liftTensorCast (Nat.succ_le_of_lt m.isLt) R (coeff m))

lemma homogenizePolyUpTo_def (R : ℝ) (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) :
    homogenizePolyUpTo R coeff =
      symmetrizeTensor (∑ m : Fin d, liftTensorCast (Nat.succ_le_of_lt m.isLt) R (coeff m)) := rfl

/-- `homogenizePolyUpTo R coeff` is always a symmetric order-`d` tensor. -/
theorem isSymmTensor_homogenizePolyUpTo (R : ℝ)
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) :
    IsSymmTensor (homogenizePolyUpTo R coeff) :=
  isSymmTensor_symmetrizeTensor _

/-- On `scaledSimplex ι R` with `R ≠ 0`, `homogenizePolyUpTo R coeff` evaluates identically to
`evalPolyUpTo coeff`. -/
theorem evalTensorForm_homogenizePolyUpTo [Fintype ι] {R : ℝ} (hR : R ≠ 0)
    (coeff : ∀ m : Fin d, (Fin (m.val + 1) → ι) → ℝ) {x : ι → ℝ}
    (hx : x ∈ scaledSimplex ι R) :
    evalTensorForm (homogenizePolyUpTo R coeff) x = evalPolyUpTo coeff x := by
  rw [homogenizePolyUpTo_def, evalTensorForm_symmetrizeTensor, evalTensorForm_sum, evalPolyUpTo_def]
  exact Finset.sum_congr rfl fun m _ ↦
    evalTensorForm_liftTensorCast (Nat.succ_le_of_lt m.isLt) hR (coeff m) hx

end SymmetricTensorForms

/-! ### Linear-equality quadratic penalty Hamiltonians and exact ground-state equivalence -/

section LinearEqualityPenalty

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Squared Euclidean residual `∑ i, ((A *ᵥ y) i - b i)^2` for the linear system `A *ᵥ y = b`. -/
def linEqPenalty (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) : ℝ :=
  ∑ i : m, ((A *ᵥ y) i - b i) ^ 2

lemma linEqPenalty_def (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    linEqPenalty A b y = ∑ i : m, ((A *ᵥ y) i - b i) ^ 2 := rfl

@[simp, grind =] lemma linEqPenalty_apply (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    linEqPenalty A b y = ∑ i : m, ((A *ᵥ y) i - b i) ^ 2 := rfl

/-- Penalized linear-objective Hamiltonian `c ⬝ᵥ y + α * linEqPenalty A b y`. -/
def penalizedHamiltonian (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ) (y : n → ℝ) : ℝ :=
  c ⬝ᵥ y + α * linEqPenalty A b y

lemma penalizedHamiltonian_def (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ) (α : ℝ)
    (y : n → ℝ) :
    penalizedHamiltonian c A b α y = c ⬝ᵥ y + α * linEqPenalty A b y := rfl

@[simp, grind =] lemma penalizedHamiltonian_apply (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (y : n → ℝ) :
    penalizedHamiltonian c A b α y = c ⬝ᵥ y + α * ∑ i : m, ((A *ᵥ y) i - b i) ^ 2 := rfl

/-- `linEqPenalty A b y` is always nonnegative. -/
theorem linEqPenalty_nonneg (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    0 ≤ linEqPenalty A b y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `linEqPenalty A b y` vanishes iff `A *ᵥ y = b`. -/
theorem linEqPenalty_eq_zero_iff (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    linEqPenalty A b y = 0 ↔ A *ᵥ y = b := by
  rw [linEqPenalty_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, sub_eq_zero, funext_iff]

/-- `linEqPenalty A b y` is strictly positive iff `A *ᵥ y ≠ b`. -/
theorem linEqPenalty_pos_iff (A : Matrix m n ℝ) (b : m → ℝ) (y : n → ℝ) :
    0 < linEqPenalty A b y ↔ A *ᵥ y ≠ b := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, linEqPenalty_eq_zero_iff]
  exact and_iff_right (linEqPenalty_nonneg A b y)

/-- At any feasible vector `A *ᵥ y = b`, `penalizedHamiltonian c A b α y` equals `c ⬝ᵥ y`. -/
theorem penalizedHamiltonian_of_mulVec_eq (c : n → ℝ) {A : Matrix m n ℝ} {b : m → ℝ}
    (α : ℝ) {y : n → ℝ} (hy : A *ᵥ y = b) :
    penalizedHamiltonian c A b α y = c ⬝ᵥ y := by
  rw [penalizedHamiltonian_def, (linEqPenalty_eq_zero_iff A b y).mpr hy, mul_zero, add_zero]

/-- For `0 ≤ α`, `c ⬝ᵥ y ≤ penalizedHamiltonian c A b α y` holds everywhere. -/
theorem le_penalizedHamiltonian_of_nonneg (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    {α : ℝ} (hα : 0 ≤ α) (y : n → ℝ) :
    c ⬝ᵥ y ≤ penalizedHamiltonian c A b α y := by
  rw [penalizedHamiltonian_def]
  exact le_add_of_nonneg_right (mul_nonneg hα (linEqPenalty_nonneg A b y))

omit [Fintype n] in
/-- The scaled normal matrix `α • (Aᵀ * A)` is always symmetric. -/
theorem isSymm_smul_transpose_mul_self (α : ℝ) (A : Matrix m n ℝ) :
    (α • (Aᵀ * A)).IsSymm := by
  ext i j; simp [Matrix.mul_apply, mul_comm]

private lemma dotProduct_transpose_mulVec (A : Matrix m n ℝ) (u : m → ℝ) (y : n → ℝ) :
    y ⬝ᵥ (Aᵀ *ᵥ u) = (A *ᵥ y) ⬝ᵥ u := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Exact QUBO Expansion of Linear-Equality Penalized Hamiltonians**: `penalizedHamiltonian`
expands as `Optimization.Qubo.quboObj (α • (Aᵀ * A)) (c - (2 * α) • (Aᵀ *ᵥ b)) (α * (b ⬝ᵥ b))`. -/
theorem penalizedHamiltonian_eq_quboObj (c : n → ℝ) (A : Matrix m n ℝ) (b : m → ℝ)
    (α : ℝ) (y : n → ℝ) :
    penalizedHamiltonian c A b α y =
      Optimization.Qubo.quboObj (α • (Aᵀ * A)) (c - (2 * α) • (Aᵀ *ᵥ b)) (α * (b ⬝ᵥ b)) y := by
  have hquad : y ⬝ᵥ ((α • (Aᵀ * A)) *ᵥ y) = α * ((A *ᵥ y) ⬝ᵥ (A *ᵥ y)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec]
  have hlin : (c - (2 * α) • (Aᵀ *ᵥ b)) ⬝ᵥ y = c ⬝ᵥ y - 2 * α * ((A *ᵥ y) ⬝ᵥ b) := by
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (Aᵀ *ᵥ b) y,
      dotProduct_transpose_mulVec]
  rw [Optimization.Qubo.quboObj_def, penalizedHamiltonian_def, linEqPenalty_def, hquad, hlin]
  simp only [dotProduct, Finset.mul_sum]
  have hsum : (∑ i : m, α * ((A *ᵥ y) i - b i) ^ 2) =
      (∑ i : m, α * ((A *ᵥ y) i * (A *ᵥ y) i)) -
        (∑ i : m, 2 * α * ((A *ᵥ y) i * b i)) + ∑ i : m, α * (b i * b i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Integer Residual Gap**: for integer `A : Matrix m n ℤ`, `b : m → ℤ`, and `y : n → ℤ`, if
`A *ᵥ y ≠ b`, then the real squared residual penalty is at least `1`. -/
theorem one_le_linEqPenalty_of_int_mulVec_ne (A : Matrix m n ℤ) (b : m → ℤ) (y : n → ℤ)
    (hne : A *ᵥ y ≠ b) :
    1 ≤ linEqPenalty (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) (fun j ↦ (y j : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hsq_int : (1 : ℤ) ≤ ((A *ᵥ y) i₀ - b i₀) ^ 2 := by
    have habs : (1 : ℤ) ≤ |(A *ᵥ y) i₀ - b i₀| := Int.one_le_abs (sub_ne_zero.mpr hi₀)
    nlinarith [sq_abs ((A *ᵥ y) i₀ - b i₀)]
  let r : m → ℝ := fun i ↦ (((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (y j : ℝ)) i - (b i : ℝ)) ^ 2
  have hr₀ : (1 : ℝ) ≤ r i₀ := by
    have hcast : ((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (y j : ℝ)) i₀ = ((A *ᵥ y) i₀ : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    dsimp only [r]; rw [hcast]; exact_mod_cast hsq_int
  rw [linEqPenalty_def]
  exact hr₀.trans (Finset.single_le_sum (f := r) (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀))

/-- **Exact Penalty Feasibility Theorem**: on any domain `Ω` with residual violation gap `δ > 0`,
objective lower bound `L`, reference point `yStar ∈ Ω`, and penalty weight
`α > (c ⬝ᵥ yStar - L) / δ`, every `y₀ ∈ Ω` with `penalizedHamiltonian c A b α y₀ ≤ c ⬝ᵥ yStar`
satisfies `A *ᵥ y₀ = b`. -/
theorem feasible_of_penalizedHamiltonian_le {Ω : Set (n → ℝ)} {c : n → ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {yStar y₀ : n → ℝ} {L δ α : ℝ}
    (hδ : 0 < δ) (hgap : ∀ y ∈ Ω, A *ᵥ y ≠ b → δ ≤ linEqPenalty A b y)
    (hL : ∀ y ∈ Ω, L ≤ c ⬝ᵥ y) (hyStar_mem : yStar ∈ Ω)
    (hα : (c ⬝ᵥ yStar - L) / δ < α) (hy₀ : y₀ ∈ Ω)
    (hle : penalizedHamiltonian c A b α y₀ ≤ c ⬝ᵥ yStar) :
    A *ᵥ y₀ = b := by
  by_contra hne
  have hα_pos : 0 < α := lt_of_le_of_lt (div_nonneg (sub_nonneg.mpr (hL yStar hyStar_mem)) hδ.le) hα
  have hmul : c ⬝ᵥ yStar - L < α * δ := (div_lt_iff₀ hδ).mp hα
  have hpen : α * δ ≤ α * linEqPenalty A b y₀ :=
    mul_le_mul_of_nonneg_left (hgap y₀ hy₀ hne) hα_pos.le
  have hLy₀ := hL y₀ hy₀
  rw [penalizedHamiltonian_def] at hle
  linarith

/-- **Exact Penalty Ground-State Equivalence**: under violation gap `δ > 0`, lower bound `L` on `Ω`,
feasible witness `yStar ∈ Ω` (`A *ᵥ yStar = b`), and `α > (c ⬝ᵥ yStar - L) / δ`, global minimizers
of `penalizedHamiltonian c A b α` over `Ω` coincide with constrained global minimizers of `c ⬝ᵥ ·`
over `{y ∈ Ω | A *ᵥ y = b}`. -/
theorem isMinOn_penalizedHamiltonian_iff {Ω : Set (n → ℝ)} {c : n → ℝ} {A : Matrix m n ℝ}
    {b : m → ℝ} {yStar : n → ℝ} {L δ α : ℝ}
    (hδ : 0 < δ) (hgap : ∀ y ∈ Ω, A *ᵥ y ≠ b → δ ≤ linEqPenalty A b y)
    (hL : ∀ y ∈ Ω, L ≤ c ⬝ᵥ y) (hyStar_mem : yStar ∈ Ω) (hyStar_eq : A *ᵥ yStar = b)
    (hα : (c ⬝ᵥ yStar - L) / δ < α) (y₀ : n → ℝ) :
    (y₀ ∈ Ω ∧ IsMinOn (penalizedHamiltonian c A b α) Ω y₀) ↔
      (y₀ ∈ Ω ∧ A *ᵥ y₀ = b ∧ ∀ y ∈ Ω, A *ᵥ y = b → c ⬝ᵥ y₀ ≤ c ⬝ᵥ y) := by
  constructor
  · rintro ⟨hy₀, hmin⟩
    rw [isMinOn_iff] at hmin
    have hle_star : penalizedHamiltonian c A b α y₀ ≤ c ⬝ᵥ yStar := by
      have h := hmin yStar hyStar_mem
      rwa [penalizedHamiltonian_of_mulVec_eq c α hyStar_eq] at h
    have hy₀_eq : A *ᵥ y₀ = b :=
      feasible_of_penalizedHamiltonian_le hδ hgap hL hyStar_mem hα hy₀ hle_star
    refine ⟨hy₀, hy₀_eq, fun y hy hy_eq ↦ ?_⟩
    have h := hmin y hy
    rwa [penalizedHamiltonian_of_mulVec_eq c α hy₀_eq,
      penalizedHamiltonian_of_mulVec_eq c α hy_eq] at h
  · rintro ⟨hy₀, hy₀_eq, hopt⟩
    refine ⟨hy₀, isMinOn_iff.mpr fun y hy ↦ ?_⟩
    rw [penalizedHamiltonian_of_mulVec_eq c α hy₀_eq]
    by_cases hy_eq : A *ᵥ y = b
    · rw [penalizedHamiltonian_of_mulVec_eq c α hy_eq]; exact hopt y hy hy_eq
    · have hstar_lt : c ⬝ᵥ yStar < penalizedHamiltonian c A b α y := by
        by_contra hnot; push Not at hnot
        exact hy_eq (feasible_of_penalizedHamiltonian_le hδ hgap hL hyStar_mem hα hy hnot)
      exact (hopt yStar hyStar_mem hyStar_eq).trans hstar_lt.le

private lemma int_domain_gap {Ω : Set (n → ℝ)} {A : Matrix m n ℤ} {b : m → ℤ}
    (hΩ_int : ∀ y ∈ Ω, ∃ z : n → ℤ, y = fun j ↦ (z j : ℝ)) :
    ∀ y ∈ Ω, (A.map (Int.cast : ℤ → ℝ)) *ᵥ y ≠ (fun i ↦ (b i : ℝ)) →
      1 ≤ linEqPenalty (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) y := by
  intro y hy hne
  obtain ⟨z, rfl⟩ := hΩ_int y hy
  refine one_le_linEqPenalty_of_int_mulVec_ne A b z fun heq ↦ hne ?_
  ext i; simpa [Matrix.mulVec, dotProduct] using congr_arg (Int.cast : ℤ → ℝ) (congr_fun heq i)

/-- Integer-lattice specialization (`δ = 1`) of `feasible_of_penalizedHamiltonian_le`. -/
theorem feasible_of_int_penalizedHamiltonian_le {Ω : Set (n → ℝ)} {c : n → ℝ}
    {A : Matrix m n ℤ} {b : m → ℤ} {yStar y₀ : n → ℝ} {L α : ℝ}
    (hΩ_int : ∀ y ∈ Ω, ∃ z : n → ℤ, y = fun j ↦ (z j : ℝ))
    (hL : ∀ y ∈ Ω, L ≤ c ⬝ᵥ y) (hyStar_mem : yStar ∈ Ω)
    (hα : c ⬝ᵥ yStar - L < α) (hy₀ : y₀ ∈ Ω)
    (hle : penalizedHamiltonian c (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) α y₀ ≤
      c ⬝ᵥ yStar) :
    (A.map (Int.cast : ℤ → ℝ)) *ᵥ y₀ = fun i ↦ (b i : ℝ) :=
  feasible_of_penalizedHamiltonian_le zero_lt_one (int_domain_gap hΩ_int) hL hyStar_mem
    (by simpa using hα) hy₀ hle

/-- Integer-lattice specialization (`δ = 1`) of `isMinOn_penalizedHamiltonian_iff`. -/
theorem isMinOn_int_penalizedHamiltonian_iff {Ω : Set (n → ℝ)} {c : n → ℝ}
    {A : Matrix m n ℤ} {b : m → ℤ} {yStar : n → ℝ} {L α : ℝ}
    (hΩ_int : ∀ y ∈ Ω, ∃ z : n → ℤ, y = fun j ↦ (z j : ℝ))
    (hL : ∀ y ∈ Ω, L ≤ c ⬝ᵥ y) (hyStar_mem : yStar ∈ Ω)
    (hyStar_eq : (A.map (Int.cast : ℤ → ℝ)) *ᵥ yStar = fun i ↦ (b i : ℝ))
    (hα : c ⬝ᵥ yStar - L < α) (y₀ : n → ℝ) :
    (y₀ ∈ Ω ∧
        IsMinOn (penalizedHamiltonian c (A.map (Int.cast : ℤ → ℝ)) (fun i ↦ (b i : ℝ)) α) Ω y₀) ↔
      (y₀ ∈ Ω ∧ (A.map (Int.cast : ℤ → ℝ)) *ᵥ y₀ = (fun i ↦ (b i : ℝ)) ∧
        ∀ y ∈ Ω, (A.map (Int.cast : ℤ → ℝ)) *ᵥ y = (fun i ↦ (b i : ℝ)) → c ⬝ᵥ y₀ ≤ c ⬝ᵥ y) :=
  isMinOn_penalizedHamiltonian_iff zero_lt_one (int_domain_gap hΩ_int) hL hyStar_mem hyStar_eq
    (by simpa using hα) y₀

end LinearEqualityPenalty

/-! ### Guarded coefficient dynamic range in decibels -/

section DynamicRange

/-- Guarded ratio `max_{x ∈ S \ {0}} |x| / min_{x ∈ S \ {0}} |x|` of nonzero coefficient magnitudes
in `S : Finset ℝ`, defaulting to `1` when `S` contains no nonzero entries. -/
noncomputable def coeffDynamicRatio (S : Finset ℝ) : ℝ :=
  if h : (S.filter (· ≠ 0)).Nonempty then
    ((S.filter (· ≠ 0)).image abs).max' (h.image abs) /
      ((S.filter (· ≠ 0)).image abs).min' (h.image abs)
  else 1

lemma coeffDynamicRatio_def (S : Finset ℝ) :
    coeffDynamicRatio S =
      if h : (S.filter (· ≠ 0)).Nonempty then
        ((S.filter (· ≠ 0)).image abs).max' (h.image abs) /
          ((S.filter (· ≠ 0)).image abs).min' (h.image abs)
      else 1 := rfl

/-- When `S` has no nonzero elements, `coeffDynamicRatio S = 1`. -/
theorem coeffDynamicRatio_of_not_nonempty {S : Finset ℝ}
    (h : ¬ (S.filter (· ≠ 0)).Nonempty) : coeffDynamicRatio S = 1 := by
  simp [coeffDynamicRatio_def, h]

/-- When `S` contains a nonzero element, `coeffDynamicRatio S` equals `max |x| / min |x|` over the
nonzero entries of `S`. -/
theorem coeffDynamicRatio_eq_div {S : Finset ℝ} (h : (S.filter (· ≠ 0)).Nonempty) :
    coeffDynamicRatio S =
      ((S.filter (· ≠ 0)).image abs).max' (h.image abs) /
        ((S.filter (· ≠ 0)).image abs).min' (h.image abs) := by
  simp [coeffDynamicRatio_def, h]

/-- `coeffDynamicRatio ∅ = 1`. -/
@[simp] theorem coeffDynamicRatio_empty : coeffDynamicRatio ∅ = 1 := by
  simp [coeffDynamicRatio_def]

private noncomputable abbrev absNonzero (S : Finset ℝ) : Finset ℝ :=
  (S.filter (· ≠ 0)).image abs

private lemma pos_of_mem_absNonzero {S : Finset ℝ} {z : ℝ} (hz : z ∈ absNonzero S) : 0 < z := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  exact abs_pos.mpr (Finset.mem_filter.mp hy).2

/-- Every singleton `{a}` has `coeffDynamicRatio {a} = 1`. -/
@[simp] theorem coeffDynamicRatio_singleton (a : ℝ) : coeffDynamicRatio {a} = 1 := by
  by_cases ha : a = 0
  · subst ha; rw [coeffDynamicRatio_of_not_nonempty]; simp
  · have hfilt : ({a} : Finset ℝ).filter (· ≠ 0) = {a} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact ha
    have hne : (({a} : Finset ℝ).filter (· ≠ 0)).Nonempty := by
      rw [hfilt]; exact Finset.singleton_nonempty a
    rw [coeffDynamicRatio_eq_div hne]
    simp [hfilt, div_self (abs_ne_zero.mpr ha)]

/-- `coeffDynamicRatio S` is always at least `1`. -/
theorem one_le_coeffDynamicRatio (S : Finset ℝ) : 1 ≤ coeffDynamicRatio S := by
  by_cases h : (S.filter (· ≠ 0)).Nonempty
  · rw [coeffDynamicRatio_eq_div h]
    exact (one_le_div (pos_of_mem_absNonzero (Finset.min'_mem _ _))).mpr
      (Finset.min'_le _ _ (Finset.max'_mem _ _))
  · rw [coeffDynamicRatio_of_not_nonempty h]

/-- `coeffDynamicRatio S` is strictly positive for every `S : Finset ℝ`. -/
theorem coeffDynamicRatio_pos (S : Finset ℝ) : 0 < coeffDynamicRatio S :=
  lt_of_lt_of_le zero_lt_one (one_le_coeffDynamicRatio S)

/-- Coefficient dynamic range in decibels `10 * Real.logb 10 (coeffDynamicRatio S)`. -/
noncomputable def dynamicRangeDb (S : Finset ℝ) : ℝ :=
  10 * Real.logb 10 (coeffDynamicRatio S)

lemma dynamicRangeDb_def (S : Finset ℝ) :
    dynamicRangeDb S = 10 * Real.logb 10 (coeffDynamicRatio S) := rfl

/-- `dynamicRangeDb ∅ = 0`. -/
@[simp] theorem dynamicRangeDb_empty : dynamicRangeDb ∅ = 0 := by simp [dynamicRangeDb_def]

/-- Every singleton `{a}` has zero decibel dynamic range. -/
@[simp] theorem dynamicRangeDb_singleton (a : ℝ) : dynamicRangeDb {a} = 0 := by
  simp [dynamicRangeDb_def]

/-- `dynamicRangeDb S` is nonnegative for every `S : Finset ℝ`. -/
theorem dynamicRangeDb_nonneg (S : Finset ℝ) : 0 ≤ dynamicRangeDb S :=
  mul_nonneg (by norm_num) (Real.logb_nonneg (by norm_num) (one_le_coeffDynamicRatio S))

private lemma absNonzero_mono {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂)
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) :
    (S₂.filter (· ≠ 0)).Nonempty ∧ absNonzero S₁ ⊆ absNonzero S₂ :=
  ⟨hne₁.mono (Finset.filter_subset_filter _ hsub),
    Finset.image_subset_image (Finset.filter_subset_filter _ hsub)⟩

/-- Subset monotonicity of `coeffDynamicRatio` over subsets containing a nonzero entry. -/
theorem coeffDynamicRatio_mono {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂)
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) :
    coeffDynamicRatio S₁ ≤ coeffDynamicRatio S₂ := by
  obtain ⟨hne₂, himg⟩ := absNonzero_mono hsub hne₁
  rw [coeffDynamicRatio_eq_div hne₁, coeffDynamicRatio_eq_div hne₂]
  have hmin₂_pos := pos_of_mem_absNonzero (Finset.min'_mem (absNonzero S₂) (hne₂.image abs))
  have hmax₁_pos := pos_of_mem_absNonzero (Finset.max'_mem (absNonzero S₁) (hne₁.image abs))
  exact (div_le_div_of_nonneg_left hmax₁_pos.le hmin₂_pos
    (Finset.min'_le _ _ (himg (Finset.min'_mem _ (hne₁.image abs))))).trans
      (div_le_div_of_nonneg_right
        (Finset.le_max' _ _ (himg (Finset.max'_mem _ (hne₁.image abs)))) hmin₂_pos.le)

/-- Subset monotonicity of `dynamicRangeDb` over subsets containing a nonzero entry. -/
theorem dynamicRangeDb_mono {S₁ S₂ : Finset ℝ} (hsub : S₁ ⊆ S₂)
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) :
    dynamicRangeDb S₁ ≤ dynamicRangeDb S₂ := by
  rw [dynamicRangeDb_def, dynamicRangeDb_def]
  exact mul_le_mul_of_nonneg_left
    (Real.logb_le_logb_of_le (by norm_num) (coeffDynamicRatio_pos S₁)
      (coeffDynamicRatio_mono hsub hne₁)) (by norm_num)

/-- Inserting a nonzero entry `x` strictly smaller in magnitude than all nonzero entries of `S₁`
strictly increases `coeffDynamicRatio`. -/
theorem coeffDynamicRatio_lt_of_abs_lt_min {S₁ : Finset ℝ} {x : ℝ}
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) (hx0 : x ≠ 0)
    (hxmin : ∀ y ∈ S₁, y ≠ 0 → |x| < |y|) :
    coeffDynamicRatio S₁ < coeffDynamicRatio (insert x S₁) := by
  obtain ⟨hne₂, himg⟩ := absNonzero_mono (Finset.subset_insert x S₁) hne₁
  rw [coeffDynamicRatio_eq_div hne₁, coeffDynamicRatio_eq_div hne₂]
  have hx_mem : |x| ∈ absNonzero (insert x S₁) :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x S₁, hx0⟩, rfl⟩
  have hx_lt_min₁ : |x| < (absNonzero S₁).min' (hne₁.image abs) := by
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne₁.image abs))
    rw [← hy_eq]; exact hxmin y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have hmin₂_pos := pos_of_mem_absNonzero (Finset.min'_mem _ (hne₂.image abs))
  have hmax₁_pos := pos_of_mem_absNonzero (Finset.max'_mem _ (hne₁.image abs))
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_left hmax₁_pos hmin₂_pos
      ((Finset.min'_le _ _ hx_mem).trans_lt hx_lt_min₁))
    (div_le_div_of_nonneg_right
      (Finset.le_max' _ _ (himg (Finset.max'_mem _ (hne₁.image abs)))) hmin₂_pos.le)

/-- Inserting a nonzero entry `x` strictly smaller in magnitude than all nonzero entries of `S₁`
strictly increases `dynamicRangeDb`. -/
theorem dynamicRangeDb_lt_of_abs_lt_min {S₁ : Finset ℝ} {x : ℝ}
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) (hx0 : x ≠ 0)
    (hxmin : ∀ y ∈ S₁, y ≠ 0 → |x| < |y|) :
    dynamicRangeDb S₁ < dynamicRangeDb (insert x S₁) := by
  rw [dynamicRangeDb_def, dynamicRangeDb_def]
  linarith [Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10) (coeffDynamicRatio_pos S₁)
    (coeffDynamicRatio_pos (insert x S₁)) (coeffDynamicRatio_lt_of_abs_lt_min hne₁ hx0 hxmin)]

/-- Inserting a nonzero entry `x` strictly larger in magnitude than all nonzero entries of `S₁`
strictly increases `coeffDynamicRatio`. -/
theorem coeffDynamicRatio_lt_of_max_lt_abs {S₁ : Finset ℝ} {x : ℝ}
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) (hx0 : x ≠ 0)
    (hxmax : ∀ y ∈ S₁, y ≠ 0 → |y| < |x|) :
    coeffDynamicRatio S₁ < coeffDynamicRatio (insert x S₁) := by
  obtain ⟨hne₂, himg⟩ := absNonzero_mono (Finset.subset_insert x S₁) hne₁
  rw [coeffDynamicRatio_eq_div hne₁, coeffDynamicRatio_eq_div hne₂]
  have hx_mem : |x| ∈ absNonzero (insert x S₁) :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_insert_self x S₁, hx0⟩, rfl⟩
  have hx_le_max₂ : |x| ≤ (absNonzero (insert x S₁)).max' (hne₂.image abs) :=
    Finset.le_max' _ _ hx_mem
  have hmax₁_lt_x : (absNonzero S₁).max' (hne₁.image abs) < |x| := by
    obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne₁.image abs))
    rw [← hy_eq]; exact hxmax y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2
  have hmin₁_pos := pos_of_mem_absNonzero (Finset.min'_mem _ (hne₁.image abs))
  have hmin₂_pos := pos_of_mem_absNonzero (Finset.min'_mem _ (hne₂.image abs))
  have hmax₂_pos := lt_of_lt_of_le (abs_pos.mpr hx0) hx_le_max₂
  exact lt_of_lt_of_le
    (div_lt_div_of_pos_right (hmax₁_lt_x.trans_le hx_le_max₂) hmin₁_pos)
    (div_le_div_of_nonneg_left hmax₂_pos.le hmin₂_pos
      (Finset.min'_le _ _ (himg (Finset.min'_mem _ (hne₁.image abs)))))

/-- Inserting a nonzero entry `x` strictly larger in magnitude than all nonzero entries of `S₁`
strictly increases `dynamicRangeDb`. -/
theorem dynamicRangeDb_lt_of_max_lt_abs {S₁ : Finset ℝ} {x : ℝ}
    (hne₁ : (S₁.filter (· ≠ 0)).Nonempty) (hx0 : x ≠ 0)
    (hxmax : ∀ y ∈ S₁, y ≠ 0 → |y| < |x|) :
    dynamicRangeDb S₁ < dynamicRangeDb (insert x S₁) := by
  rw [dynamicRangeDb_def, dynamicRangeDb_def]
  linarith [Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10) (coeffDynamicRatio_pos S₁)
    (coeffDynamicRatio_pos (insert x S₁)) (coeffDynamicRatio_lt_of_max_lt_abs hne₁ hx0 hxmax)]

/-- Nonzero scalar multiplication invariance of `coeffDynamicRatio`. -/
theorem coeffDynamicRatio_image_mul {c : ℝ} (hc : c ≠ 0) (S : Finset ℝ) :
    coeffDynamicRatio (S.image (c * ·)) = coeffDynamicRatio S := by
  have hfilt_eq : (S.image (c * ·)).filter (· ≠ 0) = (S.filter (· ≠ 0)).image (c * ·) := by
    ext z; simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨y, hy, hzy⟩, hcz⟩ ↦ ⟨y, ⟨hy, right_ne_zero_of_mul (hzy ▸ hcz)⟩, hzy⟩,
      fun ⟨y, ⟨hy, hy0⟩, hzy⟩ ↦ ⟨⟨y, hy, hzy⟩, hzy ▸ mul_ne_zero hc hy0⟩⟩
  by_cases hne : (S.filter (· ≠ 0)).Nonempty
  · have hne' : ((S.image (c * ·)).filter (· ≠ 0)).Nonempty := hfilt_eq ▸ hne.image (c * ·)
    rw [coeffDynamicRatio_eq_div hne', coeffDynamicRatio_eq_div hne]
    let A := absNonzero S
    let A' := absNonzero (S.image (c * ·))
    have hA' : A' = A.image (|c| * ·) := by
      ext u; simp only [A', A, absNonzero, hfilt_eq, Finset.mem_image, exists_exists_and_eq_and,
        abs_mul]
    have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hmax : A'.max' (hne'.image abs) = |c| * A.max' (hne.image abs) := by
      refine le_antisymm (Finset.max'_le _ _ _ fun u hu ↦ ?_) (Finset.le_max' A' _ ?_)
      · rw [hA'] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        exact mul_le_mul_of_nonneg_left (Finset.le_max' A a ha) hc_pos.le
      · rw [hA']; exact Finset.mem_image.mpr ⟨A.max' (hne.image abs), Finset.max'_mem _ _, rfl⟩
    have hmin : A'.min' (hne'.image abs) = |c| * A.min' (hne.image abs) := by
      refine le_antisymm (Finset.min'_le A' _ ?_) (Finset.le_min' _ _ _ fun u hu ↦ ?_)
      · rw [hA']; exact Finset.mem_image.mpr ⟨A.min' (hne.image abs), Finset.min'_mem _ _, rfl⟩
      · rw [hA'] at hu; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
        exact mul_le_mul_of_nonneg_left (Finset.min'_le A a ha) hc_pos.le
    change A'.max' (hne'.image abs) / A'.min' (hne'.image abs) =
      A.max' (hne.image abs) / A.min' (hne.image abs)
    rw [hmax, hmin, mul_div_mul_left _ _ hc_pos.ne']
  · have hne' : ¬ ((S.image (c * ·)).filter (· ≠ 0)).Nonempty := by
      rw [hfilt_eq, Finset.image_nonempty]; exact hne
    rw [coeffDynamicRatio_of_not_nonempty hne', coeffDynamicRatio_of_not_nonempty hne]

/-- Nonzero scalar multiplication invariance of `dynamicRangeDb`. -/
theorem dynamicRangeDb_image_mul {c : ℝ} (hc : c ≠ 0) (S : Finset ℝ) :
    dynamicRangeDb (S.image (c * ·)) = dynamicRangeDb S := by
  rw [dynamicRangeDb_def, coeffDynamicRatio_image_mul hc, ← dynamicRangeDb_def]

/-- Explicit dynamic ratio `b / a` for any positive ordered pair `0 < a ≤ b`. -/
theorem coeffDynamicRatio_pair {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    coeffDynamicRatio {a, b} = b / a := by
  have hb : 0 < b := ha.trans_le hab
  have hfilt : ({a, b} : Finset ℝ).filter (· ≠ 0) = {a, b} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> [exact ha.ne'; exact hb.ne']
  have hne : (({a, b} : Finset ℝ).filter (· ≠ 0)).Nonempty := by
    rw [hfilt]; exact ⟨a, Finset.mem_insert_self a {b}⟩
  have himg : absNonzero {a, b} = {a, b} := by
    simp only [absNonzero, hfilt]; ext x; simp [abs_of_pos ha, abs_of_pos hb]
  rw [coeffDynamicRatio_eq_div hne]
  have hmax : (absNonzero {a, b}).max' (hne.image abs) = b := by
    refine le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ ?_) (Finset.le_max' _ _ ?_)
    · rw [himg] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hab
      · exact (Finset.mem_singleton.mp hx').le
    · rw [himg]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hmin : (absNonzero {a, b}).min' (hne.image abs) = a := by
    refine le_antisymm (Finset.min'_le _ _ ?_) (Finset.le_min' _ _ _ fun x hx ↦ ?_)
    · rw [himg]; exact Finset.mem_insert_self a {b}
    · rw [himg] at hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rw [Finset.mem_singleton.mp hx']; exact hab
  change (absNonzero {a, b}).max' (hne.image abs) / (absNonzero {a, b}).min' (hne.image abs) = b / a
  rw [hmax, hmin]

private lemma logb_ten_pow (x : ℝ) (k : ℕ) :
    Real.logb 10 (x ^ k) = (k : ℝ) * Real.logb 10 x := by
  rw [Real.logb, Real.logb, Real.log_pow, mul_div_assoc]

private lemma logb_ten_ten_pow (k : ℕ) : Real.logb 10 ((10 : ℝ) ^ k) = (k : ℝ) := by
  rw [logb_ten_pow 10 k, Real.logb_self_eq_one (by norm_num), mul_one]

/-- Rational benchmark bounds `2 < Real.logb 10 200 ∧ Real.logb 10 200 < 7 / 3`. -/
theorem logb_ten_twoHundred_bounds :
    2 < Real.logb 10 200 ∧ Real.logb 10 200 < 7 / 3 := by
  have hlow : (2 : ℝ) < Real.logb 10 200 := by
    have h := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)
      (by positivity : (0 : ℝ) < (10 : ℝ) ^ 2) (by norm_num : (0 : ℝ) < 200) (by norm_num)
    rw [logb_ten_ten_pow 2] at h; push_cast at h; exact h
  have hhigh : Real.logb 10 200 < 7 / 3 := by
    have h := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)
      (by positivity : (0 : ℝ) < (200 : ℝ) ^ 3) (by positivity : (0 : ℝ) < (10 : ℝ) ^ 7)
      (by norm_num)
    rw [logb_ten_pow 200 3, logb_ten_ten_pow 7] at h; push_cast at h; linarith
  exact ⟨hlow, hhigh⟩

/-- Rational decibel benchmark bounds `23 < dynamicRangeDb {1, 200} < 70 / 3` (`≈ 23.01 dB`). -/
theorem dynamicRangeDb_pair_one_twoHundred :
    23 < dynamicRangeDb {1, 200} ∧ dynamicRangeDb {1, 200} < 70 / 3 := by
  have hratio : coeffDynamicRatio {1, 200} = 200 := by
    rw [coeffDynamicRatio_pair zero_lt_one (by norm_num)]; norm_num
  rw [dynamicRangeDb_def, hratio]
  have hlow : 23 < 10 * Real.logb 10 200 := by
    have h := Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)
      (by positivity : (0 : ℝ) < (10 : ℝ) ^ 23) (by positivity : (0 : ℝ) < (200 : ℝ) ^ 10)
      (by norm_num)
    rw [logb_ten_ten_pow 23, logb_ten_pow 200 10] at h; push_cast at h; exact h
  exact ⟨hlow, by linarith [logb_ten_twoHundred_bounds.2]⟩

end DynamicRange

/-! ### Explicit binary witnesses and penalty-threshold sharpness on `Fin 2` -/

section BinaryWitnesses

/-- Non-symmetric order-`2` tensor on `Fin 2` supported on the off-diagonal entry `(0, 1)`. -/
def upperTriTensor (idx : Fin 2 → Fin 2) : ℝ :=
  if idx 0 = 0 ∧ idx 1 = 1 then 1 else 0

lemma upperTriTensor_def :
    upperTriTensor = fun idx : Fin 2 → Fin 2 ↦ if idx 0 = 0 ∧ idx 1 = 1 then 1 else 0 := rfl

@[simp, grind =] lemma upperTriTensor_apply (idx : Fin 2 → Fin 2) :
    upperTriTensor idx = if idx 0 = 0 ∧ idx 1 = 1 then 1 else 0 := rfl

/-- `upperTriTensor` is not symmetric under `Equiv.Perm (Fin 2)`. -/
theorem not_isSymmTensor_upperTriTensor : ¬ IsSymmTensor upperTriTensor := by
  intro hsymm
  have h := hsymm (Equiv.swap 0 1) id
  simp [upperTriTensor_apply] at h

/-- Symmetrizing `upperTriTensor` produces a distinct tensor. -/
theorem symmetrizeTensor_upperTriTensor_ne :
    symmetrizeTensor upperTriTensor ≠ upperTriTensor := by
  intro heq
  have hsymm := isSymmTensor_symmetrizeTensor upperTriTensor
  rw [heq] at hsymm
  exact not_isSymmTensor_upperTriTensor hsymm

/-- `upperTriTensor` evaluates on `x : Fin 2 → ℝ` to the bilinear product `x 0 * x 1`. -/
theorem evalTensorForm_upperTriTensor (x : Fin 2 → ℝ) :
    evalTensorForm upperTriTensor x = x 0 * x 1 := by
  let e : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
    ⟨fun p ↦ ![p.1, p.2], fun f ↦ (f 0, f 1), fun _ ↦ rfl, fun f ↦ by ext k; fin_cases k <;> rfl⟩
  have he : ∀ p : Fin 2 × Fin 2, e p = ![p.1, p.2] := fun _ ↦ rfl
  rw [evalTensorForm_def, ← e.sum_comp, Fintype.sum_prod_type]
  simp [he, Fin.sum_univ_two, Fin.prod_univ_two]

/-- Nontrivial witness on `Fin 2` of a non-symmetric tensor whose symmetrization is symmetric and
evaluates to the exact same quadratic polynomial everywhere. -/
theorem exists_not_isSymmTensor_fin_two :
    ∃ T : (Fin 2 → Fin 2) → ℝ, ¬ IsSymmTensor T ∧ IsSymmTensor (symmetrizeTensor T) ∧
      ∀ x : Fin 2 → ℝ, evalTensorForm (symmetrizeTensor T) x = evalTensorForm T x :=
  ⟨upperTriTensor, not_isSymmTensor_upperTriTensor, isSymmTensor_symmetrizeTensor upperTriTensor,
    evalTensorForm_symmetrizeTensor upperTriTensor⟩

/-- Constraint matrix `A = [1  1]` (`Fin 1 × Fin 2`) for the binary penalty-sharpness witness. -/
def sharpPenaltyMatrix : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1

/-- Right-hand side `b = [1]` (`Fin 1 → ℝ`) enforcing `y 0 + y 1 = 1`. -/
def sharpPenaltyRhs : Fin 1 → ℝ := fun _ ↦ 1

/-- Linear cost vector `c = (2, 3)` (`Fin 2 → ℝ`) for the binary penalty-sharpness witness. -/
def sharpPenaltyCost : Fin 2 → ℝ := ![2, 3]

/-- Unique optimal feasible binary solution `yStar = (1, 0)` for `(sharpPenaltyMatrix,
sharpPenaltyRhs, sharpPenaltyCost)`. -/
def sharpPenaltyOpt : Fin 2 → ℝ := ![1, 0]

private lemma binary_fin_two_cases {y : Fin 2 → ℝ} (hy : PaperLib.UnitCommitment.IsBinaryVec y) :
    y = ![0, 0] ∨ y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1] := by
  rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1
  · left; ext j; fin_cases j <;> simp [h0, h1]
  · right; right; left; ext j; fin_cases j <;> simp [h0, h1]
  · right; left; ext j; fin_cases j <;> simp [h0, h1]
  · right; right; right; ext j; fin_cases j <;> simp [h0, h1]

private lemma sharpPenalty_eval (α : ℝ) :
    penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α 0 = α ∧
      penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α ![0, 0] = α ∧
      penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α ![1, 0] = 2 ∧
      penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α ![0, 1] = 3 ∧
      penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α ![1, 1] =
        5 + α := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [penalizedHamiltonian, linEqPenalty, sharpPenaltyCost, sharpPenaltyMatrix,
      sharpPenaltyRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma two_le_sharpPenaltyCost_of_feasible {y : Fin 2 → ℝ}
    (hy : PaperLib.UnitCommitment.IsBinaryVec y)
    (hfeas : sharpPenaltyMatrix *ᵥ y = sharpPenaltyRhs) :
    2 ≤ sharpPenaltyCost ⬝ᵥ y := by
  have hsum : y 0 + y 1 = 1 := by
    simpa [sharpPenaltyMatrix, sharpPenaltyRhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using congr_fun hfeas 0
  rcases binary_fin_two_cases hy with rfl | rfl | rfl | rfl <;>
    norm_num [sharpPenaltyCost, dotProduct, Fin.sum_univ_two] at hsum <;>
    norm_num [sharpPenaltyCost, dotProduct, Fin.sum_univ_two]

/-- Verification of the exact penalty parameters on `{y : Fin 2 → ℝ | IsBinaryVec y}`: violation
gap `δ = 1`, objective lower bound `L = 0`, feasible optimum `sharpPenaltyOpt` with objective `2`,
and exact theoretical threshold `(2 - 0) / 1 = 2`. -/
theorem sharpPenaltyGap_and_bounds :
    PaperLib.UnitCommitment.IsBinaryVec sharpPenaltyOpt ∧
      sharpPenaltyMatrix *ᵥ sharpPenaltyOpt = sharpPenaltyRhs ∧
      sharpPenaltyCost ⬝ᵥ sharpPenaltyOpt = 2 ∧
      (∀ y, PaperLib.UnitCommitment.IsBinaryVec y → 0 ≤ sharpPenaltyCost ⬝ᵥ y) ∧
      (∀ y, PaperLib.UnitCommitment.IsBinaryVec y → sharpPenaltyMatrix *ᵥ y ≠ sharpPenaltyRhs →
        1 ≤ linEqPenalty sharpPenaltyMatrix sharpPenaltyRhs y) := by
  refine ⟨fun j ↦ by fin_cases j <;> simp [sharpPenaltyOpt], ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i
    simp [sharpPenaltyMatrix, sharpPenaltyOpt, sharpPenaltyRhs, Matrix.mulVec, dotProduct]
  · simp [sharpPenaltyCost, sharpPenaltyOpt, dotProduct]
  · intro y hy
    rcases binary_fin_two_cases hy with rfl | rfl | rfl | rfl <;>
      norm_num [sharpPenaltyCost, dotProduct, Fin.sum_univ_two]
  · intro y hy hne
    rcases binary_fin_two_cases hy with rfl | rfl | rfl | rfl
    · norm_num [linEqPenalty, sharpPenaltyMatrix, sharpPenaltyRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · exfalso; apply hne; ext i; fin_cases i
      simp [sharpPenaltyMatrix, sharpPenaltyRhs, Matrix.mulVec, dotProduct]
    · exfalso; apply hne; ext i; fin_cases i
      simp [sharpPenaltyMatrix, sharpPenaltyRhs, Matrix.mulVec, dotProduct]
    · norm_num [linEqPenalty, sharpPenaltyMatrix, sharpPenaltyRhs, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]

/-- **Sub-threshold Infeasibility (`α < 2`)**: for every penalty weight strictly below the exact
threshold `2`, the infeasible vector `0` is a global minimizer on `{0, 1}^2`. -/
theorem isMinOn_zero_sharpPenalty_of_lt_two {α : ℝ} (hα_lt : α < 2) :
    (0 : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | PaperLib.UnitCommitment.IsBinaryVec y} ∧
      sharpPenaltyMatrix *ᵥ (0 : Fin 2 → ℝ) ≠ sharpPenaltyRhs ∧
      IsMinOn (penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α)
        {y : Fin 2 → ℝ | PaperLib.UnitCommitment.IsBinaryVec y} 0 := by
  obtain ⟨h0, h00, h10, h01, h11⟩ := sharpPenalty_eval α
  refine ⟨PaperLib.UnitCommitment.isBinaryVec_zero, ?_, isMinOn_iff.mpr fun y hy ↦ ?_⟩
  · intro heq; have hc := congr_fun heq 0; simp [sharpPenaltyRhs] at hc
  · rw [h0]; rcases binary_fin_two_cases hy with rfl | rfl | rfl | rfl <;> linarith

/-- **Sub-threshold Failure of Feasible Ground States (`α < 2`)**: no feasible vector in `{0, 1}^2`
minimizes the penalized Hamiltonian when `α < 2`. -/
theorem not_isMinOn_feasible_sharpPenalty_of_lt_two {α : ℝ} {y : Fin 2 → ℝ} (hα_lt : α < 2)
    (hy : PaperLib.UnitCommitment.IsBinaryVec y)
    (hfeas : sharpPenaltyMatrix *ᵥ y = sharpPenaltyRhs) :
    ¬ IsMinOn (penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α)
        {z : Fin 2 → ℝ | PaperLib.UnitCommitment.IsBinaryVec z} y := by
  intro hmin
  have hle0 := isMinOn_iff.mp hmin 0 PaperLib.UnitCommitment.isBinaryVec_zero
  rw [penalizedHamiltonian_of_mulVec_eq sharpPenaltyCost α hfeas, (sharpPenalty_eval α).1] at hle0
  linarith [two_le_sharpPenaltyCost_of_feasible hy hfeas]

/-- **Super-threshold Exact Recovery (`2 < α`)**: for every penalty weight strictly above the exact
threshold `2`, the feasible optimum `sharpPenaltyOpt = (1, 0)` minimizes the penalized Hamiltonian
over `{0, 1}^2`. -/
theorem isMinOn_opt_sharpPenalty_of_two_lt {α : ℝ} (hα : 2 < α) :
    IsMinOn (penalizedHamiltonian sharpPenaltyCost sharpPenaltyMatrix sharpPenaltyRhs α)
      {y : Fin 2 → ℝ | PaperLib.UnitCommitment.IsBinaryVec y} sharpPenaltyOpt := by
  obtain ⟨hopt_bin, hopt_eq, hopt_val, hL, hgap⟩ := sharpPenaltyGap_and_bounds
  have hthresh : (sharpPenaltyCost ⬝ᵥ sharpPenaltyOpt - 0) / 1 < α := by linarith [hopt_val]
  refine ((isMinOn_penalizedHamiltonian_iff zero_lt_one hgap hL hopt_bin hopt_eq hthresh
    sharpPenaltyOpt).mpr ⟨hopt_bin, hopt_eq, fun y hy hfeas ↦ ?_⟩).2
  rw [hopt_val]; exact two_le_sharpPenaltyCost_of_feasible hy hfeas

/-- **Penalty-Threshold Razor-Sharpness Summary**: there exist a finite binary domain `Ω`, linear
equality `A *ᵥ y = b`, cost `c`, and feasible optimum `yStar ∈ Ω` with exact threshold
`τ = (c ⬝ᵥ yStar - L) / δ = 2` such that every `α < τ` (in particular every `0 < α < τ`) admits an
infeasible global minimizer while every `α > τ` makes `yStar` a global minimizer. -/
theorem exists_sharp_penalty_threshold_fin_two :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c yStar : Fin 2 → ℝ),
      PaperLib.UnitCommitment.IsBinaryVec yStar ∧ A *ᵥ yStar = b ∧ c ⬝ᵥ yStar = 2 ∧
      (∀ α < 2, ∃ y₀, PaperLib.UnitCommitment.IsBinaryVec y₀ ∧ A *ᵥ y₀ ≠ b ∧
        IsMinOn (penalizedHamiltonian c A b α)
          {y | PaperLib.UnitCommitment.IsBinaryVec y} y₀) ∧
      (∀ α > 2,
        IsMinOn (penalizedHamiltonian c A b α)
          {y | PaperLib.UnitCommitment.IsBinaryVec y} yStar) := by
  obtain ⟨hopt_bin, hopt_eq, hopt_val, _, _⟩ := sharpPenaltyGap_and_bounds
  refine ⟨sharpPenaltyMatrix, sharpPenaltyRhs, sharpPenaltyCost, sharpPenaltyOpt, hopt_bin,
    hopt_eq, hopt_val, fun α hα2 ↦ ?_, fun α hα2 ↦ isMinOn_opt_sharpPenalty_of_two_lt hα2⟩
  obtain ⟨h0_bin, h0_ne, h0_min⟩ := isMinOn_zero_sharpPenalty_of_lt_two hα2
  exact ⟨0, h0_bin, h0_ne, h0_min⟩

end BinaryWitnesses

end Optimization.SimplexPolynomial
