/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Explicit Hoffman Constant, Error Bounds, and Linear System Perturbation Bounds

This module defines the explicit Hoffman constant $H(A)$ (`hoffmanConstant A`) for a real matrix
$A \in \mathbb{R}^{m \times n}$ via Hoffman's family $\mathcal{J}(A)$ of surjective row-index
subsets (`IsHoffmanSurjectiveIndexSet A J`), develops the variational subset modulus
(`hoffmanSubsetModulus`), proves explicit-constant Hoffman error and perturbation bounds on
`A.halfspacePolyhedron b`, and establishes closed-form formulas and sharpness witnesses. All
declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `LinearProgramming.IsHoffmanSurjectiveIndexSet` (`_def`, `_iff`, `_empty`, `_mono`,
  `_iff_not_exists_dual`, `_of_linearIndependent`, `_singleton_iff`): Hoffman's family
  $\mathcal{J}(A)$ and its Fourier–Motzkin dual characterization.
- `LinearProgramming.hoffmanSubsetModulus` (`_def`, `_eq_sInf`, `_eq_zero_of_not`, `_nonneg`,
  `_pos`, `_singleton`, `_le_mul`, `exists_unit_nonneg_eq_hoffmanSubsetModulus`): variational
  subset modulus, sphere attainment, strict positivity, and conic homogeneity.
- `LinearProgramming.hoffmanConstant` (`_def`, `_nonneg`, `_le_iff`, `_zero`,
  `_pos_of_ne_zero`, `_eq_zero_iff`, `inv_hoffmanSubsetModulus_le_hoffmanConstant`): explicit
  Hoffman constant $H(A)$.
- `LinearProgramming.hoffman_error_bound_euclidean`, `LinearProgramming.hoffman_error_bound`,
  `LinearProgramming.hoffman_perturbation_bound`,
  `LinearProgramming.hoffman_perturbation_bound_same_rhs`,
  `LinearProgramming.hoffman_perturbation_bound_same_matrix`: explicit error/perturbation bounds.
- `LinearProgramming.hoffmanConstant_finOne`, `LinearProgramming.hoffman_error_bound_sharp_finOne`,
  `LinearProgramming.hoffmanConstant_diagonal`, `LinearProgramming.hoffmanConstant_diagonal_finTwo`,
  `LinearProgramming.exists_isHoffmanSurjectiveIndexSet_not_linearIndependent`,
  `LinearProgramming.exists_not_isHoffmanSurjectiveIndexSet_opposite_rows`: closed-form formulas
  and sharpness/separation witnesses.
-/

@[expose] public section

noncomputable section

open scoped Matrix RealInnerProductSpace

namespace LinearProgramming

/-! ### Hoffman's surjective index sets -/

section SurjectiveIndexSet

variable {m n : Type*} [Fintype n]

/-- A finite row-index subset `J : Finset m` belongs to Hoffman's surjective family `𝒥(A)` when
the restricted linear inequality system `(A *ᵥ x) j ≤ y j` (`j ∈ J`) is feasible for every
right-hand side `y : J → ℝ`. -/
def IsHoffmanSurjectiveIndexSet (A : Matrix m n ℝ) (J : Finset m) : Prop :=
  ∀ y : J → ℝ, ∃ x : n → ℝ, ∀ j : J, (A *ᵥ x) j.val ≤ y j

/-- Definitional unfolding of `LinearProgramming.IsHoffmanSurjectiveIndexSet`. -/
lemma isHoffmanSurjectiveIndexSet_def (A : Matrix m n ℝ) (J : Finset m) :
    IsHoffmanSurjectiveIndexSet A J =
      (∀ y : J → ℝ, ∃ x : n → ℝ, ∀ j : J, (A *ᵥ x) j.val ≤ y j) := rfl

/-- Equivalence form of `LinearProgramming.IsHoffmanSurjectiveIndexSet`. -/
@[simp, grind =]
lemma isHoffmanSurjectiveIndexSet_iff {A : Matrix m n ℝ} {J : Finset m} :
    IsHoffmanSurjectiveIndexSet A J ↔
      ∀ y : J → ℝ, ∃ x : n → ℝ, ∀ j : J, (A *ᵥ x) j.val ≤ y j := Iff.rfl

/-- The empty row-index subset always belongs to `𝒥(A)`. -/
theorem isHoffmanSurjectiveIndexSet_empty (A : Matrix m n ℝ) :
    IsHoffmanSurjectiveIndexSet A ∅ :=
  fun _ ↦ ⟨0, fun j ↦ False.elim (Finset.notMem_empty j.val j.property)⟩

/-- Passing to a subset preserves Hoffman surjectivity. -/
theorem isHoffmanSurjectiveIndexSet_mono {A : Matrix m n ℝ} {I J : Finset m}
    (hIJ : I ⊆ J) (hJ : IsHoffmanSurjectiveIndexSet A J) :
    IsHoffmanSurjectiveIndexSet A I := by
  classical
  intro y
  let y' : J → ℝ := fun j ↦ if h : j.val ∈ I then y ⟨j.val, h⟩ else 0
  obtain ⟨x, hx⟩ := hJ y'
  exact ⟨x, fun i ↦ by simpa [y', i.property] using hx ⟨i.val, hIJ i.property⟩⟩

/-- **Dual characterization of Hoffman's surjective index sets.** A finite row subset `J` satisfies
`IsHoffmanSurjectiveIndexSet A J` if and only if no nonzero nonnegative combination of the rows
indexed by `J` vanishes. -/
theorem isHoffmanSurjectiveIndexSet_iff_not_exists_dual (A : Matrix m n ℝ) (J : Finset m) :
    IsHoffmanSurjectiveIndexSet A J ↔
      ¬ ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ v ≠ 0 ∧ (∑ j : J, v j • A j.val) = 0 := by
  let D : Matrix J n ℝ := Matrix.of fun j k ↦ A j.val k
  have hD_tr (w : J → ℝ) : Dᵀ *ᵥ w = ∑ j : J, w j • A j.val := by
    ext k
    simp only [D, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  constructor
  · rintro hJ ⟨v, hv0, hvne, hvsum⟩
    have hv_pos : ∃ j₀ : J, 0 < v j₀ := by
      by_contra hno
      push Not at hno
      exact hvne (funext fun j ↦ le_antisymm (hno j) (hv0 j))
    obtain ⟨j₀, hj₀⟩ := hv_pos
    have hdot_neg : v ⬝ᵥ (fun _ : J ↦ (-1 : ℝ)) < 0 := by
      simp only [dotProduct, mul_neg, mul_one, Finset.sum_neg_distrib, neg_lt_zero]
      exact Finset.sum_pos' (fun j _ ↦ hv0 j) ⟨j₀, Finset.mem_univ j₀, hj₀⟩
    obtain ⟨x, hx⟩ := hJ (fun _ ↦ -1)
    exact (D.exists_mulVec_le_iff_not_exists_dual (fun _ : J ↦ -1)).mp ⟨x, hx⟩
      ⟨v, hv0, (hD_tr v).trans hvsum, hdot_neg⟩
  · intro hdual y
    refine (D.exists_mulVec_le_iff_not_exists_dual y).mpr ?_
    rintro ⟨w, hw0, hDw, hw_lt⟩
    have hw_ne : w ≠ 0 := by
      intro hwz
      rw [hwz, zero_dotProduct] at hw_lt
      exact lt_irrefl 0 hw_lt
    exact hdual ⟨w, hw0, hw_ne, (hD_tr w).symm.trans hDw⟩

/-- Any finite subset of linearly independent rows of `A` lies in `𝒥(A)`. -/
theorem isHoffmanSurjectiveIndexSet_of_linearIndependent {A : Matrix m n ℝ} {J : Finset m}
    (hli : LinearIndependent ℝ (fun j : J ↦ A j.val)) :
    IsHoffmanSurjectiveIndexSet A J := by
  rw [isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
  rintro ⟨v, _, hvne, hvsum⟩
  exact hvne (funext fun j ↦ (Fintype.linearIndependent_iff.mp hli) v hvsum j)

/-- A singleton `{i}` belongs to `𝒥(A)` if and only if row `A i` is nonzero. -/
theorem isHoffmanSurjectiveIndexSet_singleton_iff (A : Matrix m n ℝ) (i : m) :
    IsHoffmanSurjectiveIndexSet A {i} ↔ A i ≠ 0 := by
  constructor
  · intro h hi0
    refine (isHoffmanSurjectiveIndexSet_iff_not_exists_dual A {i}).mp h
      ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
    · intro hz
      have h1 : (1 : ℝ) = 0 := congrFun hz ⟨i, Finset.mem_singleton_self i⟩
      norm_num at h1
    · simp [hi0]
  · intro hne
    refine isHoffmanSurjectiveIndexSet_of_linearIndependent ?_
    rw [linearIndependent_unique_iff]
    exact hne

end SurjectiveIndexSet

/-! ### Subset modulus on surjective index sets -/

section SubsetModulus

variable {m n : Type*} [Fintype n]

private lemma bddBelow_modulusImage (A : Matrix m n ℝ) (J : Finset m) :
    BddBelow ((fun v : J → ℝ ↦ Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2)) ''
      {v : J → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j : J, (v j) ^ 2 = 1}) :=
  ⟨0, by rintro _ ⟨_, _, h⟩; rw [← h]; exact Real.sqrt_nonneg _⟩

/-- The Hoffman subset modulus on a finite row subset `J : Finset m`: the infimum of
`‖A_Jᵀ v‖₂` over nonnegative unit vectors `v : J → ℝ` (`‖v‖₂ = 1`) when `J` is nonempty and
Hoffman-surjective, and `0` otherwise. -/
noncomputable def hoffmanSubsetModulus (A : Matrix m n ℝ) (J : Finset m) : ℝ :=
  @ite ℝ (J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J) (Classical.propDecidable _)
    (sInf ((fun v : J → ℝ ↦ Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2)) ''
      {v : J → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j : J, (v j) ^ 2 = 1}))
    0

/-- Definitional unfolding of `LinearProgramming.hoffmanSubsetModulus`. -/
lemma hoffmanSubsetModulus_def (A : Matrix m n ℝ) (J : Finset m) :
    hoffmanSubsetModulus A J =
      @ite ℝ (J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J) (Classical.propDecidable _)
        (sInf ((fun v : J → ℝ ↦ Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2)) ''
          {v : J → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j : J, (v j) ^ 2 = 1}))
        0 := rfl

/-- On a nonempty Hoffman-surjective index set `J`, `hoffmanSubsetModulus A J` equals the infimum
over nonnegative `ℓ²`-unit vectors on `J`. -/
theorem hoffmanSubsetModulus_eq_sInf {A : Matrix m n ℝ} {J : Finset m}
    (hne : J.Nonempty) (hJ : IsHoffmanSurjectiveIndexSet A J) :
    hoffmanSubsetModulus A J =
      sInf ((fun v : J → ℝ ↦ Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2)) ''
        {v : J → ℝ | (∀ j, 0 ≤ v j) ∧ ∑ j : J, (v j) ^ 2 = 1}) := by
  rw [hoffmanSubsetModulus_def]
  exact (@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun h ↦ absurd ⟨hne, hJ⟩ h

/-- Outside nonempty Hoffman-surjective index sets, `hoffmanSubsetModulus A J` defaults to `0`. -/
theorem hoffmanSubsetModulus_eq_zero_of_not {A : Matrix m n ℝ} {J : Finset m}
    (h : ¬ (J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J)) :
    hoffmanSubsetModulus A J = 0 := by
  rw [hoffmanSubsetModulus_def]
  exact (@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr fun h' ↦ absurd h' h

/-- `hoffmanSubsetModulus A J` is always nonnegative. -/
theorem hoffmanSubsetModulus_nonneg (A : Matrix m n ℝ) (J : Finset m) :
    0 ≤ hoffmanSubsetModulus A J := by
  by_cases h : J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J
  · rw [hoffmanSubsetModulus_eq_sInf h.1 h.2]
    exact Real.sInf_nonneg fun _ ⟨_, _, h'⟩ ↦ h' ▸ Real.sqrt_nonneg _
  · rw [hoffmanSubsetModulus_eq_zero_of_not h]

/-- Exact singleton formula: for any row `i`, `hoffmanSubsetModulus A {i}` equals the Euclidean
norm `√(∑ k, (A i k) ^ 2)` of row `i`. -/
theorem hoffmanSubsetModulus_singleton (A : Matrix m n ℝ) (i : m) :
    hoffmanSubsetModulus A {i} = Real.sqrt (∑ k : n, (A i k) ^ 2) := by
  by_cases hi : A i = 0
  · have hnot : ¬ (({i} : Finset m).Nonempty ∧ IsHoffmanSurjectiveIndexSet A {i}) := by
      rintro ⟨_, hsurj⟩
      exact ((isHoffmanSurjectiveIndexSet_singleton_iff A i).mp hsurj) hi
    rw [hoffmanSubsetModulus_eq_zero_of_not hnot]
    simp [hi]
  · have hsurj : IsHoffmanSurjectiveIndexSet A {i} :=
      (isHoffmanSurjectiveIndexSet_singleton_iff A i).mpr hi
    have hmem :
        Real.sqrt (∑ k : n, (A i k) ^ 2) ∈
          (fun v : ({i} : Finset m) → ℝ ↦
            Real.sqrt (∑ k : n, (∑ j : ({i} : Finset m), v j * A j.val k) ^ 2)) ''
            {v : ({i} : Finset m) → ℝ |
              (∀ j, 0 ≤ v j) ∧ ∑ j : ({i} : Finset m), (v j) ^ 2 = 1} :=
      ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by simp⟩, by simp⟩
    rw [hoffmanSubsetModulus_eq_sInf (Finset.singleton_nonempty i) hsurj]
    refine le_antisymm (csInf_le (bddBelow_modulusImage A {i}) hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    rw [Fintype.sum_unique] at hv1
    have hv_val : v default = 1 := by nlinarith [hv0 default]
    simp [hv_val]

/-- On a nonempty Hoffman-surjective index set `J`, the subset modulus is attained by a
nonnegative `ℓ²`-unit vector `v : J → ℝ`. -/
theorem exists_unit_nonneg_eq_hoffmanSubsetModulus (A : Matrix m n ℝ) {J : Finset m}
    (hne : J.Nonempty) (hJ : IsHoffmanSurjectiveIndexSet A J) :
    ∃ v : J → ℝ, (∀ j, 0 ≤ v j) ∧ ∑ j : J, (v j) ^ 2 = 1 ∧
      Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2) = hoffmanSubsetModulus A J := by
  classical
  let E := EuclideanSpace ℝ J
  let F := EuclideanSpace ℝ n
  let S : Set E := {w : E | (∀ j : J, 0 ≤ w j) ∧ ‖w‖ = 1}
  let T : E →L[ℝ] F := LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (WithLp.equiv 2 (n → ℝ)).symm fun k ↦ ∑ j : J, w j * A j.val k
      map_add' := fun u w ↦ by
        apply WithLp.ofLp_injective
        ext k
        change ∑ j : J, (u j + w j) * A j.val k =
          (∑ j : J, u j * A j.val k) + (∑ j : J, w j * A j.val k)
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w ↦ by
        apply WithLp.ofLp_injective
        ext k
        change ∑ j : J, (r * w j) * A j.val k = r * ∑ j : J, w j * A j.val k
        simp only [mul_assoc, Finset.mul_sum] }
  have hT_norm (w : E) : ‖T w‖ = Real.sqrt (∑ k : n, (∑ j : J, w j * A j.val k) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp [T, Real.norm_eq_abs, sq_abs]
  have hS_eq : S = Metric.sphere (0 : E) 1 ∩ ⋂ j : J, {w : E | 0 ≤ w j} := by
    ext w; simp [S, and_comm]
  have hS_closed : IsClosed (⋂ j : J, {w : E | 0 ≤ w j}) :=
    isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)
  have hS_compact : IsCompact S := by
    rw [hS_eq]; exact (isCompact_sphere (0 : E) 1).inter_right hS_closed
  have ⟨j₀, hj₀⟩ := hne
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℝ), fun j ↦ ?_, ?_⟩
    · dsimp only
      rw [PiLp.ofLp_single, Pi.single_apply]
      split_ifs <;> norm_num
    · rw [EuclideanSpace.norm_eq]; simp
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    hS_compact.exists_isMinOn hS_ne (continuous_norm.comp T.continuous).continuousOn
  have hw₀_sum : ∑ j : J, (w₀.ofLp j) ^ 2 = 1 := by
    have hsq : ‖w₀‖ ^ 2 = 1 := by rw [hw₀_mem.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  refine ⟨w₀.ofLp, hw₀_mem.1, hw₀_sum, ?_⟩
  rw [hoffmanSubsetModulus_eq_sInf hne hJ]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖T w₀‖, ⟨w₀.ofLp, ⟨hw₀_mem.1, hw₀_sum⟩, (hT_norm w₀).symm⟩⟩ ?_
    rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
    let w : E := (WithLp.equiv 2 (J → ℝ)).symm v
    have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [w, Real.norm_eq_abs, sq_abs] using hv1
    have hw_mem : w ∈ S := ⟨hv0, by nlinarith [norm_nonneg w]⟩
    have hle : ‖T w₀‖ ≤ ‖T w‖ := hw₀_min hw_mem
    rw [hT_norm w₀, hT_norm w] at hle
    exact hle
  · exact csInf_le (bddBelow_modulusImage A J) ⟨w₀.ofLp, ⟨hw₀_mem.1, hw₀_sum⟩, rfl⟩

/-- On every nonempty Hoffman-surjective index set `J`, `hoffmanSubsetModulus A J` is strictly
positive. -/
theorem hoffmanSubsetModulus_pos {A : Matrix m n ℝ} {J : Finset m}
    (hne : J.Nonempty) (hJ : IsHoffmanSurjectiveIndexSet A J) :
    0 < hoffmanSubsetModulus A J := by
  obtain ⟨v, hv0, hv1, hveq⟩ := exists_unit_nonneg_eq_hoffmanSubsetModulus A hne hJ
  refine lt_of_le_of_ne (hoffmanSubsetModulus_nonneg A J) fun hz ↦ ?_
  have hsqrt0 : Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2) = 0 := hveq.trans hz.symm
  have hsum0 : ∑ k : n, (∑ j : J, v j * A j.val k) ^ 2 = 0 :=
    (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsqrt0
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
  have hv_sum : (∑ j : J, v j • A j.val) = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact sq_eq_zero_iff.mp (hterm0 k (Finset.mem_univ k))
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact (isHoffmanSurjectiveIndexSet_iff_not_exists_dual A J).mp hJ ⟨v, hv0, hv_ne, hv_sum⟩

/-- Conic lower bound for `hoffmanSubsetModulus`: for any `J ∈ 𝒥(A)` (`J.Nonempty`) and every
nonnegative vector `v : J → ℝ`, `hoffmanSubsetModulus A J * ‖v‖₂ ≤ ‖A_Jᵀ v‖₂`. -/
theorem hoffmanSubsetModulus_le_mul (A : Matrix m n ℝ) (J : Finset m)
    (hne : J.Nonempty) (hJ : IsHoffmanSurjectiveIndexSet A J)
    (v : J → ℝ) (hv : ∀ j, 0 ≤ v j) :
    hoffmanSubsetModulus A J * Real.sqrt (∑ j : J, (v j) ^ 2) ≤
      Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2) := by
  let r : ℝ := Real.sqrt (∑ j : J, (v j) ^ 2)
  change hoffmanSubsetModulus A J * r ≤ _
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero]; exact Real.sqrt_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let u : J → ℝ := fun j ↦ r⁻¹ * v j
    have hu0 : ∀ j, 0 ≤ u j := fun j ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hv j)
    have hr_sq : r ^ 2 = ∑ j : J, (v j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hu1 : ∑ j : J, (u j) ^ 2 = 1 := by
      calc ∑ j : J, (r⁻¹ * v j) ^ 2
          = (r ^ 2)⁻¹ * ∑ j : J, (v j) ^ 2 := by
            simp_rw [mul_pow, inv_pow, ← Finset.mul_sum]
        _ = (r ^ 2)⁻¹ * r ^ 2 := by rw [hr_sq]
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne')
    have hinf_le :
        hoffmanSubsetModulus A J ≤ Real.sqrt (∑ k : n, (∑ j : J, u j * A j.val k) ^ 2) := by
      rw [hoffmanSubsetModulus_eq_sInf hne hJ]
      exact csInf_le (bddBelow_modulusImage A J) ⟨u, ⟨hu0, hu1⟩, rfl⟩
    have hscale :
        Real.sqrt (∑ k : n, (∑ j : J, u j * A j.val k) ^ 2) =
          r⁻¹ * Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2) := by
      have hinner :
          ∑ k : n, (∑ j : J, u j * A j.val k) ^ 2 =
            (r⁻¹) ^ 2 * ∑ k : n, (∑ j : J, v j * A j.val k) ^ 2 := by
        simp only [u, mul_assoc, ← Finset.mul_sum, mul_pow]
      rw [hinner, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hr_pos.le)]
    rw [hscale] at hinf_le
    have hmul := mul_le_mul_of_nonneg_right hinf_le hr_pos.le
    rwa [mul_right_comm r⁻¹ _ r, inv_mul_cancel₀ hr_pos.ne', one_mul] at hmul

end SubsetModulus

/-! ### Explicit Hoffman constant -/

section HoffmanConstant

variable {m n : Type*} [Fintype m] [Fintype n]

private lemma mem_hoffmanFilter {A : Matrix m n ℝ} {J : Finset m} :
    J ∈ (@Finset.filter (Finset m)
      (fun J : Finset m ↦ J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J)
      (Classical.decPred _) Finset.univ) ↔
      J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J := by
  rw [@Finset.mem_filter (Finset m) _ (Classical.decPred _)]
  simp

/-- The explicit Hoffman constant `H(A)` of a real matrix `A : Matrix m n ℝ`, defined as the
maximum of `(hoffmanSubsetModulus A J)⁻¹` over all nonempty Hoffman-surjective row-index subsets
`J ∈ 𝒥(A)` (and `0` when `A = 0`). -/
noncomputable def hoffmanConstant (A : Matrix m n ℝ) : ℝ :=
  (@insert ℝ (Finset ℝ) (@Finset.instInsert _ (Classical.decEq ℝ)) 0
    (@Finset.image (Finset m) ℝ (Classical.decEq ℝ)
      (fun J ↦ (hoffmanSubsetModulus A J)⁻¹)
      (@Finset.filter (Finset m)
        (fun J : Finset m ↦ J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J)
        (Classical.decPred _) Finset.univ))).sup'
    (@Finset.insert_nonempty ℝ (Classical.decEq ℝ) 0 _) id

/-- Definitional unfolding of `LinearProgramming.hoffmanConstant`. -/
lemma hoffmanConstant_def (A : Matrix m n ℝ) :
    hoffmanConstant A =
      (@insert ℝ (Finset ℝ) (@Finset.instInsert _ (Classical.decEq ℝ)) 0
        (@Finset.image (Finset m) ℝ (Classical.decEq ℝ)
          (fun J ↦ (hoffmanSubsetModulus A J)⁻¹)
          (@Finset.filter (Finset m)
            (fun J : Finset m ↦ J.Nonempty ∧ IsHoffmanSurjectiveIndexSet A J)
            (Classical.decPred _) Finset.univ))).sup'
        (@Finset.insert_nonempty ℝ (Classical.decEq ℝ) 0 _) id := rfl

/-- The Hoffman constant `hoffmanConstant A` is always nonnegative. -/
theorem hoffmanConstant_nonneg (A : Matrix m n ℝ) : 0 ≤ hoffmanConstant A := by
  classical
  rw [hoffmanConstant_def]
  exact Finset.le_sup' id (Finset.mem_insert_self 0 _)

/-- For every nonempty Hoffman-surjective index set `J`, `(hoffmanSubsetModulus A J)⁻¹` is bounded
above by `hoffmanConstant A`. -/
theorem inv_hoffmanSubsetModulus_le_hoffmanConstant (A : Matrix m n ℝ) {J : Finset m}
    (hne : J.Nonempty) (hJ : IsHoffmanSurjectiveIndexSet A J) :
    (hoffmanSubsetModulus A J)⁻¹ ≤ hoffmanConstant A := by
  classical
  rw [hoffmanConstant_def]
  exact Finset.le_sup' id (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun J ↦ (hoffmanSubsetModulus A J)⁻¹)
      (mem_hoffmanFilter.mpr ⟨hne, hJ⟩)))

/-- Upper-bound characterization of `hoffmanConstant A`: `hoffmanConstant A ≤ c` holds if and
only if `0 ≤ c` and `(hoffmanSubsetModulus A J)⁻¹ ≤ c` for every nonempty Hoffman-surjective row
subset `J`. -/
theorem hoffmanConstant_le_iff {A : Matrix m n ℝ} {c : ℝ} :
    hoffmanConstant A ≤ c ↔
      0 ≤ c ∧ ∀ J : Finset m, J.Nonempty → IsHoffmanSurjectiveIndexSet A J →
        (hoffmanSubsetModulus A J)⁻¹ ≤ c := by
  classical
  rw [hoffmanConstant_def, Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (Finset.mem_insert_self 0 _), fun J hne hJ ↦ ?_⟩
    exact h _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun J ↦ (hoffmanSubsetModulus A J)⁻¹)
        (mem_hoffmanFilter.mpr ⟨hne, hJ⟩)))
  · rintro ⟨hc0, hJ⟩ r hr
    rcases Finset.mem_insert.mp hr with rfl | hr_img
    · exact hc0
    · rcases Finset.mem_image.mp hr_img with ⟨J, hJ_mem, rfl⟩
      rcases mem_hoffmanFilter.mp hJ_mem with ⟨hne, hsurj⟩
      exact hJ J hne hsurj

/-- The Hoffman constant of the zero matrix is `0`. -/
@[simp]
theorem hoffmanConstant_zero : hoffmanConstant (0 : Matrix m n ℝ) = 0 := by
  classical
  refine le_antisymm ?_ (hoffmanConstant_nonneg 0)
  rw [hoffmanConstant_le_iff]
  refine ⟨le_rfl, fun J hne hJ ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := hne
  exfalso
  refine (isHoffmanSurjectiveIndexSet_iff_not_exists_dual (0 : Matrix m n ℝ) J).mp hJ
    ⟨fun j ↦ if j = ⟨j₀, hj₀⟩ then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
  · intro hz
    have h1 : (1 : ℝ) = 0 := by simpa using congrFun hz ⟨j₀, hj₀⟩
    norm_num at h1
  · ext k; have hrow : ∀ j : J, (0 : Matrix m n ℝ) j.val = 0 := fun _ ↦ rfl; simp [hrow]

/-- Whenever `A ≠ 0`, its Hoffman constant is strictly positive. -/
theorem hoffmanConstant_pos_of_ne_zero {A : Matrix m n ℝ} (hA : A ≠ 0) :
    0 < hoffmanConstant A := by
  have hij : ∃ i : m, ∃ j : n, A i j ≠ 0 := by
    by_contra hno; push Not at hno; exact hA (Matrix.ext hno)
  obtain ⟨i, j, hij⟩ := hij
  have hsurj : IsHoffmanSurjectiveIndexSet A {i} :=
    (isHoffmanSurjectiveIndexSet_singleton_iff A i).mpr fun h0 ↦ hij (congrFun h0 j)
  exact lt_of_lt_of_le (inv_pos.mpr (hoffmanSubsetModulus_pos (Finset.singleton_nonempty i) hsurj))
    (inv_hoffmanSubsetModulus_le_hoffmanConstant A (Finset.singleton_nonempty i) hsurj)

/-- The Hoffman constant `hoffmanConstant A` vanishes if and only if `A = 0`. -/
@[simp]
theorem hoffmanConstant_eq_zero_iff {A : Matrix m n ℝ} :
    hoffmanConstant A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hoffmanConstant_zero]⟩
  by_contra hA; exact (hoffmanConstant_pos_of_ne_zero hA).ne' h

end HoffmanConstant

/-! ### Explicit-constant Hoffman error bound and perturbation bounds -/

section ErrorAndPerturbationBounds

variable {m n : Type*} [Fintype m] [Fintype n]

/-- **Explicit-constant Hoffman error bound on `EuclideanSpace ℝ n`.** For any real matrix
`A : Matrix m n ℝ`, right-hand side `b : m → ℝ` with nonempty half-space polyhedron
`A.halfspacePolyhedron b`, and point `xHat : EuclideanSpace ℝ n`, there exists
`x : EuclideanSpace ℝ n` with `x.ofLp ∈ A.halfspacePolyhedron b` (realized by the Hilbert metric
projection) satisfying
`‖x - xHat‖ ≤ hoffmanConstant A * √(∑ i, (max 0 ((A *ᵥ xHat.ofLp) i - b i)) ^ 2)`. -/
theorem hoffman_error_bound_euclidean (A : Matrix m n ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) (xHat : EuclideanSpace ℝ n) :
    ∃ x : EuclideanSpace ℝ n, x.ofLp ∈ A.halfspacePolyhedron b ∧
      ‖x - xHat‖ ≤
        hoffmanConstant A * Real.sqrt (∑ i : m, (max 0 ((A *ᵥ xHat.ofLp) i - b i)) ^ 2) := by
  classical
  let E := EuclideanSpace ℝ n
  let a : m → E := fun i ↦ (WithLp.equiv 2 (n → ℝ)).symm (A i)
  have ha_inner (i : m) (z : E) : ⟪a i, z⟫ = (A *ᵥ z.ofLp) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [a, star_trivial, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  let P : Set E := {z : E | ∀ i, ⟪a i, z⟫ ≤ b i}
  have hP_iff (z : E) : z ∈ P ↔ z.ofLp ∈ A.halfspacePolyhedron b := by
    simp [P, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, ha_inner]
  have hneE : P.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨(WithLp.equiv 2 (n → ℝ)).symm x₀, (hP_iff _).mpr hx₀⟩
  have hP_poly : TauCeti.IsConvexPolyhedron P := TauCeti.isConvexPolyhedron_halfspaceInter a b
  let p : E := GameTheory.hilbertProjection P hneE hP_poly.isClosed.isComplete hP_poly.convex xHat
  have hp : p ∈ P :=
    GameTheory.hilbertProjection_mem P hneE hP_poly.isClosed.isComplete hP_poly.convex xHat
  refine ⟨p, (hP_iff p).mp hp, ?_⟩
  rw [norm_sub_rev p xHat]
  obtain ⟨c₀, hc₀_nonneg, hc₀_inact, hv_sum⟩ := TauCeti.mem_active_cone_of_forall_inner_le_zero
    a b hp fun y hy ↦ GameTheory.inner_hilbertProjection_le_zero
      hneE hP_poly.isClosed.isComplete hP_poly.convex xHat hy
  obtain ⟨J, μ, hJli, hμ_nonneg, _hμJ, hμ_supp, hvμ⟩ :=
    TauCeti.exists_linearIndependent_nonneg_sum_eq hc₀_nonneg hv_sum
  by_cases hJne : J.Nonempty
  · have hJli_rows : LinearIndependent ℝ (fun j : J ↦ A j.val) := by
      rw [Fintype.linearIndependent_iff] at hJli ⊢
      intro c hc
      apply hJli c
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_sum, WithLp.ofLp_zero]
      ext k
      have hk := congrFun hc k
      rw [Finset.sum_apply] at hk ⊢
      exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans hk
    have hJ_surj : IsHoffmanSurjectiveIndexSet A J :=
      isHoffmanSurjectiveIndexSet_of_linearIndependent hJli_rows
    have hmod_pos : 0 < hoffmanSubsetModulus A J := hoffmanSubsetModulus_pos hJne hJ_surj
    let v : J → ℝ := fun j ↦ μ j.val
    have hv0 : ∀ j : J, 0 ≤ v j := fun j ↦ hμ_nonneg j.val
    have hcoord (k : n) : (xHat - p) k = ∑ j : J, v j * A j.val k := by
      have hk := congrArg WithLp.ofLp hvμ
      rw [WithLp.ofLp_sum] at hk
      have hkc := congrFun hk k
      rw [Finset.sum_apply, ← Finset.sum_coe_sort J (fun j ↦ (μ j • a j).ofLp k)] at hkc
      exact hkc
    have hnorm_eq :
        ‖xHat - p‖ = Real.sqrt (∑ k : n, (∑ j : J, v j * A j.val k) ^ 2) := by
      rw [EuclideanSpace.norm_eq]
      refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [Real.norm_eq_abs, sq_abs, hcoord k]
    have hv_le_norm :
        Real.sqrt (∑ j : J, (v j) ^ 2) ≤ hoffmanConstant A * ‖xHat - p‖ := by
      have hmul := hoffmanSubsetModulus_le_mul A J hJne hJ_surj v hv0
      rw [← hnorm_eq] at hmul
      have hdiv :
          Real.sqrt (∑ j : J, (v j) ^ 2) ≤ (hoffmanSubsetModulus A J)⁻¹ * ‖xHat - p‖ := by
        calc Real.sqrt (∑ j : J, (v j) ^ 2)
            = (hoffmanSubsetModulus A J)⁻¹ *
                (hoffmanSubsetModulus A J * Real.sqrt (∑ j : J, (v j) ^ 2)) :=
              (inv_mul_cancel_left₀ hmod_pos.ne' _).symm
          _ ≤ (hoffmanSubsetModulus A J)⁻¹ * ‖xHat - p‖ :=
              mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hmod_pos.le)
      exact hdiv.trans (mul_le_mul_of_nonneg_right
        (inv_hoffmanSubsetModulus_le_hoffmanConstant A hJne hJ_surj) (norm_nonneg _))
    have hμ_active (j : m) : μ j * (⟪a j, p⟫ - b j) = 0 := by
      rcases (hp j).eq_or_lt with heq | hlt
      · simp [heq]
      · simp [hμ_supp j (hc₀_inact j hlt)]
    have hinner : ‖xHat - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, xHat⟫ - b j) := by
      rw [← real_inner_self_eq_norm_sq,
        show ⟪xHat - p, xHat - p⟫ = ⟪∑ j ∈ J, μ j • a j, xHat - p⟫ by rw [hvμ], sum_inner]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_left, inner_sub_right]; linarith [hμ_active j]
    have hsq :
        ‖xHat - p‖ ^ 2 ≤
          hoffmanConstant A * ‖xHat - p‖ *
            Real.sqrt (∑ i : m, (max 0 ((A *ᵥ xHat.ofLp) i - b i)) ^ 2) := by
      calc ‖xHat - p‖ ^ 2 = ∑ j ∈ J, μ j * (⟪a j, xHat⟫ - b j) := hinner
        _ ≤ ∑ j ∈ J, μ j * max 0 (⟪a j, xHat⟫ - b j) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_max_right 0 _) (hμ_nonneg j)
        _ = ∑ j : J, v j * max 0 ((A *ᵥ xHat.ofLp) j.val - b j.val) := by
            rw [← Finset.sum_coe_sort J (fun j ↦ μ j * max 0 (⟪a j, xHat⟫ - b j))]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [v, ha_inner]
        _ ≤ Real.sqrt (∑ j : J, (v j) ^ 2) *
              Real.sqrt (∑ j : J, (max 0 ((A *ᵥ xHat.ofLp) j.val - b j.val)) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ v
              (fun j ↦ max 0 ((A *ᵥ xHat.ofLp) j.val - b j.val))
        _ ≤ (hoffmanConstant A * ‖xHat - p‖) *
              Real.sqrt (∑ i : m, (max 0 ((A *ᵥ xHat.ofLp) i - b i)) ^ 2) := by
            refine mul_le_mul hv_le_norm (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
              (mul_nonneg (hoffmanConstant_nonneg A) (norm_nonneg _))
            rw [Finset.sum_coe_sort J (fun i ↦ (max 0 ((A *ᵥ xHat.ofLp) i - b i)) ^ 2)]
            exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    by_cases h0 : ‖xHat - p‖ = 0
    · rw [h0]; exact mul_nonneg (hoffmanConstant_nonneg A) (Real.sqrt_nonneg _)
    · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  · rw [Finset.not_nonempty_iff_eq_empty] at hJne
    simp only [hJne, Finset.sum_empty] at hvμ
    rw [hvμ, norm_zero]
    exact mul_nonneg (hoffmanConstant_nonneg A) (Real.sqrt_nonneg _)

/-- **Explicit-constant Hoffman error bound (coordinate form).** For any real matrix
`A : Matrix m n ℝ`, right-hand side `b : m → ℝ` with nonempty `A.halfspacePolyhedron b`, and any
point `xHat : n → ℝ`, there exists `x ∈ A.halfspacePolyhedron b` satisfying
`√(∑ j, (x j - xHat j) ^ 2) ≤ hoffmanConstant A * √(∑ i, (max 0 ((A *ᵥ xHat) i - b i)) ^ 2)`. -/
theorem hoffman_error_bound (A : Matrix m n ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) (xHat : n → ℝ) :
    ∃ x ∈ A.halfspacePolyhedron b,
      Real.sqrt (∑ j : n, (x j - xHat j) ^ 2) ≤
        hoffmanConstant A * Real.sqrt (∑ i : m, (max 0 ((A *ᵥ xHat) i - b i)) ^ 2) := by
  obtain ⟨x, hx, hbound⟩ :=
    hoffman_error_bound_euclidean A b hne ((WithLp.equiv 2 (n → ℝ)).symm xHat)
  refine ⟨x.ofLp, hx, ?_⟩
  have hnorm : Real.sqrt (∑ j : n, (x.ofLp j - xHat j) ^ 2) =
      ‖x - (WithLp.equiv 2 (n → ℝ)).symm xHat‖ := by
    rw [EuclideanSpace.norm_eq]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Real.norm_eq_abs, sq_abs]
  simpa [hnorm] using hbound

/-- **Explicit-constant Hoffman perturbation bound.** If `xHat : n → ℝ` satisfies the perturbed
system `Ahat *ᵥ xHat ≤ bhat` and the target polyhedron `A.halfspacePolyhedron b` is nonempty, then
there exists `x ∈ A.halfspacePolyhedron b` with
`‖x - xHat‖₂ ≤ hoffmanConstant A * √(∑ i, (max 0 (((A - Ahat) *ᵥ xHat) i - (b i - bhat i))) ^ 2)`.
-/
theorem hoffman_perturbation_bound (A Ahat : Matrix m n ℝ) (b bhat : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) {xHat : n → ℝ} (hxHat : Ahat *ᵥ xHat ≤ bhat) :
    ∃ x ∈ A.halfspacePolyhedron b,
      Real.sqrt (∑ j : n, (x j - xHat j) ^ 2) ≤
        hoffmanConstant A *
          Real.sqrt (∑ i : m, (max 0 (((A - Ahat) *ᵥ xHat) i - (b i - bhat i))) ^ 2) := by
  obtain ⟨x, hx, hbound⟩ := hoffman_error_bound A b hne xHat
  refine ⟨x, hx, hbound.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
    (hoffmanConstant_nonneg A))⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (A *ᵥ xHat) i - b i ≤ ((A - Ahat) *ᵥ xHat) i - (b i - bhat i) := by
    have hsub : ((A - Ahat) *ᵥ xHat) i = (A *ᵥ xHat) i - (Ahat *ᵥ xHat) i := by
      rw [Matrix.sub_mulVec, Pi.sub_apply]
    linarith [hxHat i]
  exact pow_le_pow_left₀ (le_max_left _ _)
    (max_le (le_max_left _ _) (hle.trans (le_max_right _ _))) 2

/-- **Hoffman perturbation bound with fixed right-hand side.** When `Ahat *ᵥ xHat ≤ b` and
`A.halfspacePolyhedron b` is nonempty, there exists `x ∈ A.halfspacePolyhedron b` with
`‖x - xHat‖₂ ≤ hoffmanConstant A * √(∑ i, (max 0 (((A - Ahat) *ᵥ xHat) i)) ^ 2)`. -/
theorem hoffman_perturbation_bound_same_rhs (A Ahat : Matrix m n ℝ) (b : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) {xHat : n → ℝ} (hxHat : Ahat *ᵥ xHat ≤ b) :
    ∃ x ∈ A.halfspacePolyhedron b,
      Real.sqrt (∑ j : n, (x j - xHat j) ^ 2) ≤
        hoffmanConstant A * Real.sqrt (∑ i : m, (max 0 (((A - Ahat) *ᵥ xHat) i)) ^ 2) := by
  simpa only [sub_self, sub_zero] using hoffman_perturbation_bound A Ahat b b hne hxHat

/-- **Hoffman perturbation bound with fixed matrix.** When `A *ᵥ xHat ≤ bhat` and
`A.halfspacePolyhedron b` is nonempty, there exists `x ∈ A.halfspacePolyhedron b` with
`‖x - xHat‖₂ ≤ hoffmanConstant A * √(∑ i, (max 0 (bhat i - b i)) ^ 2)`. -/
theorem hoffman_perturbation_bound_same_matrix (A : Matrix m n ℝ) (b bhat : m → ℝ)
    (hne : (A.halfspacePolyhedron b).Nonempty) {xHat : n → ℝ} (hxHat : A *ᵥ xHat ≤ bhat) :
    ∃ x ∈ A.halfspacePolyhedron b,
      Real.sqrt (∑ j : n, (x j - xHat j) ^ 2) ≤
        hoffmanConstant A * Real.sqrt (∑ i : m, (max 0 (bhat i - b i)) ^ 2) := by
  simpa [sub_self, Matrix.zero_mulVec] using hoffman_perturbation_bound A A b bhat hne hxHat

end ErrorAndPerturbationBounds

/-! ### Closed-form constants, sharpness, and non-vacuity witnesses -/

section Witnesses

/-- Closed-form Hoffman constant for a `1 × 1` nonzero real matrix:
`hoffmanConstant [[c]] = |c|⁻¹`. -/
theorem hoffmanConstant_finOne {c : ℝ} (hc : c ≠ 0) :
    hoffmanConstant (Matrix.of fun _ _ : Fin 1 ↦ c) = |c|⁻¹ := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let J₀ : Finset (Fin 1) := {0}
  have hsurj : IsHoffmanSurjectiveIndexSet A J₀ :=
    (isHoffmanSurjectiveIndexSet_singleton_iff A 0).mpr fun h0 ↦ hc (congrFun h0 0)
  have hmod : hoffmanSubsetModulus A J₀ = |c| := by
    change hoffmanSubsetModulus A {0} = |c|
    rw [hoffmanSubsetModulus_singleton]
    simp [A, Real.sqrt_sq_eq_abs]
  refine le_antisymm ?_ ?_
  · rw [hoffmanConstant_le_iff]
    refine ⟨inv_nonneg.mpr (abs_nonneg c), fun J hJne _ ↦ ?_⟩
    have hJ_eq : J = J₀ := by
      ext i; rcases hJne with ⟨x, hx⟩
      simp [J₀, Subsingleton.elim i 0, Subsingleton.elim x 0 ▸ hx]
    rw [hJ_eq, hmod]
  · have hle := inv_hoffmanSubsetModulus_le_hoffmanConstant A (Finset.singleton_nonempty 0) hsurj
    change (hoffmanSubsetModulus A J₀)⁻¹ ≤ hoffmanConstant A at hle
    rwa [hmod] at hle

/-- Sharpness witness for `hoffman_error_bound` on `1 × 1` matrices: for `c > 0`, `A = [[c]]`,
`b = 0`, and `xHat = 1`, the Hoffman bound `hoffmanConstant A * violation = 1` equals the exact
Euclidean distance from `xHat` to `A.halfspacePolyhedron 0`. -/
theorem hoffman_error_bound_sharp_finOne {c : ℝ} (hc : 0 < c) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
    let b : Fin 1 → ℝ := 0
    let xHat : Fin 1 → ℝ := fun _ ↦ 1
    (∀ x ∈ A.halfspacePolyhedron b,
      hoffmanConstant A * Real.sqrt (∑ i : Fin 1, (max 0 ((A *ᵥ xHat) i - b i)) ^ 2) ≤
        Real.sqrt (∑ j : Fin 1, (x j - xHat j) ^ 2)) ∧
      ((0 : Fin 1 → ℝ) ∈ A.halfspacePolyhedron b ∧
        hoffmanConstant A * Real.sqrt (∑ i : Fin 1, (max 0 ((A *ᵥ xHat) i - b i)) ^ 2) =
          Real.sqrt (∑ j : Fin 1, ((0 : Fin 1 → ℝ) j - xHat j) ^ 2)) := by
  intro A b xHat
  have hH : hoffmanConstant A = c⁻¹ := by rw [hoffmanConstant_finOne hc.ne', abs_of_pos hc]
  have hrhs :
      hoffmanConstant A * Real.sqrt (∑ i : Fin 1, (max 0 ((A *ᵥ xHat) i - b i)) ^ 2) = 1 := by
    have hmul : (A *ᵥ xHat) 0 = c := by simp [A, xHat, Matrix.mulVec, dotProduct]
    simp [hH, hmul, b, max_eq_right hc.le, Real.sqrt_sq hc.le, inv_mul_cancel₀ hc.ne']
  refine ⟨fun x hx ↦ ?_, ⟨fun _ ↦ by simp [A, b], ?_⟩⟩
  · have hx0 : x 0 ≤ 0 := by
      have hle := hx 0
      simp only [A, b, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Pi.zero_apply] at hle
      nlinarith
    have hsq : (x 0 - 1) ^ 2 = (1 - x 0) ^ 2 := by ring
    have hdist : Real.sqrt (∑ j : Fin 1, (x j - xHat j) ^ 2) = 1 - x 0 := by
      simp [xHat, hsq, Real.sqrt_sq (by linarith : 0 ≤ 1 - x 0)]
    rw [hrhs, hdist]; linarith
  · rw [hrhs]; simp [xHat]

private lemma sum_diagonal_sq_eq {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℝ)
    (J : Finset n) (v : J → ℝ) :
    ∑ k : n, (∑ j : J, v j * Matrix.diagonal d j.val k) ^ 2 = ∑ j : J, (v j * d j.val) ^ 2 := by
  have hterm (k : n) :
      (∑ j : J, v j * Matrix.diagonal d j.val k) ^ 2 =
        ∑ j : J, if k = j.val then (v j * d j.val) ^ 2 else 0 := by
    by_cases hk : k ∈ J
    · have hL : ∑ j : J, v j * Matrix.diagonal d j.val k = v ⟨k, hk⟩ * d k := by
        rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hjne ↦ by
          rw [Matrix.diagonal_apply_ne d (fun h ↦ hjne (Subtype.ext h)), mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hR : (∑ j : J, if k = j.val then (v j * d j.val) ^ 2 else 0) =
          (v ⟨k, hk⟩ * d k) ^ 2 := by
        rw [Finset.sum_eq_single ⟨k, hk⟩
          (fun j _ hjne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hjne)
          (fun h ↦ absurd (Finset.mem_univ _) h)]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      rw [hL, hR]
    · have hL : ∑ j : J, v j * Matrix.diagonal d j.val k = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [Matrix.diagonal_apply_ne d (fun h ↦ by subst h; exact hk j.property), mul_zero]
      have hR : ∑ j : J, (if k = j.val then (v j * d j.val) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd
            (by subst h; exact j.property) hk
      rw [hL, hR, zero_pow two_ne_zero]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Closed-form Hoffman constant for an invertible diagonal matrix `Matrix.diagonal d` on a
nonempty finite index type: `hoffmanConstant (Matrix.diagonal d) = sup_i |d i|⁻¹`. -/
theorem hoffmanConstant_diagonal {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {d : n → ℝ} (hd : ∀ i, d i ≠ 0) :
    hoffmanConstant (Matrix.diagonal d) =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |d i|⁻¹) := by
  let D : Matrix n n ℝ := Matrix.diagonal d
  have hsingle (i : n) : IsHoffmanSurjectiveIndexSet D {i} :=
    (isHoffmanSurjectiveIndexSet_singleton_iff D i).mpr fun h0 ↦
      hd i (by simpa [D] using congrFun h0 i)
  have hsingle_mod (i : n) : hoffmanSubsetModulus D {i} = |d i| := by
    rw [hoffmanSubsetModulus_singleton]
    have hsum : ∑ k : n, (D i k) ^ 2 = (d i) ^ 2 := by
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [D, Matrix.diagonal_apply_ne d hki.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [D]
    rw [hsum, Real.sqrt_sq_eq_abs]
  refine le_antisymm ?_ ?_
  · rw [hoffmanConstant_le_iff]
    refine ⟨le_trans (inv_nonneg.mpr (abs_nonneg (d (Classical.arbitrary n))))
      (Finset.le_sup' (fun i ↦ |d i|⁻¹) (Finset.mem_univ _)), fun J hJne hJ ↦ ?_⟩
    let minAbs : ℝ := J.inf' hJne (fun i ↦ |d i|)
    have hmin_pos : 0 < minAbs := (Finset.lt_inf'_iff hJne).mpr fun i _ ↦ abs_pos.mpr (hd i)
    have hmin_le_mod : minAbs ≤ hoffmanSubsetModulus D J := by
      rw [hoffmanSubsetModulus_eq_sInf hJne hJ]
      refine le_csInf ?_ ?_
      · obtain ⟨i₀, hi₀⟩ := hJne
        let v₀ : J → ℝ := fun j ↦ if j.val = i₀ then 1 else 0
        have hv₀_0 : ∀ j : J, 0 ≤ v₀ j := fun j ↦ by dsimp [v₀]; split_ifs <;> norm_num
        have hv₀_1 : ∑ j : J, (v₀ j) ^ 2 = 1 := by
          rw [Finset.sum_eq_single ⟨i₀, hi₀⟩ (fun j _ hjne ↦ by
            simp [v₀, ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h) hjne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [v₀]
        exact ⟨_, ⟨v₀, ⟨hv₀_0, hv₀_1⟩, rfl⟩⟩
      · rintro _ ⟨v, ⟨hv0, hv1⟩, rfl⟩
        have hsum_sq : minAbs ^ 2 ≤ ∑ k : n, (∑ j : J, v j * D j.val k) ^ 2 := by
          rw [show D = Matrix.diagonal d from rfl, sum_diagonal_sq_eq d J v]
          calc minAbs ^ 2 = ∑ j : J, (v j) ^ 2 * minAbs ^ 2 := by
                rw [← Finset.sum_mul, hv1, one_mul]
            _ ≤ ∑ j : J, (v j * d j.val) ^ 2 :=
                Finset.sum_le_sum fun j _ ↦ by
                  rw [mul_pow, show (d j.val) ^ 2 = |d j.val| ^ 2 from (sq_abs _).symm]
                  exact mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ hmin_pos.le (Finset.inf'_le (fun i ↦ |d i|) j.property) 2)
                    (sq_nonneg _)
        rw [← Real.sqrt_sq hmin_pos.le]
        exact Real.sqrt_le_sqrt hsum_sq
    refine (inv_anti₀ hmin_pos hmin_le_mod).trans ?_
    obtain ⟨i₀, _, heq⟩ := Finset.exists_mem_eq_inf' hJne (fun i ↦ |d i|)
    change (J.inf' hJne fun i ↦ |d i|)⁻¹ ≤ _
    rw [heq]
    exact Finset.le_sup' (fun i ↦ |d i|⁻¹) (Finset.mem_univ i₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    rw [← hsingle_mod i]
    exact inv_hoffmanSubsetModulus_le_hoffmanConstant D (Finset.singleton_nonempty i) (hsingle i)

/-- Explicit diagonal Hoffman constant formula on `Fin 2`: when `d 0 ≠ 0` and `d 1 ≠ 0`,
`hoffmanConstant (Matrix.diagonal d) = max |d 0|⁻¹ |d 1|⁻¹`. -/
theorem hoffmanConstant_diagonal_finTwo {d : Fin 2 → ℝ} (hd0 : d 0 ≠ 0) (hd1 : d 1 ≠ 0) :
    hoffmanConstant (Matrix.diagonal d) = max |d 0|⁻¹ |d 1|⁻¹ := by
  rw [hoffmanConstant_diagonal (Fin.forall_fin_two.mpr ⟨hd0, hd1⟩)]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le
      (Finset.le_sup' (fun i : Fin 2 ↦ |d i|⁻¹) (Finset.mem_univ 0))
      (Finset.le_sup' (fun i : Fin 2 ↦ |d i|⁻¹) (Finset.mem_univ 1))

/-- Separation witness: Hoffman's surjective family `𝒥(A)` is strictly larger than the collection
of linearly independent row subsets. For `A = [1; 2] ∈ ℝ^{2 × 1}`, `J = Finset.univ` is
Hoffman-surjective yet linearly dependent. -/
theorem exists_isHoffmanSurjectiveIndexSet_not_linearIndependent :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (J : Finset (Fin 2)),
      IsHoffmanSurjectiveIndexSet A J ∧ ¬ LinearIndependent ℝ (fun j : J ↦ A j.val) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 2
  have hA0 : A 0 0 = 1 := rfl
  have hA1 : A 1 0 = 2 := rfl
  refine ⟨A, Finset.univ, ?_, ?_⟩
  · rw [isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
    rintro ⟨v, hv0, hvne, hvsum⟩
    have h0 := congrFun hvsum 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
      (fun j ↦ v ⟨j, Finset.mem_univ j⟩ * A j 0), Fin.sum_univ_two, hA0, hA1] at h0
    have hv0_0 : v ⟨0, Finset.mem_univ 0⟩ = 0 := by
      linarith [hv0 ⟨0, Finset.mem_univ 0⟩, hv0 ⟨1, Finset.mem_univ 1⟩]
    have hv0_1 : v ⟨1, Finset.mem_univ 1⟩ = 0 := by
      linarith [hv0 ⟨0, Finset.mem_univ 0⟩, hv0 ⟨1, Finset.mem_univ 1⟩]
    refine hvne (funext fun j ↦ ?_)
    obtain ⟨jval, _⟩ := j
    fin_cases jval <;> assumption
  · intro hli
    let c : ↥(Finset.univ : Finset (Fin 2)) → ℝ := fun j ↦ if j.val = 0 then 2 else -1
    have hsum : (∑ j : (Finset.univ : Finset (Fin 2)), c j • A j.val) = 0 := by
      ext k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2))
        (fun j ↦ c ⟨j, Finset.mem_univ j⟩ * A j 0), Fin.sum_univ_two, hA0, hA1]
      norm_num [c]
    have hc0 := (Fintype.linearIndependent_iff.mp hli) c hsum ⟨0, Finset.mem_univ 0⟩
    simp [c] at hc0

/-- Opposite-rows exclusion witness: for `A = [1; -1] ∈ ℝ^{2 × 1}`, both singletons `{0}` and `{1}`
lie in `𝒥(A)`, the full pair `Finset.univ` is excluded from `𝒥(A)`, and `hoffmanConstant A = 1`. -/
theorem exists_not_isHoffmanSurjectiveIndexSet_opposite_rows :
    let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    IsHoffmanSurjectiveIndexSet A {0} ∧ IsHoffmanSurjectiveIndexSet A {1} ∧
      ¬ IsHoffmanSurjectiveIndexSet A Finset.univ ∧ hoffmanConstant A = 1 := by
  intro A
  have h0 : IsHoffmanSurjectiveIndexSet A {0} :=
    (isHoffmanSurjectiveIndexSet_singleton_iff A 0).mpr fun hz ↦ by simpa [A] using congrFun hz 0
  have h1 : IsHoffmanSurjectiveIndexSet A {1} :=
    (isHoffmanSurjectiveIndexSet_singleton_iff A 1).mpr fun hz ↦ by simpa [A] using congrFun hz 0
  have huniv : ¬ IsHoffmanSurjectiveIndexSet A Finset.univ := by
    rw [isHoffmanSurjectiveIndexSet_iff_not_exists_dual]
    push Not
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, ?_⟩
    · intro hz; have h1' : (1 : ℝ) = 0 := congrFun hz ⟨0, Finset.mem_univ 0⟩; norm_num at h1'
    · ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
      rw [Finset.sum_coe_sort (Finset.univ : Finset (Fin 2)) (fun j ↦ A j k), Fin.sum_univ_two]
      simp [A]
  have hmod0 : hoffmanSubsetModulus A {0} = 1 := by rw [hoffmanSubsetModulus_singleton]; simp [A]
  have hmod1 : hoffmanSubsetModulus A {1} = 1 := by rw [hoffmanSubsetModulus_singleton]; simp [A]
  refine ⟨h0, h1, huniv, le_antisymm ?_ ?_⟩
  · rw [hoffmanConstant_le_iff]
    refine ⟨zero_le_one, fun J hJne hJ ↦ ?_⟩
    by_cases h0mem : (0 : Fin 2) ∈ J <;> by_cases h1mem : (1 : Fin 2) ∈ J
    · have hJ_univ : J = Finset.univ := by ext i; fin_cases i <;> simp [h0mem, h1mem]
      exact absurd (hJ_univ ▸ hJ) huniv
    · have hJ0 : J = {0} := by ext i; fin_cases i <;> simp [h0mem, h1mem]
      simp [hJ0, hmod0]
    · have hJ1 : J = {1} := by ext i; fin_cases i <;> simp [h0mem, h1mem]
      simp [hJ1, hmod1]
    · exfalso; obtain ⟨i, hi⟩ := hJne; fin_cases i <;> contradiction
  · simpa [hmod0] using
      inv_hoffmanSubsetModulus_le_hoffmanConstant A (Finset.singleton_nonempty 0) h0

end Witnesses

end LinearProgramming
