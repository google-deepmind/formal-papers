module

public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Gallager Biregular LDPC Configuration-Model Ensemble

This module develops the foundational definitions and combinatorial probability primitives for the
classical Gallager and Richardson--Urbanke $(\ell, r)$-biregular configuration-model LDPC ensemble
over $\mathbb{F}_2$. It defines the socket bijections, half-edge multiplicities, binary
parity-check matrices, half-edge vertex and unique-neighbor expansion, uniform permutation
probability, exact permutation fiber counts for left-kernel events and neighborhood containment,
and the shared binomial, binary-entropy, and geometric tail inequalities used in the companion rank
and expansion concentration modules.

## Main declarations (`InformationTheory.GallagerEnsemble`)

- **Configuration model and parity-check matrix**: `leftSocketEquiv`, `rightSocketEquiv`,
  `checkOf`, `edgeMultiplicity`, `parityCheckMatrix`, `sum_edgeMultiplicity_check`,
  `sum_edgeMultiplicity_var`, `hammingNorm_row_parityCheckMatrix_le`,
  `hammingNorm_col_parityCheckMatrix_le`, `sum_col_parityCheckMatrix`,
  `vecMul_one_parityCheckMatrix_of_even`, `rank_lt_iff_exists_vecMul_eq_zero`,
  `rank_lt_sub_one_iff_exists_vecMul_eq_zero`, `rank_parityCheckMatrix_le_sub_one_of_even`.
- **Half-edge expansion and code expansion**: `rightNeighbors`, `uniqueNeighborChecks`,
  `uniqueNeighborChecks_subset_rightNeighbors`, `IsVertexExpander`, `IsUniqueNeighborExpander`,
  `IsVertexExpander.isUniqueNeighborExpander`, `IsUniqueNeighborExpander.isCodeExpanding`.
- **Uniform ensemble probability and fiber counts**: `prob`, `prob_def`, `prob_nonneg`,
  `prob_le_one`, `prob_compl`, `prob_mono`, `prob_exists_le_sum`, `prob_or_le`,
  `exists_of_prob_not_lt_one`, `evenPoly`, `evenSubsets`, `evenPolyCoeff`,
  `prob_vecMul_parityCheckMatrix_eq_zero`, `prob_rightNeighbors_subset`.
- **Shared binomial, entropy, and geometric tail inequalities**: `choose_le_exp_mul_div_pow`,
  `div_pow_le_choose`, `choose_div_choose_le_div_pow`, `binEntropy_choose_bounds`,
  `sum_pow_le_of_small_ratio`.

## References

* Benedikt Placke, Grace M. Sommers, Nikolas P. Breuckmann, Tibor Rakovszky, Vedika Khemani,
  *Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
  approach from the theory of LDPC codes*, arXiv:2507.13342 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Finset Function
open scoped Matrix Nat

namespace InformationTheory.GallagerEnsemble

/-! ### 1. Configuration Model and Parity-Check Matrix -/

section ConfigModel

/-- Socket bijection indexing the `ℓ` half-edges of each of the `n` variable nodes. -/
def leftSocketEquiv (n ℓ : ℕ) : Fin n × Fin ℓ ≃ Fin (n * ℓ) :=
  finProdFinEquiv

/-- Definitional equality for `leftSocketEquiv`. -/
theorem leftSocketEquiv_def (n ℓ : ℕ) : leftSocketEquiv n ℓ = finProdFinEquiv :=
  rfl

/-- Socket bijection indexing the `r` half-edges of each of the `m` check nodes under the
degree-balance relation `n * ℓ = m * r`. -/
def rightSocketEquiv {n m ℓ r : ℕ} (h : n * ℓ = m * r) : Fin m × Fin r ≃ Fin (n * ℓ) :=
  finProdFinEquiv.trans (finCongr h.symm)

/-- Definitional equality for `rightSocketEquiv`. -/
theorem rightSocketEquiv_def {n m ℓ r : ℕ} (h : n * ℓ = m * r) :
    rightSocketEquiv h = finProdFinEquiv.trans (finCongr h.symm) :=
  rfl

/-- Check node incident to the `j`-th half-edge of variable node `v` under socket matching `π`. -/
def checkOf {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (v : Fin n) (j : Fin ℓ) : Fin m :=
  ((rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))).1

/-- Definitional equality for `checkOf`. -/
theorem checkOf_def {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (v : Fin n) (j : Fin ℓ) :
    checkOf h π v j = ((rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))).1 :=
  rfl

/-- Number of parallel half-edges connecting variable node `v` to check node `c` under `π`. -/
def edgeMultiplicity {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (c : Fin m) (v : Fin n) : ℕ :=
  #(Finset.univ.filter fun j : Fin ℓ ↦ checkOf h π v j = c)

/-- Definitional equality for `edgeMultiplicity`. -/
theorem edgeMultiplicity_def {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (c : Fin m) (v : Fin n) :
    edgeMultiplicity h π c v = #(Finset.univ.filter fun j : Fin ℓ ↦ checkOf h π v j = c) :=
  rfl

/-- Binary parity-check matrix associated with socket matching `π`, reducing edge multiplicities
modulo `2`. -/
def parityCheckMatrix {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ))) :
    Matrix (Fin m) (Fin n) (ZMod 2) :=
  Matrix.of fun c v ↦ (edgeMultiplicity h π c v : ZMod 2)

/-- Entry evaluation of `parityCheckMatrix`. -/
@[simp, grind =]
theorem parityCheckMatrix_apply {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (c : Fin m) (v : Fin n) :
    parityCheckMatrix h π c v = (edgeMultiplicity h π c v : ZMod 2) :=
  rfl

/-- Every variable node has total outgoing half-edge degree `ℓ`. -/
theorem sum_edgeMultiplicity_check {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (v : Fin n) :
    ∑ c : Fin m, edgeMultiplicity h π c v = ℓ := by
  simpa [edgeMultiplicity] using
    (Finset.card_eq_sum_card_fiberwise
      (f := checkOf h π v) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Every check node has total incoming half-edge degree `r`. -/
theorem sum_edgeMultiplicity_var {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (c : Fin m) :
    ∑ v : Fin n, edgeMultiplicity h π c v = r := by
  let e : Fin n × Fin ℓ ≃ Fin m × Fin r :=
    (leftSocketEquiv n ℓ).trans (π.trans (rightSocketEquiv h).symm)
  have hcard : ∑ v : Fin n, edgeMultiplicity h π c v =
      #(Finset.univ.filter fun p : Fin n × Fin ℓ ↦ (e p).1 = c) := by
    simp only [edgeMultiplicity, Finset.card_filter]
    rw [Fintype.sum_prod_type]
    rfl
  rw [hcard]
  trans #(Finset.univ : Finset (Fin r))
  · refine Finset.card_bij (fun p _ ↦ (e p).2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ h2
      have h1 : (e p₁).1 = (e p₂).1 := by
        rw [(Finset.mem_filter.mp hp₁).2, (Finset.mem_filter.mp hp₂).2]
      exact e.injective (Prod.ext h1 h2)
    · intro i _
      refine ⟨e.symm (c, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> simp
  · simp

/-- Every row of `parityCheckMatrix h π` has Hamming weight at most `r`. -/
theorem hammingNorm_row_parityCheckMatrix_le {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (c : Fin m) :
    hammingNorm (parityCheckMatrix h π c) ≤ r := by
  rw [hammingNorm]
  calc #(Finset.univ.filter fun v : Fin n ↦ parityCheckMatrix h π c v ≠ 0)
      = ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ parityCheckMatrix h π c v ≠ 0), 1 := by simp
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ parityCheckMatrix h π c v ≠ 0),
          edgeMultiplicity h π c v := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        have hne : (edgeMultiplicity h π c v : ZMod 2) ≠ 0 := (Finset.mem_filter.mp hv).2
        have hpos : edgeMultiplicity h π c v ≠ 0 := fun h0 ↦ hne (by simp [h0])
        omega
    _ ≤ ∑ v : Fin n, edgeMultiplicity h π c v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = r := sum_edgeMultiplicity_var h π c

/-- Every column of `parityCheckMatrix h π` has Hamming weight at most `ℓ`. -/
theorem hammingNorm_col_parityCheckMatrix_le {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (v : Fin n) :
    hammingNorm (fun c ↦ parityCheckMatrix h π c v) ≤ ℓ := by
  rw [hammingNorm]
  calc #(Finset.univ.filter fun c : Fin m ↦ parityCheckMatrix h π c v ≠ 0)
      = ∑ _c ∈ Finset.univ.filter (fun c : Fin m ↦ parityCheckMatrix h π c v ≠ 0), 1 := by simp
    _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin m ↦ parityCheckMatrix h π c v ≠ 0),
          edgeMultiplicity h π c v := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hne : (edgeMultiplicity h π c v : ZMod 2) ≠ 0 := (Finset.mem_filter.mp hc).2
        have hpos : edgeMultiplicity h π c v ≠ 0 := fun h0 ↦ hne (by simp [h0])
        omega
    _ ≤ ∑ c : Fin m, edgeMultiplicity h π c v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = ℓ := sum_edgeMultiplicity_check h π v

/-- Column sum of `parityCheckMatrix h π` equals `ℓ` modulo `2`. -/
theorem sum_col_parityCheckMatrix {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (v : Fin n) :
    ∑ c : Fin m, parityCheckMatrix h π c v = (ℓ : ZMod 2) := by
  simp only [parityCheckMatrix_apply]
  rw [← Nat.cast_sum, sum_edgeMultiplicity_check h π v]

/-- For even `ℓ`, the all-ones vector lies in the left kernel of `parityCheckMatrix h π`. -/
theorem vecMul_one_parityCheckMatrix_of_even {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (hℓ : Even ℓ) :
    (fun _ : Fin m ↦ (1 : ZMod 2)) ᵥ* parityCheckMatrix h π = 0 := by
  ext v
  simp only [Matrix.vecMul, dotProduct, one_mul, Pi.zero_apply, sum_col_parityCheckMatrix]
  rcases hℓ with ⟨k, rfl⟩
  push_cast
  exact CharTwo.add_self_eq_zero (k : ZMod 2)

private lemma rank_add_finrank_ker_transpose {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    H.rank + Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) = m := by
  have htr : Hᵀ.rank = H.rank := Matrix.rank_transpose H
  have hrn := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  rw [← htr, ← Matrix.finrank_range_mulVecLin]
  exact hrn

/-- A binary `m × n` matrix has rank strictly less than `m` if and only if its left kernel
contains a nonzero binary vector. -/
theorem rank_lt_iff_exists_vecMul_eq_zero {m n : ℕ} (H : Matrix (Fin m) (Fin n) (ZMod 2)) :
    H.rank < m ↔ ∃ y : Fin m → ZMod 2, y ≠ 0 ∧ y ᵥ* H = 0 := by
  have hrn := rank_add_finrank_ker_transpose H
  constructor
  · intro hlt
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) := by omega
    have hne : LinearMap.ker Hᵀ.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    refine ⟨y, hy0, ?_⟩
    rw [← Matrix.mulVec_transpose]
    exact LinearMap.mem_ker.mp hyK
  · rintro ⟨y, hy0, hyH⟩
    have hyK : y ∈ LinearMap.ker Hᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
      exact hyH
    have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨y, hyK⟩, fun h0 ↦ hy0 (congrArg Subtype.val h0)⟩
    omega

/-- When `0 < m` and the all-ones vector lies in the left kernel of `H`, the rank of `H` is
strictly less than `m - 1` if and only if the left kernel contains a vector distinct from both `0`
and the all-ones vector. -/
theorem rank_lt_sub_one_iff_exists_vecMul_eq_zero {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) (ZMod 2)) (hm : 0 < m)
    (h1 : (fun _ : Fin m ↦ (1 : ZMod 2)) ᵥ* H = 0) :
    H.rank < m - 1 ↔
      ∃ y : Fin m → ZMod 2, y ≠ 0 ∧ y ≠ (fun _ : Fin m ↦ (1 : ZMod 2)) ∧ y ᵥ* H = 0 := by
  let ones : Fin m → ZMod 2 := fun _ ↦ 1
  have hones0 : ones ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, hm⟩
    exact one_ne_zero this
  have honesK : ones ∈ LinearMap.ker Hᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    exact h1
  have hspan_le : Submodule.span (ZMod 2) {ones} ≤ LinearMap.ker Hᵀ.mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr honesK)
  have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {ones}) = 1 :=
    finrank_span_singleton hones0
  have hrn := rank_add_finrank_ker_transpose H
  constructor
  · intro hlt
    have hgt : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {ones}) <
        Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) := by omega
    have hlt_sub : Submodule.span (ZMod 2) {ones} < LinearMap.ker Hᵀ.mulVecLin :=
      lt_of_le_of_ne hspan_le fun heq ↦ by rw [heq] at hgt; exact lt_irrefl _ hgt
    obtain ⟨y, hyK, hyS⟩ := exists_mem_notMem_of_lt hlt_sub
    refine ⟨y, ?_, ?_, ?_⟩
    · intro rfl; exact hyS (Submodule.zero_mem _)
    · intro rfl; exact hyS (Submodule.subset_span (Set.mem_singleton _))
    · rw [← Matrix.mulVec_transpose]; exact LinearMap.mem_ker.mp hyK
  · rintro ⟨y, hy0, hy1, hyH⟩
    have hyK : y ∈ LinearMap.ker Hᵀ.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]; exact hyH
    have hyS : y ∉ Submodule.span (ZMod 2) {ones} := by
      intro hmem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc' : c = 0 ∨ c = 1 := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) c
      rcases hc' with rfl | rfl
      · exact hy0 (by rw [← hc, zero_smul])
      · exact hy1 (by rw [← hc, one_smul])
    have hlt_sub : Submodule.span (ZMod 2) {ones} < LinearMap.ker Hᵀ.mulVecLin :=
      lt_of_le_of_ne hspan_le fun heq ↦ hyS (heq.symm ▸ hyK)
    have hgt : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {ones}) <
        Module.finrank (ZMod 2) (LinearMap.ker Hᵀ.mulVecLin) :=
      Submodule.finrank_lt_finrank_of_lt hlt_sub
    omega

/-- When `ℓ` is even and `0 < m`, every parity-check matrix in the `(ℓ, r)`-ensemble has rank at
most `m - 1`, because the all-ones vector lies in its left kernel. -/
theorem rank_parityCheckMatrix_le_sub_one_of_even {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (hℓ : Even ℓ) (hm : 0 < m) :
    (parityCheckMatrix h π).rank ≤ m - 1 := by
  have hlt : (parityCheckMatrix h π).rank < m :=
    (rank_lt_iff_exists_vecMul_eq_zero _).mpr
      ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, hm⟩),
        vecMul_one_parityCheckMatrix_of_even h π hℓ⟩
  omega

end ConfigModel

/-! ### 2. Half-Edge Expansion and Code Expansion -/

section HalfEdgeExpansion

/-- Check nodes incident to at least one half-edge of a variable-node subset `S`. -/
def rightNeighbors {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun c : Fin m ↦ ∃ v ∈ S, ∃ j : Fin ℓ, checkOf h π v j = c

/-- Membership characterization for `rightNeighbors`. -/
@[simp, grind =]
theorem mem_rightNeighbors_iff {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (S : Finset (Fin n)) (c : Fin m) :
    c ∈ rightNeighbors h π S ↔ ∃ v ∈ S, ∃ j : Fin ℓ, checkOf h π v j = c := by
  simp [rightNeighbors]

/-- Check nodes receiving total half-edge multiplicity exactly `1` from `S`. -/
def uniqueNeighborChecks {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun c : Fin m ↦ ∑ v ∈ S, edgeMultiplicity h π c v = 1

/-- Membership characterization for `uniqueNeighborChecks`. -/
@[simp, grind =]
theorem mem_uniqueNeighborChecks_iff {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (S : Finset (Fin n)) (c : Fin m) :
    c ∈ uniqueNeighborChecks h π S ↔ ∑ v ∈ S, edgeMultiplicity h π c v = 1 := by
  simp [uniqueNeighborChecks]

/-- Every unique-neighbor check of `S` belongs to `rightNeighbors h π S`. -/
theorem uniqueNeighborChecks_subset_rightNeighbors {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (S : Finset (Fin n)) :
    uniqueNeighborChecks h π S ⊆ rightNeighbors h π S := by
  intro c hc
  rw [mem_uniqueNeighborChecks_iff] at hc
  rw [mem_rightNeighbors_iff]
  have hne : ∃ v ∈ S, edgeMultiplicity h π c v ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ v ∈ S, edgeMultiplicity h π c v = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨v, hvS, hpos⟩ := hne
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
  exact ⟨v, hvS, j, (Finset.mem_filter.mp hj).2⟩

/-- Half-edge `(δ, γ)`-vertex expansion for a configuration-model matching `π`. -/
def IsVertexExpander {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
      γ * (#S : ℝ) ≤ (#(rightNeighbors h π S) : ℝ)

/-- Definitional equality for `IsVertexExpander`. -/
theorem isVertexExpander_def {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (δ γ : ℝ) :
    IsVertexExpander h π δ γ =
      (0 < δ ∧ 0 < γ ∧
        ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
          γ * (#S : ℝ) ≤ (#(rightNeighbors h π S) : ℝ)) :=
  rfl

/-- Characterization of `IsVertexExpander`. -/
@[grind =]
theorem isVertexExpander_iff {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (δ γ : ℝ) :
    IsVertexExpander h π δ γ ↔
      0 < δ ∧ 0 < γ ∧
        ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
          γ * (#S : ℝ) ≤ (#(rightNeighbors h π S) : ℝ) :=
  Iff.rfl

/-- Half-edge `(δ, γ)`-unique-neighbor expansion for a configuration-model matching `π`. -/
def IsUniqueNeighborExpander {n m ℓ r : ℕ} (h : n * ℓ = m * r) (π : Equiv.Perm (Fin (n * ℓ)))
    (δ γ : ℝ) : Prop :=
  0 < δ ∧ 0 < γ ∧
    ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
      γ * (#S : ℝ) ≤ (#(uniqueNeighborChecks h π S) : ℝ)

/-- Definitional equality for `IsUniqueNeighborExpander`. -/
theorem isUniqueNeighborExpander_def {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (δ γ : ℝ) :
    IsUniqueNeighborExpander h π δ γ =
      (0 < δ ∧ 0 < γ ∧
        ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
          γ * (#S : ℝ) ≤ (#(uniqueNeighborChecks h π S) : ℝ)) :=
  rfl

/-- Characterization of `IsUniqueNeighborExpander`. -/
@[grind =]
theorem isUniqueNeighborExpander_iff {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (π : Equiv.Perm (Fin (n * ℓ))) (δ γ : ℝ) :
    IsUniqueNeighborExpander h π δ γ ↔
      0 < δ ∧ 0 < γ ∧
        ∀ S : Finset (Fin n), (#S : ℝ) ≤ δ * (n : ℝ) →
          γ * (#S : ℝ) ≤ (#(uniqueNeighborChecks h π S) : ℝ) :=
  Iff.rfl

/-- Double-counting reduction from half-edge `(δ, α * ℓ)`-vertex expansion to
`(δ, (2 * α - 1) * ℓ)`-unique-neighbor expansion when `0 < ℓ` and `1 / 2 < α`. -/
theorem IsVertexExpander.isUniqueNeighborExpander {n m ℓ r : ℕ} {h : n * ℓ = m * r}
    {π : Equiv.Perm (Fin (n * ℓ))} {δ α : ℝ} (hℓ : 0 < ℓ) (hα : 1 / 2 < α)
    (hve : IsVertexExpander h π δ (α * (ℓ : ℝ))) :
    IsUniqueNeighborExpander h π δ ((2 * α - 1) * (ℓ : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  refine ⟨hve.1, mul_pos (by linarith) hℓ_pos, fun S hS ↦ ?_⟩
  let deg : Fin m → ℕ := fun c ↦ ∑ v ∈ S, edgeMultiplicity h π c v
  have htotal : ∑ c ∈ rightNeighbors h π S, deg c = ℓ * #S := by
    have hfull : ∑ c : Fin m, deg c = ℓ * #S := by
      calc ∑ c : Fin m, ∑ v ∈ S, edgeMultiplicity h π c v
          = ∑ v ∈ S, ∑ c : Fin m, edgeMultiplicity h π c v := Finset.sum_comm
        _ = ∑ _v ∈ S, ℓ := Finset.sum_congr rfl fun v _ ↦ sum_edgeMultiplicity_check h π v
        _ = ℓ * #S := by simp [mul_comm]
    have hzero : ∑ c ∈ Finset.univ \ rightNeighbors h π S, deg c = 0 := by
      refine Finset.sum_eq_zero fun c hc ↦ Finset.sum_eq_zero fun v hvS ↦ ?_
      have hnmem : c ∉ rightNeighbors h π S := (Finset.mem_sdiff.mp hc).2
      rw [mem_rightNeighbors_iff] at hnmem
      rw [edgeMultiplicity, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hEq
      exact hnmem ⟨v, hvS, j, hEq⟩
    have hsplit := Finset.sum_sdiff (Finset.subset_univ (rightNeighbors h π S)) (f := deg)
    omega
  have hsub : uniqueNeighborChecks h π S ⊆ rightNeighbors h π S :=
    uniqueNeighborChecks_subset_rightNeighbors h π S
  have hpart := Finset.sum_sdiff hsub (f := deg)
  have hu : ∑ c ∈ uniqueNeighborChecks h π S, deg c = #(uniqueNeighborChecks h π S) := by
    calc ∑ c ∈ uniqueNeighborChecks h π S, deg c
        = ∑ _c ∈ uniqueNeighborChecks h π S, 1 :=
          Finset.sum_congr rfl fun c hc ↦ (mem_uniqueNeighborChecks_iff h π S c).mp hc
      _ = #(uniqueNeighborChecks h π S) := by simp
  have hmult : 2 * #(rightNeighbors h π S \ uniqueNeighborChecks h π S) ≤
      ∑ c ∈ rightNeighbors h π S \ uniqueNeighborChecks h π S, deg c := by
    calc 2 * #(rightNeighbors h π S \ uniqueNeighborChecks h π S)
        = ∑ _c ∈ rightNeighbors h π S \ uniqueNeighborChecks h π S, 2 := by simp [mul_comm]
      _ ≤ ∑ c ∈ rightNeighbors h π S \ uniqueNeighborChecks h π S, deg c := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          obtain ⟨hcN, hcU⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨v, hvS, j, hEq⟩ := (mem_rightNeighbors_iff h π S c).mp hcN
          have hpos : 0 < deg c := by
            have hj : 0 < edgeMultiplicity h π c v :=
              Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq⟩⟩
            have hle : edgeMultiplicity h π c v ≤ deg c :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hvS
            omega
          have hne1 : deg c ≠ 1 := fun h1 ↦ hcU ((mem_uniqueNeighborChecks_iff h π S c).mpr h1)
          omega
  have hcard_sdiff : #(rightNeighbors h π S \ uniqueNeighborChecks h π S) =
      #(rightNeighbors h π S) - #(uniqueNeighborChecks h π S) := Finset.card_sdiff_of_subset hsub
  have hcard_le : #(uniqueNeighborChecks h π S) ≤ #(rightNeighbors h π S) :=
    Finset.card_le_card hsub
  have hnat : 2 * #(rightNeighbors h π S) ≤ ℓ * #S + #(uniqueNeighborChecks h π S) := by omega
  have hreal : (2 : ℝ) * (#(rightNeighbors h π S) : ℝ) ≤
      (ℓ : ℝ) * (#S : ℝ) + (#(uniqueNeighborChecks h π S) : ℝ) := by exact_mod_cast hnat
  have hve_bd : α * (ℓ : ℝ) * (#S : ℝ) ≤ (#(rightNeighbors h π S) : ℝ) := hve.2.2 S hS
  linarith

/-- Half-edge `(δ, γ)`-unique-neighbor expansion implies `(δ, γ)`-code expansion of the binary
parity-check matrix `parityCheckMatrix h π`. -/
theorem IsUniqueNeighborExpander.isCodeExpanding {n m ℓ r : ℕ} {h : n * ℓ = m * r}
    {π : Equiv.Perm (Fin (n * ℓ))} {δ γ : ℝ} (hu : IsUniqueNeighborExpander h π δ γ) :
    (parityCheckMatrix h π).IsCodeExpanding δ γ := by
  refine ⟨hu.1, hu.2.1, fun x hx ↦ ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ x v ≠ 0
  have hS_card : #S = hammingNorm x := rfl
  have hS_le : (#S : ℝ) ≤ δ * (n : ℝ) := by
    rw [hS_card]
    simpa [Fintype.card_fin] using hx
  have hsub : uniqueNeighborChecks h π S ⊆
      Finset.univ.filter fun c : Fin m ↦ (parityCheckMatrix h π *ᵥ x) c ≠ 0 := by
    intro c hc
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ c, ?_⟩
    have hmul : (parityCheckMatrix h π *ᵥ x) c = 1 := by
      rw [Matrix.mulVec, dotProduct]
      calc ∑ v : Fin n, parityCheckMatrix h π c v * x v
          = ∑ v ∈ S, parityCheckMatrix h π c v * x v := by
            refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
            intro v _ hvS
            have hx0 : x v = 0 := by
              by_contra hne
              exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne⟩)
            simp [hx0]
        _ = ∑ v ∈ S, (edgeMultiplicity h π c v : ZMod 2) := by
            refine Finset.sum_congr rfl fun v hvS ↦ ?_
            have hne : x v ≠ 0 := (Finset.mem_filter.mp hvS).2
            have hx1 : x v = 1 := by
              generalize x v = b at hne ⊢
              fin_cases b
              · exact absurd rfl hne
              · rfl
            simp [hx1]
        _ = ((∑ v ∈ S, edgeMultiplicity h π c v : ℕ) : ZMod 2) := by rw [Nat.cast_sum]
        _ = 1 := by rw [(mem_uniqueNeighborChecks_iff h π S c).mp hc, Nat.cast_one]
    rw [hmul]
    exact one_ne_zero
  have hle : (#(uniqueNeighborChecks h π S) : ℝ) ≤
      (hammingNorm (parityCheckMatrix h π *ᵥ x) : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hbd := hu.2.2 S hS_le
  rw [hS_card] at hbd
  exact hbd.trans hle

end HalfEdgeExpansion

/-! ### 3. Uniform Permutation Probability and Combinatorial Fiber Counts -/

section UniformProb

/-- Uniform probability of an event `E` over `Equiv.Perm (Fin N)`. -/
noncomputable def prob {N : ℕ} (E : Equiv.Perm (Fin N) → Prop) : ℝ := by
  classical
  exact (#(Finset.univ.filter E) : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ)

/-- Definitional equality for `prob`. -/
theorem prob_def {N : ℕ} (E : Equiv.Perm (Fin N) → Prop) [DecidablePred E] :
    prob E = (#(Finset.univ.filter E) : ℝ) / (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
  classical
  simp only [prob]
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable Finset.univ E _)

/-- `prob E` is nonnegative. -/
theorem prob_nonneg {N : ℕ} (E : Equiv.Perm (Fin N) → Prop) : 0 ≤ prob E := by
  classical
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `prob E` is at most `1`. -/
theorem prob_le_one {N : ℕ} (E : Equiv.Perm (Fin N) → Prop) : prob E ≤ 1 := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos N)
  rw [prob, div_le_one hpos]
  exact_mod_cast Finset.card_filter_le Finset.univ E

/-- Complement law for `prob`. -/
theorem prob_compl {N : ℕ} (E : Equiv.Perm (Fin N) → Prop) :
    prob (fun π ↦ ¬ E π) = 1 - prob E := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hsum : #(Finset.univ.filter E) + #(Finset.univ.filter fun π ↦ ¬ E π) =
      Fintype.card (Equiv.Perm (Fin N)) := by
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset _)) E
  have hreal : (#(Finset.univ.filter E) : ℝ) + (#(Finset.univ.filter fun π ↦ ¬ E π) : ℝ) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℝ) := by exact_mod_cast hsum
  rw [prob_def E, prob_def (fun π ↦ ¬ E π)]
  field_simp [hpos.ne']
  linarith

/-- Monotonicity of uniform permutation probability under event implication. -/
theorem prob_mono {N : ℕ} {E₁ E₂ : Equiv.Perm (Fin N) → Prop}
    (himp : ∀ π, E₁ π → E₂ π) : prob E₁ ≤ prob E₂ := by
  classical
  rw [prob_def E₁, prob_def E₂]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter E₁ ⊆ Finset.univ.filter E₂ := by
    intro π hπ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ π, himp π (Finset.mem_filter.mp hπ).2⟩
  exact_mod_cast Finset.card_le_card hsub

/-- Finite union bound for uniform permutation probability. -/
theorem prob_exists_le_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → Equiv.Perm (Fin N) → Prop) :
    prob (fun π ↦ ∃ i ∈ s, P i π) ≤ ∑ i ∈ s, prob (P i) := by
  classical
  rw [prob_def]
  simp only [prob_def, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (Fintype.card (Equiv.Perm (Fin N))))
  have hsub : Finset.univ.filter (fun π ↦ ∃ i ∈ s, P i π) ⊆
      s.biUnion fun i ↦ Finset.univ.filter (P i) := by
    intro π hπ
    obtain ⟨i, hi, hP⟩ := (Finset.mem_filter.mp hπ).2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hP⟩⟩
  have hcard : #(Finset.univ.filter (fun π ↦ ∃ i ∈ s, P i π)) ≤
      ∑ i ∈ s, #(Finset.univ.filter (P i)) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  exact_mod_cast hcard

/-- Binary union bound for uniform permutation probability. -/
theorem prob_or_le {N : ℕ} (E₁ E₂ : Equiv.Perm (Fin N) → Prop) :
    prob (fun π ↦ E₁ π ∨ E₂ π) ≤ prob E₁ + prob E₂ := by
  have h := prob_exists_le_sum (s := ({true, false} : Finset Bool))
    (P := fun b π ↦ if b then E₁ π else E₂ π)
  refine (prob_mono fun π hπ ↦ ?_).trans (h.trans_eq ?_)
  · rcases hπ with h1 | h2
    · exact ⟨true, by simp, h1⟩
    · exact ⟨false, by simp, h2⟩
  · simp

/-- If the failure probability of an event `E` is strictly less than `1`, then there exists a
permutation satisfying `E`. -/
theorem exists_of_prob_not_lt_one {N : ℕ} {E : Equiv.Perm (Fin N) → Prop}
    (hlt : prob (fun π ↦ ¬ E π) < 1) : ∃ π : Equiv.Perm (Fin N), E π := by
  by_contra hall
  push Not at hall
  have h1 : prob (fun π ↦ ¬ E π) = 1 := by
    have h0 : prob E = 0 := by
      classical
      simp [prob, Finset.filter_eq_empty_iff.mpr fun π _ ↦ hall π]
    rw [prob_compl, h0, sub_zero]
  linarith

/-- Even-degree generating polynomial `p_ℓ(x) = ((1 + x)^ℓ + (1 - x)^ℓ) / 2`. -/
noncomputable def evenPoly (ℓ : ℕ) (x : ℝ) : ℝ :=
  ((1 + x) ^ ℓ + (1 - x) ^ ℓ) / 2

/-- Definitional equality for `evenPoly`. -/
theorem evenPoly_def (ℓ : ℕ) (x : ℝ) : evenPoly ℓ x = ((1 + x) ^ ℓ + (1 - x) ^ ℓ) / 2 :=
  rfl

/-- Collection of `k`-element subsets of `Fin (n * ℓ)` meeting every variable-node fiber
`{v} × Fin ℓ` in an even number of sockets. -/
def evenSubsets (n ℓ k : ℕ) : Finset (Finset (Fin (n * ℓ))) :=
  (Finset.univ : Finset (Fin (n * ℓ))).powersetCard k |>.filter fun A ↦
    ∀ v : Fin n, Even #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A)

/-- Definitional equality for `evenSubsets`. -/
theorem evenSubsets_def (n ℓ k : ℕ) :
    evenSubsets n ℓ k =
      ((Finset.univ : Finset (Fin (n * ℓ))).powersetCard k |>.filter fun A ↦
        ∀ v : Fin n, Even #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A)) :=
  rfl

/-- Membership characterization for `evenSubsets`. -/
@[simp, grind =]
theorem mem_evenSubsets_iff {n ℓ k : ℕ} {A : Finset (Fin (n * ℓ))} :
    A ∈ evenSubsets n ℓ k ↔
      #A = k ∧
        ∀ v : Fin n, Even #(Finset.univ.filter fun j : Fin ℓ ↦ leftSocketEquiv n ℓ (v, j) ∈ A) := by
  simp [evenSubsets]

/-- Number of `k`-element subsets of `Fin (n * ℓ)` meeting every variable-node fiber
`{v} × Fin ℓ` in an even number of sockets (equivalently, the coefficient of `x^k` in
`(evenPoly ℓ x)^n`). -/
def evenPolyCoeff (n ℓ k : ℕ) : ℕ :=
  #(evenSubsets n ℓ k)

/-- Definitional equality for `evenPolyCoeff`. -/
theorem evenPolyCoeff_def (n ℓ k : ℕ) : evenPolyCoeff n ℓ k = #(evenSubsets n ℓ k) :=
  rfl

private lemma card_perm_image_eq {N : ℕ} (A B : Finset (Fin N)) (hcard : #A = #B) :
    #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ A.image π = B) =
      (#A)! * (N - #A)! := by
  classical
  let T := ({x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B}) ×
      ({x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B})
  have hcardT : Fintype.card T = (#A)! * (N - #A)! := by
    have hcA : Fintype.card {x : Fin N // x ∈ A} = #A := Fintype.card_coe A
    have hcB : Fintype.card {y : Fin N // y ∈ B} = #B := Fintype.card_coe B
    have hcAc : Fintype.card {x : Fin N // x ∉ A} = N - #A := by
      have := Fintype.card_subtype_compl (fun x : Fin N ↦ x ∈ A)
      rw [Fintype.card_fin, hcA] at this
      exact this
    have hcBc : Fintype.card {y : Fin N // y ∉ B} = N - #B := by
      have := Fintype.card_subtype_compl (fun y : Fin N ↦ y ∈ B)
      rw [Fintype.card_fin, hcB] at this
      exact this
    have eA : {x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B} :=
      Fintype.equivOfCardEq (hcA.trans (hcard.trans hcB.symm))
    have eAc : {x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B} :=
      Fintype.equivOfCardEq (hcAc.trans (by rw [hcard, hcBc]))
    have h1 : Fintype.card ({x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B}) = (#A)! := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eA.symm), Fintype.card_perm, hcA]
    have h2 : Fintype.card ({x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B}) = (N - #A)! := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eAc.symm), Fintype.card_perm, hcAc]
    rw [Fintype.card_prod, h1, h2]
  rw [← hcardT, ← Finset.card_univ]
  refine (Finset.card_bij
    (fun (p : T) _ ↦ (Equiv.sumCompl (· ∈ A)).symm.trans
      ((Equiv.sumCongr p.1 p.2).trans (Equiv.sumCompl (· ∈ B))))
    ?_ ?_ ?_).symm
  · intro ⟨e₁, e₂⟩ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext y
    simp only [Finset.mem_image, Equiv.trans_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [Equiv.sumCompl_symm_apply_of_pos hx]
    · intro hy
      refine ⟨(e₁.symm ⟨y, hy⟩).val, (e₁.symm ⟨y, hy⟩).property, ?_⟩
      simp [Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨y, hy⟩).property]
  · intro ⟨e₁, e₂⟩ _ ⟨f₁, f₂⟩ _ hEq
    refine Prod.ext (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_)
      (Equiv.ext fun ⟨x, hx⟩ ↦ Subtype.ext ?_)
    · have := Equiv.congr_fun hEq x
      simpa [Equiv.sumCompl_symm_apply_of_pos hx] using this
    · have := Equiv.congr_fun hEq x
      simpa [Equiv.sumCompl_symm_apply_of_neg hx] using this
  · intro π hπ
    have hAB : A.image π = B := (Finset.mem_filter.mp hπ).2
    have hmem : ∀ x, π x ∈ B ↔ x ∈ A := by
      intro x
      rw [← hAB, Finset.mem_image]
      exact ⟨fun ⟨x', hx', hxx'⟩ ↦ π.injective hxx' ▸ hx', fun hx ↦ ⟨x, hx, rfl⟩⟩
    let e₁ : {x : Fin N // x ∈ A} ≃ {y : Fin N // y ∈ B} :=
      { toFun := fun x ↦ ⟨π x.val, (hmem x.val).mpr x.property⟩
        invFun := fun y ↦ ⟨π.symm y.val, (hmem (π.symm y.val)).mp (by simp)⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.val) }
    let e₂ : {x : Fin N // x ∉ A} ≃ {y : Fin N // y ∉ B} :=
      { toFun := fun x ↦ ⟨π x.val, fun hB ↦ x.property ((hmem x.val).mp hB)⟩
        invFun := fun y ↦
          ⟨π.symm y.val, fun hA ↦ y.property (by simpa using (hmem (π.symm y.val)).mpr hA)⟩
        left_inv := fun x ↦ Subtype.ext (π.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (π.apply_symm_apply y.val) }
    refine ⟨(e₁, e₂), Finset.mem_univ _, Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ A
    · simp [e₁, Equiv.sumCompl_symm_apply_of_pos hx]
    · simp [e₂, Equiv.sumCompl_symm_apply_of_neg hx]

private lemma prob_biUnion_image_eq {N : ℕ} (ℱ : Finset (Finset (Fin N))) (B : Finset (Fin N))
    (hcard : ∀ A ∈ ℱ, #A = #B) :
    prob (fun π : Equiv.Perm (Fin N) ↦ ∃ A ∈ ℱ, A.image π = B) =
      (#ℱ : ℝ) / (N.choose #B : ℝ) := by
  classical
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ ∃ A ∈ ℱ, A.image π = B) =
      ℱ.biUnion fun A ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ A.image π = B) := by
    ext π
    simp
  have hdisj : (ℱ : Set (Finset (Fin N))).PairwiseDisjoint
      fun A ↦ Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ A.image π = B) := by
    intro A₁ _ A₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro π h₁ h₂
    have e₁ : A₁.image π = B := (Finset.mem_filter.mp h₁).2
    have e₂ : A₂.image π = B := (Finset.mem_filter.mp h₂).2
    apply hne
    ext x
    have : π x ∈ A₁.image π ↔ π x ∈ A₂.image π := by rw [e₁, e₂]
    simpa [Finset.mem_image, π.injective.eq_iff] using this
  have hcard_eq : #(Finset.univ.filter (fun π : Equiv.Perm (Fin N) ↦ ∃ A ∈ ℱ, A.image π = B)) =
      #ℱ * ((#B)! * (N - #B)!) := by
    rw [hfilt, Finset.card_biUnion hdisj]
    calc ∑ A ∈ ℱ, #(Finset.univ.filter fun π : Equiv.Perm (Fin N) ↦ A.image π = B)
        = ∑ _A ∈ ℱ, (#B)! * (N - #B)! := by
          refine Finset.sum_congr rfl fun A hA ↦ ?_
          rw [card_perm_image_eq A B (hcard A hA), hcard A hA]
      _ = #ℱ * ((#B)! * (N - #B)!) := by simp
  have hle : #B ≤ N := by simpa using Finset.card_le_univ B
  have hfact : (#B)! * (N - #B)! * N.choose #B = N ! := by
    rw [← Nat.choose_mul_factorial_mul_factorial hle]
    ring
  have hfactR : ((#B)! : ℝ) * ((N - #B)! : ℝ) * (N.choose #B : ℝ) = (N ! : ℝ) := by
    exact_mod_cast hfact
  have hN_pos : (0 : ℝ) < (N ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hch_pos : (0 : ℝ) < (N.choose #B : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hle)
  rw [prob_def, hcard_eq, Fintype.card_perm, Fintype.card_fin]
  push_cast
  rw [div_eq_div_iff hN_pos.ne' hch_pos.ne']
  nlinarith

/-- Exact probability that a fixed binary check vector `y : Fin m → ZMod 2` of Hamming weight `w`
lies in the left kernel of `parityCheckMatrix h π`. -/
theorem prob_vecMul_parityCheckMatrix_eq_zero {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (y : Fin m → ZMod 2) :
    prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ y ᵥ* parityCheckMatrix h π = 0) =
      (evenPolyCoeff n ℓ (r * hammingNorm y) : ℝ) /
        ((m * r).choose (r * hammingNorm y) : ℝ) := by
  let Ty : Finset (Fin m) := Finset.univ.filter fun c : Fin m ↦ y c ≠ 0
  let By : Finset (Fin (n * ℓ)) :=
    (Ty ×ˢ (Finset.univ : Finset (Fin r))).map (rightSocketEquiv h).toEmbedding
  have hBy_card : #By = r * hammingNorm y := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
    rfl
  have hev : ∀ π : Equiv.Perm (Fin (n * ℓ)),
      (y ᵥ* parityCheckMatrix h π = 0) ↔
        ∃ A ∈ evenSubsets n ℓ (r * hammingNorm y), A.image π = By := by
    intro π
    have hvec : (y ᵥ* parityCheckMatrix h π = 0) ↔
        ∀ v : Fin n, Even #(Finset.univ.filter fun j : Fin ℓ ↦
          π (leftSocketEquiv n ℓ (v, j)) ∈ By) := by
      rw [funext_iff]
      refine forall_congr' fun v ↦ ?_
      have hsum : (y ᵥ* parityCheckMatrix h π) v =
          ((#(Finset.univ.filter fun j : Fin ℓ ↦
            π (leftSocketEquiv n ℓ (v, j)) ∈ By) : ℕ) : ZMod 2) := by
        rw [Matrix.vecMul, dotProduct]
        calc ∑ c : Fin m, y c * parityCheckMatrix h π c v
            = ∑ c ∈ Ty, y c * parityCheckMatrix h π c v := by
              refine (Finset.sum_subset (Finset.subset_univ Ty) ?_).symm
              intro c _ hcT
              have hy0 : y c = 0 := by
                by_contra hne
                exact hcT (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne⟩)
              simp [hy0]
          _ = ∑ c ∈ Ty, (edgeMultiplicity h π c v : ZMod 2) := by
              refine Finset.sum_congr rfl fun c hcT ↦ ?_
              have hne : y c ≠ 0 := (Finset.mem_filter.mp hcT).2
              have hy1 : y c = 1 := by
                generalize y c = b at hne ⊢
                fin_cases b
                · exact absurd rfl hne
                · rfl
              simp [hy1]
          _ = ((∑ c ∈ Ty, edgeMultiplicity h π c v : ℕ) : ZMod 2) := by rw [Nat.cast_sum]
          _ = _ := by
              congr 1
              have hfib : ∑ c ∈ Ty, edgeMultiplicity h π c v =
                  #(Finset.univ.filter fun j : Fin ℓ ↦ checkOf h π v j ∈ Ty) := by
                simp only [edgeMultiplicity, Finset.card_filter]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp [Finset.sum_ite_eq]
              rw [hfib]
              congr 1
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, By, Finset.mem_map,
                Finset.mem_product, Equiv.toEmbedding_apply]
              constructor
              · intro hcT
                let q := (rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))
                exact ⟨q, ⟨hcT, trivial⟩, (rightSocketEquiv h).apply_symm_apply _⟩
              · rintro ⟨⟨c, i⟩, ⟨hcT, _⟩, hEq⟩
                have hq : (c, i) = (rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j))) := by
                  have := congrArg (rightSocketEquiv h).symm hEq
                  simpa using this
                change ((rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))).1 ∈ Ty
                rw [← hq]
                exact hcT
      rw [hsum, Pi.zero_apply, ZMod.natCast_eq_zero_iff_even]
    rw [hvec]
    constructor
    · intro hpar
      refine ⟨By.image π.symm, ?_, ?_⟩
      · rw [mem_evenSubsets_iff]
        refine ⟨by rw [Finset.card_image_of_injective _ π.symm.injective, hBy_card], fun v ↦ ?_⟩
        convert hpar v using 2
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨u, hu, huEq⟩ ↦ by rw [← huEq, π.apply_symm_apply]; exact hu,
          fun hu ↦ ⟨π (leftSocketEquiv n ℓ (v, j)), hu, π.symm_apply_apply _⟩⟩
      · ext u
        simp [Finset.mem_image]
    · rintro ⟨A, hA, hAB⟩ v
      have hpar := (mem_evenSubsets_iff.mp hA).2 v
      convert hpar using 2
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hAB, Finset.mem_image,
        π.injective.eq_iff, exists_eq_right]
  have hcongr : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ y ᵥ* parityCheckMatrix h π = 0) =
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ∃ A ∈ evenSubsets n ℓ (r * hammingNorm y), A.image π = By) := by
    congr 1; funext π; exact propext (hev π)
  rw [hcongr, prob_biUnion_image_eq]
  · rw [hBy_card, ← evenPolyCoeff_def, h]
  · intro A hA
    rw [hBy_card, (mem_evenSubsets_iff.mp hA).1]

/-- Exact probability that the check-node neighborhood `rightNeighbors h π S` is contained in
`T`. -/
theorem prob_rightNeighbors_subset {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (S : Finset (Fin n)) (T : Finset (Fin m)) :
    prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ rightNeighbors h π S ⊆ T) =
      ((r * #T).choose (ℓ * #S) : ℝ) / ((n * ℓ).choose (ℓ * #S) : ℝ) := by
  let AS : Finset (Fin (n * ℓ)) :=
    (S ×ˢ (Finset.univ : Finset (Fin ℓ))).map (leftSocketEquiv n ℓ).toEmbedding
  let BT : Finset (Fin (n * ℓ)) :=
    (T ×ˢ (Finset.univ : Finset (Fin r))).map (rightSocketEquiv h).toEmbedding
  have hAS : #AS = ℓ * #S := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hBT : #BT = r * #T := by
    rw [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hev : ∀ π : Equiv.Perm (Fin (n * ℓ)),
      (rightNeighbors h π S ⊆ T) ↔ ∃ C ∈ BT.powersetCard #AS, AS.image π = C := by
    intro π
    have hsub_iff : (rightNeighbors h π S ⊆ T) ↔ AS.image π ⊆ BT := by
      constructor
      · intro hsub u hu
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨⟨v, j⟩, hvj, rfl⟩ := Finset.mem_map.mp hx
        have hvS : v ∈ S := (Finset.mem_product.mp hvj).1
        have hcT : checkOf h π v j ∈ T :=
          hsub ((mem_rightNeighbors_iff h π S _).mpr ⟨v, hvS, j, rfl⟩)
        let q := (rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))
        exact Finset.mem_map.mpr ⟨q, Finset.mem_product.mpr ⟨hcT, Finset.mem_univ _⟩,
          (rightSocketEquiv h).apply_symm_apply _⟩
      · intro hsub c hc
        obtain ⟨v, hvS, j, rfl⟩ := (mem_rightNeighbors_iff h π S c).mp hc
        have hx : leftSocketEquiv n ℓ (v, j) ∈ AS :=
          Finset.mem_map.mpr ⟨(v, j), Finset.mem_product.mpr ⟨hvS, Finset.mem_univ _⟩, rfl⟩
        have hu : π (leftSocketEquiv n ℓ (v, j)) ∈ BT := hsub (Finset.mem_image_of_mem π hx)
        obtain ⟨⟨c', i⟩, hc'i, hEq⟩ := Finset.mem_map.mp hu
        have hc'T : c' ∈ T := (Finset.mem_product.mp hc'i).1
        have hq : (c', i) = (rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j))) := by
          have := congrArg (rightSocketEquiv h).symm hEq
          simpa using this
        change ((rightSocketEquiv h).symm (π (leftSocketEquiv n ℓ (v, j)))).1 ∈ T
        rw [← hq]
        exact hc'T
    rw [hsub_iff]
    constructor
    · intro hsub
      exact ⟨AS.image π,
        Finset.mem_powersetCard.mpr ⟨hsub, Finset.card_image_of_injective _ π.injective⟩, rfl⟩
    · rintro ⟨C, hC, hEq⟩
      rw [hEq]
      exact (Finset.mem_powersetCard.mp hC).1
  have hcongr : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ rightNeighbors h π S ⊆ T) =
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ ∃ C ∈ BT.powersetCard #AS, AS.image π = C) := by
    congr 1; funext π; exact propext (hev π)
  rw [hcongr]
  have hsym : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ ∃ C ∈ BT.powersetCard #AS, AS.image π = C) =
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ ∃ C ∈ BT.powersetCard #AS, C.image π = AS) := by
    classical
    rw [prob_def, prob_def]
    congr 2
    refine Finset.card_bij (fun π _ ↦ π.symm) ?_ (fun _ _ _ _ hEq ↦ Equiv.symm_bijective.1 hEq) ?_
    · intro π hπ
      obtain ⟨C, hC, hEq⟩ := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, ?_⟩
      ext u; simp [← hEq, Finset.mem_image]
    · intro π hπ
      obtain ⟨C, hC, hEq⟩ := (Finset.mem_filter.mp hπ).2
      refine ⟨π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, C, hC, ?_⟩, π.symm_symm⟩
      ext u; simp [← hEq, Finset.mem_image]
  rw [hsym, prob_biUnion_image_eq]
  · rw [Finset.card_powersetCard, hBT, hAS]
  · intro C hC
    exact (Finset.mem_powersetCard.mp hC).2

end UniformProb

/-! ### 4. Binomial, Binary-Entropy, and Geometric Tail Inequalities -/

section CombinatorialBounds

/-- Standard Stirling-type binomial upper bound `N.choose k ≤ (e * N / k) ^ k` for `1 ≤ k`. -/
theorem choose_le_exp_mul_div_pow {N k : ℕ} (hk : 1 ≤ k) :
    (N.choose k : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by
  have h1 : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k ! : ℝ) := Nat.choose_le_pow_div k N
  have h2 : (k : ℝ) ^ k / (k ! : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (k ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hinv : ((k ! : ℝ))⁻¹ ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one, le_div_iff₀ (pow_pos hk_pos k)]
    rw [div_le_iff₀ hfact_pos] at h2
    rw [inv_mul_le_iff₀ hfact_pos]
    linarith
  calc (N.choose k : ℝ)
      ≤ (N : ℝ) ^ k * ((k ! : ℝ))⁻¹ := by rw [div_eq_mul_inv] at h1; exact h1
    _ ≤ (N : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg (Nat.cast_nonneg N) k)
    _ = (Real.exp 1 * (N : ℝ) / (k : ℝ)) ^ k := by rw [← mul_pow]; ring

/-- Elementary binomial lower bound `(N / k) ^ k ≤ N.choose k` for `1 ≤ k ≤ N`. -/
theorem div_pow_le_choose {N k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ N) :
    ((N : ℝ) / (k : ℝ)) ^ k ≤ (N.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdesc : (N.choose k : ℝ) =
      (∏ j ∈ Finset.range k, ((N - j : ℕ) : ℝ)) / (∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ)) := by
    have h1 : (N.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((N - j : ℕ) : ℝ) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have h2 : (k ! : ℝ) = ∏ j ∈ Finset.range k, ((k - j : ℕ) : ℝ) := by
      rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    rw [← h1, ← h2, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos k)).ne']
  rw [hdesc, ← Finset.prod_div_distrib]
  calc ((N : ℝ) / (k : ℝ)) ^ k
      = ∏ _j ∈ Finset.range k, ((N : ℝ) / (k : ℝ)) := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range k, ((N - j : ℕ) : ℝ) / ((k - j : ℕ) : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg k))
          fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        have hkj_pos : (0 : ℝ) < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hk_pos hkj_pos]
        have hnat : N * (k - j) ≤ (N - j) * k := by
          zify [show j ≤ k by omega, show j ≤ N by omega]; nlinarith
        exact_mod_cast hnat

/-- Hypergeometric ratio upper bound `a.choose k / b.choose k ≤ (a / b) ^ k` for `a ≤ b` and
`0 < b`. -/
theorem choose_div_choose_le_div_pow {a b k : ℕ} (hab : a ≤ b) (hb : 0 < b) :
    (a.choose k : ℝ) / (b.choose k : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ k := by
  by_cases hka : a < k
  · rw [Nat.choose_eq_zero_of_lt hka, Nat.cast_zero, zero_div]; positivity
  · push Not at hka
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hdesc : (a.choose k : ℝ) / (b.choose k : ℝ) =
        (∏ j ∈ Finset.range k, ((a - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range k, ((b - j : ℕ) : ℝ)) := by
      have ha1 : (a.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((a - j : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hb1 : (b.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((b - j : ℕ) : ℝ) := by
        rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hkf : (k ! : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos k)).ne'
      rw [← ha1, ← hb1, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      rw [mul_div_mul_left _ _ hkf]
    rw [hdesc, ← Finset.prod_div_distrib]
    calc ∏ j ∈ Finset.range k, ((a - j : ℕ) : ℝ) / ((b - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.range k, ((a : ℝ) / (b : ℝ)) := by
          refine Finset.prod_le_prod₀
            (fun j _ ↦ div_nonneg (Nat.cast_nonneg (a - j)) (Nat.cast_nonneg (b - j)))
            fun j hj ↦ ?_
          have hjk : j < k := Finset.mem_range.mp hj
          have hbj_pos : (0 : ℝ) < ((b - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hbj_pos hb_pos]
          have hnat : (a - j) * b ≤ a * (b - j) := by
            zify [show j ≤ a by omega, show j ≤ b by omega]; nlinarith
          exact_mod_cast hnat
      _ = ((a : ℝ) / (b : ℝ)) ^ k := by rw [Finset.prod_const, Finset.card_range]

private lemma binom_pmf_le_mode {N k j : ℕ} (hk0 : 0 < k) (hkN : k < N) (hjN : j ≤ N) :
    (N.choose j : ℝ) * ((k : ℝ) / (N : ℝ)) ^ j * (1 - (k : ℝ) / (N : ℝ)) ^ (N - j) ≤
      (N.choose k : ℝ) * ((k : ℝ) / (N : ℝ)) ^ k * (1 - (k : ℝ) / (N : ℝ)) ^ (N - k) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_trans hk0 hkN)
  let p : ℝ := (k : ℝ) / (N : ℝ)
  let f : ℕ → ℝ := fun i ↦ (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - i)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr ((div_le_one hN_pos).mpr (Nat.cast_le.mpr hkN.le))
  have h1p_eq : 1 - p = ((N - k : ℕ) : ℝ) / (N : ℝ) := by
    simp only [p]; rw [Nat.cast_sub hkN.le]; field_simp [hN_pos.ne']
  have hstep : ∀ i, i < N →
      f (i + 1) = (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - (i + 1)) *
        (((N - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) * p) ∧
      f i = (N.choose i : ℝ) * p ^ i * (1 - p) ^ (N - (i + 1)) * (1 - p) := by
    intro i hiN
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    have hch : (N.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (N.choose i : ℝ) * ((N - i : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N i
    have hrat : (N.choose (i + 1) : ℝ) =
        (N.choose i : ℝ) * ((N - i : ℕ) : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      rw [eq_div_iff hi1.ne']; exact hch
    have hsub : (1 - p) ^ (N - i) = (1 - p) ^ (N - (i + 1)) * (1 - p) := by
      rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ]
    exact ⟨by simp only [f, hrat, pow_succ]; ring, by simp only [f, hsub]; ring⟩
  have hstep_up : ∀ i, i < k → f i ≤ f (i + 1) := by
    intro i hik
    obtain ⟨h1, h2⟩ := hstep i (lt_trans hik hkN)
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    rw [h1p_eq, show p = (k : ℝ) / (N : ℝ) from rfl, div_mul_div_comm,
      div_le_div_iff₀ hN_pos (mul_pos hi1 hN_pos)]
    have hnatR : ((N - k : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) ≤ ((N - i : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast (show (N - k) * (i + 1) ≤ (N - i) * k by
        zify [hkN.le, show i ≤ N by omega]; nlinarith)
    nlinarith
  have hstep_dn : ∀ i, k ≤ i → i < N → f (i + 1) ≤ f i := by
    intro i hki hiN
    obtain ⟨h1, h2⟩ := hstep i hiN
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hi1 : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos i)
    rw [h1p_eq, show p = (k : ℝ) / (N : ℝ) from rfl, div_mul_div_comm,
      div_le_div_iff₀ (mul_pos hi1 hN_pos) hN_pos]
    have hnatR : ((N - i : ℕ) : ℝ) * (k : ℝ) ≤ ((N - k : ℕ) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (N - i) * k ≤ (N - k) * (i + 1) by
        zify [hkN.le, show i ≤ N by omega]; nlinarith)
    nlinarith
  change f j ≤ f k
  rcases le_total j k with hjk | hkj
  · have hup : ∀ d, j + d ≤ k → f j ≤ f (j + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep1 : f (j + d) ≤ f (j + (d + 1)) := by
          simpa [Nat.add_assoc] using hstep_up (j + d) (by omega)
        exact (ih (by omega)).trans hstep1
    simpa [Nat.add_sub_of_le hjk] using hup (k - j) (by omega)
  · have hdn : ∀ d, k + d ≤ N → f (k + d) ≤ f k := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hstep1 : f (k + (d + 1)) ≤ f (k + d) := by
          simpa [Nat.add_assoc] using hstep_dn (k + d) (by omega) (by omega)
        exact hstep1.trans (ih (by omega))
    simpa [Nat.add_sub_of_le hkj] using hdn (j - k) (by omega)

/-- Two-sided binary-entropy bounds for binomial coefficients: for `1 ≤ N` and `k ≤ N`,
`(N + 1)⁻¹ * exp (N * H(k / N)) ≤ N.choose k ≤ exp (N * H(k / N))`. -/
theorem binEntropy_choose_bounds {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    ((N : ℝ) + 1)⁻¹ * Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) ≤ (N.choose k : ℝ) ∧
      (N.choose k : ℝ) ≤ Real.exp ((N : ℝ) * Real.binEntropy ((k : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Nat.cast_zero, zero_div, Real.binEntropy_zero, mul_zero, Real.exp_zero, mul_one,
      Nat.choose_zero_right, Nat.cast_one, le_refl, and_true]
    exact inv_le_one_of_one_le₀ (by linarith)
  by_cases hkN : k = N
  · subst hkN
    simp only [div_self hN_pos.ne', Real.binEntropy_one, mul_zero, Real.exp_zero, mul_one,
      Nat.choose_self, Nat.cast_one, le_refl, and_true]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hk_pos_nat : 0 < k := Nat.pos_of_ne_zero hk0
  have hk_lt_N : k < N := lt_of_le_of_ne hk hkN
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
  let p : ℝ := (k : ℝ) / (N : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hN_pos
  have hp1 : 0 < 1 - p := by
    rw [sub_pos, div_lt_one hN_pos]; exact_mod_cast hk_lt_N
  have hexp_eq : p ^ k * (1 - p) ^ (N - k) = Real.exp (-((N : ℝ) * Real.binEntropy p)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    have hlog : Real.log (p ^ k * (1 - p) ^ (N - k)) =
        -((N : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p))) := by
      rw [Real.log_mul (pow_pos hp0 k).ne' (pow_pos hp1 _).ne', Real.log_pow, Real.log_pow,
        Nat.cast_sub hk]
      have hNp : (N : ℝ) * p = (k : ℝ) := mul_div_cancel₀ (k : ℝ) hN_pos.ne'
      have hN1p : (N : ℝ) * (1 - p) = (N : ℝ) - (k : ℝ) := by linarith
      calc (k : ℝ) * Real.log p + ((N : ℝ) - (k : ℝ)) * Real.log (1 - p)
          = (N : ℝ) * p * Real.log p + (N : ℝ) * (1 - p) * Real.log (1 - p) := by rw [hNp, hN1p]
        _ = -((N : ℝ) * (-p * Real.log p + -(1 - p) * Real.log (1 - p))) := by ring
    rw [← hlog, Real.exp_log (mul_pos (pow_pos hp0 k) (pow_pos hp1 _))]
  have hbinom : ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 := by
    calc ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j)
        = ∑ j ∈ Finset.range (N + 1), p ^ j * (1 - p) ^ (N - j) * (N.choose j : ℝ) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (p + (1 - p)) ^ N := (add_pow p (1 - p) N).symm
      _ = 1 := by rw [add_sub_cancel, one_pow]
  have hexp_pos : 0 < Real.exp ((N : ℝ) * Real.binEntropy p) := Real.exp_pos _
  constructor
  · have hsum_le : 1 ≤ ((N : ℝ) + 1) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by
      calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
            hbinom.symm
        _ ≤ ∑ _j ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) :=
            Finset.sum_le_sum fun j hj ↦
              binom_pmf_le_mode hk_pos_nat hk_lt_N (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = ((N : ℝ) + 1) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)) := by simp
    rw [mul_assoc, hexp_eq, Real.exp_neg] at hsum_le
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
    have hmul := mul_le_mul_of_nonneg_right hsum_le hexp_pos.le
    rw [one_mul] at hmul
    have hsimp : ((N : ℝ) + 1) * ((N.choose k : ℝ) * (Real.exp ((N : ℝ) * Real.binEntropy p))⁻¹) *
        Real.exp ((N : ℝ) * Real.binEntropy p) = (N.choose k : ℝ) * ((N : ℝ) + 1) := by
      field_simp [hexp_pos.ne']
    linarith
  · have hsingle : (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 :=
      (Finset.single_le_sum (f := fun j ↦ (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j))
        (fun j _ ↦ by positivity) (Finset.mem_range.mpr (by omega))).trans_eq hbinom
    rw [mul_assoc, hexp_eq, Real.exp_neg] at hsingle
    have hmul := mul_le_mul_of_nonneg_right hsingle hexp_pos.le
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at hmul
    exact hmul

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s₁ ∩ s₂, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg hf
  linarith

/-- Master small-ratio geometric sum bound: if `K, γ, δ > 0` satisfy `K * δ ^ γ ≤ 1 / 2`, then
there exists `C > 0` such that `∑_{s=1}^{⌊δ N⌋} (K * (s / N)^γ)^s ≤ C * N^(-γ)` for all
`N ≥ 1`. -/
theorem sum_pow_le_of_small_ratio {K γ δ : ℝ} (hK : 0 < K) (hγ : 0 < γ) (hδ : 0 < δ)
    (hKδ : K * δ ^ γ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ s ∈ Finset.Icc 1 ⌊δ * (N : ℝ)⌋₊, (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ s ≤
        C * (N : ℝ) ^ (-γ) := by
  let k : ℕ := ⌈2 * (1 + γ)⌉₊
  have hk_ge : 2 * (1 + γ) ≤ (k : ℝ) := Nat.le_ceil _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₃ : ℝ := 2 * δ * (k ! : ℝ) / (Real.log 2) ^ k
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨K + 2 * K ^ 2 + C₃, by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let M : ℕ := ⌊δ * (N : ℝ)⌋₊
  let f : ℕ → ℝ := fun s ↦ (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ s
  have hf_nonneg : ∀ s, 0 ≤ f s := fun s ↦ pow_nonneg (by positivity) s
  have hhalf : ∀ s ∈ Finset.Icc 1 M, K * ((s : ℝ) / (N : ℝ)) ^ γ ≤ 1 / 2 := by
    intro s hs
    have hsM : (s : ℝ) ≤ δ * (N : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2).trans (Nat.floor_le (by positivity))
    have hdiv : (s : ℝ) / (N : ℝ) ≤ δ := (div_le_iff₀ hN_pos).mpr hsM
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hdiv hγ.le) hK.le).trans hKδ
  let S1 : Finset ℕ := (Finset.Icc 1 M).filter fun s : ℕ ↦ s = 1
  let S2 : Finset ℕ := (Finset.Icc 1 M).filter fun s : ℕ ↦ 2 ≤ s ∧ (s : ℝ) ≤ Real.sqrt (N : ℝ)
  let S3 : Finset ℕ := (Finset.Icc 1 M).filter fun s : ℕ ↦ 2 ≤ s ∧ Real.sqrt (N : ℝ) < (s : ℝ)
  have hcover : Finset.Icc 1 M ⊆ S1 ∪ (S2 ∪ S3) := by
    intro s hs
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    by_cases hEq : s = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, hEq⟩)
    · by_cases hsq : (s : ℝ) ≤ Real.sqrt (N : ℝ)
      · exact Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hs, by omega, hsq⟩))
      · push Not at hsq
        exact Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs, by omega, hsq⟩))
  have hsplit : ∑ s ∈ Finset.Icc 1 M, f s ≤
      (∑ s ∈ S1, f s) + (∑ s ∈ S2, f s) + (∑ s ∈ S3, f s) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hcover fun s _ _ ↦ hf_nonneg s
    have h2 := sum_union_le_of_nonneg (s₁ := S1) (s₂ := S2 ∪ S3) (f := f) fun s _ ↦ hf_nonneg s
    have h3 := sum_union_le_of_nonneg (s₁ := S2) (s₂ := S3) (f := f) fun s _ ↦ hf_nonneg s
    linarith
  have hB1 : ∑ s ∈ S1, f s ≤ K * (N : ℝ) ^ (-γ) := by
    have hsub : S1 ⊆ {1} := fun s hs ↦ Finset.mem_singleton.mpr (Finset.mem_filter.mp hs).2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ hf_nonneg s).trans_eq ?_
    simp [f, one_div, Real.inv_rpow hN_pos.le, Real.rpow_neg hN_pos.le]
  have hB2 : ∑ s ∈ S2, f s ≤ (2 * K ^ 2) * (N : ℝ) ^ (-γ) := by
    have hterm : ∀ s ∈ S2, f s ≤ K ^ 2 * (N : ℝ) ^ (-γ) * (1 / 2 : ℝ) ^ (s - 2) := by
      intro s hs
      obtain ⟨hsI, hs2, hsq⟩ := Finset.mem_filter.mp hs
      have hs_eq : s = 2 + (s - 2) := by omega
      have hdiv : (s : ℝ) / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_le_iff₀ hN_pos, Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow]
        have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
        calc (s : ℝ) ≤ Real.sqrt (N : ℝ) := hsq
          _ = (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) := by
              rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne', Real.mul_self_sqrt hN_pos.le]
      have hpow : ((s : ℝ) / (N : ℝ)) ^ γ ≤ (N : ℝ) ^ (-(γ / 2)) := by
        calc ((s : ℝ) / (N : ℝ)) ^ γ
            ≤ ((N : ℝ) ^ (-(1 / 2 : ℝ))) ^ γ := Real.rpow_le_rpow (by positivity) hdiv hγ.le
          _ = (N : ℝ) ^ (-(γ / 2)) := by rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
      have hsq_bd : (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ 2 ≤ K ^ 2 * (N : ℝ) ^ (-γ) := by
        calc (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ 2
            ≤ (K * (N : ℝ) ^ (-(γ / 2))) ^ 2 := by gcongr
          _ = K ^ 2 * ((N : ℝ) ^ (-(γ / 2))) ^ (2 : ℕ) := by ring
          _ = K ^ 2 * (N : ℝ) ^ (-γ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le]
              congr 2; ring
      have htail : (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ (s - 2) ≤ (1 / 2 : ℝ) ^ (s - 2) :=
        pow_le_pow_left₀ (by positivity) (hhalf s hsI) (s - 2)
      calc f s = (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ (2 + (s - 2)) := by simp only [f]; congr 1
        _ = (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ 2 * (K * ((s : ℝ) / (N : ℝ)) ^ γ) ^ (s - 2) :=
            pow_add _ 2 (s - 2)
        _ ≤ (K ^ 2 * (N : ℝ) ^ (-γ)) * (1 / 2 : ℝ) ^ (s - 2) :=
            mul_le_mul hsq_bd htail (by positivity) (by positivity)
    calc ∑ s ∈ S2, f s
        ≤ ∑ s ∈ S2, K ^ 2 * (N : ℝ) ^ (-γ) * (1 / 2 : ℝ) ^ (s - 2) := Finset.sum_le_sum hterm
      _ = K ^ 2 * (N : ℝ) ^ (-γ) * ∑ s ∈ S2, (1 / 2 : ℝ) ^ (s - 2) := by rw [← Finset.mul_sum]
      _ ≤ K ^ 2 * (N : ℝ) ^ (-γ) * 2 := by
          gcongr
          have hsub : S2.image (fun s ↦ s - 2) ⊆ Finset.range (M + 1) := by
            intro j hj
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
            have hsM : s ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
            exact Finset.mem_range.mpr (by omega)
          have hinj : Set.InjOn (fun s : ℕ ↦ s - 2) S2 := by
            intro s₁ hs₁ s₂ hs₂ hEq
            have h1 : 2 ≤ s₁ := (Finset.mem_filter.mp hs₁).2.1
            have h2 : 2 ≤ s₂ := (Finset.mem_filter.mp hs₂).2.1
            dsimp only at hEq; omega
          rw [← Finset.sum_image hinj]
          calc ∑ j ∈ S2.image (fun s ↦ s - 2), (1 / 2 : ℝ) ^ j
              ≤ ∑ j ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ j :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ = ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) :=
                geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (M + 1)
            _ ≤ 2 := by
                have hnn : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
                have hEq : ((1 / 2 : ℝ) ^ (M + 1) - 1) / (1 / 2 - 1) =
                    2 - 2 * (1 / 2 : ℝ) ^ (M + 1) := by ring
                linarith
      _ = (2 * K ^ 2) * (N : ℝ) ^ (-γ) := by ring
  have hB3 : ∑ s ∈ S3, f s ≤ C₃ * (N : ℝ) ^ (-γ) := by
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hexp_bd : Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) ≤
        ((k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-(1 + γ)) := by
      have hpow : (Real.log 2 * Real.sqrt (N : ℝ)) ^ k / (k ! : ℝ) ≤
          Real.exp (Real.log 2 * Real.sqrt (N : ℝ)) :=
        Real.pow_div_factorial_le_exp (Real.log 2 * Real.sqrt (N : ℝ)) (by positivity) k
      have hden_pos : 0 < (Real.log 2 * Real.sqrt (N : ℝ)) ^ k := by positivity
      have hinv : Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) ≤
          (k ! : ℝ) / (Real.log 2 * Real.sqrt (N : ℝ)) ^ k := by
        rw [Real.exp_neg, le_div_iff₀ hden_pos, inv_mul_le_iff₀ (Real.exp_pos _)]
        rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hpow
        linarith
      refine hinv.trans ?_
      rw [mul_pow, div_mul_eq_div_div, div_eq_mul_inv ((k ! : ℝ) / (Real.log 2) ^ k)]
      gcongr
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_neg hN_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hterm : ∀ s ∈ S3, f s ≤ Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) := by
      intro s hs
      obtain ⟨hsI, _, hgt⟩ := Finset.mem_filter.mp hs
      calc f s ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) (hhalf s hsI) s
        _ = Real.exp (-(Real.log 2 * (s : ℝ))) := by
            rw [one_div, ← Real.rpow_natCast, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        _ ≤ Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ s ∈ S3, f s
        ≤ ∑ _s ∈ S3, Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) := Finset.sum_le_sum hterm
      _ = (#S3 : ℝ) * Real.exp (-(Real.log 2 * Real.sqrt (N : ℝ))) := by simp
      _ ≤ (δ * (N : ℝ)) * (((k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-(1 + γ))) := by
          refine mul_le_mul ?_ hexp_bd (Real.exp_pos _).le (by positivity)
          have hcard : #S3 ≤ M := by
            have h1 : #S3 ≤ #(Finset.Icc 1 M) := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at h1; omega
          exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (by positivity))
      _ ≤ C₃ * (N : ℝ) ^ (-γ) := by
          have hN_pow : (N : ℝ) * (N : ℝ) ^ (-(1 + γ)) = (N : ℝ) ^ (-γ) := by
            calc (N : ℝ) * (N : ℝ) ^ (-(1 + γ))
                = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 + γ)) := by rw [Real.rpow_one]
              _ = (N : ℝ) ^ ((1 : ℝ) + -(1 + γ)) := (Real.rpow_add hN_pos _ _).symm
              _ = (N : ℝ) ^ (-γ) := by congr 1; ring
          have h1 : δ * (N : ℝ) * (((k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-(1 + γ))) =
              (δ * (k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-γ) := by rw [← hN_pow]; ring
          rw [h1]
          have hnonneg : 0 ≤ (δ * (k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-γ) := by positivity
          have hC3_eq : C₃ * (N : ℝ) ^ (-γ) =
              2 * ((δ * (k ! : ℝ) / (Real.log 2) ^ k) * (N : ℝ) ^ (-γ)) := by simp only [C₃]; ring
          linarith
  linarith

end CombinatorialBounds

end InformationTheory.GallagerEnsemble
