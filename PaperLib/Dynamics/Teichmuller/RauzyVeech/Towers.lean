module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyConeMeasure
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RauzyGraph

import PaperLib.Dynamics.Teichmuller.IntervalExchange.FirstReturn
import Mathlib.Data.Set.Card

/-!
# Multi-Step Rauzy–Veech Towers, First-Return Projections, and Positive Rauzy Paths

Formalizes multi-step Rauzy–Veech Rokhlin tower heights `Dynamics.rauzyTowerHeightIter`, the
multi-step first-return and Rokhlin tower partition of `Dynamics.ietInterval ℓ`, the first-return
projection `Dynamics.rauzyProj` to the induced interval `ietInterval (rauzyVeechLenIter n π ℓ)`,
orbit-word concatenation and finite tie-free cocycle identities for `Dynamics.rvOrbitWord`,
positive Rauzy paths `Dynamics.IsPositiveRauzyPath`, uniform height-ratio bounds along positive
Rauzy paths (`Dynamics.exists_height_ratio_bound_of_isPositiveRauzyPath`, cf. Viana 2006,
Proposition 4.23), and concrete `Fin 2` positive/negative witnesses.

## Main declarations

* `Dynamics.rauzyTowerHeightIter`, `Dynamics.rauzyTowerHeightIter_zero`,
  `Dynamics.rauzyTowerHeightIter_pos`, `Dynamics.rauzyTowerHeightIter_add`,
  `Dynamics.sum_rauzyTowerHeightIter_mul_lenIter`: multi-step tower heights, cocycle addition
  formula, and total-length / area conservation identity.
* `Dynamics.exists_translation_iterate_ietTopSubinterval_of_forall_lt`,
  `Dynamics.exists_Ico_rokhlinTowerLevelIter_of_forall_lt`,
  `Dynamics.ncard_iterate_subset_ietTopSubinterval_eq_of_forall_lt`,
  `Dynamics.iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt`,
  `Dynamics.iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt`,
  `Dynamics.pairwise_disjoint_rokhlinTowerLevelIter_of_forall_lt`,
  `Dynamics.iUnion_rokhlinTowerLevelIter_of_forall_lt`: multi-step first-return realization,
  level-by-level rigid translations, cocycle entry counts, and Rokhlin tower partition of
  `ietInterval ℓ`.
* `Dynamics.rauzyProj`, `Dynamics.rauzyProj_mem_ietInterval`,
  `Dynamics.exists_lt_rauzyTowerHeightIter_iterate_rauzyProj_eq`,
  `Dynamics.rauzyProj_midpoint_of_image_eq_Ico`: first-return projection `p_n` onto the base
  `ietInterval (rauzyVeechLenIter n π ℓ)` and midpoint preservation.
* `Dynamics.rvOrbitWord_add`, `Dynamics.fvPathPerm_and_mat_rvOrbitWord`,
  `Dynamics.IsPositiveRauzyPath`, `Dynamics.isPositiveRauzyPath_iff_exists_iterate_subset`,
  `Dynamics.exists_height_ratio_bound_of_isPositiveRauzyPath`,
  `Dynamics.exists_height_ratio_bound_for_rauzyPath`: positive Rauzy paths, geometric return
  equivalence, uniform height-ratio bound, and `Fin 2` witnesses.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix

namespace Dynamics

section MatrixAux

private lemma classical_one_eq {𝒜 : Type*} [DecidableEq 𝒜] :
    (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma map_intCast_mul {𝒜 : Type*} [Fintype 𝒜] (A B : Matrix 𝒜 𝒜 ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_one {𝒜 : Type*} [DecidableEq 𝒜] :
    (1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

private lemma iterate_ietMap_swap_iterate_ietMap {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (k : ℕ) (x : ℝ) :
    (ietMap π.swap ℓ)^[k] ((ietMap π ℓ)^[k] x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply (ietMap π.swap ℓ), Function.iterate_succ_apply' (ietMap π ℓ),
      ietMap_swap_ietMap π hℓ ((ietMap π ℓ)^[k] x), ih]

private lemma iterate_swap_comm {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (l r : ℕ) (z : ℝ) :
    (ietMap π.swap ℓ)^[l] ((ietMap π ℓ)^[r] z) =
      (ietMap π ℓ)^[r] ((ietMap π.swap ℓ)^[l] z) := by
  have hstep : ∀ y, (ietMap π.swap ℓ)^[l] (ietMap π ℓ y) =
      ietMap π ℓ ((ietMap π.swap ℓ)^[l] y) := fun y ↦ by
    induction l generalizing y with
    | zero => rfl
    | succ s _ =>
      rw [Function.iterate_succ_apply (ietMap π.swap ℓ) s (ietMap π ℓ y),
        ietMap_swap_ietMap π hℓ y, Function.iterate_succ_apply' (ietMap π.swap ℓ) s y,
        ietMap_ietMap_swap π hℓ]
  induction r generalizing z with
  | zero => rfl
  | succ r ihr =>
    rw [Function.iterate_succ_apply (ietMap π ℓ), ihr, hstep,
      Function.iterate_succ_apply (ietMap π ℓ)]

private lemma bijOn_iterate_ietMap {𝒜 : Type*} [Fintype 𝒜]
    (π : PermPair 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : ∀ γ, 0 ≤ ℓ γ) (k : ℕ) :
    Set.BijOn (ietMap π ℓ)^[k] (ietInterval ℓ) (ietInterval ℓ) := by
  induction k with
  | zero => simpa using Set.bijOn_id (ietInterval ℓ)
  | succ k ih => rw [Function.iterate_succ']; exact (bijOn_ietMap π hℓ).comp ih
end MatrixAux
/-! ### 1. Multi-Step Rauzy–Veech Tower Heights and Total Length Conservation -/
section TowerHeights
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
/-- Height `h^{(n)}_β = ∑_α B(0, n)_{α, β}` of the `n`-step Rauzy–Veech Rokhlin tower over
`ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β`. -/
noncomputable def rauzyTowerHeightIter (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) : ℕ :=
  ∑ α : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β).toNat

/-- Definitional sum formula for `Dynamics.rauzyTowerHeightIter`. -/
lemma rauzyTowerHeightIter_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ n β = ∑ α : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β).toNat := rfl

/-- Integer cast of `rauzyTowerHeightIter π ℓ n β` as the `β`-th column sum of
`rauzyVeechCocycleMatrix 0 n π ℓ`. -/
lemma coe_rauzyTowerHeightIter (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) :
    (rauzyTowerHeightIter π ℓ n β : ℤ) = ∑ α : 𝒜, rauzyVeechCocycleMatrix 0 n π ℓ α β := by
  rw [rauzyTowerHeightIter_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun α _ ↦
    Int.toNat_of_nonneg (rauzyVeechCocycleMatrix_entry_nonneg 0 n π ℓ α β)

/-- Real cast of `rauzyTowerHeightIter π ℓ n β` as the `β`-th column sum of
`rauzyVeechCocycleMatrix 0 n π ℓ`. -/
lemma natCast_real_rauzyTowerHeightIter (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) :
    (rauzyTowerHeightIter π ℓ n β : ℝ) = ∑ α : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β : ℝ) := by
  simpa using congrArg (Int.cast : ℤ → ℝ) (coe_rauzyTowerHeightIter π ℓ n β)

/-- At step `0`, every multi-step Rauzy–Veech tower height equals `1`. -/
@[simp, grind =] lemma rauzyTowerHeightIter_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ 0 β = 1 := by
  classical
  zify
  rw [coe_rauzyTowerHeightIter, rauzyVeechCocycleMatrix_self, classical_one_eq]
  simp [Matrix.one_apply]

omit [Nonempty 𝒜] in
/-- Finite tie-freeness predicate up to step `n` for Rauzy–Veech induction. -/
private def TieFreeLt (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) : Prop :=
  ∀ k < n,
    rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))

private lemma isIrreduciblePermPair_iter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} {n : ℕ}
    (hne : TieFreeLt π ℓ n) : IsIrreduciblePermPair (rauzyVeechPermIter n π ℓ) := by
  induction n with
  | zero => exact hπ
  | succ k ih =>
    rw [rauzyVeechPermIter_succ]
    exact isIrreduciblePermPair_rauzyVeechStep
      (ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)) hm (hne k (Nat.lt_succ_self k))

private lemma one_le_cocycleMatrix_diag_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) {m n : ℕ}
    (hne : TieFreeLt π ℓ n) (α : 𝒜) : 1 ≤ rauzyVeechCocycleMatrix m n π ℓ α α := by
  classical
  induction n with
  | zero =>
    rw [rauzyVeechCocycleMatrix_of_le (Nat.zero_le m), classical_one_eq, Matrix.one_apply_eq]
  | succ k ih =>
    by_cases hkm : k < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hkm), classical_one_eq,
        Matrix.one_apply_eq]
    · have hπk := isIrreduciblePermPair_iter_of_forall_lt hπ hm
        fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
      rw [rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hkm), Matrix.mul_apply]
      have hterm : 1 ≤ rauzyVeechCocycleMatrix m k π ℓ α α * rauzyVeechStepMatrix k π ℓ α α := by
        rw [rauzyVeechStepMatrix_def, rauzyVeechMatrix_diag_eq_one hπk hm, mul_one]
        exact ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
      exact hterm.trans (Finset.single_le_sum (fun γ _ ↦ mul_nonneg
        (rauzyVeechCocycleMatrix_entry_nonneg m k π ℓ α γ)
        (rauzyVeechMatrix_entry_nonneg _ _ γ α)) (Finset.mem_univ α))

/-- Under finite tie-free Rauzy–Veech induction up to step `n`, every tower height satisfies
`1 ≤ rauzyTowerHeightIter π ℓ n β`. -/
theorem rauzyTowerHeightIter_pos_of_forall_lt {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) {n : ℕ}
    (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (β : 𝒜) : 1 ≤ rauzyTowerHeightIter π ℓ n β := by
  have h1 : (1 : ℤ) ≤ ∑ α : 𝒜, rauzyVeechCocycleMatrix 0 n π ℓ α β :=
    (one_le_cocycleMatrix_diag_of_forall_lt hπ hm ℓ hne β).trans
      (Finset.single_le_sum (fun α _ ↦ rauzyVeechCocycleMatrix_entry_nonneg 0 n π ℓ α β)
        (Finset.mem_univ β))
  zify; rw [coe_rauzyTowerHeightIter]; exact h1

/-- Under `IsInfinitelyRauzyInducible π ℓ`, every tower height satisfies
`1 ≤ rauzyTowerHeightIter π ℓ n β`. -/
theorem rauzyTowerHeightIter_pos {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ)
    (β : 𝒜) : 1 ≤ rauzyTowerHeightIter π ℓ n β :=
  rauzyTowerHeightIter_pos_of_forall_lt hπ hm ℓ (fun k _ ↦ hind.2 k) β

/-- Cocycle addition law `h^{m + n}_β = ∑_γ B(m, m + n)_{γ, β} h^m_γ` for multi-step
Rauzy–Veech tower heights. -/
theorem rauzyTowerHeightIter_add (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (m n : ℕ) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ (m + n) β =
      ∑ γ : 𝒜, (rauzyVeechCocycleMatrix m (m + n) π ℓ γ β).toNat *
        rauzyTowerHeightIter π ℓ m γ := by
  zify; rw [coe_rauzyTowerHeightIter,
    ← rauzyVeechCocycleMatrix_mul (Nat.zero_le m) (Nat.le_add_right m n)]
  simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Finset.sum_mul, ← coe_rauzyTowerHeightIter,
    Int.toNat_of_nonneg (rauzyVeechCocycleMatrix_entry_nonneg m (m + n) π ℓ γ β), mul_comm]

/-- Block cocycle transition `h^n_β = ∑_γ B(m, n)_{γ, β} h^m_γ` whenever `m ≤ n`. -/
theorem rauzyTowerHeightIter_eq_sum_cocycle_of_le (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) {m n : ℕ}
    (hmn : m ≤ n) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ n β =
      ∑ γ : 𝒜, (rauzyVeechCocycleMatrix m n π ℓ γ β).toNat * rauzyTowerHeightIter π ℓ m γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; exact rauzyTowerHeightIter_add π ℓ m k β

/-- One-step height recursion `h^{n + 1}_β = ∑_γ (B_n)_{γ, β} h^n_γ`. -/
theorem rauzyTowerHeightIter_succ (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (β : 𝒜) :
    rauzyTowerHeightIter π ℓ (n + 1) β =
      ∑ γ : 𝒜, (rauzyVeechStepMatrix n π ℓ γ β).toNat * rauzyTowerHeightIter π ℓ n γ := by
  simpa [rauzyVeechCocycleMatrix_one_step] using rauzyTowerHeightIter_add π ℓ n 1 β

private lemma cocycle_mulVec_lenIter_of_forall_lt {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} {n : ℕ} (hne : TieFreeLt π ℓ n) :
    IsPosLengthVec ℓ → IsPosLengthVec (rauzyVeechLenIter n π ℓ) ∧
      (rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ rauzyVeechLenIter n π ℓ = ℓ := by
  classical
  intro hℓ
  induction n with
  | zero => exact ⟨hℓ, by rw [rauzyVeechCocycleMatrix_self, rauzyVeechLenIter_zero,
      classical_one_eq, map_intCast_one, Matrix.one_mulVec]⟩
  | succ k ih =>
    have hne_k : TieFreeLt π ℓ k := fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    obtain ⟨hℓk, hveq⟩ := ih hne_k
    have hπk := isIrreduciblePermPair_iter_of_forall_lt hπ hm hne_k
    have hk := hne k (Nat.lt_succ_self k)
    refine ⟨isPosLengthVec_rauzyVeechStep hℓk hk, ?_⟩
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), map_intCast_mul, ← Matrix.mulVec_mulVec,
      rauzyVeechStepMatrix_def, rauzyVeechLenIter_succ,
      rauzyVeechMatrix_mulVec_lengths hπk hm hk, hveq]

/-- **Total-Length / Area Conservation Identity** under finite tie-freeness:
`∑ β, h^{(n)}_β * λ^{(n)}_β = |λ|`. -/
theorem sum_rauzyTowerHeightIter_mul_lenIter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    (∑ β : 𝒜, (rauzyTowerHeightIter π ℓ n β : ℝ) * rauzyVeechLenIter n π ℓ β) =
      ietTotalLength ℓ := by
  have hmul := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).2
  calc (∑ β : 𝒜, (rauzyTowerHeightIter π ℓ n β : ℝ) * rauzyVeechLenIter n π ℓ β)
    _ = ∑ β : 𝒜, (∑ α : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β : ℝ)) *
          rauzyVeechLenIter n π ℓ β :=
        Finset.sum_congr rfl fun β _ ↦ by rw [natCast_real_rauzyTowerHeightIter]
    _ = ∑ β : 𝒜, ∑ α : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β : ℝ) *
          rauzyVeechLenIter n π ℓ β := Finset.sum_congr rfl fun β _ ↦ Finset.sum_mul ..
    _ = ∑ α : 𝒜, ∑ β : 𝒜, (rauzyVeechCocycleMatrix 0 n π ℓ α β : ℝ) *
          rauzyVeechLenIter n π ℓ β := Finset.sum_comm
    _ = ∑ α : 𝒜, ℓ α := Finset.sum_congr rfl fun α _ ↦ by
        have hα := congrFun hmul α; simpa [Matrix.mulVec, dotProduct] using hα
    _ = ietTotalLength ℓ := (ietTotalLength_apply ℓ).symm

/-- **Total-Length / Area Conservation Identity** under `IsInfinitelyRauzyInducible`:
`∑ β, h^{(n)}_β * λ^{(n)}_β = |λ|`. -/
theorem sum_rauzyTowerHeightIter_mul_lenIter {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    (∑ β : 𝒜, (rauzyTowerHeightIter π ℓ n β : ℝ) * rauzyVeechLenIter n π ℓ β) =
      ietTotalLength ℓ :=
  sum_rauzyTowerHeightIter_mul_lenIter_of_forall_lt hπ hm hind.1 (fun k _ ↦ hind.2 k)
end TowerHeights

/-! ### 2. Multi-Step First Return, Rokhlin Towers, and First-Return Projection -/

section MultistepTowers
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]

omit [Nonempty 𝒜] in
private lemma ietTopSubinterval_eq_Ico (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α : 𝒜) :
    ietTopSubinterval π ℓ α = Set.Ico (ietTopLeft π ℓ α) (ietTopLeft π ℓ α + ℓ α) := by
  rw [ietTopSubinterval_def, ← ietTopLeft_def, ← ietTopRight_def, ietTopRight_eq_add]

private lemma coe_rvZeroPerm_bot_apply [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : 𝒜) :
    ((rvZeroPerm π).bot γ : ℕ) =
      if γ = botRightLabel π then (π.bot (topRightLabel π) : ℕ) + 1
      else if (π.bot γ : ℕ) ≤ (π.bot (topRightLabel π) : ℕ) then (π.bot γ : ℕ)
      else (π.bot γ : ℕ) + 1 := by
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hkm : (π.bot (topRightLabel π) : ℕ) + 1 < Fintype.card 𝒜 := by
    have := bot_lt_card_sub_one_iff.mpr hab; omega
  rw [rvZeroPerm_bot_apply]; split_ifs with hγb hle
  · subst hγb; exact coe_rvCycle_last hkm (coe_bot_botRightLabel π)
  · exact coe_rvCycle_of_le hle
  · have hltm : (π.bot γ : ℕ) + 1 < Fintype.card 𝒜 := by
      have := bot_lt_card_sub_one_iff.mpr hγb; omega
    exact coe_rvCycle_of_gt_of_lt (by omega) hltm

private lemma bot_subset_typeZero_exact {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hgt : ℓ (botRightLabel π) < ℓ (topRightLabel π)) (β : 𝒜) :
    (β = botRightLabel π → ietBotSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) β ⊆
      ietBotSubinterval π ℓ (topRightLabel π)) ∧
    (β ≠ botRightLabel π →
      ietBotSubinterval (rvZeroPerm π) (rvZeroLen π ℓ) β ⊆ ietBotSubinterval π ℓ β) := by
  classical
  have hab := hπ.topRightLabel_ne_botRightLabel hm
  let k : Fin (Fintype.card 𝒜) := π.bot (topRightLabel π)
  have hb_new : ((rvZeroPerm π).bot (botRightLabel π) : ℕ) = (k : ℕ) + 1 := by
    rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [k]
  refine ⟨fun hβb ↦ ?_, fun hβb ↦ ?_⟩
  · subst hβb
    have hleft : ietTopLeft (rvZeroPerm π).swap (rvZeroLen π ℓ) (botRightLabel π) =
        ietTopLeft π.swap ℓ (topRightLabel π) + (ℓ (topRightLabel π) - ℓ (botRightLabel π)) := by
      rw [ietTopLeft_def, ietTopLeft_def, PermPair.swap_top, PermPair.swap_top]
      have hflt : (Finset.univ.filter fun γ ↦ (rvZeroPerm π).bot γ <
          (rvZeroPerm π).bot (botRightLabel π)) =
          insert (topRightLabel π) (Finset.univ.filter fun γ ↦ π.bot γ < k) := by
        ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.lt_def, hb_new, coe_rvZeroPerm_bot_apply hπ hm γ]
        split_ifs with hγb hle
        · subst hγb; rw [coe_bot_botRightLabel]
          exact ⟨by omega, fun h ↦ h.elim (fun e ↦ (hab.symm e).elim) (by omega)⟩
        · exact ⟨fun _ ↦ (eq_or_lt_of_le hle).imp (fun heq ↦ π.bot.injective (Fin.ext heq)) id,
            fun h ↦ h.elim (fun e ↦ by subst e; change (k : ℕ) < (k : ℕ) + 1; omega) (by omega)⟩
        · exact ⟨by omega, fun h ↦ h.elim (fun e ↦ by subst e; exact (hle le_rfl).elim) (by omega)⟩
      rw [hflt, Finset.sum_insert (by simp [k]), rvZeroLen_topRightLabel, add_comm]
      congr 1; refine Finset.sum_congr rfl fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
      rintro rfl; exact lt_irrefl _ hγ
    rw [← ietTopSubinterval_swap, ← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico,
      ietTopSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hab.symm]
    exact fun x hx ↦ ⟨by linarith [hx.1, hgt], by linarith [hx.2]⟩
  · have hleft : ietTopLeft (rvZeroPerm π).swap (rvZeroLen π ℓ) β = ietTopLeft π.swap ℓ β := by
      rw [ietTopLeft_def, ietTopLeft_def, PermPair.swap_top, PermPair.swap_top]
      by_cases hβle : (π.bot β : ℕ) ≤ (k : ℕ)
      · have hβ_new : ((rvZeroPerm π).bot β : ℕ) = (π.bot β : ℕ) := by
          rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [hβb, hβle, k]
        refine Finset.sum_congr ?_ fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
        · ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, hβ_new,
            coe_rvZeroPerm_bot_apply hπ hm γ]
          split_ifs with hγb
          · subst hγb; rw [coe_bot_botRightLabel]; omega
          · rfl
          · omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ
          rintro rfl; change (k : ℕ) < (π.bot β : ℕ) at hγ; omega
      · have hβ_new : ((rvZeroPerm π).bot β : ℕ) = (π.bot β : ℕ) + 1 := by
          rw [coe_rvZeroPerm_bot_apply hπ hm]; simp [hβb, hβle, k]
        have hflt1 : (Finset.univ.filter fun γ ↦ (rvZeroPerm π).bot γ < (rvZeroPerm π).bot β) =
            insert (topRightLabel π) (insert (botRightLabel π)
              ((Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase (topRightLabel π))) := by
          ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_erase, Fin.lt_def, hβ_new, coe_rvZeroPerm_bot_apply hπ hm γ]
          by_cases hγa : γ = topRightLabel π
          · subst hγa; simp only [hab, ↓reduceIte, le_rfl, true_or, iff_true]
            change (k : ℕ) < _; omega
          · split_ifs with hγb hle
            · subst hγb; exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ by omega⟩
            · simp only [hγa, hγb, false_or, ne_eq, not_false_eq_true, true_and]; omega
            · simp only [hγa, hγb, false_or, ne_eq, not_false_eq_true, true_and]; omega
        have ha_mem : topRightLabel π ∈ Finset.univ.filter fun γ ↦ π.bot γ < π.bot β := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          change (k : ℕ) < _; omega
        have hb_not : botRightLabel π ∉
            (Finset.univ.filter fun γ ↦ π.bot γ < π.bot β).erase (topRightLabel π) := by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
            coe_bot_botRightLabel]; have := (π.bot β).isLt; omega
        rw [hflt1, Finset.sum_insert (by simp [hab]), Finset.sum_insert hb_not,
          rvZeroLen_topRightLabel, rvZeroLen_of_ne π ℓ hab.symm, ← Finset.add_sum_erase _ ℓ ha_mem]
        rw [Finset.sum_congr rfl fun x hx ↦ rvZeroLen_of_ne π ℓ (Finset.ne_of_mem_erase hx)]; ring
    by_cases hβa : β = topRightLabel π
    · subst hβa; rw [← ietTopSubinterval_swap, ← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico,
        ietTopSubinterval_eq_Ico, hleft, rvZeroLen_topRightLabel]
      exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, hℓ (botRightLabel π)]⟩
    · rw [← ietTopSubinterval_swap, ← ietTopSubinterval_swap, ietTopSubinterval_eq_Ico,
        ietTopSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hβa]

private lemma one_step_tower_geometry {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    (hne : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π)) (β : 𝒜) :
    let π' := (rauzyVeechStep π ℓ).1; let ℓ' := (rauzyVeechStep π ℓ).2
    let a := topRightLabel π; let b := botRightLabel π
    (rauzyTowerHeight π ℓ β = 1 → ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ β ∧
      (∀ x ∈ ietTopSubinterval π' ℓ' β, ietMap π ℓ x = ietMap π' ℓ' x)) ∧
    (rauzyTowerHeight π ℓ β = 2 → ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ b ∧
      ∀ x ∈ ietTopSubinterval π' ℓ' β, ietMap π ℓ x = x + ietTranslationVec π ℓ b ∧
        ietMap π ℓ x ∈ ietTopSubinterval π ℓ a ∧ ietMap π ℓ x ∉ ietInterval ℓ' ∧
        ietMap π ℓ (ietMap π ℓ x) = ietMap π' ℓ' x) := by
  intro π' ℓ' a b; have hab := hπ.topRightLabel_ne_botRightLabel hm
  have hℓ' := isPosLengthVec_rauzyVeechStep hℓ hne
  have hsub_base : (rauzyTowerHeight π ℓ β = 1 →
        ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ β) ∧
      (rauzyTowerHeight π ℓ β = 2 → ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ b) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hn0 : ¬ ℓ b < ℓ a := not_lt.mpr hlt.le
      have hsub1 := bot_subset_typeZero_exact hπ.swap hm hℓ (by simpa using hlt) β
      simp only [topRightLabel_swap, botRightLabel_swap, ietBotSubinterval_swap] at hsub1
      have hstep : π' = (rvZeroPerm π.swap).swap ∧ ℓ' = rvZeroLen π.swap ℓ := by
        dsimp only [π', ℓ']; rw [rauzyVeechStep_of_typeOne hlt]; exact ⟨rfl, rfl⟩
      rw [hstep.1, hstep.2]
      refine ⟨fun _ ↦ hsub1.2 fun he ↦ by
          have := rauzyTowerHeight_eq_two (Or.inr ⟨hn0, he⟩); omega,
        fun _ ↦ hsub1.1 <| by
          by_contra hne_a; have := rauzyTowerHeight_eq_one (π := π) (ℓ := ℓ) (β := β)
            (fun hc ↦ hc.elim (fun h ↦ hn0 h.1) (fun h ↦ hne_a h.2)); omega⟩
    · have hstep : π' = rvZeroPerm π ∧ ℓ' = rvZeroLen π ℓ := by
        dsimp only [π', ℓ']; rw [rauzyVeechStep_of_typeZero hgt]; exact ⟨rfl, rfl⟩
      have hleft : ietTopLeft (rvZeroPerm π) (rvZeroLen π ℓ) β = ietTopLeft π ℓ β := by
        rw [ietTopLeft_def, ietTopLeft_def, rvZeroPerm_top]
        refine Finset.sum_congr rfl fun γ hγ ↦ rvZeroLen_of_ne π ℓ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hγ
        rintro rfl; rw [coe_top_topRightLabel] at hγ; have := (π.top β).isLt; omega
      rw [hstep.1, hstep.2]; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
      · by_cases hβa : β = a
        · subst hβa; rw [ietTopSubinterval_eq_Ico, ietTopSubinterval_eq_Ico, hleft,
            rvZeroLen_topRightLabel]; exact fun x hx ↦ ⟨hx.1, by linarith [hx.2, hℓ b]⟩
        · rw [ietTopSubinterval_eq_Ico, ietTopSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hβa]
      · have hβb : β = b := by
          by_contra hne_b; have := rauzyTowerHeight_eq_one (π := π) (ℓ := ℓ) (β := β)
            (fun hc ↦ hc.elim (fun h ↦ hne_b h.2) (fun h ↦ h.1 hgt)); omega
        subst hβb
        rw [ietTopSubinterval_eq_Ico, ietTopSubinterval_eq_Ico, hleft, rvZeroLen_of_ne π ℓ hab.symm]
  refine ⟨fun hh1 ↦ ⟨hsub_base.1 hh1, fun x hx ↦ ?_⟩, fun hh2 ↦ ⟨hsub_base.2 hh2, fun x hx ↦ ?_⟩⟩
  · have hrt := (rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hx).trans hh1
    have hret := iterate_rauzyFirstReturnTime_eq_ietMap hπ hm hℓ hne
      (ietTopSubinterval_subset_ietInterval π' hℓ'.nonneg β hx)
    rwa [hrt, Function.iterate_one] at hret
  · have hxb := hsub_base.2 hh2 hx
    have hrt := (rauzyFirstReturnTime_eq_rauzyTowerHeight hπ hm hℓ hne hx).trans hh2
    have hret := iterate_rauzyFirstReturnTime_eq_ietMap hπ hm hℓ hne
      (ietTopSubinterval_subset_ietInterval π' hℓ'.nonneg β hx)
    rw [hrt, Function.iterate_succ_apply', Function.iterate_one] at hret
    have hnot : ietMap π ℓ x ∉ ietInterval ℓ' := fun hm' ↦ by
      have := rauzyFirstReturnTime_of_mem hm'; omega
    have hTxJ := (bijOn_ietMap π hℓ.nonneg).mapsTo
      (ietTopSubinterval_subset_ietInterval π hℓ.nonneg b hxb)
    have hTx_a : ietMap π ℓ x ∈ ietTopSubinterval π ℓ a := by
      rw [mem_ietInterval_iff] at hTxJ hnot
      have hge := not_lt.mp (not_and.mp hnot hTxJ.1); dsimp only [ℓ'] at hge
      rw [ietTotalLength_rauzyVeechStep hne] at hge
      rw [mem_ietTopSubinterval_iff, ietTopLeft_topRightLabel, ietTopRight_topRightLabel]
      exact ⟨by linarith [min_le_left (ℓ a) (ℓ b)], hTxJ.2⟩
    exact ⟨ietMap_of_mem_ietTopSubinterval hℓ.nonneg hxb, hTx_a, hnot, hret⟩

private lemma cocycle_step_col_entries {π : PermPair 𝒜} (hm : 2 ≤ Fintype.card 𝒜)
    (ℓ : 𝒜 → ℝ) (n : ℕ) (hπ₀ : IsIrreduciblePermPair (rauzyVeechPermIter n π ℓ))
    (hℓ₀_ne : rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)) ≠
      rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ)))
    (α β : 𝒜) :
    let π₀ := rauzyVeechPermIter n π ℓ; let ℓ₀ := rauzyVeechLenIter n π ℓ
    (rauzyTowerHeight π₀ ℓ₀ β = 1 →
      rauzyVeechCocycleMatrix 0 (n + 1) π ℓ α β = rauzyVeechCocycleMatrix 0 n π ℓ α β ∧
      rauzyTowerHeightIter π ℓ (n + 1) β = rauzyTowerHeightIter π ℓ n β) ∧
    (rauzyTowerHeight π₀ ℓ₀ β = 2 →
      rauzyVeechCocycleMatrix 0 (n + 1) π ℓ α β =
        rauzyVeechCocycleMatrix 0 n π ℓ α (botRightLabel π₀) +
          rauzyVeechCocycleMatrix 0 n π ℓ α (topRightLabel π₀) ∧
      rauzyTowerHeightIter π ℓ (n + 1) β =
        rauzyTowerHeightIter π ℓ n (botRightLabel π₀) +
          rauzyTowerHeightIter π ℓ n (topRightLabel π₀)) := by
  classical
  intro π₀ ℓ₀; have hab := hπ₀.topRightLabel_ne_botRightLabel hm
  have hstep_entry : ∀ γ : 𝒜,
      (rauzyTowerHeight π₀ ℓ₀ β = 1 →
        rauzyVeechCocycleMatrix 0 (n + 1) π ℓ γ β = rauzyVeechCocycleMatrix 0 n π ℓ γ β) ∧
      (rauzyTowerHeight π₀ ℓ₀ β = 2 →
        rauzyVeechCocycleMatrix 0 (n + 1) π ℓ γ β =
          rauzyVeechCocycleMatrix 0 n π ℓ γ (botRightLabel π₀) +
            rauzyVeechCocycleMatrix 0 n π ℓ γ (topRightLabel π₀)) := by
    intro γ
    have hmul_eq : ∀ {i j : 𝒜}, i ≠ j → (rauzyVeechCocycleMatrix 0 n π ℓ * elemAddMat i j) γ β =
        if β = j then rauzyVeechCocycleMatrix 0 n π ℓ γ j + rauzyVeechCocycleMatrix 0 n π ℓ γ i
        else rauzyVeechCocycleMatrix 0 n π ℓ γ β := by
      intro i j hij; rw [Matrix.mul_apply]; by_cases hβj : β = j
      · subst hβj; simp only [↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({β, i} : Finset 𝒜))]
        · rw [Finset.sum_pair hij.symm]; simp [elemAddMat_apply, hij, hij.symm]
        · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [elemAddMat_apply, hk.1, hk.2]
      · simp only [hβj, ↓reduceIte]; rw [Finset.sum_eq_single β]
        · simp [elemAddMat_apply, hβj]
        · intro k _ hkβ; simp [elemAddMat_apply, hkβ, hβj]
        · intro h; exact (h (Finset.mem_univ β)).elim
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le n), rauzyVeechStepMatrix_def]
    rcases lt_or_gt_of_ne hℓ₀_ne with hlt | hgt
    · have hn0 : ¬ ℓ₀ (botRightLabel π₀) < ℓ₀ (topRightLabel π₀) := not_lt.mpr hlt.le
      refine ⟨fun hh1 ↦ ?_, fun hh2 ↦ ?_⟩
      · have hne_a : β ≠ topRightLabel π₀ := fun he ↦ by
          have := rauzyTowerHeight_eq_two (π := π₀) (ℓ := ℓ₀) (Or.inr ⟨hn0, he⟩); omega
        change (rauzyVeechCocycleMatrix 0 n π ℓ * rauzyVeechMatrix π₀ ℓ₀) γ β = _
        rw [rauzyVeechMatrix_of_typeOne hlt, hmul_eq hab.symm]
        exact ite_eq_right_iff.mpr fun hc ↦ (hne_a hc).elim
      · have hβa : β = topRightLabel π₀ := by
          by_contra hne_a; have := rauzyTowerHeight_eq_one (π := π₀) (ℓ := ℓ₀) (β := β)
            (fun hc ↦ hc.elim (fun h ↦ hn0 h.1) (fun h ↦ hne_a h.2)); omega
        change (rauzyVeechCocycleMatrix 0 n π ℓ * rauzyVeechMatrix π₀ ℓ₀) γ β = _
        rw [rauzyVeechMatrix_of_typeOne hlt, hmul_eq hab.symm,
          ite_eq_left_iff.mpr fun hc ↦ (hc hβa).elim, add_comm]
    · refine ⟨fun hh1 ↦ ?_, fun hh2 ↦ ?_⟩
      · have hne_b : β ≠ botRightLabel π₀ := fun he ↦ by
          have := rauzyTowerHeight_eq_two (π := π₀) (ℓ := ℓ₀) (Or.inl ⟨hgt, he⟩); omega
        change (rauzyVeechCocycleMatrix 0 n π ℓ * rauzyVeechMatrix π₀ ℓ₀) γ β = _
        rw [rauzyVeechMatrix_of_typeZero hgt, hmul_eq hab]
        exact ite_eq_right_iff.mpr fun hc ↦ (hne_b hc).elim
      · have hβb : β = botRightLabel π₀ := by
          by_contra hne_b; have := rauzyTowerHeight_eq_one (π := π₀) (ℓ := ℓ₀) (β := β)
            (fun hc ↦ hc.elim (fun h ↦ hne_b h.2) (fun h ↦ h.1 hgt)); omega
        change (rauzyVeechCocycleMatrix 0 n π ℓ * rauzyVeechMatrix π₀ ℓ₀) γ β = _
        rw [rauzyVeechMatrix_of_typeZero hgt, hmul_eq hab,
          ite_eq_left_iff.mpr fun hc ↦ (hc hβb).elim]
  refine ⟨fun hh1 ↦ ⟨(hstep_entry α).1 hh1, ?_⟩, fun hh2 ↦ ⟨(hstep_entry α).2 hh2, ?_⟩⟩
  · zify; simp only [coe_rauzyTowerHeightIter]
    exact Finset.sum_congr rfl fun γ _ ↦ (hstep_entry γ).1 hh1
  · zify; simp only [coe_rauzyTowerHeightIter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ ↦ (hstep_entry γ).2 hh2

private lemma multistep_tower_core {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) (n : ℕ)
    (hne : TieFreeLt π ℓ n) :
    let T := ietMap π ℓ; let πn := rauzyVeechPermIter n π ℓ; let ℓn := rauzyVeechLenIter n π ℓ
    let In := ietTopSubinterval πn ℓn; let hn := rauzyTowerHeightIter π ℓ n
    (∀ β j, j < hn β → (∃ δ : ℝ, ∀ x ∈ In β, T^[j] x = x + δ) ∧
      (∃ α : 𝒜, T^[j] '' In β ⊆ ietTopSubinterval π ℓ α)) ∧
    (∀ β, (∀ j, 1 ≤ j → j < hn β → ∀ x ∈ In β, T^[j] x ∉ ietInterval ℓn) ∧
      (∀ x ∈ In β, T^[hn β] x = ietMap πn ℓn x)) ∧
    (∀ α β, Set.ncard {j : ℕ | j < hn β ∧ T^[j] '' In β ⊆ ietTopSubinterval π ℓ α} =
      (rauzyVeechCocycleMatrix 0 n π ℓ α β).toNat) ∧
    ((⋃ (β : 𝒜) (j : Fin (hn β)), T^[j.val] '' In β) = ietInterval ℓ) := by
  classical
  induction n with
  | zero =>
    dsimp only
    simp only [rauzyVeechPermIter_zero, rauzyVeechLenIter_zero, rauzyTowerHeightIter_zero]
    refine ⟨fun β j hj ↦ ?_, fun β ↦ ⟨fun j hj1 hj2 _ _ ↦ by omega, fun x hx ↦ by simp⟩,
      fun α β ↦ ?_, ?_⟩
    · obtain rfl : j = 0 := by omega
      exact ⟨⟨0, fun x _ ↦ by simp⟩, ⟨β, by simp⟩⟩
    · rw [rauzyVeechCocycleMatrix_self, classical_one_eq]; by_cases hαβ : α = β
      · subst hαβ
        have hset : {j : ℕ | j < 1 ∧ (ietMap π ℓ)^[j] '' ietTopSubinterval π ℓ α ⊆
            ietTopSubinterval π ℓ α} = {0} := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          exact ⟨fun ⟨hj, _⟩ ↦ by omega, fun hj ↦ ⟨by omega, by simp [hj]⟩⟩
        rw [hset, Set.ncard_singleton, Matrix.one_apply_eq]; rfl
      · have hne_sub : ¬ ietTopSubinterval π ℓ β ⊆ ietTopSubinterval π ℓ α := fun hsub ↦ by
          have hx : ietTopLeft π ℓ β ∈ ietTopSubinterval π ℓ β := by
            rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith [hℓ β]⟩
          exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓ.nonneg hαβ)
            (hsub hx) hx
        have hset : {j : ℕ | j < 1 ∧ (ietMap π ℓ)^[j] '' ietTopSubinterval π ℓ β ⊆
            ietTopSubinterval π ℓ α} = ∅ := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hj; obtain rfl : j = 0 := by omega
          simpa using hne_sub
        rw [hset, Set.ncard_empty, Matrix.one_apply_ne hαβ]; rfl
    · refine Subset.antisymm (iUnion_subset fun β ↦ iUnion_subset fun j ↦ ?_) fun z hz ↦ ?_
      · have hj0 : j.val = 0 := Nat.lt_one_iff.mp (rauzyTowerHeightIter_zero π ℓ β ▸ j.isLt)
        rw [hj0]; simpa using ietTopSubinterval_subset_ietInterval π hℓ.nonneg β
      · rw [← iUnion_ietTopSubinterval π hℓ.nonneg, mem_iUnion] at hz; rcases hz with ⟨β, hzβ⟩
        exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr
          ⟨⟨0, by rw [rauzyTowerHeightIter_zero]; exact Nat.one_pos⟩, by simpa using hzβ⟩⟩
  | succ k ih =>
    have hne_k : TieFreeLt π ℓ k := fun m hm_lt ↦ hne m (Nat.lt_succ_of_lt hm_lt)
    obtain ⟨ih_tr, ih_ret, ih_cnt, ih_cov⟩ := ih hne_k
    have hπk := isIrreduciblePermPair_iter_of_forall_lt hπ hm hne_k
    have hℓk := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne_k hℓ).1
    have hℓ' := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
    have hnek := hne k (Nat.lt_succ_self k)
    let πk := rauzyVeechPermIter k π ℓ; let ℓk := rauzyVeechLenIter k π ℓ
    let π' := rauzyVeechPermIter (k + 1) π ℓ; let ℓ' := rauzyVeechLenIter (k + 1) π ℓ
    let a := topRightLabel πk; let b := botRightLabel πk
    have hJ'_sub := ietInterval_rauzyVeechStep_subset hℓk hnek
    have hgeom := fun β ↦ one_step_tower_geometry hπk hm hℓk hnek β
    have hcol := fun α β ↦ cocycle_step_col_entries hm ℓ k hπk hnek α β
    have hI'_nonempty : ∀ β, (ietTopSubinterval π' ℓ' β).Nonempty := fun β ↦
      ⟨ietTopLeft π' ℓ' β, by
        rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith [hℓ' β]⟩⟩
    have htr_new : ∀ β j, j < rauzyTowerHeightIter π ℓ (k + 1) β →
        (∃ δ : ℝ, ∀ x ∈ ietTopSubinterval π' ℓ' β, (ietMap π ℓ)^[j] x = x + δ) ∧
        (∃ α : 𝒜, (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ α) := by
      intro β j hj; rcases rauzyTowerHeight_mem_pair πk ℓk β with hh1 | hh2
      · rw [((hcol β β).1 hh1).2] at hj; obtain ⟨hsub, _⟩ := (hgeom β).1 hh1
        obtain ⟨⟨δ, hδ⟩, ⟨α, hα⟩⟩ := ih_tr β j hj
        exact ⟨⟨δ, fun x hx ↦ hδ x (hsub hx)⟩, ⟨α, (Set.image_mono hsub).trans hα⟩⟩
      · rw [((hcol β β).2 hh2).2] at hj
        change j < rauzyTowerHeightIter π ℓ k b + rauzyTowerHeightIter π ℓ k a at hj
        obtain ⟨hsub, hTx⟩ := (hgeom β).2 hh2
        by_cases hjb : j < rauzyTowerHeightIter π ℓ k b
        · obtain ⟨⟨δ, hδ⟩, ⟨α, hα⟩⟩ := ih_tr b j hjb
          exact ⟨⟨δ, fun x hx ↦ hδ x (hsub hx)⟩, ⟨α, (Set.image_mono hsub).trans hα⟩⟩
        · have hj' : j - rauzyTowerHeightIter π ℓ k b < rauzyTowerHeightIter π ℓ k a := by omega
          obtain ⟨⟨δ', hδ'⟩, ⟨α, hα⟩⟩ := ih_tr a (j - rauzyTowerHeightIter π ℓ k b) hj'
          refine ⟨⟨ietTranslationVec πk ℓk b + δ', fun x hx ↦ ?_⟩, ⟨α, ?_⟩⟩
          · rw [show j = (j - rauzyTowerHeightIter π ℓ k b) +
                rauzyTowerHeightIter π ℓ k b by omega, Function.iterate_add_apply,
              (ih_ret b).2 x (hsub hx)]
            have hTx_eq := (hTx x hx).1
            change (ietMap π ℓ)^[j - rauzyTowerHeightIter π ℓ k b] (ietMap πk ℓk x) = _
            rw [hδ' _ (hTx x hx).2.1, hTx_eq]; ring
          · rintro z ⟨x, hx, rfl⟩
            rw [show j = (j - rauzyTowerHeightIter π ℓ k b) +
                rauzyTowerHeightIter π ℓ k b by omega, Function.iterate_add_apply,
              (ih_ret b).2 x (hsub hx)]
            exact hα ⟨ietMap πk ℓk x, (hTx x hx).2.1, rfl⟩
    have hret_new : ∀ β,
        (∀ j, 1 ≤ j → j < rauzyTowerHeightIter π ℓ (k + 1) β →
          ∀ x ∈ ietTopSubinterval π' ℓ' β, (ietMap π ℓ)^[j] x ∉ ietInterval ℓ') ∧
        (∀ x ∈ ietTopSubinterval π' ℓ' β,
          (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ (k + 1) β] x = ietMap π' ℓ' x) := by
      intro β; rcases rauzyTowerHeight_mem_pair πk ℓk β with hh1 | hh2
      · obtain ⟨hsub, hTeq⟩ := (hgeom β).1 hh1; rw [((hcol β β).1 hh1).2]
        refine ⟨fun j hj1 hj2 x hx hm' ↦ (ih_ret β).1 j hj1 hj2 x (hsub hx) (hJ'_sub hm'),
          fun x hx ↦ ((ih_ret β).2 x (hsub hx)).trans (hTeq x hx)⟩
      · obtain ⟨hsub, hTx⟩ := (hgeom β).2 hh2; rw [((hcol β β).2 hh2).2]
        change (∀ j, 1 ≤ j →
            j < rauzyTowerHeightIter π ℓ k b + rauzyTowerHeightIter π ℓ k a →
            ∀ x ∈ ietTopSubinterval π' ℓ' β, (ietMap π ℓ)^[j] x ∉ ietInterval ℓ') ∧
          (∀ x ∈ ietTopSubinterval π' ℓ' β,
            (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ k b + rauzyTowerHeightIter π ℓ k a] x =
              ietMap π' ℓ' x)
        refine ⟨fun j hj1 hj2 x hx ↦ ?_, fun x hx ↦ ?_⟩
        · by_cases hjb : j < rauzyTowerHeightIter π ℓ k b
          · exact fun hm' ↦ (ih_ret b).1 j hj1 hjb x (hsub hx) (hJ'_sub hm')
          · by_cases hjeq : j = rauzyTowerHeightIter π ℓ k b
            · rw [hjeq, (ih_ret b).2 x (hsub hx)]; exact (hTx x hx).2.2.1
            · rw [show j = (j - rauzyTowerHeightIter π ℓ k b) +
                  rauzyTowerHeightIter π ℓ k b by omega, Function.iterate_add_apply,
                (ih_ret b).2 x (hsub hx)]
              exact fun hm' ↦ (ih_ret a).1 _ (by omega) (by omega) _ (hTx x hx).2.1 (hJ'_sub hm')
        · rw [add_comm, Function.iterate_add_apply, (ih_ret b).2 x (hsub hx),
            (ih_ret a).2 _ (hTx x hx).2.1]; exact (hTx x hx).2.2.2
    have hcnt_new : ∀ α β,
        Set.ncard {j : ℕ | j < rauzyTowerHeightIter π ℓ (k + 1) β ∧
          (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ α} =
        (rauzyVeechCocycleMatrix 0 (k + 1) π ℓ α β).toNat := by
      intro α β
      have huniq_sub : ∀ {γ : 𝒜} {S : Set ℝ} {j : ℕ}, S.Nonempty →
          S ⊆ ietTopSubinterval πk ℓk γ → j < rauzyTowerHeightIter π ℓ k γ →
          ((ietMap π ℓ)^[j] '' S ⊆ ietTopSubinterval π ℓ α ↔
            (ietMap π ℓ)^[j] '' ietTopSubinterval πk ℓk γ ⊆ ietTopSubinterval π ℓ α) := by
        intro γ S j ⟨x₀, hx₀⟩ hS hj
        refine ⟨fun hsub ↦ ?_, fun hsub ↦ (Set.image_mono hS).trans hsub⟩
        obtain ⟨α', hα'⟩ := (ih_tr γ j hj).2
        obtain rfl : α = α' := by
          by_contra hne_α
          exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓ.nonneg hne_α)
            (hsub ⟨x₀, hx₀, rfl⟩) (hα' ⟨x₀, hS hx₀, rfl⟩)
        exact hα'
      rcases rauzyTowerHeight_mem_pair πk ℓk β with hh1 | hh2
      · obtain ⟨hsub, _⟩ := (hgeom β).1 hh1
        rw [((hcol α β).1 hh1).1, ((hcol β β).1 hh1).2]
        have heq : {j : ℕ | j < rauzyTowerHeightIter π ℓ k β ∧
            (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ α} =
            {j : ℕ | j < rauzyTowerHeightIter π ℓ k β ∧
              (ietMap π ℓ)^[j] '' ietTopSubinterval πk ℓk β ⊆ ietTopSubinterval π ℓ α} := by
          ext j; simp only [Set.mem_ofPred_eq]
          exact and_congr_right fun hj ↦ huniq_sub (hI'_nonempty β) hsub hj
        rw [heq, ih_cnt α β]
      · obtain ⟨hsub, hTx⟩ := (hgeom β).2 hh2
        rw [((hcol α β).2 hh2).1, ((hcol β β).2 hh2).2]
        change Set.ncard {j : ℕ | j < rauzyTowerHeightIter π ℓ k b + rauzyTowerHeightIter π ℓ k a ∧
            (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ α} =
          (rauzyVeechCocycleMatrix 0 k π ℓ α b + rauzyVeechCocycleMatrix 0 k π ℓ α a).toNat
        let S₁ := {j : ℕ | j < rauzyTowerHeightIter π ℓ k b ∧
          (ietMap π ℓ)^[j] '' ietTopSubinterval πk ℓk b ⊆ ietTopSubinterval π ℓ α}
        let A₂ := {j' : ℕ | j' < rauzyTowerHeightIter π ℓ k a ∧
          (ietMap π ℓ)^[j'] '' ietTopSubinterval πk ℓk a ⊆ ietTopSubinterval π ℓ α}
        let S₂ := (fun j' ↦ rauzyTowerHeightIter π ℓ k b + j') '' A₂
        have hS_eq : {j : ℕ | j < rauzyTowerHeightIter π ℓ k b + rauzyTowerHeightIter π ℓ k a ∧
            (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β ⊆ ietTopSubinterval π ℓ α} =
            S₁ ∪ S₂ := by
          ext j; simp only [Set.mem_ofPred_eq, Set.mem_union, S₁, S₂, Set.mem_image, A₂]
          constructor
          · rintro ⟨hj, hsub_j⟩
            by_cases hjb : j < rauzyTowerHeightIter π ℓ k b
            · exact Or.inl ⟨hjb, (huniq_sub (hI'_nonempty β) hsub hjb).mp hsub_j⟩
            · refine Or.inr ⟨j - rauzyTowerHeightIter π ℓ k b, ⟨by omega, ?_⟩, by omega⟩
              have himg_eq : (ietMap π ℓ)^[j] '' ietTopSubinterval π' ℓ' β =
                  (ietMap π ℓ)^[j - rauzyTowerHeightIter π ℓ k b] ''
                    (ietMap πk ℓk '' ietTopSubinterval π' ℓ' β) := by
                have hsp : j = (j - rauzyTowerHeightIter π ℓ k b) +
                    rauzyTowerHeightIter π ℓ k b := by omega
                ext z; simp only [Set.mem_image]
                refine ⟨fun ⟨x, hx, hx_eq⟩ ↦ ⟨ietMap πk ℓk x, ⟨x, hx, rfl⟩, ?_⟩,
                  fun ⟨y, ⟨x, hx, hy⟩, hy_eq⟩ ↦ ⟨x, hx, ?_⟩⟩
                · rw [← (ih_ret b).2 x (hsub hx), ← Function.iterate_add_apply, ← hsp]; exact hx_eq
                · rw [hsp, Function.iterate_add_apply, (ih_ret b).2 x (hsub hx), hy]; exact hy_eq
              rw [himg_eq] at hsub_j
              have hsub_a : ietMap πk ℓk '' ietTopSubinterval π' ℓ' β ⊆
                  ietTopSubinterval πk ℓk a := fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ (hTx x hx).2.1
              exact (huniq_sub ((hI'_nonempty β).image _) hsub_a (by omega)).mp hsub_j
          · rintro (⟨hjb, hsub_j⟩ | ⟨j', ⟨hj', hsub_j'⟩, rfl⟩)
            · exact ⟨by omega, (huniq_sub (hI'_nonempty β) hsub hjb).mpr hsub_j⟩
            · refine ⟨by omega, ?_⟩; rintro z ⟨x, hx, rfl⟩
              rw [add_comm, Function.iterate_add_apply, (ih_ret b).2 x (hsub hx)]
              exact hsub_j' ⟨ietMap πk ℓk x, (hTx x hx).2.1, rfl⟩
        have hdisj : Disjoint S₁ S₂ := by
          rw [Set.disjoint_left]; rintro j ⟨hj, _⟩ ⟨j', _, rfl⟩; dsimp only [S₁, S₂] at *; omega
        have hfin₁ : S₁.Finite := (Set.finite_lt_nat _).subset fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1
        have hfin₂ : S₂.Finite :=
          ((Set.finite_lt_nat _).subset fun _ h ↦ (Set.mem_ofPred_eq ▸ h).1).image _
        rw [hS_eq, Set.ncard_union_eq hdisj hfin₁ hfin₂, Set.ncard_image_of_injective A₂
          (fun _ _ h ↦ by omega), ih_cnt α b, ih_cnt α a]
        have h1 := rauzyVeechCocycleMatrix_entry_nonneg 0 k π ℓ α b
        have h2 := rauzyVeechCocycleMatrix_entry_nonneg 0 k π ℓ α a; omega
    have hcov_new : (⋃ (β : 𝒜) (j : Fin (rauzyTowerHeightIter π ℓ (k + 1) β)),
        (ietMap π ℓ)^[j.val] '' ietTopSubinterval π' ℓ' β) = ietInterval ℓ := by
      refine Subset.antisymm (iUnion_subset fun β ↦ iUnion_subset fun j ↦ ?_) fun z hz ↦ ?_
      · rintro z ⟨x, hx, rfl⟩
        exact (bijOn_iterate_ietMap π hℓ.nonneg j.val).mapsTo
          (ietInterval_rauzyVeechLenIter_subset_aux hπ hm hℓ (k + 1) hne
            (ietTopSubinterval_subset_ietInterval π' hℓ'.nonneg β hx))
      · rw [← ih_cov, mem_iUnion] at hz; rcases hz with ⟨γ, hz⟩
        rw [mem_iUnion] at hz; rcases hz with ⟨j, x, hxγ, rfl⟩
        by_cases hxJ' : x ∈ ietInterval ℓ'
        · rw [← iUnion_ietTopSubinterval π' hℓ'.nonneg, mem_iUnion] at hxJ'
          rcases hxJ' with ⟨β, hxβ⟩; rcases rauzyTowerHeight_mem_pair πk ℓk β with hh1 | hh2
          · obtain ⟨hsub, _⟩ := (hgeom β).1 hh1
            obtain rfl : γ = β := by
              by_contra hne_γ
              exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval πk hℓk.nonneg hne_γ)
                hxγ (hsub hxβ)
            exact mem_iUnion.mpr ⟨γ, mem_iUnion.mpr
              ⟨⟨j.val, by rw [((hcol γ γ).1 hh1).2]; exact j.isLt⟩, x, hxβ, rfl⟩⟩
          · obtain ⟨hsub, _⟩ := (hgeom β).2 hh2
            obtain rfl : γ = b := by
              by_contra hne_γ
              exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval πk hℓk.nonneg hne_γ)
                hxγ (hsub hxβ)
            exact mem_iUnion.mpr ⟨β, mem_iUnion.mpr
              ⟨⟨j.val, by rw [((hcol β β).2 hh2).2]; exact j.isLt.trans_le (Nat.le_add_right _ _)⟩,
                x, hxβ, rfl⟩⟩
        · have hxJk := ietTopSubinterval_subset_ietInterval πk hℓk.nonneg γ hxγ
          obtain ⟨x', ⟨hx'J', hr2⟩, hx'eq⟩ :=
            (bijOn_ietMap_returnTwo_diff hπk hm hℓk hnek).surjOn ⟨hxJk, hxJ'⟩
          change x' ∈ ietInterval ℓ' at hx'J'
          rw [← iUnion_ietTopSubinterval π' hℓ'.nonneg, mem_iUnion] at hx'J'
          rcases hx'J' with ⟨β, hx'β⟩
          have hh2 : rauzyTowerHeight πk ℓk β = 2 := by
            rw [← rauzyFirstReturnTime_eq_rauzyTowerHeight hπk hm hℓk hnek hx'β, hr2]
          obtain ⟨hsub, hTx⟩ := (hgeom β).2 hh2
          obtain rfl : γ = a := by
            by_contra hne_γ
            exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval πk hℓk.nonneg hne_γ)
              hxγ (hx'eq ▸ (hTx x' hx'β).2.1)
          refine mem_iUnion.mpr ⟨β, mem_iUnion.mpr
            ⟨⟨rauzyTowerHeightIter π ℓ k b + j.val, by
                rw [((hcol β β).2 hh2).2]; exact Nat.add_lt_add_left j.isLt _⟩, x', hx'β, ?_⟩⟩
          have hadd : rauzyTowerHeightIter π ℓ k b + j.val =
              j.val + rauzyTowerHeightIter π ℓ k b := Nat.add_comm _ _
          change (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ k b + j.val] x' = (ietMap π ℓ)^[j.val] x
          rw [hadd, Function.iterate_add_apply, (ih_ret b).2 x' (hsub hx'β), hx'eq]
    exact ⟨htr_new, hret_new, hcnt_new, hcov_new⟩
  where
    rauzyTowerHeight_mem_pair (π₀ : PermPair 𝒜) (ℓ₀ : 𝒜 → ℝ) (β : 𝒜) :
        rauzyTowerHeight π₀ ℓ₀ β = 1 ∨ rauzyTowerHeight π₀ ℓ₀ β = 2 := by
      have h1 := rauzyTowerHeight_pos π₀ ℓ₀ β; have h2 := rauzyTowerHeight_le_two π₀ ℓ₀ β; omega
    ietInterval_rauzyVeechLenIter_subset_aux {π₀ : PermPair 𝒜} (hπ₀ : IsIrreduciblePermPair π₀)
        (hm₀ : 2 ≤ Fintype.card 𝒜) {ℓ₀ : 𝒜 → ℝ} (hℓ₀ : IsPosLengthVec ℓ₀) (m : ℕ)
        (hm_ne : TieFreeLt π₀ ℓ₀ m) :
        ietInterval (rauzyVeechLenIter m π₀ ℓ₀) ⊆ ietInterval ℓ₀ := by
      induction m with
      | zero => exact Subset.rfl
      | succ r ihr =>
        have hr_ne := fun s hs ↦ hm_ne s (Nat.lt_succ_of_lt hs)
        have hℓr := (cocycle_mulVec_lenIter_of_forall_lt hπ₀ hm₀ hr_ne hℓ₀).1
        exact (ietInterval_rauzyVeechStep_subset hℓr (hm_ne r (Nat.lt_succ_self r))).trans
          (ihr hr_ne)

/-- On each tower floor `j < rauzyTowerHeightIter π ℓ n β`, `(ietMap π ℓ)^[j]` acts on
`I^{(n)}_β = ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β` as a
constant translation `x ↦ x + δ`. -/
theorem exists_translation_iterate_ietTopSubinterval_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (β : 𝒜) {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n β) :
    ∃ δ : ℝ, ∀ x ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β,
      (ietMap π ℓ)^[j] x = x + δ :=
  ((multistep_tower_core hπ hm hℓ n hne).1 β j hj).1

/-- Each multi-step Rokhlin tower floor `(ietMap π ℓ)^[j] '' I^{(n)}_β` is a half-open interval
`Set.Ico a (a + λ^{(n)}_β)`. -/
theorem exists_Ico_rokhlinTowerLevelIter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (β : 𝒜) {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n β) :
    ∃ a : ℝ, (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β =
        Set.Ico a (a + rauzyVeechLenIter n π ℓ β) := by
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ hm hℓ hne β hj
  refine ⟨ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β + δ, ?_⟩
  rw [ietTopSubinterval_eq_Ico]; refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro y ⟨x, hx, rfl⟩; rw [hδ x (by rw [ietTopSubinterval_eq_Ico]; exact hx), mem_Ico]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hx : y - δ ∈ Set.Ico (ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β)
        (ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β +
          rauzyVeechLenIter n π ℓ β) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact ⟨y - δ, hx, by rw [hδ (y - δ) (by rw [ietTopSubinterval_eq_Ico]; exact hx)]; ring⟩

/-- Each multi-step tower floor `(ietMap π ℓ)^[j] '' I^{(n)}_β` (`j < h^{(n)}_β`) is contained
in a unique top subinterval `ietTopSubinterval π ℓ α`. -/
theorem existsUnique_ietTopSubinterval_subset_of_iterate_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (β : 𝒜) {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n β) :
    ∃! α : 𝒜, (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ⊆
        ietTopSubinterval π ℓ α := by
  obtain ⟨α, hα⟩ := ((multistep_tower_core hπ hm hℓ n hne).1 β j hj).2
  refine ⟨α, hα, fun α' hα' ↦ ?_⟩
  have hℓn := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
  have hx₀ : ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ∈
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith [hℓn β]⟩
  by_contra hne_α
  exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval π hℓ.nonneg hne_α)
    (hα' ⟨_, hx₀, rfl⟩) (hα ⟨_, hx₀, rfl⟩)

/-- Exact cocycle visit count: the number of indices `0 ≤ j < h^{(n)}_β` for which
`(ietMap π ℓ)^[j] '' I^{(n)}_β ⊆ ietTopSubinterval π ℓ α` equals `B(0, n)_{α, β}`. -/
theorem ncard_iterate_subset_ietTopSubinterval_eq_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (α β : 𝒜) :
    Set.ncard {j : ℕ | j < rauzyTowerHeightIter π ℓ n β ∧
      (ietMap π ℓ)^[j] ''
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ⊆
          ietTopSubinterval π ℓ α} = (rauzyVeechCocycleMatrix 0 n π ℓ α β).toNat :=
  (multistep_tower_core hπ hm hℓ n hne).2.2.1 α β

/-- Existence of a visit `0 ≤ j < h^{(n)}_β` landing in `ietTopSubinterval π ℓ α` is equivalent
to `1 ≤ B(0, n)_{α, β}`. -/
theorem exists_lt_rauzyTowerHeightIter_subset_iff_one_le_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (α β : 𝒜) :
    (∃ j < rauzyTowerHeightIter π ℓ n β, (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ⊆
        ietTopSubinterval π ℓ α) ↔ 1 ≤ rauzyVeechCocycleMatrix 0 n π ℓ α β := by
  let S := {j : ℕ | j < rauzyTowerHeightIter π ℓ n β ∧
    (ietMap π ℓ)^[j] '' ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ⊆
      ietTopSubinterval π ℓ α}
  have hfin : S.Finite := (Set.finite_lt_nat _).subset fun _ h ↦ h.1
  have hcard := ncard_iterate_subset_ietTopSubinterval_eq_of_forall_lt hπ hm hℓ hne α β
  have hnn := rauzyVeechCocycleMatrix_entry_nonneg 0 n π ℓ α β
  change S.ncard = (rauzyVeechCocycleMatrix 0 n π ℓ α β).toNat at hcard
  refine ⟨fun ⟨j, hj, hsub⟩ ↦ ?_, fun h1 ↦ ?_⟩
  · have hpos : 0 < S.ncard := (Set.ncard_pos hfin).mpr ⟨j, hj, hsub⟩; omega
  · have hpos : 0 < S.ncard := by omega
    obtain ⟨j, hj, hsub⟩ := (Set.ncard_pos hfin).mp hpos; exact ⟨j, hj, hsub⟩

/-- First-return minimality: for `1 ≤ j < rauzyTowerHeightIter π ℓ n β` and `x ∈ I^{(n)}_β`,
`(ietMap π ℓ)^[j] x ∉ ietInterval (rauzyVeechLenIter n π ℓ)`. -/
theorem iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    {β : 𝒜} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < rauzyTowerHeightIter π ℓ n β)
    {x : ℝ} (hx : x ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β) :
    (ietMap π ℓ)^[j] x ∉ ietInterval (rauzyVeechLenIter n π ℓ) :=
  ((multistep_tower_core hπ hm hℓ n hne).2.1 β).1 j hj1 hj2 x hx

/-- Multi-step first-return realization: for `x ∈ I^{(n)}_β`,
`(ietMap π ℓ)^[h^{(n)}_β] x = ietMap (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) x`. -/
theorem iterate_rauzyTowerHeightIter_eq_ietMap_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    {β : 𝒜} {x : ℝ}
    (hx : x ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β) :
    (ietMap π ℓ)^[rauzyTowerHeightIter π ℓ n β] x =
      ietMap (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) x :=
  ((multistep_tower_core hπ hm hℓ n hne).2.1 β).2 x hx

/-- Pairwise disjointness of all `n`-step Rokhlin tower levels
`(ietMap π ℓ)^[j] '' I^{(n)}_β` (`β : 𝒜`, `0 ≤ j < h^{(n)}_β`). -/
theorem pairwise_disjoint_rokhlinTowerLevelIter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    Pairwise (Disjoint on fun p : Σ β : 𝒜, Fin (rauzyTowerHeightIter π ℓ n β) ↦
      (ietMap π ℓ)^[(p.2 : ℕ)] ''
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) p.1) := by
  have hℓn := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
  have hJn_sub : ietInterval (rauzyVeechLenIter n π ℓ) ⊆ ietInterval ℓ := by
    induction n with
    | zero => exact Subset.rfl
    | succ r ihr =>
      have hr := fun s hs ↦ hne s (Nat.lt_succ_of_lt hs)
      have hℓr := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hr hℓ).1
      exact (ietInterval_rauzyVeechStep_subset hℓr (hne r (Nat.lt_succ_self r))).trans (ihr hr hℓr)
  rintro ⟨β₁, j₁⟩ ⟨β₂, j₂⟩ hne_p; rw [Function.onFun, Set.disjoint_left]; dsimp only
  rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hz⟩
  have hx₁J := hJn_sub (ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β₁ hx₁)
  have hx₂J := hJn_sub (ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β₂ hx₂)
  rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
  · rw [show (j₂ : ℕ) = (j₁ : ℕ) + ((j₂ : ℕ) - (j₁ : ℕ)) by omega,
      Function.iterate_add_apply] at hz
    have hmemJ := (bijOn_iterate_ietMap π hℓ.nonneg ((j₂ : ℕ) - (j₁ : ℕ))).mapsTo hx₂J
    have hxeq := (bijOn_iterate_ietMap π hℓ.nonneg (j₁ : ℕ)).injOn hmemJ hx₁J hz
    exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ hm hℓ hne
      (by omega) (by have := j₂.isLt; omega) hx₂
      (hxeq.symm ▸ ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β₁ hx₁)
  · rw [heq] at hz
    have hxeq := (bijOn_iterate_ietMap π hℓ.nonneg (j₂ : ℕ)).injOn hx₂J hx₁J hz
    obtain rfl : β₁ = β₂ := by
      by_contra hne_β
      exact Set.disjoint_left.mp (pairwise_disjoint_ietTopSubinterval _ hℓn.nonneg hne_β)
        hx₁ (hxeq ▸ hx₂)
    exact hne_p (Sigma.ext rfl (heq_of_eq (Fin.ext heq)))
  · rw [show (j₁ : ℕ) = (j₂ : ℕ) + ((j₁ : ℕ) - (j₂ : ℕ)) by omega,
      Function.iterate_add_apply] at hz
    have hmemJ := (bijOn_iterate_ietMap π hℓ.nonneg ((j₁ : ℕ) - (j₂ : ℕ))).mapsTo hx₁J
    have hxeq := (bijOn_iterate_ietMap π hℓ.nonneg (j₂ : ℕ)).injOn hx₂J hmemJ hz
    exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ hm hℓ hne
      (by omega) (by have := j₁.isLt; omega) hx₁
      (hxeq ▸ ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β₂ hx₂)

/-- The union of all `n`-step Rokhlin tower levels equals `ietInterval ℓ`. -/
theorem iUnion_rokhlinTowerLevelIter_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    (⋃ (β : 𝒜) (j : Fin (rauzyTowerHeightIter π ℓ n β)),
      (ietMap π ℓ)^[(j : ℕ)] ''
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β) =
      ietInterval ℓ := (multistep_tower_core hπ hm hℓ n hne).2.2.2

/-- First-return projection `p_n(x) = T^{-l}(x)` onto `ietInterval (rauzyVeechLenIter n π ℓ)`,
where `l ≥ 0` is the least nonnegative integer with `T^{-l}(x)` landing in the `n`-th domain. -/
noncomputable def rauzyProj (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  let := Classical.propDecidable
  if h : ∃ l : ℕ, (ietMap π.swap ℓ)^[l] x ∈ ietInterval (rauzyVeechLenIter n π ℓ) then
    (ietMap π.swap ℓ)^[Nat.find h] x
  else x

/-- Definitional formula for `Dynamics.rauzyProj`. -/
lemma rauzyProj_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) (x : ℝ) :
    rauzyProj π ℓ n x = (let := Classical.propDecidable
      if h : ∃ l : ℕ, (ietMap π.swap ℓ)^[l] x ∈ ietInterval (rauzyVeechLenIter n π ℓ) then
        (ietMap π.swap ℓ)^[Nat.find h] x
      else x) := rfl

/-- On `ietInterval (rauzyVeechLenIter n π ℓ)`, `rauzyProj π ℓ n` acts as the identity. -/
lemma rauzyProj_of_mem_ietInterval {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {n : ℕ} {x : ℝ}
    (hx : x ∈ ietInterval (rauzyVeechLenIter n π ℓ)) : rauzyProj π ℓ n x = x := by
  classical
  have hex : ∃ l : ℕ, (ietMap π.swap ℓ)^[l] x ∈ ietInterval (rauzyVeechLenIter n π ℓ) :=
    ⟨0, by simpa using hx⟩
  have h0 : Nat.find hex = 0 := Nat.eq_zero_of_le_zero (Nat.find_le (by simpa using hx))
  rw [rauzyProj_def]; dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hex), h0, Function.iterate_zero, id_eq]

/-- When `x ∈ (ietMap π ℓ)^[j] '' I^{(n)}_β` (`j < h^{(n)}_β`), `rauzyProj π ℓ n x` belongs
to the tower base `I^{(n)}_β`, equals `(ietMap π.swap ℓ)^[j] x`, and satisfies
`(ietMap π ℓ)^[j] (rauzyProj π ℓ n x) = x`. -/
theorem rauzyProj_mem_base_of_mem_level_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    {β : 𝒜} {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n β) {x : ℝ}
    (hx : x ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β) :
    rauzyProj π ℓ n x ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ∧
      (ietMap π.swap ℓ)^[j] x = rauzyProj π ℓ n x ∧
      (ietMap π ℓ)^[j] (rauzyProj π ℓ n x) = x := by
  classical
  obtain ⟨x₀, hx₀, rfl⟩ := hx
  have hℓn := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
  have hinv_j := iterate_ietMap_swap_iterate_ietMap π hℓ.nonneg j x₀
  have hx₀_Jn := ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β hx₀
  have hex : ∃ l : ℕ, (ietMap π.swap ℓ)^[l] ((ietMap π ℓ)^[j] x₀) ∈
      ietInterval (rauzyVeechLenIter n π ℓ) := ⟨j, hinv_j.symm ▸ hx₀_Jn⟩
  have hfind_le : Nat.find hex ≤ j := Nat.find_le (hinv_j.symm ▸ hx₀_Jn)
  have hfind_ge : j ≤ Nat.find hex := by
    by_contra hlt; push Not at hlt
    let l := Nat.find hex; have hl_mem := Nat.find_spec hex
    have heq_l : (ietMap π.swap ℓ)^[l] ((ietMap π ℓ)^[j] x₀) = (ietMap π ℓ)^[j - l] x₀ := by
      have harg : (ietMap π ℓ)^[j] x₀ = (ietMap π ℓ)^[j - l] ((ietMap π ℓ)^[l] x₀) := by
        rw [← Function.iterate_add_apply, show j - l + l = j by omega]
      rw [harg, iterate_swap_comm π hℓ.nonneg, iterate_ietMap_swap_iterate_ietMap π hℓ.nonneg]
    rw [heq_l] at hl_mem
    exact iterate_notMem_ietInterval_of_lt_rauzyTowerHeightIter_of_forall_lt hπ hm hℓ hne
      (by omega) (by omega) hx₀ hl_mem
  have hproj_eq : rauzyProj π ℓ n ((ietMap π ℓ)^[j] x₀) = x₀ := by
    rw [rauzyProj_def]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hex), le_antisymm hfind_le hfind_ge, hinv_j]
  rw [hproj_eq]; exact ⟨hx₀, hinv_j, rfl⟩

/-- `rauzyProj π ℓ n` maps `ietInterval ℓ` into `ietInterval (rauzyVeechLenIter n π ℓ)`. -/
theorem rauzyProj_mem_ietInterval_of_forall_lt {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    {x : ℝ} (hx : x ∈ ietInterval ℓ) :
    rauzyProj π ℓ n x ∈ ietInterval (rauzyVeechLenIter n π ℓ) := by
  rw [← iUnion_rokhlinTowerLevelIter_of_forall_lt hπ hm hℓ hne, mem_iUnion] at hx
  rcases hx with ⟨β, hx⟩; rw [mem_iUnion] at hx; rcases hx with ⟨j, hxj⟩
  have hℓn := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
  exact ietTopSubinterval_subset_ietInterval _ hℓn.nonneg β
    (rauzyProj_mem_base_of_mem_level_of_forall_lt hπ hm hℓ hne j.isLt hxj).1

/-- `rauzyProj π ℓ n` maps `ietInterval ℓ` into `ietInterval (rauzyVeechLenIter n π ℓ)` under
`IsInfinitelyRauzyInducible π ℓ`. -/
theorem rauzyProj_mem_ietInterval {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ)
    {x : ℝ} (hx : x ∈ ietInterval ℓ) :
    rauzyProj π ℓ n x ∈ ietInterval (rauzyVeechLenIter n π ℓ) :=
  rauzyProj_mem_ietInterval_of_forall_lt hπ hm hind.1 (fun k _ ↦ hind.2 k) hx

/-- For every `x ∈ ietInterval ℓ`, there exist `β : 𝒜`, `j < h^{(n)}_β`, and `δ : ℝ` such
that `rauzyProj π ℓ n x ∈ I^{(n)}_β`, `(ietMap π ℓ)^[j] (rauzyProj π ℓ n x) = x`, and
`(ietMap π ℓ)^[j]` translates `I^{(n)}_β` by `δ`. -/
theorem exists_lt_rauzyTowerHeightIter_iterate_rauzyProj_eq {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) {x : ℝ} (hx : x ∈ ietInterval ℓ) :
    ∃ (β : 𝒜) (j : ℕ) (δ : ℝ),
      j < rauzyTowerHeightIter π ℓ n β ∧
      rauzyProj π ℓ n x ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ∧
      (ietMap π ℓ)^[j] (rauzyProj π ℓ n x) = x ∧
      (∀ y ∈ ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β,
        (ietMap π ℓ)^[j] y = y + δ) := by
  have hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) := fun k _ ↦ hind.2 k
  have hx' := hx
  rw [← iUnion_rokhlinTowerLevelIter_of_forall_lt hπ hm hind.1 hne, mem_iUnion] at hx'
  rcases hx' with ⟨β, hx'⟩; rw [mem_iUnion] at hx'; rcases hx' with ⟨j, hxj⟩
  obtain ⟨hp_mem, _, hp_it⟩ :=
    rauzyProj_mem_base_of_mem_level_of_forall_lt hπ hm hind.1 hne j.isLt hxj
  obtain ⟨δ, hδ⟩ :=
    exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ hm hind.1 hne β j.isLt
  exact ⟨β, j.val, δ, j.isLt, hp_mem, hp_it, hδ⟩

/-- Center preservation: if a tower floor `(ietMap π ℓ)^[j] '' I^{(n)}_β` equals
`Set.Ico a (a + λ^{(n)}_β)`, then `rauzyProj π ℓ n` maps the floor midpoint `a + λ^{(n)}_β / 2`
to the base midpoint `ietTopLeft π^{(n)} λ^{(n)} β + λ^{(n)}_β / 2`. -/
theorem rauzyProj_midpoint_of_image_eq_Ico {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    {β : 𝒜} {j : ℕ} (hj : j < rauzyTowerHeightIter π ℓ n β) {a : ℝ}
    (himg : (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β =
        Set.Ico a (a + rauzyVeechLenIter n π ℓ β)) :
    rauzyProj π ℓ n (a + rauzyVeechLenIter n π ℓ β / 2) =
      ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β +
        rauzyVeechLenIter n π ℓ β / 2 := by
  have hℓn := (cocycle_mulVec_lenIter_of_forall_lt hπ hm hne hℓ).1
  have hlen_pos : 0 < rauzyVeechLenIter n π ℓ β := hℓn β
  have hmid_mem : a + rauzyVeechLenIter n π ℓ β / 2 ∈ (ietMap π ℓ)^[j] ''
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
    rw [himg, mem_Ico]; constructor <;> linarith
  obtain ⟨hp_mem, _, hp_it⟩ :=
    rauzyProj_mem_base_of_mem_level_of_forall_lt hπ hm hℓ hne hj hmid_mem
  obtain ⟨δ, hδ⟩ := exists_translation_iterate_ietTopSubinterval_of_forall_lt hπ hm hℓ hne β hj
  have hleft_mem : ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β ∈
      ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add]; exact ⟨le_rfl, by linarith⟩
  have hleft_im : ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β + δ ∈
      Set.Ico a (a + rauzyVeechLenIter n π ℓ β) := by
    rw [← hδ _ hleft_mem, ← himg]; exact ⟨_, hleft_mem, rfl⟩
  have ha_le : a ≤ ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β + δ :=
    hleft_im.1
  have hle_a : ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β + δ ≤ a := by
    by_contra hlt; push Not at hlt
    have ha_mem : a ∈ (ietMap π ℓ)^[j] ''
        ietTopSubinterval (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β := by
      rw [himg, mem_Ico]; exact ⟨le_rfl, by linarith⟩
    rcases ha_mem with ⟨y, hy, hy_eq⟩; rw [hδ y hy] at hy_eq
    rw [mem_ietTopSubinterval_iff] at hy; linarith [hy.1]
  have ha_eq : a = ietTopLeft (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) β + δ :=
    (le_antisymm hle_a ha_le).symm
  rw [hδ _ hp_mem] at hp_it; linarith
end MultistepTowers
/-! ### 3. Orbit Words, Positive Rauzy Paths, and Uniform Height-Ratio Bounds -/
section PositiveRauzyPaths
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
/-- Definitional recursion formula for `Dynamics.rvOrbitWord` at `0`. -/
lemma rvOrbitWord_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rvOrbitWord π ℓ 0 = [] := rfl

/-- Definitional recursion formula for `Dynamics.rvOrbitWord` at `n + 1`. -/
lemma rvOrbitWord_succ (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (n : ℕ) :
    rvOrbitWord π ℓ (n + 1) = rvOrbitWord π ℓ n ++
      [let := Classical.propDecidable
       !(rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ)) <
         rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)))] := rfl

/-- Concatenation law for `rvOrbitWord` under shift `m + k`. -/
lemma rvOrbitWord_add (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (m k : ℕ) :
    rvOrbitWord π ℓ (m + k) =
      rvOrbitWord π ℓ m ++
        rvOrbitWord (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) k := by
  induction k with
  | zero => simp [rvOrbitWord_zero]
  | succ r ih =>
    rw [Nat.add_succ, rvOrbitWord_succ, ih, rvOrbitWord_succ, List.append_assoc]
    congr 2; have h := rauzyVeechIter_add m r π ℓ
    rw [show rauzyVeechPermIter (m + r) π ℓ =
        rauzyVeechPermIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) from
        congrArg Prod.fst h,
      show rauzyVeechLenIter (m + r) π ℓ =
        rauzyVeechLenIter r (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) from
        congrArg Prod.snd h]

/-- Combinatorial path transition and cocycle agreement along `rvOrbitWord π ℓ n` under finite
tie-freeness up to step `n`. -/
theorem fvPathPerm_and_mat_rvOrbitWord {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} {n : ℕ}
    (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    fvPathPerm (rvOrbitWord π ℓ n) π = rauzyVeechPermIter n π ℓ ∧
      fvPathMat (rvOrbitWord π ℓ n) π = rauzyVeechCocycleMatrix 0 n π ℓ := by
  classical
  induction n with
  | zero => refine ⟨rfl, by rw [rvOrbitWord_zero, fvPathMat_nil, rauzyVeechCocycleMatrix_self]⟩
  | succ k ih =>
    obtain ⟨ih_p, ih_m⟩ := ih fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)
    let πk := rauzyVeechPermIter k π ℓ; let ℓk := rauzyVeechLenIter k π ℓ
    let t : Bool := !(ℓk (botRightLabel πk) < ℓk (topRightLabel πk))
    have hnek := hne k (Nat.lt_succ_self k)
    have hstep_p : fvStepPerm t πk = rauzyVeechPermIter (k + 1) π ℓ := by
      rw [rauzyVeechPermIter_succ]; by_cases hlt : ℓk (botRightLabel πk) < ℓk (topRightLabel πk)
      · rw [show t = false by simp [t, hlt], fvStepPerm_false, rauzyVeechStep_of_typeZero hlt]
      · rw [show t = true by simp [t, hlt], fvStepPerm_true,
          rauzyVeechStep_of_typeOne (lt_of_le_of_ne (not_lt.mp hlt) hnek)]
    have hstep_m : fvStepMat t πk = rauzyVeechStepMatrix k π ℓ := by
      rw [rauzyVeechStepMatrix_def]; by_cases hlt : ℓk (botRightLabel πk) < ℓk (topRightLabel πk)
      · rw [show t = false by simp [t, hlt], fvStepMat_def, fvStepWinner_false,
          fvStepLoser_false, rauzyVeechMatrix_of_typeZero hlt]
      · rw [show t = true by simp [t, hlt], fvStepMat_def, fvStepWinner_true, fvStepLoser_true,
          rauzyVeechMatrix_of_typeOne (lt_of_le_of_ne (not_lt.mp hlt) hnek)]
    have h1 : fvPathMat [t] πk = fvStepMat t πk := by
      rw [fvPathMat_cons, fvPathMat_nil, Matrix.mul_one]
    constructor
    · change fvPathPerm (rvOrbitWord π ℓ k ++ [t]) π = rauzyVeechPermIter (k + 1) π ℓ
      rw [fvPathPerm_append, ih_p, fvPathPerm_cons, fvPathPerm_nil, hstep_p]
    · change fvPathMat (rvOrbitWord π ℓ k ++ [t]) π = rauzyVeechCocycleMatrix 0 (k + 1) π ℓ
      rw [fvPathMat_append, ih_p, ih_m, h1, hstep_m,
        rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k)]

/-- Cylinder realization lemma: multiplying a positive length vector `v` by `fvPathMat γ π` yields
a positive vector `ℓ` whose first `γ.length` Rauzy–Veech steps are tie-free, follow `γ`, land at
`(fvPathPerm γ π, v)`, and realize cocycle matrix `fvPathMat γ π`. -/
theorem rauzyVeechIter_of_fvPathMat_mulVec {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) {v : 𝒜 → ℝ} (hv : IsPosLengthVec v) :
    let ℓ := (fvPathMat γ π).map (Int.cast : ℤ → ℝ) *ᵥ v
    IsPosLengthVec ℓ ∧
    (∀ k < γ.length,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) ∧
    rvOrbitWord π ℓ γ.length = γ ∧ rauzyVeechPermIter γ.length π ℓ = fvPathPerm γ π ∧
    rauzyVeechLenIter γ.length π ℓ = v ∧
    rauzyVeechCocycleMatrix 0 γ.length π ℓ = fvPathMat γ π := by
  classical
  induction γ generalizing π with
  | nil =>
    dsimp only; rw [show (fvPathMat ([] : List Bool) π).map (Int.cast : ℤ → ℝ) *ᵥ v = v by
      rw [fvPathMat_nil, classical_one_eq, map_intCast_one, Matrix.one_mulVec]]
    refine ⟨hv, fun k hk ↦ by simp at hk, rfl, rfl, rfl,
      by rw [List.length_nil, rauzyVeechCocycleMatrix_self, fvPathMat_nil]⟩
  | cons t γ ih =>
    dsimp only; have hπ1 := isIrred_fvStepPerm hπ hm t
    obtain ⟨hx1_pos, hx1_ne, hx1_word, hx1_perm, hx1_len, _⟩ := ih hπ1
    let x1 : 𝒜 → ℝ := (fvPathMat γ (fvStepPerm t π)).map (Int.cast : ℤ → ℝ) *ᵥ v
    let ℓ : 𝒜 → ℝ := (fvPathMat (t :: γ) π).map (Int.cast : ℤ → ℝ) *ᵥ v
    have hℓ_eq : ℓ = (fvStepMat t π).map (Int.cast : ℤ → ℝ) *ᵥ x1 := by
      dsimp only [ℓ, x1]; rw [fvPathMat_cons, map_intCast_mul, Matrix.mulVec_mulVec]
    have hne := hπ.topRightLabel_ne_botRightLabel hm
    have hℓ_coord : ∀ α, ℓ α =
        x1 α + if α = fvStepWinner t π then x1 (fvStepLoser t π) else 0 := fun α ↦ by
      rw [hℓ_eq, fvStepMat_def, elemAddMat_mulVec]
    have hℓ_pos : IsPosLengthVec ℓ := fun α ↦ by
      rw [hℓ_coord α]; split_ifs
      · exact add_pos (hx1_pos _) (hx1_pos _)
      · rw [add_zero]; exact hx1_pos α
    have hlt : ℓ (fvStepLoser t π) < ℓ (fvStepWinner t π) := by
      have hwl : fvStepWinner t π ≠ fvStepLoser t π := by cases t <;> [exact hne; exact hne.symm]
      rw [hℓ_coord (fvStepLoser t π), hℓ_coord (fvStepWinner t π)]
      have hwin_pos : 0 < x1 (fvStepWinner t π) := hx1_pos _
      rw [ite_eq_right_iff.mpr (fun h ↦ (hwl.symm h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), add_zero]; linarith
    have hne0 : ℓ (topRightLabel π) ≠ ℓ (botRightLabel π) := by
      cases t <;> [exact hlt.ne'; exact hlt.ne]
    have hstep_eq : rauzyVeechStep π ℓ = (fvStepPerm t π, x1) := by
      have hlen_upd : rvZeroLen (if t then π.swap else π) ℓ = x1 := by
        ext α; by_cases hα : α = fvStepWinner t π
        · subst hα; cases t
          · simp only [Bool.false_eq_true, ↓reduceIte, fvStepWinner_false, rvZeroLen_topRightLabel]
            rw [hℓ_coord (topRightLabel π), hℓ_coord (botRightLabel π)]; simp [hne.symm]
          · simp only [↓reduceIte, fvStepWinner_true]
            have h0 := rvZeroLen_topRightLabel π.swap ℓ
            simp only [topRightLabel_swap, botRightLabel_swap] at h0
            rw [h0, hℓ_coord (botRightLabel π), hℓ_coord (topRightLabel π)]; simp [hne]
        · cases t
          · simp only [fvStepWinner_false] at hα
            simp only [Bool.false_eq_true, ↓reduceIte, rvZeroLen_of_ne π ℓ hα, hℓ_coord α,
              fvStepWinner_false, hα, add_zero]
          · simp only [fvStepWinner_true] at hα
            simp only [↓reduceIte, rvZeroLen_of_ne π.swap ℓ (by simpa using hα), hℓ_coord α,
              fvStepWinner_true, hα, add_zero]
      cases t
      · rw [rauzyVeechStep_of_typeZero hlt, fvStepPerm_false]; exact Prod.ext rfl hlen_upd
      · rw [rauzyVeechStep_of_typeOne hlt, fvStepPerm_true]; exact Prod.ext rfl hlen_upd
    have hshift : ∀ k, rauzyVeechIter (1 + k) π ℓ = rauzyVeechIter k (fvStepPerm t π) x1 :=
      fun k ↦ by
        rw [rauzyVeechIter_add 1 k π ℓ]
        have h1 : rauzyVeechIter 1 π ℓ = (fvStepPerm t π, x1) := hstep_eq
        rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, h1]
    have hne_all : TieFreeLt π ℓ (t :: γ).length := by
      intro k hk; cases k with
      | zero => exact hne0
      | succ r =>
        rw [show r + 1 = 1 + r by omega]
        change (rauzyVeechIter (1 + r) π ℓ).2 (topRightLabel (rauzyVeechIter (1 + r) π ℓ).1) ≠
          (rauzyVeechIter (1 + r) π ℓ).2 (botRightLabel (rauzyVeechIter (1 + r) π ℓ).1)
        rw [hshift r]; exact hx1_ne r (by simpa using hk)
    have hword0 : rvOrbitWord π ℓ 1 = [t] := by
      rw [rvOrbitWord_succ, rvOrbitWord_zero, List.nil_append, rauzyVeechPermIter_zero,
        rauzyVeechLenIter_zero]
      cases t
      · simp only [fvStepLoser_false, fvStepWinner_false] at hlt; simp [hlt]
      · simp only [fvStepLoser_true, fvStepWinner_true] at hlt; simp [not_lt.mpr hlt.le]
    have hword_all : rvOrbitWord π ℓ (t :: γ).length = t :: γ := by
      rw [List.length_cons, Nat.add_comm, rvOrbitWord_add, hword0]
      have h1 : rauzyVeechIter 1 π ℓ = (fvStepPerm t π, x1) := hstep_eq
      rw [rauzyVeechPermIter_def, rauzyVeechLenIter_def, h1, hx1_word]; rfl
    refine ⟨hℓ_pos, hne_all, hword_all, ?_, ?_, ?_⟩
    · rw [List.length_cons, Nat.add_comm, rauzyVeechPermIter_def, hshift γ.length]; exact hx1_perm
    · rw [List.length_cons, Nat.add_comm, rauzyVeechLenIter_def, hshift γ.length]; exact hx1_len
    · rw [← (fvPathPerm_and_mat_rvOrbitWord hne_all).2, hword_all]

/-- A combinatorial Rauzy path `γ : List Bool` starting at `π` is *positive* if every entry of
its transition matrix `fvPathMat γ π` is at least `1`. -/
def IsPositiveRauzyPath (π : PermPair 𝒜) (γ : List Bool) : Prop :=
  ∀ α β : 𝒜, 1 ≤ fvPathMat γ π α β

/-- Definitional equality for `Dynamics.IsPositiveRauzyPath`. -/
lemma isPositiveRauzyPath_def (π : PermPair 𝒜) (γ : List Bool) :
    IsPositiveRauzyPath π γ = (∀ α β : 𝒜, 1 ≤ fvPathMat γ π α β) := rfl

/-- Entrywise characterization of `Dynamics.IsPositiveRauzyPath`. -/
@[grind =] lemma isPositiveRauzyPath_iff {π : PermPair 𝒜} {γ : List Bool} :
    IsPositiveRauzyPath π γ ↔ ∀ α β : 𝒜, 1 ≤ fvPathMat γ π α β := Iff.rfl

/-- **Geometric Characterization of Positive Rauzy Paths**: `IsPositiveRauzyPath π γ` holds iff
for every tie-free positive length vector `ℓ` following `γ` from `π`, every `|γ|`-step tower
column `I^{|γ|}_β` visits every initial top subinterval `I_α` before returning to `I^{|γ|}`. -/
theorem isPositiveRauzyPath_iff_exists_iterate_subset {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    IsPositiveRauzyPath π γ ↔
      ∀ (ℓ : 𝒜 → ℝ), IsPosLengthVec ℓ →
        (∀ k < γ.length,
          rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
            rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) →
        rvOrbitWord π ℓ γ.length = γ →
        ∀ α β : 𝒜, ∃ k < rauzyTowerHeightIter π ℓ γ.length β,
          (ietMap π ℓ)^[k] ''
            ietTopSubinterval (rauzyVeechPermIter γ.length π ℓ)
              (rauzyVeechLenIter γ.length π ℓ) β ⊆ ietTopSubinterval π ℓ α := by
  constructor
  · intro hpos ℓ hℓ hne hword α β
    have hmat : rauzyVeechCocycleMatrix 0 γ.length π ℓ = fvPathMat γ π := by
      rw [← (fvPathPerm_and_mat_rvOrbitWord hne).2, hword]
    exact (exists_lt_rauzyTowerHeightIter_subset_iff_one_le_of_forall_lt hπ hm hℓ hne α β).mpr
      (hmat ▸ hpos α β)
  · intro hvisit α β
    obtain ⟨hℓ_pos, hne, hword, _, _, hmat⟩ :=
      rauzyVeechIter_of_fvPathMat_mulVec hπ hm γ (fun _ ↦ zero_lt_one)
    obtain ⟨k, hk, hsub⟩ := hvisit _ hℓ_pos hne hword α β
    have h1 := (exists_lt_rauzyTowerHeightIter_subset_iff_one_le_of_forall_lt
      hπ hm hℓ_pos hne α β).mp ⟨k, hk, hsub⟩
    rwa [hmat] at h1

/-- Explicit integer column-sum bound on tower heights along a positive Rauzy path `γ` starting at
`π₀`: `h^{(n)}_α ≤ fvColSum π₀ γ α * h^{(n)}_β` for all `α, β`. -/
theorem rauzyTowerHeightIter_le_colSum_mul_of_isPositiveRauzyPath {π₀ : PermPair 𝒜}
    {γ : List Bool} (hpos : IsPositiveRauzyPath π₀ γ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ)
    {n : ℕ} (hgn : γ.length ≤ n)
    (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)))
    (hperm : rauzyVeechPermIter (n - γ.length) π ℓ = π₀)
    (hword : rvOrbitWord π₀ (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ)
    (α β : 𝒜) :
    rauzyTowerHeightIter π ℓ n α ≤ fvColSum π₀ γ α * rauzyTowerHeightIter π ℓ n β := by
  let m := n - γ.length; have hmn : m ≤ n := Nat.sub_le n γ.length
  have hm_add : m + γ.length = n := Nat.sub_add_cancel hgn
  have hne_shift : TieFreeLt π₀ (rauzyVeechLenIter m π ℓ) γ.length := by
    intro k hk; have hit := rauzyVeechIter_add m k π ℓ
    have hp : rauzyVeechPermIter k π₀ (rauzyVeechLenIter m π ℓ) =
        rauzyVeechPermIter (m + k) π ℓ := by
      rw [rauzyVeechPermIter_def, ← hperm]; exact congrArg Prod.fst hit.symm
    have hl : rauzyVeechLenIter k π₀ (rauzyVeechLenIter m π ℓ) =
        rauzyVeechLenIter (m + k) π ℓ := by
      rw [rauzyVeechLenIter_def, ← hperm]; exact congrArg Prod.snd hit.symm
    rw [hp, hl]; exact hne (m + k) (by omega)
  have hblock : rauzyVeechCocycleMatrix m n π ℓ = fvPathMat γ π₀ := by
    calc rauzyVeechCocycleMatrix m n π ℓ
      _ = rauzyVeechCocycleMatrix m (m + γ.length) π ℓ := by rw [hm_add]
      _ = rauzyVeechCocycleMatrix 0 γ.length π₀ (rauzyVeechLenIter m π ℓ) := by
          rw [rauzyVeechCocycleMatrix_add_shift, hperm]
      _ = fvPathMat γ π₀ := by rw [← (fvPathPerm_and_mat_rvOrbitWord hne_shift).2, hword]
  have hα := rauzyTowerHeightIter_eq_sum_cocycle_of_le π ℓ hmn α
  have hβ := rauzyTowerHeightIter_eq_sum_cocycle_of_le π ℓ hmn β
  rw [hblock] at hα hβ
  have hentry_le : ∀ δ : 𝒜, (fvPathMat γ π₀ δ α).toNat ≤ fvColSum π₀ γ α := fun δ ↦ by
    zify; rw [Int.toNat_of_nonneg (rvPathMat_entry_nonneg γ π₀ δ α), rvColSum_cast]
    exact Finset.single_le_sum (fun δ' _ ↦ rvPathMat_entry_nonneg γ π₀ δ' α) (Finset.mem_univ δ)
  have h1_le : ∀ δ : 𝒜, 1 ≤ (fvPathMat γ π₀ δ β).toNat := fun δ ↦ by have := hpos δ β; omega
  calc rauzyTowerHeightIter π ℓ n α
    _ = ∑ δ : 𝒜, (fvPathMat γ π₀ δ α).toNat * rauzyTowerHeightIter π ℓ m δ := hα
    _ ≤ ∑ δ : 𝒜, fvColSum π₀ γ α * rauzyTowerHeightIter π ℓ m δ :=
        Finset.sum_le_sum fun δ _ ↦ Nat.mul_le_mul_right _ (hentry_le δ)
    _ = fvColSum π₀ γ α * ∑ δ : 𝒜, rauzyTowerHeightIter π ℓ m δ := (Finset.mul_sum ..).symm
    _ ≤ fvColSum π₀ γ α *
          ∑ δ : 𝒜, (fvPathMat γ π₀ δ β).toNat * rauzyTowerHeightIter π ℓ m δ :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun δ _ ↦ by
          simpa using Nat.mul_le_mul_right (rauzyTowerHeightIter π ℓ m δ) (h1_le δ))
    _ = fvColSum π₀ γ α * rauzyTowerHeightIter π ℓ n β := by rw [← hβ]

private lemma div_lt_of_height_le_colSum_mul {π₀ : PermPair 𝒜} {γ : List Bool}
    (hpos : IsPositiveRauzyPath π₀ γ) {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) (ℓ : 𝒜 → ℝ) {n : ℕ} (hgn : γ.length ≤ n) (hne : TieFreeLt π ℓ n)
    (hperm : rauzyVeechPermIter (n - γ.length) π ℓ = π₀)
    (hword : rvOrbitWord π₀ (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ)
    (α β : 𝒜) :
    (rauzyTowerHeightIter π ℓ n α : ℝ) / (rauzyTowerHeightIter π ℓ n β : ℝ) ≤
      (fvColSum π₀ γ α : ℝ) := by
  have hle_real : (rauzyTowerHeightIter π ℓ n α : ℝ) ≤
      (fvColSum π₀ γ α : ℝ) * (rauzyTowerHeightIter π ℓ n β : ℝ) := by
    exact_mod_cast rauzyTowerHeightIter_le_colSum_mul_of_isPositiveRauzyPath
      hpos π ℓ hgn hne hperm hword α β
  exact (div_le_iff₀ (Nat.cast_pos.mpr (rauzyTowerHeightIter_pos_of_forall_lt hπ hm ℓ hne β))).mpr
    hle_real

/-- **Uniform Height-Ratio Bound Along a Positive Rauzy Path** (pointed at `π₀`): given
`IsPositiveRauzyPath π₀ γ`, there exists `ρ > 0` (independent of `π`, `ℓ`, `n`) such that
whenever an orbit `(π, ℓ)` follows `γ` from `π^{(n - |γ|)} = π₀` to step `n`, every tower height
ratio satisfies `h^{(n)}_α / h^{(n)}_β < ρ`. -/
theorem exists_height_ratio_bound_of_isPositiveRauzyPath (hm : 2 ≤ Fintype.card 𝒜)
    (π₀ : PermPair 𝒜) (γ : List Bool) (hpos : IsPositiveRauzyPath π₀ γ) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (π : PermPair 𝒜), IsIrreduciblePermPair π →
      ∀ (ℓ : 𝒜 → ℝ) (n : ℕ), γ.length ≤ n →
      (∀ k < n,
        rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
          rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) →
      rauzyVeechPermIter (n - γ.length) π ℓ = π₀ →
      rvOrbitWord π₀ (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ →
      ∀ α β : 𝒜, (rauzyTowerHeightIter π ℓ n α : ℝ) / (rauzyTowerHeightIter π ℓ n β : ℝ) < ρ := by
  have hsum_nn : (0 : ℝ) ≤ ∑ α : 𝒜, (fvColSum π₀ γ α : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  refine ⟨(∑ α : 𝒜, (fvColSum π₀ γ α : ℝ)) + 1, by linarith, ?_⟩
  intro π hπ ℓ n hgn hne hperm hword α β
  have hdiv := div_lt_of_height_le_colSum_mul hpos hπ hm ℓ hgn hne hperm hword α β
  have hsum_le : (fvColSum π₀ γ α : ℝ) ≤ ∑ γ' : 𝒜, (fvColSum π₀ γ γ' : ℝ) :=
    Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ α)
  linarith

/-- **Uniform Height-Ratio Bound Along Any Positive Rauzy Path** (cf. Viana 2006,
Proposition 4.23): for any
combinatorial word `γ : List Bool`, there exists `ρ > 0` depending only on `γ` (and `𝒜`) such that
for every irreducible `π`, every `ℓ`, and every `n ≥ γ.length` whose last `γ.length` steps follow
`γ` from a permutation `π₀` with `IsPositiveRauzyPath π₀ γ`, every tower height ratio satisfies
`h^{(n)}_α / h^{(n)}_β < ρ`. -/
theorem exists_height_ratio_bound_for_rauzyPath (hm : 2 ≤ Fintype.card 𝒜) (γ : List Bool) :
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ (π : PermPair 𝒜), IsIrreduciblePermPair π →
      ∀ (ℓ : 𝒜 → ℝ) (n : ℕ), γ.length ≤ n →
      (∀ k < n,
        rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
          rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) →
      IsPositiveRauzyPath (rauzyVeechPermIter (n - γ.length) π ℓ) γ →
      rvOrbitWord (rauzyVeechPermIter (n - γ.length) π ℓ)
        (rauzyVeechLenIter (n - γ.length) π ℓ) γ.length = γ →
      ∀ α β : 𝒜, (rauzyTowerHeightIter π ℓ n α : ℝ) / (rauzyTowerHeightIter π ℓ n β : ℝ) < ρ := by
  classical
  have : Finite (PermPair 𝒜) := Finite.of_injective (fun σ : PermPair 𝒜 ↦ (σ.top, σ.bot))
    fun _ _ h ↦ PermPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  let _ : Fintype (PermPair 𝒜) := Fintype.ofFinite (PermPair 𝒜)
  let M : ℕ := Finset.univ.sup fun π₀ : PermPair 𝒜 ↦ ∑ α : 𝒜, fvColSum π₀ γ α
  refine ⟨(M : ℝ) + 1, by positivity, ?_⟩
  intro π hπ ℓ n hgn hne hpos hword α β
  set π₀ := rauzyVeechPermIter (n - γ.length) π ℓ
  have hdiv := div_lt_of_height_le_colSum_mul hpos hπ hm ℓ hgn hne rfl hword α β
  have hreal_M : (fvColSum π₀ γ α : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ α)).trans
      (Finset.le_sup (f := fun σ : PermPair 𝒜 ↦ ∑ α' : 𝒜, fvColSum σ γ α') (Finset.mem_univ π₀))
  linarith
end PositiveRauzyPaths
/-! ### 4. Concrete `Fin 2` Positive and Negative Witnesses -/
section Witnesses
private lemma finTwoSwapPerm_step_perms :
    fvStepPerm false finTwoSwapPerm = finTwoSwapPerm ∧
      fvStepPerm true finTwoSwapPerm = finTwoSwapPerm := by
  have htop : topRightLabel finTwoSwapPerm = 1 := topRightLabel_finTwoSwapPerm
  have hts : topRightLabel finTwoSwapPerm.swap = 0 := by simp
  constructor
  · rw [fvStepPerm_false]; refine PermPair.ext (by ext i; rfl) (Equiv.ext fun i ↦ Fin.ext ?_)
    fin_cases i
    · rw [rvZeroPerm_bot_apply, htop]; exact coe_rvCycle_last (by decide) (by decide)
    · rw [rvZeroPerm_bot_apply, htop]; exact coe_rvCycle_of_le le_rfl
  · rw [fvStepPerm_true]; refine PermPair.ext (Equiv.ext fun i ↦ Fin.ext ?_) (by ext i; rfl)
    fin_cases i
    · change ((rvZeroPerm finTwoSwapPerm.swap).bot 0 : ℕ) = _
      rw [rvZeroPerm_bot_apply, hts]; exact coe_rvCycle_of_le le_rfl
    · change ((rvZeroPerm finTwoSwapPerm.swap).bot 1 : ℕ) = _
      rw [rvZeroPerm_bot_apply, hts]; exact coe_rvCycle_last (by decide) (by decide)

private lemma fvPathMat_finTwoSwapPerm_false_true (α β : Fin 2) :
    fvPathMat [false, true] finTwoSwapPerm α β = if α = 1 ∧ β = 1 then 2 else 1 := by
  rw [fvPathMat_cons, fvPathMat_cons, fvPathMat_nil, finTwoSwapPerm_step_perms.1,
    classical_one_eq, Matrix.mul_one, fvStepMat_def, fvStepMat_def, fvStepWinner_false,
    fvStepLoser_false, fvStepWinner_true, fvStepLoser_true, topRightLabel_finTwoSwapPerm,
    botRightLabel_finTwoSwapPerm, Matrix.mul_apply]
  fin_cases α <;> fin_cases β <;> simp [Fin.sum_univ_two, elemAddMat_apply]

/-- Positive Rauzy path witness on `Fin 2`: `[false, true]` at `finTwoSwapPerm` has transition
matrix `[[1, 1], [1, 2]]` with all entries `≥ 1`. -/
theorem isPositiveRauzyPath_finTwoSwapPerm_false_true :
    IsPositiveRauzyPath finTwoSwapPerm [false, true] := fun α β ↦ by
  rw [fvPathMat_finTwoSwapPerm_false_true]; split_ifs <;> norm_num

/-- Negative Rauzy path witness on `Fin 2`: the single-step path `[false]` at `finTwoSwapPerm`
has `(0, 1)` entry `0`, so it is not positive. -/
theorem not_isPositiveRauzyPath_finTwoSwapPerm_false :
    ¬ IsPositiveRauzyPath finTwoSwapPerm [false] := by
  intro hpos; have h01 := hpos 0 1
  rw [fvPathMat_cons, fvPathMat_nil, classical_one_eq, Matrix.mul_one, fvStepMat_def,
    fvStepWinner_false, fvStepLoser_false, topRightLabel_finTwoSwapPerm,
    botRightLabel_finTwoSwapPerm, elemAddMat_apply] at h01
  norm_num at h01

/-- Concrete `Fin 2` multi-step tower, height, total-length, and projection witness at `n = 2`
along the positive Rauzy path `[false, true]` with `ℓ = (2, 3)`. -/
theorem exists_fin_two_tower_and_height_ratio_witness :
    ∃ (π : PermPair (Fin 2)) (ℓ : Fin 2 → ℝ),
      IsIrreduciblePermPair π ∧ IsPosLengthVec ℓ ∧ IsPositiveRauzyPath π [false, true] ∧
      rvOrbitWord π ℓ 2 = [false, true] ∧
      rauzyTowerHeightIter π ℓ 2 0 = 2 ∧ rauzyTowerHeightIter π ℓ 2 1 = 3 ∧
      (∑ β : Fin 2, (rauzyTowerHeightIter π ℓ 2 β : ℝ) * rauzyVeechLenIter 2 π ℓ β) =
        ietTotalLength ℓ ∧ rauzyProj π ℓ 2 (0.5 : ℝ) = (0.5 : ℝ) := by
  let ℓ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  have hℓ : IsPosLengthVec ℓ := fun i ↦ by fin_cases i <;> norm_num [ℓ]
  have hℓ_eq : ℓ = (fvPathMat [false, true] finTwoSwapPerm).map (Int.cast : ℤ → ℝ) *ᵥ
      (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
      fvPathMat_finTwoSwapPerm_false_true, Fin.sum_univ_two]
    fin_cases i <;> norm_num [ℓ]
  obtain ⟨_, hne, hword, _, hlen, hmat⟩ := rauzyVeechIter_of_fvPathMat_mulVec
    isIrreduciblePermPair_finTwoSwapPerm le_rfl [false, true] (fun _ ↦ zero_lt_one)
  rw [← hℓ_eq] at hne hword hlen hmat
  have hh0 : rauzyTowerHeightIter finTwoSwapPerm ℓ 2 0 = 2 := by
    zify; rw [coe_rauzyTowerHeightIter]
    change ∑ α : Fin 2, rauzyVeechCocycleMatrix 0 ([false, true] : List Bool).length
      finTwoSwapPerm ℓ α 0 = 2
    rw [hmat, Fin.sum_univ_two, fvPathMat_finTwoSwapPerm_false_true 0 0,
      fvPathMat_finTwoSwapPerm_false_true 1 0]; norm_num
  have hh1 : rauzyTowerHeightIter finTwoSwapPerm ℓ 2 1 = 3 := by
    zify; rw [coe_rauzyTowerHeightIter]
    change ∑ α : Fin 2, rauzyVeechCocycleMatrix 0 ([false, true] : List Bool).length
      finTwoSwapPerm ℓ α 1 = 3
    rw [hmat, Fin.sum_univ_two, fvPathMat_finTwoSwapPerm_false_true 0 1,
      fvPathMat_finTwoSwapPerm_false_true 1 1]; norm_num
  have hmem : (0.5 : ℝ) ∈ ietInterval (rauzyVeechLenIter 2 finTwoSwapPerm ℓ) := by
    change (0.5 : ℝ) ∈ ietInterval (rauzyVeechLenIter ([false, true] : List Bool).length
      finTwoSwapPerm ℓ)
    rw [hlen, mem_ietInterval_iff, ietTotalLength_apply, Fin.sum_univ_two]; norm_num
  refine ⟨finTwoSwapPerm, ℓ, isIrreduciblePermPair_finTwoSwapPerm, hℓ,
    isPositiveRauzyPath_finTwoSwapPerm_false_true, hword, hh0, hh1,
    sum_rauzyTowerHeightIter_mul_lenIter_of_forall_lt
      isIrreduciblePermPair_finTwoSwapPerm le_rfl hℓ hne,
    rauzyProj_of_mem_ietInterval hmem⟩
end Witnesses
end Dynamics
