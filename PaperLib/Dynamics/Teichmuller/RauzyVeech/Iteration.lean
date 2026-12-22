module

public import PaperLib.Dynamics.Teichmuller.IntervalExchange.Induction

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Iterated Rauzy–Veech Induction, Cocycle Matrices, and Generic Inducibility

Formalizes iterated Rauzy–Veech induction `(π^{(n)}, λ^{(n)}) = ℛ^n(π, λ)`, step and product
`SL(ℤ^𝒜)` cocycle matrices `B_{m+1} ⋯ B_n`, preservation of irreducibility and positivity under
infinite Rauzy–Veech inducibility, and generic full Lebesgue measure of infinite inducibility
outside a countable union of proper linear hyperplanes in `ℝ^𝒜`.

## Main declarations

* `Dynamics.rauzyVeechIter`, `Dynamics.rauzyVeechPermIter`, `Dynamics.rauzyVeechLenIter`:
  iterated Rauzy–Veech state `(π^{(n)}, λ^{(n)}) = ℛ^n(π, λ)` and addition law
  `Dynamics.rauzyVeechIter_add`.
* `Dynamics.rauzyVeechStepMatrix`, `Dynamics.rauzyVeechCocycleMatrix`,
  `Dynamics.rauzyVeechCocycleMatrix_mul`, `Dynamics.rauzyVeechCocycleMatrix_add_shift`,
  `Dynamics.rauzyVeechCocycleMatrix_entry_nonneg`: step transition matrix `B(π^{(k)}, λ^{(k)})`
  and product cocycle matrix `B_{m+1} ⋯ B_n`.
* `Dynamics.IsInfinitelyRauzyInducible`,
  `Dynamics.IsInfinitelyRauzyInducible.isIrreduciblePermPair`,
  `Dynamics.IsInfinitelyRauzyInducible.isPosLengthVec`,
  `Dynamics.IsInfinitelyRauzyInducible.cocycle_mulVec_lenIter_of_le`,
  `Dynamics.IsInfinitelyRauzyInducible.det_cocycleMatrix`,
  `Dynamics.IsInfinitelyRauzyInducible.one_le_cocycleMatrix_diag`: infinite Rauzy–Veech
  inducibility and iterated cocycle invariants.
* `Dynamics.exists_countable_hyperplanes_not_isInfinitelyRauzyInducible`,
  `Dynamics.ae_isInfinitelyRauzyInducible`: generic infinite inducibility outside a countable
  union of proper linear hyperplanes of Lebesgue measure zero.

## References

* Przemysław Berk, Frank Trujillo, *On the ergodicity of infinite antisymmetric extensions of
  symmetric IETs*, arXiv:2304.01868 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Matrix

namespace Dynamics

section LinearHyperplaneAux

private lemma map_intCast_one {𝒜 : Type*} [DecidableEq 𝒜] :
    (1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j; simp [Matrix.one_apply]

section FintypeHyperplane
variable {𝒜 : Type*} [Fintype 𝒜]
private lemma map_intCast_mul (A B : Matrix 𝒜 𝒜 ℤ) :
    (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [Matrix.mul_apply]

private def rauzyTieHyperplane (A : Matrix 𝒜 𝒜 ℤ) (α β : 𝒜) : Submodule ℝ (𝒜 → ℝ) :=
  LinearMap.ker
    ({ toFun := fun v ↦ (A.map (Int.cast : ℤ → ℝ) *ᵥ v) α - (A.map (Int.cast : ℤ → ℝ) *ᵥ v) β
       map_add' := fun u w ↦ by simp only [Matrix.mulVec_add, Pi.add_apply]; ring
       map_smul' := fun c u ↦ by
         simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } :
      (𝒜 → ℝ) →ₗ[ℝ] ℝ)

private lemma mem_rauzyTieHyperplane_iff {A : Matrix 𝒜 𝒜 ℤ} {α β : 𝒜} {v : 𝒜 → ℝ} :
    v ∈ rauzyTieHyperplane A α β ↔
      (A.map (Int.cast : ℤ → ℝ) *ᵥ v) α = (A.map (Int.cast : ℤ → ℝ) *ᵥ v) β := by
  change (A.map (Int.cast : ℤ → ℝ) *ᵥ v) α - (A.map (Int.cast : ℤ → ℝ) *ᵥ v) β = 0 ↔ _
  exact sub_eq_zero

private lemma int_matrix_inv_mulVec [DecidableEq 𝒜] {B : Matrix 𝒜 𝒜 ℤ} (hdet : B.det = 1)
    (v : 𝒜 → ℝ) : (B⁻¹).map (Int.cast : ℤ → ℝ) *ᵥ (B.map (Int.cast : ℤ → ℝ) *ᵥ v) = v := by
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B (by rw [hdet]; exact isUnit_one)
  have hmap : (B⁻¹).map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← map_intCast_mul, h1, map_intCast_one]
  rw [Matrix.mulVec_mulVec, hmap, Matrix.one_mulVec]

end FintypeHyperplane
end LinearHyperplaneAux

section IteratedRauzyVeech
variable {𝒜 : Type*} [Fintype 𝒜] [Nonempty 𝒜]
/-- Iterated Rauzy–Veech state `(π^{(n)}, λ^{(n)}) = ℛ^n(π, λ)`. -/
noncomputable def rauzyVeechIter : ℕ → PermPair 𝒜 → (𝒜 → ℝ) → PermPair 𝒜 × (𝒜 → ℝ)
  | 0, π, ℓ => (π, ℓ)
  | n + 1, π, ℓ => rauzyVeechStep (rauzyVeechIter n π ℓ).1 (rauzyVeechIter n π ℓ).2

/-- Definitional recursion formula for `Dynamics.rauzyVeechIter`. -/
lemma rauzyVeechIter_def (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechIter n π ℓ = Nat.rec (π, ℓ) (fun _ p ↦ rauzyVeechStep p.1 p.2) n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (fun p ↦ rauzyVeechStep p.1 p.2) ih

/-- The `0`-th Rauzy–Veech iterate returns the initial state `(π, ℓ)`. -/
@[simp, grind =] lemma rauzyVeechIter_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechIter 0 π ℓ = (π, ℓ) := rfl

/-- Successor step of `rauzyVeechIter`. -/
@[simp, grind =] lemma rauzyVeechIter_succ (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechIter (n + 1) π ℓ =
      rauzyVeechStep (rauzyVeechIter n π ℓ).1 (rauzyVeechIter n π ℓ).2 := rfl

/-- Combinatorial permutation component `π^{(n)}` of the `n`-th Rauzy–Veech iterate. -/
noncomputable def rauzyVeechPermIter (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : PermPair 𝒜 :=
  (rauzyVeechIter n π ℓ).1

/-- Definitional projection formula for `Dynamics.rauzyVeechPermIter`. -/
lemma rauzyVeechPermIter_def (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechPermIter n π ℓ = (rauzyVeechIter n π ℓ).1 := rfl

/-- The `0`-th permutation iterate is `π`. -/
@[simp, grind =] lemma rauzyVeechPermIter_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechPermIter 0 π ℓ = π := rfl

/-- Subinterval length vector component `λ^{(n)}` of the `n`-th Rauzy–Veech iterate. -/
noncomputable def rauzyVeechLenIter (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : 𝒜 → ℝ :=
  (rauzyVeechIter n π ℓ).2

/-- Definitional projection formula for `Dynamics.rauzyVeechLenIter`. -/
lemma rauzyVeechLenIter_def (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechLenIter n π ℓ = (rauzyVeechIter n π ℓ).2 := rfl

/-- The `0`-th length iterate is `ℓ`. -/
@[simp, grind =] lemma rauzyVeechLenIter_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechLenIter 0 π ℓ = ℓ := rfl

/-- Successor step of `rauzyVeechPermIter`. -/
@[simp, grind =] lemma rauzyVeechPermIter_succ (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechPermIter (n + 1) π ℓ =
      (rauzyVeechStep (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ)).1 := rfl

/-- Successor step of `rauzyVeechLenIter`. -/
@[simp, grind =] lemma rauzyVeechLenIter_succ (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechLenIter (n + 1) π ℓ =
      (rauzyVeechStep (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ)).2 := rfl

/-- Pairing identity `ℛ^n(π, λ) = (π^{(n)}, λ^{(n)})`. -/
lemma rauzyVeechIter_eq_mk (n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechIter n π ℓ = (rauzyVeechPermIter n π ℓ, rauzyVeechLenIter n π ℓ) := rfl

/-- Addition law `ℛ^{m + n}(π, λ) = ℛ^n(ℛ^m(π, λ))` for iterated Rauzy–Veech induction. -/
theorem rauzyVeechIter_add (m n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : rauzyVeechIter (m + n) π ℓ =
      rauzyVeechIter n (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) := by
  induction n with
  | zero => simp [rauzyVeechIter_eq_mk]
  | succ k ih => rw [Nat.add_succ, rauzyVeechIter_succ, ih, rauzyVeechIter_succ]

/-- Step transition matrix `B(π^{(k)}, λ^{(k)}) ∈ SL(ℤ^𝒜)` (`0`-indexed `k` matching `B_{k+1}`). -/
noncomputable def rauzyVeechStepMatrix (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : Matrix 𝒜 𝒜 ℤ :=
  rauzyVeechMatrix (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ)

/-- Definitional formula for `Dynamics.rauzyVeechStepMatrix`. -/
lemma rauzyVeechStepMatrix_def (k : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : rauzyVeechStepMatrix k π ℓ =
      rauzyVeechMatrix (rauzyVeechPermIter k π ℓ) (rauzyVeechLenIter k π ℓ) := rfl

/-- The `0`-th step transition matrix equals `rauzyVeechMatrix π ℓ`. -/
@[simp, grind =] lemma rauzyVeechStepMatrix_zero (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechStepMatrix 0 π ℓ = rauzyVeechMatrix π ℓ := rfl

/-- Product Rauzy–Veech cocycle matrix `B_{m+1} ⋯ B_n ∈ Matrix 𝒜 𝒜 ℤ` over steps `[m, n)`,
defined without `[DecidableEq 𝒜]` in the public signature and equal to `1` when `n ≤ m`. -/
noncomputable def rauzyVeechCocycleMatrix (m : ℕ) : ℕ → PermPair 𝒜 → (𝒜 → ℝ) → Matrix 𝒜 𝒜 ℤ
  | 0, _, _ => let := Classical.typeDecidableEq 𝒜; 1
  | n + 1, π, ℓ =>
      if n < m then let := Classical.typeDecidableEq 𝒜; 1
      else rauzyVeechCocycleMatrix m n π ℓ * rauzyVeechStepMatrix n π ℓ

/-- Definitional recursion formula for `Dynamics.rauzyVeechCocycleMatrix`. -/
lemma rauzyVeechCocycleMatrix_def (m n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m n π ℓ =
      Nat.rec (let := Classical.typeDecidableEq 𝒜; 1)
        (fun k acc ↦ if k < m then (let := Classical.typeDecidableEq 𝒜; 1)
          else acc * rauzyVeechStepMatrix k π ℓ) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [rauzyVeechCocycleMatrix]; split_ifs with h
    · rfl
    · exact congrArg (· * rauzyVeechStepMatrix k π ℓ) ih

/-- When `n ≤ m`, the cocycle product over `[m, n)` is the identity matrix. -/
lemma rauzyVeechCocycleMatrix_of_le {m n : ℕ} (h : n ≤ m) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m n π ℓ = (let := Classical.typeDecidableEq 𝒜; 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    dsimp only [rauzyVeechCocycleMatrix]
    exact ite_eq_left_iff.mpr fun hc ↦ (hc (Nat.lt_of_succ_le h)).elim

/-- The empty-block cocycle matrix `B(m, m)` is the identity matrix. -/
@[simp, grind =] lemma rauzyVeechCocycleMatrix_self (m : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m m π ℓ = (let := Classical.typeDecidableEq 𝒜; 1) :=
  rauzyVeechCocycleMatrix_of_le le_rfl π ℓ

/-- Right-step recursion for `rauzyVeechCocycleMatrix` when `m ≤ n`. -/
lemma rauzyVeechCocycleMatrix_succ_of_le {m n : ℕ} (h : m ≤ n) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m (n + 1) π ℓ =
      rauzyVeechCocycleMatrix m n π ℓ * rauzyVeechStepMatrix n π ℓ := by
  dsimp only [rauzyVeechCocycleMatrix]
  exact ite_eq_right_iff.mpr fun hc ↦ (not_lt.mpr h hc).elim

/-- Single-step specialization `B(m, m + 1) = B(π^{(m)}, λ^{(m)})`. -/
lemma rauzyVeechCocycleMatrix_one_step (m : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m (m + 1) π ℓ = rauzyVeechStepMatrix m π ℓ := by
  classical
  rw [rauzyVeechCocycleMatrix_succ_of_le le_rfl, rauzyVeechCocycleMatrix_self]
  exact Matrix.one_mul _

/-- Multiplicative cocycle law `B(m, k) * B(k, n) = B(m, n)` for `m ≤ k ≤ n`. -/
theorem rauzyVeechCocycleMatrix_mul {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n)
    (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m k π ℓ * rauzyVeechCocycleMatrix k n π ℓ =
      rauzyVeechCocycleMatrix m n π ℓ := by
  classical
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmk
    exact Matrix.one_mul (1 : Matrix 𝒜 𝒜 ℤ)
  | succ r ih =>
    rcases eq_or_lt_of_le hkn with rfl | hkr
    · rw [rauzyVeechCocycleMatrix_self]; exact Matrix.mul_one _
    · have hkr' : k ≤ r := Nat.lt_succ_iff.mp hkr
      rw [rauzyVeechCocycleMatrix_succ_of_le hkr',
        rauzyVeechCocycleMatrix_succ_of_le (hmk.trans hkr'), ← Matrix.mul_assoc, ih hkr']

/-- Shift identity `B(m, m + n)(π, λ) = B(0, n)(π^{(m)}, λ^{(m)})`. -/
theorem rauzyVeechCocycleMatrix_add_shift (m n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    rauzyVeechCocycleMatrix m (m + n) π ℓ =
      rauzyVeechCocycleMatrix 0 n (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) := by
  induction n with
  | zero => rw [Nat.add_zero, rauzyVeechCocycleMatrix_self, rauzyVeechCocycleMatrix_self]
  | succ k ih =>
    rw [Nat.add_succ, rauzyVeechCocycleMatrix_succ_of_le (Nat.le_add_right m k),
      rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), ih]
    congr 1
    rw [rauzyVeechStepMatrix_def, rauzyVeechStepMatrix_def, rauzyVeechPermIter_def,
      rauzyVeechLenIter_def, rauzyVeechIter_add]
    rfl

/-- All entries of `rauzyVeechCocycleMatrix m n π ℓ` are nonnegative. -/
theorem rauzyVeechCocycleMatrix_entry_nonneg (m n : ℕ) (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) (α β : 𝒜) :
    0 ≤ rauzyVeechCocycleMatrix m n π ℓ α β := by
  classical
  induction n generalizing α β with
  | zero => change 0 ≤ (1 : Matrix 𝒜 𝒜 ℤ) α β; rw [Matrix.one_apply]; split_ifs <;> omega
  | succ k ih =>
    by_cases hkm : k < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hkm)]
      change 0 ≤ (1 : Matrix 𝒜 𝒜 ℤ) α β; rw [Matrix.one_apply]; split_ifs <;> omega
    · rw [rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hkm), Matrix.mul_apply]
      exact Finset.sum_nonneg fun γ _ ↦
        mul_nonneg (ih α γ) (rauzyVeechMatrix_entry_nonneg _ _ γ β)

/-- `(π, ℓ)` is infinitely Rauzy–Veech inducible if `ℓ ∈ ℝ_{>0}^𝒜` and no iterate hits an
equal-length tie between the top and bottom rightmost subintervals. -/
def IsInfinitelyRauzyInducible (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) : Prop :=
  IsPosLengthVec ℓ ∧ ∀ n : ℕ,
    rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)) ≠
      rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))

/-- Definitional equality for `Dynamics.IsInfinitelyRauzyInducible`. -/
lemma isInfinitelyRauzyInducible_def (π : PermPair 𝒜) (ℓ : 𝒜 → ℝ) :
    IsInfinitelyRauzyInducible π ℓ = (IsPosLengthVec ℓ ∧ ∀ n : ℕ,
      rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)) ≠
        rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ))) := rfl

/-- Characterization of `Dynamics.IsInfinitelyRauzyInducible` by positivity and absence of
rightmost length ties at every iterate. -/
@[simp, grind =] lemma isInfinitelyRauzyInducible_iff {π : PermPair 𝒜} {ℓ : 𝒜 → ℝ} :
    IsInfinitelyRauzyInducible π ℓ ↔ IsPosLengthVec ℓ ∧ ∀ n : ℕ,
      rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)) ≠
        rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ)) := Iff.rfl

private lemma iter_props_of_forall_lt {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ) {n : ℕ}
    (hne : ∀ k < n, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    IsIrreduciblePermPair (rauzyVeechPermIter n π ℓ) ∧
      IsPosLengthVec (rauzyVeechLenIter n π ℓ) ∧
      (rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ rauzyVeechLenIter n π ℓ = ℓ := by
  classical
  induction n with
  | zero =>
    refine ⟨hπ, hℓ, ?_⟩
    rw [rauzyVeechCocycleMatrix_self, rauzyVeechLenIter_zero]
    change ((1 : Matrix 𝒜 𝒜 ℤ).map (Int.cast : ℤ → ℝ)) *ᵥ ℓ = ℓ
    rw [map_intCast_one, Matrix.one_mulVec]
  | succ k ih =>
    obtain ⟨hπk, hℓk, hveq⟩ := ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
    have hk := hne k (Nat.lt_succ_self k)
    refine ⟨isIrreduciblePermPair_rauzyVeechStep hπk hm hk,
      isPosLengthVec_rauzyVeechStep hℓk hk, ?_⟩
    rw [rauzyVeechCocycleMatrix_succ_of_le (Nat.zero_le k), map_intCast_mul, ← Matrix.mulVec_mulVec,
      rauzyVeechStepMatrix_def, rauzyVeechLenIter_succ,
      rauzyVeechMatrix_mulVec_lengths hπk hm hk, hveq]

/-- Determinant `1` for `rauzyVeechCocycleMatrix m n π ℓ` when the first `n` steps are tie-free. -/
lemma det_rauzyVeechCocycleMatrix_of_forall_lt [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hℓ : IsPosLengthVec ℓ)
    {m n : ℕ} (hne : ∀ k < n,
      rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
        rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ))) :
    (rauzyVeechCocycleMatrix m n π ℓ).det = 1 := by
  have heq : (let := Classical.typeDecidableEq 𝒜; (1 : Matrix 𝒜 𝒜 ℤ)) = 1 := by
    ext α β; simp [Matrix.one_apply]
  induction n with
  | zero => rw [rauzyVeechCocycleMatrix_of_le (Nat.zero_le m), heq, Matrix.det_one]
  | succ k ih =>
    by_cases hkm : k < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hkm), heq, Matrix.det_one]
    · have hπk := (iter_props_of_forall_lt hπ hm hℓ (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))).1
      rw [rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hkm), Matrix.det_mul,
        ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)), rauzyVeechStepMatrix_def,
        det_rauzyVeechMatrix_of_decidableEq hπk hm, one_mul]

/-- Under `IsInfinitelyRauzyInducible π ℓ`, every iterate `π^{(n)}` remains irreducible. -/
theorem IsInfinitelyRauzyInducible.isIrreduciblePermPair {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    IsIrreduciblePermPair (rauzyVeechPermIter n π ℓ) :=
  (iter_props_of_forall_lt hπ hm hind.1 fun k _ ↦ hind.2 k).1

/-- Under `IsInfinitelyRauzyInducible π ℓ`, every iterate `λ^{(n)}` remains strictly positive. -/
theorem IsInfinitelyRauzyInducible.isPosLengthVec {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    IsPosLengthVec (rauzyVeechLenIter n π ℓ) :=
  (iter_props_of_forall_lt hπ hm hind.1 fun k _ ↦ hind.2 k).2.1

/-- Under `IsInfinitelyRauzyInducible π ℓ`, the `n`-th shift `(π^{(n)}, λ^{(n)})` is also
infinitely Rauzy–Veech inducible. -/
theorem IsInfinitelyRauzyInducible.iter {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ} (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    IsInfinitelyRauzyInducible (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) := by
  refine ⟨hind.isPosLengthVec hπ hm n, fun k ↦ ?_⟩
  have heq := rauzyVeechIter_add n k π ℓ
  rw [show rauzyVeechPermIter k (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) =
      rauzyVeechPermIter (n + k) π ℓ from congrArg Prod.fst heq.symm,
    show rauzyVeechLenIter k (rauzyVeechPermIter n π ℓ) (rauzyVeechLenIter n π ℓ) =
      rauzyVeechLenIter (n + k) π ℓ from congrArg Prod.snd heq.symm]
  exact hind.2 (n + k)

/-- Iterated length transition `λ = B_1 ⋯ B_n λ^{(n)}` under `IsInfinitelyRauzyInducible π ℓ`. -/
theorem IsInfinitelyRauzyInducible.cocycle_mulVec_lenIter {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (n : ℕ) :
    (rauzyVeechCocycleMatrix 0 n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ rauzyVeechLenIter n π ℓ = ℓ :=
  (iter_props_of_forall_lt hπ hm hind.1 fun k _ ↦ hind.2 k).2.2

/-- Block length transition `λ^{(m)} = B_{m+1} ⋯ B_n λ^{(n)}` for `m ≤ n`. -/
theorem IsInfinitelyRauzyInducible.cocycle_mulVec_lenIter_of_le {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) {m n : ℕ} (hmn : m ≤ n) :
    (rauzyVeechCocycleMatrix m n π ℓ).map (Int.cast : ℤ → ℝ) *ᵥ rauzyVeechLenIter n π ℓ =
      rauzyVeechLenIter m π ℓ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [rauzyVeechCocycleMatrix_add_shift,
    show rauzyVeechLenIter (m + k) π ℓ =
      rauzyVeechLenIter k (rauzyVeechPermIter m π ℓ) (rauzyVeechLenIter m π ℓ) from
      congrArg Prod.snd (rauzyVeechIter_add m k π ℓ)]
  exact (hind.iter hπ hm m).cocycle_mulVec_lenIter (hind.isIrreduciblePermPair hπ hm m) hm k

/-- Every cocycle matrix `B_{m+1} ⋯ B_n` has determinant `1` under `IsInfinitelyRauzyInducible`. -/
theorem IsInfinitelyRauzyInducible.det_cocycleMatrix [DecidableEq 𝒜] {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (m n : ℕ) :
    (rauzyVeechCocycleMatrix m n π ℓ).det = 1 :=
  det_rauzyVeechCocycleMatrix_of_forall_lt hπ hm hind.1 fun k _ ↦ hind.2 k

/-- Diagonal entries of `rauzyVeechCocycleMatrix m n π ℓ` are at least `1`. -/
theorem IsInfinitelyRauzyInducible.one_le_cocycleMatrix_diag {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) {ℓ : 𝒜 → ℝ}
    (hind : IsInfinitelyRauzyInducible π ℓ) (m n : ℕ) (α : 𝒜) :
    1 ≤ rauzyVeechCocycleMatrix m n π ℓ α α := by
  classical
  induction n with
  | zero =>
    rw [rauzyVeechCocycleMatrix_of_le (Nat.zero_le m)]; change 1 ≤ (1 : Matrix 𝒜 𝒜 ℤ) α α; simp
  | succ k ih =>
    by_cases hkm : k < m
    · rw [rauzyVeechCocycleMatrix_of_le (Nat.succ_le_of_lt hkm)]
      change 1 ≤ (1 : Matrix 𝒜 𝒜 ℤ) α α; simp
    · rw [rauzyVeechCocycleMatrix_succ_of_le (not_lt.mp hkm), Matrix.mul_apply]
      have hterm : 1 ≤ rauzyVeechCocycleMatrix m k π ℓ α α * rauzyVeechStepMatrix k π ℓ α α := by
        rw [rauzyVeechStepMatrix_def,
          rauzyVeechMatrix_diag_eq_one (hind.isIrreduciblePermPair hπ hm k) hm, mul_one]
        exact ih
      exact hterm.trans (Finset.single_le_sum (fun γ _ ↦ mul_nonneg
        (rauzyVeechCocycleMatrix_entry_nonneg m k π ℓ α γ)
        (rauzyVeechMatrix_entry_nonneg _ _ γ α)) (Finset.mem_univ α))

/-- **Generic Infinite Rauzy–Veech Inducibility (Hyperplane Cover)**: for an irreducible
permutation pair `π` with `2 ≤ Fintype.card 𝒜`, there exists a countable sequence
`H : ℕ → Submodule ℝ (𝒜 → ℝ)` of proper linear subspaces of `ℝ^𝒜` of total Lebesgue measure zero
covering all positive length vectors `ℓ` that fail `IsInfinitelyRauzyInducible π ℓ`. -/
theorem exists_countable_hyperplanes_not_isInfinitelyRauzyInducible {π : PermPair 𝒜}
    (hπ : IsIrreduciblePermPair π) (hm : 2 ≤ Fintype.card 𝒜) :
    ∃ H : ℕ → Submodule ℝ (𝒜 → ℝ),
      (∀ i, H i ≠ ⊤) ∧
      volume (⋃ i : ℕ, (H i : Set (𝒜 → ℝ))) = 0 ∧
      {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ ∧ ¬ IsInfinitelyRauzyInducible π ℓ} ⊆
        ⋃ i : ℕ, (H i : Set (𝒜 → ℝ)) := by
  classical
  have : Countable (Matrix 𝒜 𝒜 ℤ) := Function.Injective.countable (f := fun M i j ↦ M i j)
    fun _ _ h ↦ Matrix.ext fun i j ↦ congrFun (congrFun h i) j
  have : Finite (PermPair 𝒜) := Finite.of_injective (fun σ : PermPair 𝒜 ↦ (σ.top, σ.bot))
    fun _ _ h ↦ PermPair.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  let ι := {p : Matrix 𝒜 𝒜 ℤ × PermPair 𝒜 // p.1.det = 1 ∧ IsIrreduciblePermPair p.2}
  have : Countable ι := Subtype.countable
  have : Nonempty ι := ⟨⟨(1, π), Matrix.det_one, hπ⟩⟩
  obtain ⟨f, hf_surj⟩ := exists_surjective_nat ι
  let H₀ : ι → Submodule ℝ (𝒜 → ℝ) :=
    fun i ↦ rauzyTieHyperplane i.val.1⁻¹ (topRightLabel i.val.2) (botRightLabel i.val.2)
  let H : ℕ → Submodule ℝ (𝒜 → ℝ) := fun k ↦ H₀ (f k)
  have hproper₀ : ∀ i : ι, H₀ i ≠ ⊤ := fun i htop ↦ by
    have hne := i.property.2.topRightLabel_ne_botRightLabel hm
    let w : 𝒜 → ℝ := fun γ ↦ if γ = topRightLabel i.val.2 then 1 else 0
    have hmem : i.val.1.map (Int.cast : ℤ → ℝ) *ᵥ w ∈ H₀ i := by rw [htop]; trivial
    rw [mem_rauzyTieHyperplane_iff, int_matrix_inv_mulVec i.property.1] at hmem
    simp [w, hne.symm] at hmem
  have hproper : ∀ k : ℕ, H k ≠ ⊤ := fun k ↦ hproper₀ (f k)
  have hnull : volume (⋃ k : ℕ, (H k : Set (𝒜 → ℝ))) = 0 :=
    measure_iUnion_null fun k ↦ Measure.addHaar_submodule volume (H k) (hproper k)
  refine ⟨H, hproper, hnull, fun ℓ ⟨hℓ, hnot⟩ ↦ ?_⟩
  rw [isInfinitelyRauzyInducible_iff, not_and, not_forall] at hnot
  have hex : ∃ n : ℕ, rauzyVeechLenIter n π ℓ (topRightLabel (rauzyVeechPermIter n π ℓ)) =
      rauzyVeechLenIter n π ℓ (botRightLabel (rauzyVeechPermIter n π ℓ)) := by
    obtain ⟨n, hn⟩ := hnot hℓ; exact ⟨n, not_ne_iff.mp hn⟩
  let n₀ := Nat.find hex
  have hlt : ∀ k < n₀, rauzyVeechLenIter k π ℓ (topRightLabel (rauzyVeechPermIter k π ℓ)) ≠
      rauzyVeechLenIter k π ℓ (botRightLabel (rauzyVeechPermIter k π ℓ)) :=
    fun k hk htie ↦ Nat.find_min hex hk htie
  have heq₀ : rauzyVeechLenIter n₀ π ℓ (topRightLabel (rauzyVeechPermIter n₀ π ℓ)) =
      rauzyVeechLenIter n₀ π ℓ (botRightLabel (rauzyVeechPermIter n₀ π ℓ)) := Nat.find_spec hex
  obtain ⟨hπ_n₀, _, hB_mul⟩ := iter_props_of_forall_lt hπ hm hℓ hlt
  have hdet_n₀ : (rauzyVeechCocycleMatrix 0 n₀ π ℓ).det = 1 :=
    det_rauzyVeechCocycleMatrix_of_forall_lt hπ hm hℓ hlt
  let idx : ι := ⟨(rauzyVeechCocycleMatrix 0 n₀ π ℓ, rauzyVeechPermIter n₀ π ℓ), hdet_n₀, hπ_n₀⟩
  obtain ⟨k₀, hk₀⟩ := hf_surj idx
  have hinv := hB_mul ▸ int_matrix_inv_mulVec hdet_n₀ (rauzyVeechLenIter n₀ π ℓ)
  refine mem_iUnion.mpr ⟨k₀, ?_⟩
  change ℓ ∈ H₀ (f k₀); rw [hk₀, mem_rauzyTieHyperplane_iff]
  dsimp only [idx]; rw [hinv]; exact heq₀

/-- Almost every positive length vector `ℓ ∈ ℝ_{>0}^𝒜` with respect to Lebesgue measure is
infinitely Rauzy–Veech inducible. -/
theorem ae_isInfinitelyRauzyInducible {π : PermPair 𝒜} (hπ : IsIrreduciblePermPair π)
    (hm : 2 ≤ Fintype.card 𝒜) :
    ∀ᵐ ℓ ∂(volume.restrict {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ}), IsInfinitelyRauzyInducible π ℓ := by
  obtain ⟨H, _, hnull, hsub⟩ := exists_countable_hyperplanes_not_isInfinitelyRauzyInducible hπ hm
  rw [ae_restrict_iff' (by
    have heq : {ℓ : 𝒜 → ℝ | IsPosLengthVec ℓ} = ⋂ α : 𝒜, {ℓ : 𝒜 → ℝ | 0 < ℓ α} := by
      ext ℓ; simp [isPosLengthVec_iff]
    rw [heq]
    exact (isOpen_iInter_of_finite fun α ↦
      isOpen_lt continuous_const (continuous_apply α)).measurableSet), eventually_iff_exists_mem]
  refine ⟨(⋃ i : ℕ, (H i : Set (𝒜 → ℝ)))ᶜ, mem_ae_iff.mpr (by simpa using hnull), ?_⟩
  intro ℓ hnotH hpos; by_contra hnot; exact hnotH (hsub ⟨hpos, hnot⟩)

end IteratedRauzyVeech

end Dynamics
