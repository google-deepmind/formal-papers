module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Cooperative Games and the Shapley Value

This module develops transferable-utility cooperative games in characteristic-function form over
finite player sets `ι`, together with the axiomatic theory and explicit formula for the Shapley
value (Shapley 1953):

- **Allocation axioms**: symmetry (`IsSymmetricAllocation`), efficiency (`IsEfficientAllocation`),
  unit normalization (`IsNormalizedAllocation`), dummy-player nullity (`IsDummyAllocation`), and
  linearity across characteristic functions (`IsLinearAllocation`).
- **Shapley weights and Shapley value**: combinatorial marginal-contribution weights
  `shapleyWeight n k = k! (n - k - 1)! / n!` and the Shapley allocation `shapleyValue U i`,
  together with zero-game and constant-game evaluation (`shapleyValue_zero`, `shapleyValue_const`),
  additivity (`shapleyValue_add`), homogeneity (`shapleyValue_smul`), and Shapley's uniqueness
  theorem (`eq_shapleyValue_of_axioms`).
- **Shapley's axiomatic characterization**: verification that `shapleyValue` satisfies symmetry
  (`isSymmetricAllocation_shapleyValue`), efficiency (`isEfficientAllocation_shapleyValue`),
  dummy-player nullity (`isDummyAllocation_shapleyValue`), and linearity
  (`isLinearAllocation_shapleyValue`), followed by Harsanyi dividends (`harsanyiDividend`) and
  Shapley's uniqueness theorem (`eq_shapleyValue_of_axioms`).
- **Proportional allocation and concrete witnesses**: the proportional surplus allocation rule
  `proportionalAllocation` (which satisfies efficiency, symmetry, and dummy-player nullity on
  zero-normalized games, while failing linearity), unit-normalized Shapley allocation
  `normalizedShapleyValue`, an exact evaluation on a three-player asymmetric glove game on `Fin 3`
  (`shapleyValue_gloveGame_witness_fin_three`), and two-player non-linearity and non-normalization
  witnesses (`not_isLinearAllocation_proportional_witness_fin_two`,
  `not_isLinearAllocation_normalizedShapleyValue_fin_two`,
  `not_isNormalizedAllocation_shapleyValue_fin_two`).

## Main declarations

- `GameTheory.IsSymmetricAllocation`, `GameTheory.isSymmetricAllocation_def`,
  `GameTheory.isSymmetricAllocation_iff`: equal treatment of symmetric players.
- `GameTheory.IsEfficientAllocation`, `GameTheory.isEfficientAllocation_def`,
  `GameTheory.isEfficientAllocation_iff`: grand-coalition surplus efficiency.
- `GameTheory.IsNormalizedAllocation`, `GameTheory.isNormalizedAllocation_def`,
  `GameTheory.isNormalizedAllocation_iff`: unit-sum normalization of allocations.
- `GameTheory.IsDummyAllocation`, `GameTheory.isDummyAllocation_def`,
  `GameTheory.isDummyAllocation_iff`: zero payoff for dummy players.
- `GameTheory.IsLinearAllocation`, `GameTheory.isLinearAllocation_def`,
  `GameTheory.isLinearAllocation_iff`: linearity of allocation rules in the characteristic function.
- `GameTheory.shapleyWeight`, `GameTheory.shapleyWeight_def`, `GameTheory.shapleyWeight_nonneg`,
  `GameTheory.shapleyValue`, `GameTheory.shapleyValue_def`, `GameTheory.shapleyValue_zero`,
  `GameTheory.shapleyValue_const`, `GameTheory.shapleyValue_add`, `GameTheory.shapleyValue_smul`:
  combinatorial Shapley weights, the Shapley value, and algebraic evaluation rules.
- `GameTheory.isSymmetricAllocation_shapleyValue`,
  `GameTheory.isEfficientAllocation_shapleyValue`,
  `GameTheory.isDummyAllocation_shapleyValue`,
  `GameTheory.isLinearAllocation_shapleyValue`: Shapley's four axioms for `shapleyValue`.
- `GameTheory.harsanyiDividend`, `GameTheory.harsanyiDividend_def`,
  `GameTheory.harsanyiDividend_empty`, `GameTheory.eq_shapleyValue_of_axioms`: Harsanyi
  dividends and uniqueness of the Shapley value.
- `GameTheory.proportionalAllocation`, `GameTheory.normalizedShapleyValue`,
  `GameTheory.gloveGameFinThree`, `GameTheory.shapleyValue_gloveGame_witness_fin_three`,
  `GameTheory.not_isLinearAllocation_proportional_witness_fin_two`,
  `GameTheory.not_isLinearAllocation_normalizedShapleyValue_fin_two`,
  `GameTheory.not_isNormalizedAllocation_shapleyValue_fin_two`: concrete positive and negative
  witnesses on `Fin 3` and `Fin 2`.

## References

* Rodrigo Mendoza-Smith, *Geometric Data Valuation via Leverage Scores*, arXiv:2511.02100 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace GameTheory

section AllocationAxioms

/-- An allocation $\varphi : \iota \to \beta$ is *symmetric* for a characteristic function
$U : \mathrm{Finset}\,\iota \to \alpha$ if any two players $i, j \in \iota$ whose marginal
insertions agree on all coalitions $S$ avoiding both $i$ and $j$ receive equal payoffs
$\varphi(i) = \varphi(j)$. -/
def IsSymmetricAllocation {ι α β : Type*} [DecidableEq ι]
    (U : Finset ι → α) (φ : ι → β) : Prop :=
  ∀ i j : ι, (∀ S : Finset ι, i ∉ S → j ∉ S → U (insert i S) = U (insert j S)) → φ i = φ j

/-- Definitional equality for `IsSymmetricAllocation`. -/
theorem isSymmetricAllocation_def {ι α β : Type*} [DecidableEq ι]
    (U : Finset ι → α) (φ : ι → β) :
    IsSymmetricAllocation U φ =
      (∀ i j : ι, (∀ S : Finset ι, i ∉ S → j ∉ S → U (insert i S) = U (insert j S)) →
        φ i = φ j) :=
  rfl

/-- Logical characterization of `IsSymmetricAllocation`. -/
@[simp, grind =]
theorem isSymmetricAllocation_iff {ι α β : Type*} [DecidableEq ι]
    {U : Finset ι → α} {φ : ι → β} :
    IsSymmetricAllocation U φ ↔
      ∀ i j : ι, (∀ S : Finset ι, i ∉ S → j ∉ S → U (insert i S) = U (insert j S)) →
        φ i = φ j :=
  Iff.rfl

/-- An allocation $\varphi : \iota \to \mathbb{R}$ is *efficient* for a real-valued game
$U : \mathrm{Finset}\,\iota \to \mathbb{R}$ if $\sum_{i \in \iota} \varphi(i) = U(\iota) -
U(\emptyset)$. -/
def IsEfficientAllocation {ι : Type*} [Fintype ι] (U : Finset ι → ℝ) (φ : ι → ℝ) : Prop :=
  ∑ i : ι, φ i = U Finset.univ - U ∅

/-- Definitional equality for `IsEfficientAllocation`. -/
theorem isEfficientAllocation_def {ι : Type*} [Fintype ι] (U : Finset ι → ℝ) (φ : ι → ℝ) :
    IsEfficientAllocation U φ = (∑ i : ι, φ i = U Finset.univ - U ∅) :=
  rfl

/-- Logical characterization of `IsEfficientAllocation`. -/
@[simp, grind =]
theorem isEfficientAllocation_iff {ι : Type*} [Fintype ι] {U : Finset ι → ℝ} {φ : ι → ℝ} :
    IsEfficientAllocation U φ ↔ ∑ i : ι, φ i = U Finset.univ - U ∅ :=
  Iff.rfl

/-- An allocation $\varphi : \iota \to \mathbb{R}$ is *normalized* (unit-sum) if
$\sum_{i \in \iota} \varphi(i) = 1$. -/
def IsNormalizedAllocation {ι : Type*} [Fintype ι] (φ : ι → ℝ) : Prop :=
  ∑ i : ι, φ i = 1

/-- Definitional equality for `IsNormalizedAllocation`. -/
theorem isNormalizedAllocation_def {ι : Type*} [Fintype ι] (φ : ι → ℝ) :
    IsNormalizedAllocation φ = (∑ i : ι, φ i = 1) :=
  rfl

/-- Logical characterization of `IsNormalizedAllocation`. -/
@[simp, grind =]
theorem isNormalizedAllocation_iff {ι : Type*} [Fintype ι] {φ : ι → ℝ} :
    IsNormalizedAllocation φ ↔ ∑ i : ι, φ i = 1 :=
  Iff.rfl

/-- An allocation $\varphi : \iota \to \beta$ satisfies the *dummy-player* property for
$U : \mathrm{Finset}\,\iota \to \alpha$ if every player $i \in \iota$ satisfying
$U(S \cup \{i\}) = U(S)$ for all $S \not\ni i$ receives $\varphi(i) = 0$. -/
def IsDummyAllocation {ι α β : Type*} [Zero β] [DecidableEq ι]
    (U : Finset ι → α) (φ : ι → β) : Prop :=
  ∀ i : ι, (∀ S : Finset ι, i ∉ S → U (insert i S) = U S) → φ i = 0

/-- Definitional equality for `IsDummyAllocation`. -/
theorem isDummyAllocation_def {ι α β : Type*} [Zero β] [DecidableEq ι]
    (U : Finset ι → α) (φ : ι → β) :
    IsDummyAllocation U φ =
      (∀ i : ι, (∀ S : Finset ι, i ∉ S → U (insert i S) = U S) → φ i = 0) :=
  rfl

/-- Logical characterization of `IsDummyAllocation`. -/
@[simp, grind =]
theorem isDummyAllocation_iff {ι α β : Type*} [Zero β] [DecidableEq ι]
    {U : Finset ι → α} {φ : ι → β} :
    IsDummyAllocation U φ ↔
      ∀ i : ι, (∀ S : Finset ι, i ∉ S → U (insert i S) = U S) → φ i = 0 :=
  Iff.rfl

/-- A cooperative allocation rule $\Phi : (\mathrm{Finset}\,\iota \to \mathbb{R}) \to
(\iota \to \mathbb{R})$ is *linear* if
$\Phi(\alpha U + \beta V)(i) = \alpha\,\Phi(U)(i) + \beta\,\Phi(V)(i)$ for all games $U, V$,
scalars $\alpha, \beta \in \mathbb{R}$, and players $i \in \iota$. -/
def IsLinearAllocation {ι : Type*} (Φ : (Finset ι → ℝ) → (ι → ℝ)) : Prop :=
  ∀ (U V : Finset ι → ℝ) (α β : ℝ) (i : ι),
    Φ (fun S ↦ α * U S + β * V S) i = α * Φ U i + β * Φ V i

/-- Definitional equality for `IsLinearAllocation`. -/
theorem isLinearAllocation_def {ι : Type*} (Φ : (Finset ι → ℝ) → (ι → ℝ)) :
    IsLinearAllocation Φ =
      (∀ (U V : Finset ι → ℝ) (α β : ℝ) (i : ι),
        Φ (fun S ↦ α * U S + β * V S) i = α * Φ U i + β * Φ V i) :=
  rfl

/-- Logical characterization of `IsLinearAllocation`. -/
@[simp, grind =]
theorem isLinearAllocation_iff {ι : Type*} {Φ : (Finset ι → ℝ) → (ι → ℝ)} :
    IsLinearAllocation Φ ↔
      ∀ (U V : Finset ι → ℝ) (α β : ℝ) (i : ι),
        Φ (fun S ↦ α * U S + β * V S) i = α * Φ U i + β * Φ V i :=
  Iff.rfl

end AllocationAxioms

section ShapleyDefinition

/-- Combinatorial Shapley weight $k!\,(n - k - 1)!\, / \, n!$ for a coalition of size $k$ in
an $n$-player cooperative game. -/
noncomputable def shapleyWeight (n k : ℕ) : ℝ :=
  ((Nat.factorial k * Nat.factorial (n - k - 1) : ℕ) : ℝ) / (Nat.factorial n : ℝ)

/-- Definitional equality for `shapleyWeight`. -/
theorem shapleyWeight_def (n k : ℕ) :
    shapleyWeight n k =
      ((Nat.factorial k * Nat.factorial (n - k - 1) : ℕ) : ℝ) / (Nat.factorial n : ℝ) :=
  rfl

/-- Shapley weights are nonnegative for all $n, k \in \mathbb{N}$. -/
theorem shapleyWeight_nonneg (n k : ℕ) : 0 ≤ shapleyWeight n k := by
  rw [shapleyWeight_def]
  positivity

/-- The *Shapley value* of player $i \in \iota$ in a finite cooperative game
$U : \mathrm{Finset}\,\iota \to \mathbb{R}$, given by
$\varphi_i(U) = \sum_{S \subseteq \iota \setminus \{i\}}
  \frac{|S|!\,(|\iota| - |S| - 1)!}{|\iota|!}\,\bigl(U(S \cup \{i\}) - U(S)\bigr)$. -/
noncomputable def shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    shapleyWeight (Fintype.card ι) S.card * (U (insert i S) - U S)

/-- Definitional equality for `shapleyValue`. -/
theorem shapleyValue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) (i : ι) :
    shapleyValue U i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) S.card * (U (insert i S) - U S) :=
  rfl

/-- The Shapley value of the identically zero game vanishes for every player. -/
@[simp, grind =]
theorem shapleyValue_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    shapleyValue (0 : Finset ι → ℝ) i = 0 := by
  simp only [shapleyValue_def, Pi.zero_apply, sub_zero, mul_zero, Finset.sum_const_zero]

/-- The Shapley value of any constant characteristic function vanishes for every player. -/
@[simp]
theorem shapleyValue_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (i : ι) :
    shapleyValue (fun _ ↦ c) i = 0 := by
  simp only [shapleyValue_def, sub_self, mul_zero, Finset.sum_const_zero]

end ShapleyDefinition

section ShapleyAxioms

private lemma mul_shapleyWeight_pred {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * shapleyWeight n (k - 1) =
      ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ) / (Nat.factorial n : ℝ) := by
  rw [shapleyWeight_def, mul_div_assoc', ← Nat.cast_mul,
    show n - (k - 1) - 1 = n - k by omega, ← mul_assoc, Nat.mul_factorial_pred (by omega)]

private lemma sub_mul_shapleyWeight {n k : ℕ} (hkn : k < n) :
    ((n - k : ℕ) : ℝ) * shapleyWeight n k =
      ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ) / (Nat.factorial n : ℝ) := by
  rw [shapleyWeight_def, mul_div_assoc', ← Nat.cast_mul,
    show (n - k) * (Nat.factorial k * Nat.factorial (n - k - 1)) =
      Nat.factorial k * ((n - k) * Nat.factorial (n - k - 1)) by ring,
    Nat.mul_factorial_pred (by omega)]

private lemma shapleyWeight_telescope_coeff {n k : ℕ} (hkn : k ≤ n) :
    (k : ℝ) * shapleyWeight n (k - 1) - ((n - k : ℕ) : ℝ) * shapleyWeight n k =
      if n = 0 then 0 else if k = n then 1 else if k = 0 then -1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    obtain rfl : k = 0 := by omega
    simp
  · simp only [hn, ↓reduceIte]
    have hfact_ne : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    by_cases hkn_eq : k = n
    · subst hkn_eq
      simp only [↓reduceIte, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero]
      rw [mul_shapleyWeight_pred (by omega) le_rfl, Nat.sub_self, Nat.factorial_zero, mul_one,
        div_self hfact_ne]
    · simp only [hkn_eq, ↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte, Nat.cast_zero, zero_mul, Nat.sub_zero, zero_sub]
        have hsub := sub_mul_shapleyWeight (n := n) (k := 0) (by omega)
        simp only [Nat.sub_zero, Nat.factorial_zero, one_mul, div_self hfact_ne] at hsub
        rw [hsub]
      · simp only [hk0, ↓reduceIte]
        rw [mul_shapleyWeight_pred (by omega) hkn, sub_mul_shapleyWeight (by omega), sub_self]

/-- **Symmetry axiom**: `shapleyValue` assigns equal payoffs to any two symmetric players. -/
theorem isSymmetricAllocation_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsSymmetricAllocation U (shapleyValue U) := by
  rw [isSymmetricAllocation_iff]
  intro i j hU
  by_cases hij : i = j
  · subst hij
    rfl
  rw [shapleyValue_def, shapleyValue_def]
  let τ : Equiv.Perm ι := Equiv.swap i j
  refine Finset.sum_bij (fun S _ ↦ S.map τ.toEmbedding) ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset, Finset.subset_erase] at hS ⊢
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.mem_map]
    rintro ⟨x, hxS, hτx⟩
    have hx_eq : x = i := by
      have h1 := congrArg τ hτx
      simpa [τ] using h1
    exact hS.2 (hx_eq ▸ hxS)
  · intro S₁ _ S₂ _ h12
    exact Finset.map_injective τ.toEmbedding h12
  · intro T hT
    rw [Finset.mem_powerset, Finset.subset_erase] at hT
    refine ⟨T.map τ.toEmbedding, ?_, ?_⟩
    · rw [Finset.mem_powerset, Finset.subset_erase]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.mem_map]
      rintro ⟨x, hxT, hτx⟩
      have hx_eq : x = j := by
        have h1 := congrArg τ hτx
        simpa [τ] using h1
      exact hT.2 (hx_eq ▸ hxT)
    · ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, ⟨z, hzT, rfl⟩, rfl⟩
        simpa [τ] using hzT
      · intro hxT
        exact ⟨τ x, ⟨x, hxT, rfl⟩, by simp [τ]⟩
  · intro S hS
    rw [Finset.mem_powerset, Finset.subset_erase] at hS
    have hiS : i ∉ S := hS.2
    rw [Finset.card_map]
    congr 1
    by_cases hjS : j ∈ S
    · let S' : Finset ι := S.erase j
      have hiS' : i ∉ S' := fun h ↦ hiS (Finset.erase_subset j S h)
      have hjS' : j ∉ S' := Finset.notMem_erase j S
      have hS_eq : S = insert j S' := (Finset.insert_erase hjS).symm
      have hmapS' : S'.map τ.toEmbedding = S' := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hyS', rfl⟩
          have hyi : y ≠ i := fun h ↦ hiS' (h ▸ hyS')
          have hyj : y ≠ j := fun h ↦ hjS' (h ▸ hyS')
          simpa [τ, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hyS'
        · intro hxS'
          have hxi : x ≠ i := fun h ↦ hiS' (h ▸ hxS')
          have hxj : x ≠ j := fun h ↦ hjS' (h ▸ hxS')
          exact ⟨x, hxS', Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
      have hmapS : S.map τ.toEmbedding = insert i S' := by
        rw [hS_eq, Finset.map_insert, hmapS']
        simp [τ]
      have hins : insert i S = insert j (S.map τ.toEmbedding) := by
        nth_rw 1 [hS_eq]
        rw [hmapS, Finset.insert_comm]
      rw [hins, hmapS, hS_eq, hU S' hiS' hjS']
    · have hmapS : S.map τ.toEmbedding = S := by
        ext x
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hyS, rfl⟩
          have hyi : y ≠ i := fun h ↦ hiS (h ▸ hyS)
          have hyj : y ≠ j := fun h ↦ hjS (h ▸ hyS)
          simpa [τ, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hyS
        · intro hxS
          have hxi : x ≠ i := fun h ↦ hiS (h ▸ hxS)
          have hxj : x ≠ j := fun h ↦ hjS (h ▸ hxS)
          exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
      rw [hmapS, hU S hiS hjS]

/-- **Efficiency axiom**: the Shapley values of all players sum to $U(\iota) - U(\emptyset)$. -/
theorem isEfficientAllocation_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsEfficientAllocation U (shapleyValue U) := by
  rw [isEfficientAllocation_iff]
  let n : ℕ := Fintype.card ι
  have hpos :
      (∑ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight n S.card * U (insert i S)) =
      ∑ T : Finset ι, (T.card : ℝ) * shapleyWeight n (T.card - 1) * U T := by
    have hinner : ∀ i : ι,
        (∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight n S.card * U (insert i S)) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
          shapleyWeight n (T.card - 1) * U T := by
      intro i
      refine Finset.sum_bij (fun S _ ↦ insert i S) ?_ ?_ ?_ ?_
      · intro S _
        simp
      · intro S₁ hS₁ S₂ hS₂ h12
        rw [Finset.mem_powerset, Finset.subset_erase] at hS₁ hS₂
        have h := congrArg (·.erase i) h12
        simpa [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] using h
      · intro T hT
        rw [Finset.mem_filter] at hT
        refine ⟨T.erase i, ?_, Finset.insert_erase hT.2⟩
        rw [Finset.mem_powerset, Finset.subset_erase]
        exact ⟨Finset.subset_univ _, Finset.notMem_erase i T⟩
      · intro S hS
        rw [Finset.mem_powerset, Finset.subset_erase] at hS
        rw [Finset.card_insert_of_notMem hS.2, Nat.add_sub_cancel]
    simp_rw [hinner, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ T) = T := by
      ext i
      simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hneg :
      (∑ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset, shapleyWeight n S.card * U S) =
      ∑ T : Finset ι, ((n - T.card : ℕ) : ℝ) * shapleyWeight n T.card * U T := by
    have hpow : ∀ i : ι,
        (Finset.univ.erase i).powerset = Finset.univ.filter (fun S : Finset ι ↦ i ∉ S) := by
      intro i
      ext S
      simp [Finset.subset_erase]
    simp_rw [hpow, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : ι ↦ i ∉ T) = Finset.univ \ T := by
      ext i
      simp
    rw [hfilt, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hsplit :
      (∑ i : ι, shapleyValue U i) =
      (∑ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight n S.card * U (insert i S)) -
      (∑ i : ι, ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight n S.card * U S) := by
    simp_rw [shapleyValue_def, mul_sub, Finset.sum_sub_distrib]
    rfl
  rw [hsplit, hpos, hneg, ← Finset.sum_sub_distrib]
  have hterm :
      (∑ T : Finset ι,
        ((T.card : ℝ) * shapleyWeight n (T.card - 1) * U T -
          ((n - T.card : ℕ) : ℝ) * shapleyWeight n T.card * U T)) =
      ∑ T : Finset ι,
        (if n = 0 then 0 else if T.card = n then 1 else if T.card = 0 then -1 else 0) * U T := by
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← sub_mul, shapleyWeight_telescope_coeff (Finset.card_le_univ T)]
  rw [hterm]
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    have huniv : (Finset.univ : Finset ι) = ∅ := by
      rw [← Finset.card_eq_zero]
      exact hn
    rw [huniv, sub_self]
  · simp only [hn, ↓reduceIte]
    have huniv_ne : (Finset.univ : Finset ι) ≠ ∅ := by
      intro h
      have hcard := congrArg Finset.card h
      rw [Finset.card_univ, Finset.card_empty] at hcard
      exact hn hcard
    have huniv_mem : (Finset.univ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)) :=
      Finset.mem_univ _
    have hempty_mem : (∅ : Finset ι) ∈ (Finset.univ : Finset (Finset ι)).erase Finset.univ :=
      Finset.mem_erase.mpr ⟨huniv_ne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ huniv_mem, ← Finset.add_sum_erase _ _ hempty_mem]
    have h1 :
        (if (Finset.univ : Finset ι).card = n then (1 : ℝ)
          else if (Finset.univ : Finset ι).card = 0 then -1 else 0) * U Finset.univ =
        U Finset.univ := by
      simp [n]
    have h0n : (0 : ℕ) ≠ n := Ne.symm hn
    have h2 :
        (if (∅ : Finset ι).card = n then (1 : ℝ)
          else if (∅ : Finset ι).card = 0 then -1 else 0) * U ∅ =
        -U ∅ := by
      simp [h0n]
    have h3 :
        (∑ T ∈ ((Finset.univ : Finset (Finset ι)).erase Finset.univ).erase ∅,
          (if T.card = n then (1 : ℝ) else if T.card = 0 then -1 else 0) * U T) = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hT
      have hne_empty : T.card ≠ 0 := fun h ↦ hT.1 (Finset.card_eq_zero.mp h)
      have hne_univ : T.card ≠ n := fun h ↦
        hT.2.1 (Finset.eq_univ_of_card T (by simpa [n] using h))
      simp [hne_univ, hne_empty]
    rw [h1, h2, h3, add_zero, sub_eq_add_neg]

/-- **Dummy-player axiom**: `shapleyValue` assigns $0$ to any dummy player. -/
theorem isDummyAllocation_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsDummyAllocation U (shapleyValue U) := by
  rw [isDummyAllocation_iff]
  intro i hi
  rw [shapleyValue_def]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [Finset.mem_powerset, Finset.subset_erase] at hS
  rw [hi S hS.2, sub_self, mul_zero]

/-- **Linearity axiom**: `shapleyValue` is linear in the characteristic function $U$. -/
theorem isLinearAllocation_shapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsLinearAllocation (shapleyValue (ι := ι)) := by
  rw [isLinearAllocation_iff]
  intro U V α β i
  simp_rw [shapleyValue_def]
  have hterm :
      (∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) S.card *
          ((α * U (insert i S) + β * V (insert i S)) - (α * U S + β * V S))) =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        (α * (shapleyWeight (Fintype.card ι) S.card * (U (insert i S) - U S)) +
          β * (shapleyWeight (Fintype.card ι) S.card * (V (insert i S) - V S))) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring
  rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Additivity of the Shapley value: $\varphi_i(U + V) = \varphi_i(U) + \varphi_i(V)$. -/
theorem shapleyValue_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S ↦ U S + V S) i = shapleyValue U i + shapleyValue V i := by
  have h := isLinearAllocation_iff.mp (isLinearAllocation_shapleyValue (ι := ι)) U V 1 1 i
  simpa only [one_mul] using h

/-- Scalar homogeneity of the Shapley value: $\varphi_i(\alpha U) = \alpha\,\varphi_i(U)$. -/
theorem shapleyValue_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ℝ) (U : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S ↦ α * U S) i = α * shapleyValue U i := by
  have h := isLinearAllocation_iff.mp (isLinearAllocation_shapleyValue (ι := ι)) U 0 α 0 i
  simpa only [Pi.zero_apply, mul_zero, add_zero, shapleyValue_zero] using h

end ShapleyAxioms

section ShapleyUniqueness

private def unanimityGame {ι : Type*} [DecidableEq ι] (T S : Finset ι) : ℝ :=
  if T ⊆ S then 1 else 0

private lemma unanimityGame_def {ι : Type*} [DecidableEq ι] (T S : Finset ι) :
    unanimityGame T S = if T ⊆ S then 1 else 0 :=
  rfl

/-- Harsanyi dividend (Boolean-lattice Möbius transform) of a game $U$ at coalition $T$, defined
by $d_U(T) = \sum_{R \subseteq T} (-1)^{|T| - |R|} U(R)$. -/
def harsanyiDividend {ι : Type*} (U : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * U R

/-- Definitional equality for `harsanyiDividend`. -/
theorem harsanyiDividend_def {ι : Type*} (U : Finset ι → ℝ) (T : Finset ι) :
    harsanyiDividend U T = ∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * U R :=
  rfl

/-- The Harsanyi dividend at the empty coalition equals $U(\emptyset)$. -/
@[simp]
theorem harsanyiDividend_empty {ι : Type*} (U : Finset ι → ℝ) :
    harsanyiDividend U ∅ = U ∅ := by
  simp [harsanyiDividend_def]

private lemma sum_harsanyiDividend_mul_unanimityGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) (S : Finset ι) :
    ∑ T ∈ Finset.univ.powerset, harsanyiDividend U T * unanimityGame T S = U S := by
  have hfilter :
      (∑ T ∈ Finset.univ.powerset, harsanyiDividend U T * unanimityGame T S) =
      ∑ T ∈ S.powerset, harsanyiDividend U T := by
    have hite :
        (∑ T ∈ Finset.univ.powerset, harsanyiDividend U T * unanimityGame T S) =
        ∑ T ∈ Finset.univ.powerset, if T ⊆ S then harsanyiDividend U T else 0 := by
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hTS : T ⊆ S
      · simp [unanimityGame_def, hTS]
      · simp [unanimityGame_def, hTS]
    rw [hite, ← Finset.sum_filter]
    congr 1
    ext T
    simp
  rw [hfilter]
  simp_rw [harsanyiDividend_def]
  have hpow_sub : ∀ T ∈ S.powerset,
      (∑ R ∈ T.powerset, (-1 : ℝ) ^ (T.card - R.card) * U R) =
      ∑ R ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) * U R else 0 := by
    intro T hT
    rw [Finset.mem_powerset] at hT
    rw [← Finset.sum_filter]
    congr 1
    ext R
    simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun hRT ↦ ⟨hRT.trans hT, hRT⟩, fun h ↦ h.2⟩
  rw [Finset.sum_congr rfl hpow_sub, Finset.sum_comm]
  simp_rw [← Finset.sum_filter]
  have hinner : ∀ R ∈ S.powerset,
      (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card) * U R) =
      if R = S then U S else 0 := by
    intro R hR
    rw [Finset.mem_powerset] at hR
    rw [← Finset.sum_mul]
    have hbij :
        (∑ T ∈ S.powerset.filter (R ⊆ ·), (-1 : ℝ) ^ (T.card - R.card)) =
        ∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card := by
      refine Finset.sum_bij (fun T _ ↦ T \ R) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
      · intro T₁ hT₁ T₂ hT₂ h12
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
        have h := congrArg (R ∪ ·) h12
        simpa [Finset.union_sdiff_of_subset hT₁.2, Finset.union_sdiff_of_subset hT₂.2] using h
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨R ∪ D, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.union_subset hR (hD.trans Finset.sdiff_subset), Finset.subset_union_left⟩
        · exact Finset.union_sdiff_cancel_left
            (Finset.disjoint_of_subset_right hD disjoint_sdiff_self_right)
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [Finset.card_sdiff_of_subset hT.2]
    have hpow_int :
        (∑ D ∈ (S \ R).powerset, (-1 : ℤ) ^ D.card) = if S \ R = ∅ then 1 else 0 :=
      Finset.sum_powerset_neg_one_pow_card
    have hpow_real :
        (∑ D ∈ (S \ R).powerset, (-1 : ℝ) ^ D.card) = if S \ R = ∅ then 1 else 0 := by
      exact_mod_cast hpow_int
    rw [hbij, hpow_real]
    by_cases hRS : R = S
    · subst hRS
      simp
    · have hne : S \ R ≠ ∅ := by
        intro h0
        rw [Finset.sdiff_eq_empty_iff_subset] at h0
        exact hRS (Finset.Subset.antisymm hR h0)
      simp [hne, hRS]
  rw [Finset.sum_congr rfl hinner]
  simp

private lemma allocation_unanimityGame_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ} {T : Finset ι}
    (hSym : IsSymmetricAllocation (unanimityGame T) φ)
    (hEff : IsEfficientAllocation (unanimityGame T) φ)
    (hDum : IsDummyAllocation (unanimityGame T) φ) (i : ι) :
    φ i = if i ∈ T then (1 : ℝ) / (T.card : ℝ) else 0 := by
  have hout : ∀ k : ι, k ∉ T → φ k = 0 := by
    intro k hkT
    refine hDum k fun S hkS ↦ ?_
    by_cases hTS : T ⊆ S
    · have hTins : T ⊆ insert k S := hTS.trans (Finset.subset_insert k S)
      simp [unanimityGame_def, hTS, hTins]
    · have hTins : ¬ T ⊆ insert k S := by
        intro hsub
        exact hTS fun x hxT ↦ (Finset.mem_insert.mp (hsub hxT)).resolve_left
          fun hxk ↦ hkT (hxk ▸ hxT)
      simp [unanimityGame_def, hTS, hTins]
  by_cases hiT : i ∈ T
  · simp only [hiT, ↓reduceIte]
    have hsym_T : ∀ j ∈ T, φ j = φ i := by
      intro j hjT
      refine hSym j i fun S hjS hiS ↦ ?_
      by_cases hji : j = i
      · subst hji
        rfl
      · have hnj : ¬ T ⊆ insert j S := fun hsub ↦
          (Finset.mem_insert.mp (hsub hiT)).elim (fun hij ↦ hji hij.symm) hiS
        have hni : ¬ T ⊆ insert i S := fun hsub ↦
          (Finset.mem_insert.mp (hsub hjT)).elim hji hjS
        simp [unanimityGame_def, hnj, hni]
    have hTne : T.Nonempty := ⟨i, hiT⟩
    have huniv_T : T ⊆ Finset.univ := Finset.subset_univ T
    have hnempty_T : ¬ T ⊆ (∅ : Finset ι) := by
      intro hsub
      exact Finset.notMem_empty i (hsub hiT)
    have hsum_eff : ∑ k : ι, φ k = 1 := by
      rw [isEfficientAllocation_iff] at hEff
      simpa [unanimityGame_def, huniv_T, hnempty_T] using hEff
    have hsum_split : (∑ k : ι, φ k) = (T.card : ℝ) * φ i := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : ι ↦ k ∈ T)]
      have h1 : Finset.univ.filter (fun k : ι ↦ k ∈ T) = T := by
        ext k
        simp
      have h2 : (∑ k ∈ Finset.univ.filter (fun k : ι ↦ k ∉ T), φ k) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ hout k (Finset.mem_filter.mp hk).2
      rw [h1, h2, add_zero, Finset.sum_congr rfl hsym_T, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hTne.card_pos.ne'
    rw [hsum_split, mul_comm] at hsum_eff
    exact eq_div_of_mul_eq hcard_ne hsum_eff
  · simp only [hiT, ↓reduceIte]
    exact hout i hiT

private lemma shapleyValue_unanimityGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Finset ι) (i : ι) :
    shapleyValue (unanimityGame T) i = if i ∈ T then (1 : ℝ) / (T.card : ℝ) else 0 :=
  allocation_unanimityGame_eq (isSymmetricAllocation_shapleyValue _)
    (isEfficientAllocation_shapleyValue _) (isDummyAllocation_shapleyValue _) i

private lemma IsLinearAllocation.map_zero {ι : Type*} {Φ : (Finset ι → ℝ) → (ι → ℝ)}
    (hLin : IsLinearAllocation Φ) (i : ι) :
    Φ (0 : Finset ι → ℝ) i = 0 := by
  have h := hLin 0 0 0 0 i
  simp only [zero_mul, add_zero] at h
  exact h

private lemma IsLinearAllocation.map_finset_sum {ι κ : Type*}
    {Φ : (Finset ι → ℝ) → (ι → ℝ)} (hLin : IsLinearAllocation Φ)
    (s : Finset κ) (c : κ → ℝ) (V : κ → Finset ι → ℝ) (i : ι) :
    Φ (fun S ↦ ∑ x ∈ s, c x * V x S) i = ∑ x ∈ s, c x * Φ (V x) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hLin.map_zero i
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h := hLin (V a) (fun S ↦ ∑ x ∈ s, c x * V x S) (c a) 1 i
    simp only [one_mul] at h
    rw [h, ih]

/-- **Shapley's Uniqueness Theorem**: `shapleyValue` is the unique allocation rule satisfying
symmetry, efficiency, dummy-player nullity, and linearity. -/
theorem eq_shapleyValue_of_axioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : (Finset ι → ℝ) → (ι → ℝ))
    (hSym : ∀ U, IsSymmetricAllocation U (Φ U))
    (hEff : ∀ U, IsEfficientAllocation U (Φ U))
    (hDum : ∀ U, IsDummyAllocation U (Φ U))
    (hLin : IsLinearAllocation Φ) (U : Finset ι → ℝ) (i : ι) :
    Φ U i = shapleyValue U i := by
  have hU_eq : U = fun S ↦ ∑ T ∈ Finset.univ.powerset,
      harsanyiDividend U T * unanimityGame T S := by
    ext S
    exact (sum_harsanyiDividend_mul_unanimityGame U S).symm
  nth_rw 1 [hU_eq]
  nth_rw 2 [hU_eq]
  rw [hLin.map_finset_sum, (isLinearAllocation_shapleyValue (ι := ι)).map_finset_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hΦT := allocation_unanimityGame_eq (hSym (unanimityGame T)) (hEff (unanimityGame T))
    (hDum (unanimityGame T)) i
  rw [hΦT, shapleyValue_unanimityGame]

end ShapleyUniqueness

section ProportionalAndWitnesses

/-- Proportional surplus allocation rule: when the sum of standalone singleton worths
$\sum_{j \in \iota} U(\{j\})$ is nonzero, each player $i$ receives the fraction
$U(\{i\}) / \sum_{j \in \iota} U(\{j\})$ of the grand-coalition surplus $U(\iota) - U(\emptyset)$
(and $0$ when the singleton sum vanishes). -/
noncomputable def proportionalAllocation {ι : Type*} [Fintype ι]
    (U : Finset ι → ℝ) (i : ι) : ℝ :=
  if ∑ j : ι, U {j} = 0 then 0 else (U Finset.univ - U ∅) * (U {i} / ∑ j : ι, U {j})

/-- Definitional equality for `proportionalAllocation`. -/
theorem proportionalAllocation_def {ι : Type*} [Fintype ι] (U : Finset ι → ℝ) (i : ι) :
    proportionalAllocation U i =
      if ∑ j : ι, U {j} = 0 then 0 else (U Finset.univ - U ∅) * (U {i} / ∑ j : ι, U {j}) :=
  rfl

/-- The proportional allocation of the identically zero game vanishes for every player. -/
@[simp, grind =]
theorem proportionalAllocation_zero {ι : Type*} [Fintype ι] (i : ι) :
    proportionalAllocation (0 : Finset ι → ℝ) i = 0 := by
  simp [proportionalAllocation_def]

/-- Proportional allocation is efficient whenever the sum of singleton worths is nonzero. -/
theorem isEfficientAllocation_proportionalAllocation {ι : Type*} [Fintype ι]
    {U : Finset ι → ℝ} (hsum : ∑ j : ι, U {j} ≠ 0) :
    IsEfficientAllocation U (proportionalAllocation U) := by
  rw [isEfficientAllocation_iff]
  simp only [proportionalAllocation_def, hsum, ↓reduceIte, div_eq_mul_inv, ← mul_assoc,
    ← Finset.sum_mul]
  rw [← Finset.mul_sum, mul_assoc, mul_inv_cancel₀ hsum, mul_one]

/-- Proportional allocation satisfies symmetry for every game $U$. -/
theorem isSymmetricAllocation_proportionalAllocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsSymmetricAllocation U (proportionalAllocation U) := by
  rw [isSymmetricAllocation_iff]
  intro i j hij
  have hs : U {i} = U {j} := by
    simpa using hij ∅ (Finset.notMem_empty i) (Finset.notMem_empty j)
  simp [proportionalAllocation_def, hs]

/-- Proportional allocation satisfies dummy-player nullity whenever $U(\emptyset) = 0$. -/
theorem isDummyAllocation_proportionalAllocation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Finset ι → ℝ} (h0 : U ∅ = 0) :
    IsDummyAllocation U (proportionalAllocation U) := by
  rw [isDummyAllocation_iff]
  intro i hi
  have hs : U {i} = 0 := by
    simpa [h0] using hi ∅ (Finset.notMem_empty i)
  simp [proportionalAllocation_def, hs]

/-- Unit-normalized Shapley allocation: divides each player's Shapley value by the grand-coalition
surplus $U(\iota) - U(\emptyset)$ whenever that surplus is nonzero (and returns $0$ otherwise),
yielding total sum $1$ on every game with nonzero surplus. -/
noncomputable def normalizedShapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) (i : ι) : ℝ :=
  if U Finset.univ - U ∅ = 0 then 0 else shapleyValue U i / (U Finset.univ - U ∅)

/-- Definitional equality for `normalizedShapleyValue`. -/
theorem normalizedShapleyValue_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) (i : ι) :
    normalizedShapleyValue U i =
      if U Finset.univ - U ∅ = 0 then 0 else shapleyValue U i / (U Finset.univ - U ∅) :=
  rfl

/-- The unit-normalized Shapley value of the zero game vanishes for every player. -/
@[simp, grind =]
theorem normalizedShapleyValue_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    normalizedShapleyValue (0 : Finset ι → ℝ) i = 0 := by
  simp [normalizedShapleyValue_def]

/-- Whenever $U(\iota) - U(\emptyset) \ne 0$, `normalizedShapleyValue U` is a normalized
allocation ($\sum_{i \in \iota} \varphi(i) = 1$). -/
theorem isNormalizedAllocation_normalizedShapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Finset ι → ℝ} (hsurplus : U Finset.univ - U ∅ ≠ 0) :
    IsNormalizedAllocation (normalizedShapleyValue U) := by
  rw [isNormalizedAllocation_iff]
  simp only [normalizedShapleyValue_def, hsurplus, ↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
  have heff : ∑ i : ι, shapleyValue U i = U Finset.univ - U ∅ :=
    isEfficientAllocation_iff.mp (isEfficientAllocation_shapleyValue U)
  rw [heff, mul_inv_cancel₀ hsurplus]

/-- The unit-normalized Shapley value satisfies symmetry for every game $U$. -/
theorem isSymmetricAllocation_normalizedShapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsSymmetricAllocation U (normalizedShapleyValue U) := by
  rw [isSymmetricAllocation_iff]
  intro i j hij
  have hsym := isSymmetricAllocation_iff.mp (isSymmetricAllocation_shapleyValue U) i j hij
  simp [normalizedShapleyValue_def, hsym]

/-- The unit-normalized Shapley value satisfies dummy-player nullity for every game $U$. -/
theorem isDummyAllocation_normalizedShapleyValue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Finset ι → ℝ) :
    IsDummyAllocation U (normalizedShapleyValue U) := by
  rw [isDummyAllocation_iff]
  intro i hi
  have hdum := isDummyAllocation_iff.mp (isDummyAllocation_shapleyValue U) i hi
  simp [normalizedShapleyValue_def, hdum]

/-- Three-player asymmetric glove game on `Fin 3`: player `0` holds one left glove and players
`1` and `2` each hold one right glove, so a coalition $S \subseteq \{0, 1, 2\}$ generates worth
$1$ if and only if $0 \in S$ and $(1 \in S \lor 2 \in S)$, and $0$ otherwise. -/
def gloveGameFinThree (S : Finset (Fin 3)) : ℝ :=
  if (0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S) then 1 else 0

/-- Definitional equality for `gloveGameFinThree`. -/
theorem gloveGameFinThree_def (S : Finset (Fin 3)) :
    gloveGameFinThree S =
      if (0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S) then 1 else 0 :=
  rfl

/-- Evaluation of `gloveGameFinThree`. -/
@[simp, grind =]
theorem gloveGameFinThree_apply (S : Finset (Fin 3)) :
    gloveGameFinThree S =
      if (0 : Fin 3) ∈ S ∧ ((1 : Fin 3) ∈ S ∨ (2 : Fin 3) ∈ S) then 1 else 0 :=
  rfl

/-- Explicit Shapley value witness on the three-player glove game `gloveGameFinThree`: player `0`
receives $2/3$, symmetric players `1` and `2` each receive $1/6$, and the allocation satisfies
both efficiency and unit normalization. -/
theorem shapleyValue_gloveGame_witness_fin_three :
    shapleyValue gloveGameFinThree 0 = 2 / 3 ∧
      shapleyValue gloveGameFinThree 1 = 1 / 6 ∧
      shapleyValue gloveGameFinThree 2 = 1 / 6 ∧
      IsEfficientAllocation gloveGameFinThree (shapleyValue gloveGameFinThree) ∧
      IsNormalizedAllocation (shapleyValue gloveGameFinThree) := by
  have hpow0 :
      (Finset.univ.erase (0 : Fin 3)).powerset =
        ({∅, {1}, {2}, {1, 2}} : Finset (Finset (Fin 3))) := by
    decide
  have hpow1 :
      (Finset.univ.erase (1 : Fin 3)).powerset =
        ({∅, {0}, {2}, {0, 2}} : Finset (Finset (Fin 3))) := by
    decide
  have h0 : shapleyValue gloveGameFinThree 0 = 2 / 3 := by
    rw [shapleyValue_def, hpow0]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [shapleyWeight_def, Nat.factorial]
    norm_num
  have h1 : shapleyValue gloveGameFinThree 1 = 1 / 6 := by
    rw [shapleyValue_def, hpow1]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [shapleyWeight_def, Nat.factorial]
  have h2 : shapleyValue gloveGameFinThree 2 = 1 / 6 := by
    have hsym :=
      (isSymmetricAllocation_iff.mp (isSymmetricAllocation_shapleyValue gloveGameFinThree))
        2 1 fun S h2S h1S ↦ by
      simp only [gloveGameFinThree_def, Finset.mem_insert]
      by_cases h0S : (0 : Fin 3) ∈ S
      · simp [h0S]
      · simp [h0S]
    exact hsym.trans h1
  refine ⟨h0, h1, h2, ?_, ?_⟩
  · rw [isEfficientAllocation_iff, Fin.sum_univ_three, h0, h1, h2]
    simp
    norm_num
  · rw [isNormalizedAllocation_iff, Fin.sum_univ_three, h0, h1, h2]
    norm_num

/-- Negative linearity witness on `Fin 2`: proportional surplus allocation `proportionalAllocation`
violates `IsLinearAllocation` even on monotone superadditive zero-normalized two-player games. -/
theorem not_isLinearAllocation_proportional_witness_fin_two :
    ¬ IsLinearAllocation (proportionalAllocation (ι := Fin 2)) := by
  intro hLin
  rw [isLinearAllocation_iff] at hLin
  let U : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  let V : Finset (Fin 2) → ℝ :=
    fun S ↦ if (1 : Fin 2) ∈ S then (if (0 : Fin 2) ∈ S then 4 else 2) else 0
  have h := hLin U V 1 1 0
  have hU : proportionalAllocation U 0 = 1 := by
    simp [proportionalAllocation_def, U]
  have hV : proportionalAllocation V 0 = 0 := by
    simp [proportionalAllocation_def, V]
  have hUV : proportionalAllocation (fun S ↦ 1 * U S + 1 * V S) 0 = 5 / 3 := by
    simp [proportionalAllocation_def, Fin.sum_univ_two, U, V]
    norm_num
  rw [hU, hV, hUV] at h
  norm_num at h

/-- Negative linearity witness on `Fin 2`: unit-normalized Shapley allocation
`normalizedShapleyValue` violates `IsLinearAllocation` on positive-surplus two-player games. -/
theorem not_isLinearAllocation_normalizedShapleyValue_fin_two :
    ¬ IsLinearAllocation (normalizedShapleyValue (ι := Fin 2)) := by
  intro hLin
  rw [isLinearAllocation_iff] at hLin
  let U : Finset (Fin 2) → ℝ := fun S ↦ if (0 : Fin 2) ∈ S then 1 else 0
  let V : Finset (Fin 2) → ℝ := fun S ↦ if (1 : Fin 2) ∈ S then 2 else 0
  have h := hLin U V 1 1 0
  have hpow0 :
      (Finset.univ.erase (0 : Fin 2)).powerset = ({∅, {1}} : Finset (Finset (Fin 2))) := by
    decide
  have hU : normalizedShapleyValue U 0 = 1 := by
    rw [normalizedShapleyValue_def, shapleyValue_def, hpow0,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [shapleyWeight_def, Nat.factorial, U]
    norm_num
  have hV : normalizedShapleyValue V 0 = 0 := by
    rw [normalizedShapleyValue_def, shapleyValue_def, hpow0,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [shapleyWeight_def, Nat.factorial, V]
  have hUV : normalizedShapleyValue (fun S ↦ 1 * U S + 1 * V S) 0 = 1 / 3 := by
    rw [normalizedShapleyValue_def, shapleyValue_def, hpow0,
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [shapleyWeight_def, Nat.factorial, U, V]
    norm_num
  rw [hU, hV, hUV] at h
  norm_num at h

/-- Separation witness on `Fin 2`: the Shapley value satisfies efficiency rather than unit
normalization in general (for the scaled unanimity game $S \mapsto 2 \cdot \mathbf{1}_{0 \in S}$,
the Shapley values sum to $2 \ne 1$). -/
theorem not_isNormalizedAllocation_shapleyValue_fin_two :
    ∃ U : Finset (Fin 2) → ℝ, ¬ IsNormalizedAllocation (shapleyValue U) := by
  refine ⟨fun S ↦ if (0 : Fin 2) ∈ S then 2 else 0, ?_⟩
  rw [isNormalizedAllocation_iff]
  have heff := isEfficientAllocation_iff.mp
    (isEfficientAllocation_shapleyValue (fun S : Finset (Fin 2) ↦ if (0 : Fin 2) ∈ S then 2 else 0))
  rw [heff]
  simp

end ProportionalAndWitnesses

end GameTheory
