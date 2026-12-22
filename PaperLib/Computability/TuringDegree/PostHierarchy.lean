module

public import PaperLib.Computability.TuringDegree.Basic
public import PaperLib.Computability.TuringDegree.DeltaTwo

import TauCeti.Computability.Hierarchy.Closure

/-!
# Post's Hierarchy Theorem and Arithmetical Definability

This module re-exports the relativized Post complementation theorem, jump-shift equivalences, and
relativized Post's Hierarchy Theorem from `PaperLib.Computability.TuringDegree.DeltaTwo`, and
establishes oracle monotonicity and Turing invariance of the arithmetical pointclasses,
complement-based and set-inclusion strictness separations at every positive level, and relative
arithmetical definability `IsArithmeticalIn`.

## Main declarations

- `PaperLib.ArithmeticalHierarchy.isSigma_zero_empty_iff_computablePred`,
  `PaperLib.ArithmeticalHierarchy.isDelta_one_iff_isSigma_zero`,
  `PaperLib.ArithmeticalHierarchy.isSigma_zero_mem_iff_turingReducible`,
  `PaperLib.ArithmeticalHierarchy.isDelta_one_mem_iff_turingReducible`
  (re-exported from `PaperLib.Computability.TuringDegree.DeltaTwo`):
  computability at the empty oracle, relativized Post complementation `Δ⁰₁(Z) = Σ⁰₀(Z)`, and
  Turing-reducibility characterizations for sets.
- `TauCeti.ArithmeticalHierarchy.IsSigma.mono_oracle`,
  `TauCeti.ArithmeticalHierarchy.IsPi.mono_oracle`,
  `TauCeti.ArithmeticalHierarchy.IsDelta.mono_oracle`,
  `TauCeti.ArithmeticalHierarchy.isSigma_congr_oracle`,
  `TauCeti.ArithmeticalHierarchy.isPi_congr_oracle`,
  `TauCeti.ArithmeticalHierarchy.isDelta_congr_oracle`
  (re-exported from `TauCeti.Computability.Hierarchy.Basic`):
  monotonicity and Turing-equivalence invariance of `Σ⁰ₙ`, `Π⁰ₙ`, and `Δ⁰ₙ` in the oracle.
- `PaperLib.ArithmeticalHierarchy.isSigma_two_iff_isSigma_one_jump`,
  `PaperLib.ArithmeticalHierarchy.isSigma_add_two_iff_isSigma_jump`,
  `PaperLib.ArithmeticalHierarchy.isPi_add_two_iff_isPi_jump`,
  `PaperLib.ArithmeticalHierarchy.isDelta_add_two_iff_isDelta_jump`,
  `PaperLib.ArithmeticalHierarchy.isSigma_succ_iff_isSigma_one_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.isPi_succ_iff_isPi_one_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.isDelta_succ_iff_isSigma_zero_iterate_jump`
  (re-exported from `PaperLib.Computability.TuringDegree.DeltaTwo`):
  jump-shift equivalences identifying `Σ⁰ₙ₊₂(Z)` with `Σ⁰ₙ₊₁(Z')` and `Σ⁰ₙ₊₁(Z)` with `Σ⁰₁(Z⁽ⁿ⁾)`.
- `PaperLib.ArithmeticalHierarchy.isSigma_succ_iff_exists_recursiveIn_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.isSigma_succ_iff_oneOneReducible_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.isSigma_succ_iff_manyOneReducible_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.isDelta_succ_mem_iff_turingReducible_iterate_jump`
  (re-exported from `PaperLib.Computability.TuringDegree.DeltaTwo`):
  relativized Post's Hierarchy Theorem characterizing `Σ⁰ₙ₊₁(Z)` via partial `Z⁽ⁿ⁾`-recursive
  domains, one-one reducibility, and many-one reducibility to `Z⁽ⁿ⁺¹⁾`, and `Δ⁰ₙ₊₁(Z)` sets via
  Turing reducibility to `Z⁽ⁿ⁾`.
- `PaperLib.ArithmeticalHierarchy.isSigma_succ_mem_iterate_jump`,
  `PaperLib.ArithmeticalHierarchy.not_isPi_succ_mem_iterate_jump`
  (re-exported from `PaperLib.Computability.TuringDegree.DeltaTwo`),
  `TauCeti.ArithmeticalHierarchy.isPi_add_one_compl_iterate_jump`,
  `TauCeti.ArithmeticalHierarchy.not_isSigma_add_one_compl_iterate_jump`,
  `TauCeti.ArithmeticalHierarchy.setOf_isDelta_ssubset_setOf_isSigma`,
  `TauCeti.ArithmeticalHierarchy.setOf_isDelta_ssubset_setOf_isPi`,
  `TauCeti.ArithmeticalHierarchy.setOf_isSigma_union_setOf_isPi_ssubset_setOf_isDelta_succ`:
  strictness of the relativized arithmetical hierarchy at every level.
- `TauCeti.ArithmeticalHierarchy.IsArithmeticalIn`,
  `TauCeti.ArithmeticalHierarchy.IsArithmeticalIn.of_turingReducible`,
  `TauCeti.ArithmeticalHierarchy.not_isArithmeticalIn_of_forall_iterate_jump_turingReducible`,
  `TauCeti.ArithmeticalHierarchy.isArithmeticalIn_jump`,
  `TauCeti.ArithmeticalHierarchy.not_isArithmeticalIn_omegaJump`:
  relative arithmetical definability, closure properties, downward closure under Turing
  reducibility, non-arithmeticality of uniform Turing upper bounds for all finite jumps, and
  explicit positive and negative witnesses.
-/

@[expose] public section

namespace TauCeti.ArithmeticalHierarchy

open PaperLib.ArithmeticalHierarchy

/-! ### Hierarchy strictness -/

section PostHierarchyStrictness

/-- Membership in the complement `(Set.jump^[n + 1] Z)ᶜ` belongs to `Π⁰ₙ₊₁` relative to `Z`. -/
theorem isPi_add_one_compl_iterate_jump (Z : Set ℕ) (n : ℕ) :
    IsPi Z (n + 1) (· ∈ (Set.jump^[n + 1] Z)ᶜ) := by
  classical
  exact isSigma_not_iff.1 ((isSigma_succ_mem_iterate_jump Z n).of_eq fun x ↦ by simp)

/-- **Hierarchy strictness (`Π⁰ₙ₊₁ \ Σ⁰ₙ₊₁`).** Membership in `(Set.jump^[n + 1] Z)ᶜ` does not
belong to `Σ⁰ₙ₊₁` relative to `Z`. -/
theorem not_isSigma_add_one_compl_iterate_jump (Z : Set ℕ) (n : ℕ) :
    ¬IsSigma Z (n + 1) (· ∈ (Set.jump^[n + 1] Z)ᶜ) := by
  intro hS
  exact not_isPi_succ_mem_iterate_jump Z n (isSigma_not_iff.1 hS)

/-- At every positive level `n + 1`, the `Δ⁰ₙ₊₁(Z)` sets form a strict subset of the `Σ⁰ₙ₊₁(Z)`
sets. -/
theorem setOf_isDelta_ssubset_setOf_isSigma (Z : Set ℕ) (n : ℕ) :
    {A : Set ℕ | IsDelta Z (n + 1) (· ∈ A)} ⊂ {A : Set ℕ | IsSigma Z (n + 1) (· ∈ A)} := by
  refine ssubset_iff_subset_not_subset.2 ⟨fun A hA ↦ (isDelta_iff.1 hA).1, ?_⟩
  intro hsub
  exact not_isPi_succ_mem_iterate_jump Z n
    (isDelta_iff.1 (hsub (isSigma_succ_mem_iterate_jump Z n))).2

/-- At every positive level `n + 1`, the `Δ⁰ₙ₊₁(Z)` sets form a strict subset of the `Π⁰ₙ₊₁(Z)`
sets. -/
theorem setOf_isDelta_ssubset_setOf_isPi (Z : Set ℕ) (n : ℕ) :
    {A : Set ℕ | IsDelta Z (n + 1) (· ∈ A)} ⊂ {A : Set ℕ | IsPi Z (n + 1) (· ∈ A)} := by
  refine ssubset_iff_subset_not_subset.2 ⟨fun A hA ↦ (isDelta_iff.1 hA).2, ?_⟩
  intro hsub
  exact not_isSigma_add_one_compl_iterate_jump Z n
    (isDelta_iff.1 (hsub (isPi_add_one_compl_iterate_jump Z n))).1

/-- At every positive level `n + 1`, the union of `Σ⁰ₙ₊₁(Z)` and `Π⁰ₙ₊₁(Z)` sets is strictly
contained in `Δ⁰ₙ₊₂(Z)`, witnessed by the parity join of `Set.jump^[n + 1] Z` with its
complement. -/
theorem setOf_isSigma_union_setOf_isPi_ssubset_setOf_isDelta_succ (Z : Set ℕ) (n : ℕ) :
    {A : Set ℕ | IsSigma Z (n + 1) (· ∈ A)} ∪ {A : Set ℕ | IsPi Z (n + 1) (· ∈ A)} ⊂
      {A : Set ℕ | IsDelta Z (n + 2) (· ∈ A)} := by
  refine ssubset_iff_subset_not_subset.2 ⟨?_, ?_⟩
  · rintro A (hS | hP)
    · exact hS.delta_succ
    · exact hP.delta_succ
  · intro hsub
    let K : Set ℕ := Set.jump^[n + 1] Z
    let J : Set ℕ := K.turingJoin Kᶜ
    have hK_red : TuringReducible K.oracle K.oracle := TuringReducible.refl K.oracle
    have hKc_red : TuringReducible Kᶜ.oracle K.oracle := Set.turingReducible_compl K
    have hJ_red : TuringReducible J.oracle K.oracle :=
      Set.oracle_turingJoin_turingReducible_iff.2 ⟨hK_red, hKc_red⟩
    have hJ_delta : IsDelta Z (n + 2) (· ∈ J) :=
      isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hJ_red
    rcases hsub hJ_delta with hJS | hJP
    · have hmul2 : Computable (fun x : ℕ ↦ 2 * x + 1) := Primrec.nat_double_succ.to_comp
      have hKc_sigma : IsSigma Z (n + 1) (· ∈ Kᶜ) :=
        (hJS.preimage hmul2.computableIn).of_eq fun x ↦ Set.two_mul_add_one_mem_turingJoin
      exact not_isSigma_add_one_compl_iterate_jump Z n hKc_sigma
    · have hmul : Computable (fun x : ℕ ↦ 2 * x) := Primrec.nat_double.to_comp
      have hK_pi : IsPi Z (n + 1) (· ∈ K) :=
        (hJP.preimage hmul.computableIn).of_eq fun x ↦ Set.two_mul_mem_turingJoin
      exact not_isPi_succ_mem_iterate_jump Z n hK_pi

end PostHierarchyStrictness

/-! ### Relative arithmetical definability and non-arithmetical upper bounds -/

section ArithmeticalDefinability

/-- A predicate `p` on a primitive-codable type `α` is **arithmetical in `Z`** if it belongs to
`Σ⁰ₙ` relative to `Z` for some finite quantifier level `n : ℕ`. -/
def IsArithmeticalIn (Z : Set ℕ) {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  ∃ n : ℕ, IsSigma Z n p

variable {Z A B : Set ℕ} {α β : Type*} [Primcodable α] [Primcodable β] {p q : α → Prop}

/-- Definitional unfolding of `TauCeti.ArithmeticalHierarchy.IsArithmeticalIn`. -/
theorem isArithmeticalIn_def (Z : Set ℕ) (p : α → Prop) :
    IsArithmeticalIn Z p = ∃ n : ℕ, IsSigma Z n p :=
  rfl

/-- A predicate is arithmetical in `Z` iff it belongs to `Σ⁰ₙ` relative to `Z` for some `n`. -/
@[simp, grind =]
theorem isArithmeticalIn_iff : IsArithmeticalIn Z p ↔ ∃ n : ℕ, IsSigma Z n p :=
  Iff.rfl

/-- Arithmetical definability depends only on the extension of the predicate. -/
theorem IsArithmeticalIn.of_eq (h : IsArithmeticalIn Z p) (hpq : ∀ x, p x ↔ q x) :
    IsArithmeticalIn Z q := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hn.of_eq hpq⟩

/-- Every `Σ⁰ₙ(Z)` predicate is arithmetical in `Z`. -/
theorem IsSigma.isArithmeticalIn {n : ℕ} (h : IsSigma Z n p) : IsArithmeticalIn Z p :=
  ⟨n, h⟩

/-- Every `Π⁰ₙ(Z)` predicate is arithmetical in `Z`. -/
theorem IsPi.isArithmeticalIn {n : ℕ} (h : IsPi Z n p) : IsArithmeticalIn Z p :=
  ⟨n + 1, h.sigma_succ⟩

/-- Every `Δ⁰ₙ(Z)` predicate is arithmetical in `Z`. -/
theorem IsDelta.isArithmeticalIn {n : ℕ} (h : IsDelta Z n p) : IsArithmeticalIn Z p :=
  (isDelta_iff.1 h).1.isArithmeticalIn

/-- A predicate is arithmetical in `Z` if and only if it belongs to `Π⁰ₙ(Z)` for some `n`. -/
theorem isArithmeticalIn_iff_exists_isPi :
    IsArithmeticalIn Z p ↔ ∃ n : ℕ, IsPi Z n p :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn.pi_succ⟩, fun ⟨_, hn⟩ ↦ hn.isArithmeticalIn⟩

/-- A predicate is arithmetical in `Z` if and only if it belongs to `Δ⁰ₙ(Z)` for some `n`. -/
theorem isArithmeticalIn_iff_exists_isDelta :
    IsArithmeticalIn Z p ↔ ∃ n : ℕ, IsDelta Z n p :=
  ⟨fun ⟨n, hn⟩ ↦ ⟨n + 1, hn.delta_succ⟩, fun ⟨_, hn⟩ ↦ hn.isArithmeticalIn⟩

/-- Membership in `A : Set ℕ` is arithmetical in `Z` if and only if `A.oracle` is Turing reducible
to some finite iterate `(Set.jump^[n] Z).oracle`. -/
theorem isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump :
    IsArithmeticalIn Z (· ∈ A) ↔
      ∃ n : ℕ, TuringReducible A.oracle (Set.jump^[n] Z).oracle := by
  rw [isArithmeticalIn_iff_exists_isDelta]
  constructor
  · rintro ⟨_ | n, hn⟩
    · exact ⟨0, isSigma_zero_mem_iff_turingReducible.1 (isDelta_zero_iff.1 hn)⟩
    · exact ⟨n, isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, isDelta_succ_mem_iff_turingReducible_iterate_jump.2 hn⟩

/-- Arithmetical predicates are closed under negation. -/
theorem IsArithmeticalIn.not (h : IsArithmeticalIn Z p) :
    IsArithmeticalIn Z (fun x ↦ ¬p x) := by
  obtain ⟨n, hn⟩ := isArithmeticalIn_iff_exists_isPi.1 h
  exact ⟨n, isSigma_not_iff.2 hn⟩

/-- Complementation preserves arithmetical definability relative to `Z`. -/
theorem isArithmeticalIn_not_iff :
    IsArithmeticalIn Z (fun x ↦ ¬p x) ↔ IsArithmeticalIn Z p := by
  classical
  exact ⟨fun h ↦ h.not.of_eq fun _ ↦ Classical.not_not, IsArithmeticalIn.not⟩

/-- Arithmetical predicates are closed under conjunction. -/
theorem IsArithmeticalIn.and (hp : IsArithmeticalIn Z p) (hq : IsArithmeticalIn Z q) :
    IsArithmeticalIn Z (fun x ↦ p x ∧ q x) := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hq
  exact ⟨max n m, (hn.of_le (le_max_left n m)).and (hm.of_le (le_max_right n m))⟩

/-- Arithmetical predicates are closed under disjunction. -/
theorem IsArithmeticalIn.or (hp : IsArithmeticalIn Z p) (hq : IsArithmeticalIn Z q) :
    IsArithmeticalIn Z (fun x ↦ p x ∨ q x) := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hq
  exact ⟨max n m, (hn.of_le (le_max_left n m)).or (hm.of_le (le_max_right n m))⟩

/-- Arithmetical predicates are closed under existential number quantification. -/
theorem IsArithmeticalIn.exists_nat {r : α × ℕ → Prop} (hr : IsArithmeticalIn Z r) :
    IsArithmeticalIn Z (fun x ↦ ∃ y, r (x, y)) := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨n + 1, hn.succ.exists_nat⟩

/-- Arithmetical predicates are closed under universal number quantification. -/
theorem IsArithmeticalIn.forall_nat {r : α × ℕ → Prop} (hr : IsArithmeticalIn Z r) :
    IsArithmeticalIn Z (fun x ↦ ∀ y, r (x, y)) := by
  obtain ⟨n, hn⟩ := hr
  exact (hn.pi_succ.forall_nat).isArithmeticalIn

/-- Arithmetical predicates are closed under `Z`-computable changes of parameters. -/
theorem IsArithmeticalIn.preimage (hp : IsArithmeticalIn Z p) {f : β → α}
    (hf : ComputableIn {Z.oracle} f) : IsArithmeticalIn Z (fun x ↦ p (f x)) := by
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, hn.preimage hf⟩

/-- Arithmetical definability is monotone in the oracle under Turing reducibility. -/
theorem IsArithmeticalIn.mono_oracle (hAB : TuringReducible A.oracle B.oracle)
    (hp : IsArithmeticalIn A p) : IsArithmeticalIn B p := by
  obtain ⟨n, hn⟩ := hp
  exact ⟨n, hn.mono_oracle hAB⟩

/-- Turing equivalent oracles define the same class of arithmetical predicates. -/
theorem isArithmeticalIn_congr_oracle (hAB : TuringEquivalent A.oracle B.oracle) :
    IsArithmeticalIn A p ↔ IsArithmeticalIn B p :=
  ⟨fun h ↦ h.mono_oracle hAB.1, fun h ↦ h.mono_oracle hAB.2⟩

/-- **Downward closure of arithmetical sets under Turing reducibility.** If `A ≤ᵀ B` and `B` is
arithmetical in `Z`, then `A` is arithmetical in `Z`. -/
theorem IsArithmeticalIn.of_turingReducible (hAB : TuringReducible A.oracle B.oracle)
    (hB : IsArithmeticalIn Z (· ∈ B)) : IsArithmeticalIn Z (· ∈ A) := by
  obtain ⟨n, hn⟩ := isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump.1 hB
  exact isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump.2 ⟨n, hAB.trans hn⟩

/-- **Non-arithmeticality of uniform jump upper bounds.** No set `U` whose oracle computes every
finite iterate `(Set.jump^[n] Z).oracle` can be arithmetical in `Z`. -/
theorem not_isArithmeticalIn_of_forall_iterate_jump_turingReducible {U : Set ℕ}
    (hU : ∀ n : ℕ, TuringReducible (Set.jump^[n] Z).oracle U.oracle) :
    ¬IsArithmeticalIn Z (· ∈ U) := by
  intro hA
  obtain ⟨n, hn⟩ := isArithmeticalIn_mem_iff_exists_turingReducible_iterate_jump.1 hA
  exact Set.not_iterate_jump_turingReducible_of_lt Z (Nat.lt_succ_self n) ((hU (n + 1)).trans hn)

/-- Positive witness: `Z.jump` is arithmetical in `Z`. -/
theorem isArithmeticalIn_jump (Z : Set ℕ) : IsArithmeticalIn Z (· ∈ Z.jump) :=
  ⟨1, isSigma_succ_mem_iterate_jump Z 0⟩

/-- Negative witness: the `ω`-jump `Z.omegaJump` is not arithmetical in `Z`. -/
theorem not_isArithmeticalIn_omegaJump (Z : Set ℕ) :
    ¬IsArithmeticalIn Z (· ∈ Z.omegaJump) :=
  not_isArithmeticalIn_of_forall_iterate_jump_turingReducible
    (Set.turingReducible_iterate_jump_omegaJump Z)

end ArithmeticalDefinability

end TauCeti.ArithmeticalHierarchy
