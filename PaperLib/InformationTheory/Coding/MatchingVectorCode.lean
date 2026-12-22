module

public import PaperLib.InformationTheory.Coding.LocallyDecodable
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Vector Families and 3-Query Matching Vector Codes

This module formalizes `S`-matching vector families, unrestricted and `r`-restricted matching
vector families over `ZMod m`, extremal family sizes `MV(m, n)` (`maxMVFSize`) and
`MV(m, n, r)` (`maxRestrictedMVFSize`), the divisor-minimality prime-factor bound modulo `m`,
Yekhanin's `3`-query matching vector codes with their `(3, δ, 3 * δ)`- and `(3, 1 / 12, 1 / 4)`-
local decoding guarantees, Dirichlet's finite-field instantiation of `3`-restricted matching
vector families, and concrete positive and negative witnesses in `(ZMod 6)^4`.

## Main declarations

* `InformationTheory.IsSMatchingVectorFamily`, `InformationTheory.isSMatchingVectorFamily_def`,
  `InformationTheory.isSMatchingVectorFamily_iff`: `S`-matching vector families modulo `m`,
  together with basic dot-product, monotonicity, injectivity, cardinality, and modulus bounds.
* `InformationTheory.IsMatchingVectorFamily`, `InformationTheory.isMatchingVectorFamily_def`,
  `InformationTheory.isMatchingVectorFamily_iff`: unrestricted matching vector families modulo `m`
  and equivalence with `S = Finset.univ.erase 0`.
* `InformationTheory.IsRestrictedMVF`, `InformationTheory.isRestrictedMVF_def`,
  `InformationTheory.isRestrictedMVF_iff`: `r`-restricted matching vector families
  (`|S| + 1 ≤ r`).
* `InformationTheory.maxMVFSize`, `InformationTheory.maxMVFSize_def`,
  `InformationTheory.maxRestrictedMVFSize`, `InformationTheory.maxRestrictedMVFSize_def`:
  extremal matching vector family sizes, upper bounds `≤ m ^ n`, and lower bounds `1 ≤`.
* `InformationTheory.reduceFamilyMod`, `InformationTheory.reduceFamilyMod_def`,
  `InformationTheory.reduceFamilyMod_apply`, `InformationTheory.reduceFamilyMod_dotProduct`,
  `InformationTheory.primeFactors_card_le_of_minimal_sMVF`: modular reduction of vector families
  and the prime-factor bound `m.primeFactors.card ≤ S.card` for divisor-minimal families.
* `InformationTheory.mvCodeEncode`, `InformationTheory.mvCodeEncode_def`,
  `InformationTheory.mvCodeEncode_apply`, `InformationTheory.ThreeQueryMVCode`,
  `InformationTheory.ThreeQueryMVCode.encode`, `InformationTheory.ThreeQueryMVCode.encode_def`,
  `InformationTheory.ThreeQueryMVCode.encode_apply`: Yekhanin's matching vector code encoding and
  `3`-query matching vector code structure.
* `InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode`,
  `InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode_quarter`: `(3, δ, 3 * δ)`- and
  `(3, 1 / 12, 1 / 4)`-local decodability of `ThreeQueryMVCode` using `ULift` coin spaces.
* `InformationTheory.exists_threeQueryMVCode_of_isRestrictedMVF`: Dirichlet prime-field existence
  of a `ThreeQueryMVCode` realizing any `3`-restricted matching vector family modulo `m ≥ 1`.
* `InformationTheory.exists_minimal_threeRestrictedMVF_mod_six`,
  `InformationTheory.exists_threeQueryMVCode_mod_six_zmod_seven`,
  `InformationTheory.exists_not_isMatchingVectorFamily_mod_six`,
  `InformationTheory.exists_isMatchingVectorFamily_not_isRestrictedMVF_mod_six`: concrete
  divisor-minimal positive witness, finite-field code witness, and negative witnesses for
  `m = 6`, `n = 4`, `K = 3`.

## References

* Sidhant Saraogi, *Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector
  Families*, arXiv:2608.27859 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

open scoped BigOperators

/-! ### Matching vector families and extremal bounds -/

section MatchingVectorFamilies

/-- An `S`-matching vector family in `(ZMod m)^n` of size `K`: a pair of vector families
`u, v : Fin K → Fin n → ZMod m` with `0 ∉ S`, `u i ⬝ᵥ v i = 0` for all `i`, and
`u i ⬝ᵥ v j ∈ S` for all `i ≠ j`. -/
def IsSMatchingVectorFamily {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) : Prop :=
  (0 : ZMod m) ∉ S ∧
  (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
  (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S)

/-- Definitional equality characterizing `IsSMatchingVectorFamily`. -/
theorem isSMatchingVectorFamily_def {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) :
    IsSMatchingVectorFamily S u v =
      ((0 : ZMod m) ∉ S ∧
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S)) := by
  rfl

/-- Unfolding equivalence characterizing `IsSMatchingVectorFamily`. -/
theorem isSMatchingVectorFamily_iff {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) :
    IsSMatchingVectorFamily S u v ↔
      (0 : ZMod m) ∉ S ∧
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S) := by
  rfl

/-- In an `S`-matching vector family, zero cannot belong to `S`. -/
theorem IsSMatchingVectorFamily.zero_notMem {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    (0 : ZMod m) ∉ S :=
  h.1

/-- Every diagonal inner product `u i ⬝ᵥ v i` in an `S`-matching vector family is `0`. -/
theorem IsSMatchingVectorFamily.dotProduct_self {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) (i : Fin K) :
    u i ⬝ᵥ v i = 0 :=
  h.2.1 i

/-- Every off-diagonal inner product `u i ⬝ᵥ v j` (`i ≠ j`) in an `S`-matching vector family
belongs to `S`. -/
theorem IsSMatchingVectorFamily.dotProduct_mem_of_ne {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    {i j : Fin K} (hij : i ≠ j) :
    u i ⬝ᵥ v j ∈ S :=
  h.2.2 i j hij

/-- Every off-diagonal inner product `u i ⬝ᵥ v j` (`i ≠ j`) in an `S`-matching vector family
is nonzero. -/
theorem IsSMatchingVectorFamily.dotProduct_ne_zero_of_ne {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    {i j : Fin K} (hij : i ≠ j) :
    u i ⬝ᵥ v j ≠ 0 := by
  intro h0
  exact h.zero_notMem (h0 ▸ h.dotProduct_mem_of_ne hij)

/-- Enlarging the residue set `S ⊆ S'` while avoiding `0` preserves `IsSMatchingVectorFamily`. -/
theorem IsSMatchingVectorFamily.mono {m n K : ℕ} {S S' : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    (hSS' : S ⊆ S') (h0 : (0 : ZMod m) ∉ S') :
    IsSMatchingVectorFamily S' u v :=
  ⟨h0, h.2.1, fun i j hij ↦ hSS' (h.2.2 i j hij)⟩

/-- The left family `u` of any `S`-matching vector family is injective. -/
theorem IsSMatchingVectorFamily.injective_left {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    Function.Injective u := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.dotProduct_ne_zero_of_ne hne
  rw [hij, h.dotProduct_self j] at h1
  exact h1 rfl

/-- The right family `v` of any `S`-matching vector family is injective. -/
theorem IsSMatchingVectorFamily.injective_right {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.dotProduct_ne_zero_of_ne hne
  rw [← hij, h.dotProduct_self i] at h1
  exact h1 rfl

/-- Any `S`-matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size `K ≤ m ^ n`. -/
theorem IsSMatchingVectorFamily.card_le_pow {m n K : ℕ} [NeZero m] {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    K ≤ m ^ n := by
  simpa [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective u h.injective_left

/-- Any `S`-matching vector family of size `K ≥ 2` forces `m ≠ 1`. -/
theorem IsSMatchingVectorFamily.modulus_ne_one {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) (hK : 2 ≤ K) :
    m ≠ 1 := by
  rintro rfl
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro heq
    have : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  exact h.dotProduct_ne_zero_of_ne hne (Subsingleton.elim _ _)

/-- An unrestricted matching vector family in `(ZMod m)^n`: `u i ⬝ᵥ v i = 0` for all `i` and
`u i ⬝ᵥ v j ≠ 0` for all `i ≠ j`. -/
def IsMatchingVectorFamily {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
  (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0)

/-- Definitional equality characterizing `IsMatchingVectorFamily`. -/
theorem isMatchingVectorFamily_def {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v =
      ((∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0)) := by
  rfl

/-- Unfolding equivalence characterizing `IsMatchingVectorFamily`. -/
theorem isMatchingVectorFamily_iff {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v ↔
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0) := by
  rfl

/-- Every `S`-matching vector family is an unrestricted matching vector family. -/
theorem IsSMatchingVectorFamily.isMatchingVectorFamily {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    IsMatchingVectorFamily u v :=
  ⟨h.dotProduct_self, fun _ _ hij ↦ h.dotProduct_ne_zero_of_ne hij⟩

/-- For `m ≥ 1`, unrestricted matching vector families coincide with `(ZMod m \ {0})`-matching
vector families. -/
theorem isMatchingVectorFamily_iff_isSMatchingVectorFamily {m n K : ℕ} [NeZero m]
    (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v ↔
      IsSMatchingVectorFamily (Finset.univ.erase 0) u v := by
  constructor
  · rintro ⟨hdiag, hoff⟩
    refine ⟨Finset.notMem_erase 0 Finset.univ, hdiag, fun i j hij ↦ ?_⟩
    exact Finset.mem_erase.mpr ⟨hoff i j hij, Finset.mem_univ _⟩
  · exact IsSMatchingVectorFamily.isMatchingVectorFamily

/-- The left family `u` of any matching vector family is injective. -/
theorem IsMatchingVectorFamily.injective_left {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    Function.Injective u := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.2 i j hne
  rw [hij, h.1 j] at h1
  exact h1 rfl

/-- The right family `v` of any matching vector family is injective. -/
theorem IsMatchingVectorFamily.injective_right {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.2 i j hne
  rw [← hij, h.1 i] at h1
  exact h1 rfl

/-- Any matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size `K ≤ m ^ n`. -/
theorem IsMatchingVectorFamily.card_le_pow {m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    K ≤ m ^ n := by
  simpa [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective u h.injective_left

/-- An `r`-restricted matching vector family in `(ZMod m)^n` is an `S`-matching vector family
for some residue set `S ⊆ ZMod m \ {0}` satisfying `S.card + 1 ≤ r`. -/
def IsRestrictedMVF (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  ∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v

/-- Definitional equality characterizing `IsRestrictedMVF`. -/
theorem isRestrictedMVF_def (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsRestrictedMVF r u v =
      (∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v) := by
  rfl

/-- Unfolding equivalence characterizing `IsRestrictedMVF`. -/
theorem isRestrictedMVF_iff (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsRestrictedMVF r u v ↔
      ∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v := by
  rfl

/-- Every `r`-restricted matching vector family is an unrestricted matching vector family. -/
theorem IsRestrictedMVF.isMatchingVectorFamily {r m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    IsMatchingVectorFamily u v := by
  rcases h with ⟨S, _, hS⟩
  exact hS.isMatchingVectorFamily

/-- Monotonicity of `IsRestrictedMVF` in the query parameter `r ≤ r'`. -/
theorem IsRestrictedMVF.mono {r r' m n K : ℕ} (hrr' : r ≤ r')
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    IsRestrictedMVF r' u v := by
  rcases h with ⟨S, hcard, hS⟩
  exact ⟨S, hcard.trans hrr', hS⟩

/-- Any `r`-restricted matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size
`K ≤ m ^ n`. -/
theorem IsRestrictedMVF.card_le_pow {r m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    K ≤ m ^ n :=
  h.isMatchingVectorFamily.card_le_pow

/-- Extremal size `MV(m, n)` of the largest matching vector family in `(ZMod m)^n`. -/
noncomputable def maxMVFSize (m n : ℕ) : ℕ :=
  sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v}

/-- Definitional equality characterizing `maxMVFSize`. -/
theorem maxMVFSize_def (m n : ℕ) :
    maxMVFSize m n =
      sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v} := by
  rfl

/-- Extremal size `MV(m, n, r)` of the largest `r`-restricted matching vector family in
`(ZMod m)^n`. -/
noncomputable def maxRestrictedMVFSize (m n r : ℕ) : ℕ :=
  sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v}

/-- Definitional equality characterizing `maxRestrictedMVFSize`. -/
theorem maxRestrictedMVFSize_def (m n r : ℕ) :
    maxRestrictedMVFSize m n r =
      sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v} := by
  rfl

/-- For `m ≥ 1`, the set of achievable matching vector family sizes in `(ZMod m)^n` is bounded
above by `m ^ n`. -/
theorem bddAbove_mvfSizeSet (m n : ℕ) [NeZero m] :
    BddAbove {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v} :=
  ⟨m ^ n, fun _ ⟨_, _, h⟩ ↦ h.card_le_pow⟩

/-- For `m ≥ 1`, the set of achievable `r`-restricted matching vector family sizes in
`(ZMod m)^n` is bounded above by `m ^ n`. -/
theorem bddAbove_restrictedMVFSizeSet (m n r : ℕ) [NeZero m] :
    BddAbove {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v} :=
  ⟨m ^ n, fun _ ⟨_, _, h⟩ ↦ h.card_le_pow⟩

/-- Every matching vector family of size `K` in `(ZMod m)^n` (`m ≥ 1`) satisfies
`K ≤ maxMVFSize m n`. -/
theorem le_maxMVFSize {m n K : ℕ} [NeZero m] {u v : Fin K → Fin n → ZMod m}
    (h : IsMatchingVectorFamily u v) :
    K ≤ maxMVFSize m n :=
  le_csSup (bddAbove_mvfSizeSet m n) ⟨u, v, h⟩

/-- Every `r`-restricted matching vector family of size `K` in `(ZMod m)^n` (`m ≥ 1`) satisfies
`K ≤ maxRestrictedMVFSize m n r`. -/
theorem le_maxRestrictedMVFSize {m n r K : ℕ} [NeZero m] {u v : Fin K → Fin n → ZMod m}
    (h : IsRestrictedMVF r u v) :
    K ≤ maxRestrictedMVFSize m n r :=
  le_csSup (bddAbove_restrictedMVFSizeSet m n r) ⟨u, v, h⟩

/-- Upper bound criterion for `maxRestrictedMVFSize`: if every `r`-restricted matching vector
family in `(ZMod m)^n` has size `≤ B`, then `maxRestrictedMVFSize m n r ≤ B`. -/
theorem maxRestrictedMVFSize_le_of_forall {m n r B : ℕ}
    (hB : ∀ (K : ℕ) (u v : Fin K → Fin n → ZMod m), IsRestrictedMVF r u v → K ≤ B) :
    maxRestrictedMVFSize m n r ≤ B := by
  rw [maxRestrictedMVFSize_def]
  by_cases hne : ({K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v}).Nonempty
  · exact csSup_le hne (fun K ⟨u, v, huv⟩ ↦ hB K u v huv)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le B

/-- Trivial exponential upper bound `maxRestrictedMVFSize m n r ≤ m ^ n` for `m ≥ 1`. -/
theorem maxRestrictedMVFSize_le_pow (m n r : ℕ) [NeZero m] :
    maxRestrictedMVFSize m n r ≤ m ^ n :=
  maxRestrictedMVFSize_le_of_forall (fun _ _ _ h ↦ h.card_le_pow)

/-- For `m ≥ 1`, there always exists a matching vector family of size `1` in `(ZMod m)^n`, so
`1 ≤ maxMVFSize m n`. -/
theorem one_le_maxMVFSize (m n : ℕ) [NeZero m] :
    1 ≤ maxMVFSize m n := by
  refine le_maxMVFSize (u := (0 : Fin 1 → Fin n → ZMod m))
    (v := (0 : Fin 1 → Fin n → ZMod m)) ?_
  refine ⟨fun _ ↦ by simp, fun i j hij ↦ ?_⟩
  exact False.elim (hij (Subsingleton.elim i j))

/-- For `m ≥ 1` and `1 ≤ r`, the singleton zero pair witnesses
`1 ≤ maxRestrictedMVFSize m n r`. -/
theorem one_le_maxRestrictedMVFSize (m n r : ℕ) [NeZero m] (hr : 1 ≤ r) :
    1 ≤ maxRestrictedMVFSize m n r := by
  refine le_maxRestrictedMVFSize (r := r) (u := (0 : Fin 1 → Fin n → ZMod m))
    (v := (0 : Fin 1 → Fin n → ZMod m)) ?_
  refine ⟨∅, by simpa using hr, Finset.notMem_empty 0, fun _ ↦ by simp, fun i j hij ↦ ?_⟩
  exact False.elim (hij (Subsingleton.elim i j))

end MatchingVectorFamilies

/-! ### Reduction modulo divisors and prime-factor bound -/

section ModularReduction

/-- Entrywise reduction of a vector family `u : Fin K → Fin n → ZMod m` modulo `m'`. -/
def reduceFamilyMod (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m) :
    Fin K → Fin n → ZMod m' :=
  fun i j ↦ ZMod.cast (u i j)

/-- Definitional equality characterizing `reduceFamilyMod`. -/
theorem reduceFamilyMod_def (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod m' u = fun i j ↦ ZMod.cast (u i j) := by
  rfl

/-- Evaluation of `reduceFamilyMod` at vector index `i` and coordinate `j`. -/
@[simp]
theorem reduceFamilyMod_apply (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m)
    (i : Fin K) (j : Fin n) :
    reduceFamilyMod m' u i j = ZMod.cast (u i j) := by
  rfl

/-- When `m' ∣ m`, reducing two vector families modulo `m'` commutes with inner products. -/
theorem reduceFamilyMod_dotProduct {m' m n K : ℕ} (h : m' ∣ m)
    (u v : Fin K → Fin n → ZMod m) (i j : Fin K) :
    reduceFamilyMod m' u i ⬝ᵥ reduceFamilyMod m' v j = ZMod.cast (u i ⬝ᵥ v j) := by
  simp only [dotProduct, reduceFamilyMod_apply, ← ZMod.castHom_apply (h := h) (R := ZMod m')]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul]

private theorem zmod_cast_eq_zero_iff_dvd {m m' : ℕ} [NeZero m] (x : ZMod m) :
    (ZMod.cast x : ZMod m') = 0 ↔ m' ∣ x.val := by
  rw [ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod m') m' x.val]

/-- If `(u, v)` is an `S`-matching vector family modulo `m` and remains a matching vector
family modulo a divisor `m' ∣ m`, then `(u, v) mod m'` is `(S.card + 1)`-restricted modulo
`m'`. -/
theorem IsSMatchingVectorFamily.isRestrictedMVF_reduceFamilyMod_of_isMatchingVectorFamily
    {m m' n K : ℕ} {S : Finset (ZMod m)} {u v : Fin K → Fin n → ZMod m}
    (hS : IsSMatchingVectorFamily S u v) (hdvd : m' ∣ m)
    (hMVF : IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    IsRestrictedMVF (S.card + 1) (reduceFamilyMod m' u) (reduceFamilyMod m' v) := by
  classical
  refine ⟨(S.image (ZMod.cast : ZMod m → ZMod m')).erase 0, ?_, ?_⟩
  · have h1 : ((S.image (ZMod.cast : ZMod m → ZMod m')).erase 0).card ≤
        (S.image (ZMod.cast : ZMod m → ZMod m')).card := Finset.card_erase_le
    have h2 : (S.image (ZMod.cast : ZMod m → ZMod m')).card ≤ S.card := Finset.card_image_le
    omega
  · refine ⟨Finset.notMem_erase 0 _, hMVF.1, fun i j hij ↦ ?_⟩
    rw [Finset.mem_erase]
    refine ⟨hMVF.2 i j hij, ?_⟩
    rw [reduceFamilyMod_dotProduct hdvd]
    exact Finset.mem_image_of_mem _ (hS.dotProduct_mem_of_ne hij)

/-- If `(u, v)` is an `S`-matching vector family modulo `m` that fails to be a matching vector
family modulo every proper divisor `m' ∣ m` (`m' < m`), then `m` has at most `S.card` distinct
prime factors. -/
theorem primeFactors_card_le_of_minimal_sMVF {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (hMVF : IsSMatchingVectorFamily S u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    m.primeFactors.card ≤ S.card := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have : NeZero m := ⟨hm0⟩
  have hex : ∀ p ∈ m.primeFactors, ∃ s ∈ S, (m / p) ∣ s.val := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hmp_dvd : (m / p) ∣ m := Nat.div_dvd_of_dvd hp_dvd
    have hmp_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp_prime.one_lt
    have hnot := hmin (m / p) hmp_dvd hmp_lt
    rw [isMatchingVectorFamily_iff, not_and_or] at hnot
    have hdiag : ∀ i : Fin K,
        reduceFamilyMod (m / p) u i ⬝ᵥ reduceFamilyMod (m / p) v i = 0 := by
      intro i
      rw [reduceFamilyMod_dotProduct hmp_dvd, hMVF.dotProduct_self i, ZMod.cast_zero]
    rcases hnot with hnot_diag | hnot_off
    · exact False.elim (hnot_diag hdiag)
    · push Not at hnot_off
      rcases hnot_off with ⟨i, j, hij, hzero⟩
      rw [reduceFamilyMod_dotProduct hmp_dvd, zmod_cast_eq_zero_iff_dvd] at hzero
      exact ⟨u i ⬝ᵥ v j, hMVF.dotProduct_mem_of_ne hij, hzero⟩
  choose f hf_mem hf_dvd using hex
  have hinj : Set.InjOn (fun p : ℕ ↦ if hp : p ∈ m.primeFactors then f p hp else 0)
      (m.primeFactors : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    by_contra hne
    have hp₁_prime : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂_prime : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hp₁_dvd : p₁ ∣ m := Nat.dvd_of_mem_primeFactors hp₁
    have hp₂_dvd : p₂ ∣ m := Nat.dvd_of_mem_primeFactors hp₂
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁_prime hp₂_prime).mpr hne
    have hpq_dvd : p₁ * p₂ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
    rcases hpq_dvd with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp only [mul_zero] at hr
        exact False.elim (hm0 hr)
      · exact hpos
    have hmp₁ : m / p₁ = p₂ * r := by
      rw [hr, mul_assoc]
      exact Nat.mul_div_right (p₂ * r) hp₁_prime.pos
    have hmp₂ : m / p₂ = p₁ * r := by
      have hr' : m = p₂ * (p₁ * r) := by rw [hr]; ring
      rw [hr']
      exact Nat.mul_div_right (p₁ * r) hp₂_prime.pos
    let s := f p₁ hp₁
    have hd₁ : p₂ * r ∣ s.val := hmp₁ ▸ hf_dvd p₁ hp₁
    have hd₂ : p₁ * r ∣ s.val := by
      have : (m / p₂) ∣ (f p₂ hp₂).val := hf_dvd p₂ hp₂
      rwa [hmp₂, ← heq] at this
    rcases hd₁ with ⟨k, hk⟩
    have hd₂' : r * p₁ ∣ r * (p₂ * k) := by
      have h1 : r * p₁ = p₁ * r := mul_comm r p₁
      have h2 : r * (p₂ * k) = s.val := by rw [hk]; ring
      rw [h1, h2]
      exact hd₂
    have hp₁_dvd_p₂k : p₁ ∣ p₂ * k := (Nat.mul_dvd_mul_iff_left hr_pos).mp hd₂'
    have hp₁_dvd_k : p₁ ∣ k := hcop.dvd_of_dvd_mul_left hp₁_dvd_p₂k
    rcases hp₁_dvd_k with ⟨t, rfl⟩
    have hm_dvd_s : m ∣ s.val := ⟨t, by rw [hk, hr]; ring⟩
    have hs_pos : 0 < s.val := by
      by_contra hs0
      have hs_eq0 : s = 0 :=
        (ZMod.val_eq_zero s).mp (Nat.le_zero.mp (not_lt.mp hs0))
      exact hMVF.zero_notMem (hs_eq0 ▸ hf_mem p₁ hp₁)
    exact Nat.not_le_of_gt (ZMod.val_lt s) (Nat.le_of_dvd hs_pos hm_dvd_s)
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ ↦ if hp : p ∈ m.primeFactors then f p hp else 0) ?_ hinj
  intro p hp
  rw [Finset.mem_coe] at hp
  simpa [hp] using hf_mem p hp

end ModularReduction

/-! ### Matching vector codes and 3-query local decodability -/

section MatchingVectorCode

/-- Yekhanin's matching vector code encoding map: given `u : Fin K → Fin n → ZMod m`, an
element `ζ : A`, and a coordinate equivalence `e : Fin N ≃ (Fin n → ZMod m)`, sends message
`x : Fin K → A` to the codeword `idx ↦ ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ e idx).val)`. -/
def mvCodeEncode {m n K N : ℕ} {A : Type*} [CommRing A]
    (u : Fin K → Fin n → ZMod m) (ζ : A) (e : Fin N ≃ (Fin n → ZMod m))
    (x : Fin K → A) (idx : Fin N) : A :=
  ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ e idx).val)

/-- Definitional equality characterizing `mvCodeEncode`. -/
theorem mvCodeEncode_def {m n K N : ℕ} {A : Type*} [CommRing A]
    (u : Fin K → Fin n → ZMod m) (ζ : A) (e : Fin N ≃ (Fin n → ZMod m)) :
    mvCodeEncode u ζ e =
      fun x idx ↦ ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ e idx).val) := by
  rfl

/-- Coordinate evaluation formula for `mvCodeEncode`. -/
@[simp]
theorem mvCodeEncode_apply {m n K N : ℕ} {A : Type*} [CommRing A]
    (u : Fin K → Fin n → ZMod m) (ζ : A) (e : Fin N ≃ (Fin n → ZMod m))
    (x : Fin K → A) (idx : Fin N) :
    mvCodeEncode u ζ e x idx = ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ e idx).val) := by
  rfl

/-- A `3`-query matching vector code constructed from a `3`-restricted matching vector
family `(u, v)` in `(ZMod m)^n` of size `K` and a primitive `m`-th root of unity `ζ` in a
field `A`, indexed over `Fin N` with `N = m ^ n`. -/
structure ThreeQueryMVCode (m n K N : ℕ) (A : Type*) [Field A] where
  /-- Left vector family in `(ZMod m)^n`. -/
  u : Fin K → Fin n → ZMod m
  /-- Right vector family in `(ZMod m)^n`. -/
  v : Fin K → Fin n → ZMod m
  /-- Primitive `m`-th root of unity in `A`. -/
  ζ : A
  /-- Bijection identifying codeword positions `Fin N` with `(ZMod m)^n`. -/
  coordEquiv : Fin N ≃ (Fin n → ZMod m)
  /-- Proof that `ζ` is a primitive `m`-th root of unity in `A`. -/
  isPrimitiveRoot : IsPrimitiveRoot ζ m
  /-- Proof that `(u, v)` is a `3`-restricted matching vector family modulo `m`. -/
  isThreeRestricted : IsRestrictedMVF 3 u v
  /-- Codeword length relation `N = m ^ n`. -/
  codeword_length_eq : N = m ^ n

/-- The encoding map `(Fin K → A) → (Fin N → A)` of a `ThreeQueryMVCode`. -/
def ThreeQueryMVCode.encode {m n K N : ℕ} {A : Type*} [Field A]
    (M : ThreeQueryMVCode m n K N A) : (Fin K → A) → (Fin N → A) :=
  mvCodeEncode M.u M.ζ M.coordEquiv

/-- Definitional equality characterizing `ThreeQueryMVCode.encode`. -/
theorem ThreeQueryMVCode.encode_def {m n K N : ℕ} {A : Type*} [Field A]
    (M : ThreeQueryMVCode m n K N A) :
    M.encode = mvCodeEncode M.u M.ζ M.coordEquiv := by
  rfl

/-- Coordinate evaluation formula for `ThreeQueryMVCode.encode`. -/
@[simp]
theorem ThreeQueryMVCode.encode_apply {m n K N : ℕ} {A : Type*} [Field A]
    (M : ThreeQueryMVCode m n K N A) (x : Fin K → A) (idx : Fin N) :
    M.encode x idx = ∑ j : Fin K, x j * M.ζ ^ ((M.u j ⬝ᵥ M.coordEquiv idx).val) := by
  rfl

private theorem primitiveRoot_pow_val_add {m : ℕ} [NeZero m] {A : Type*} [CommMonoid A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ m) (a b : ZMod m) :
    ζ ^ ((a + b).val) = ζ ^ a.val * ζ ^ b.val := by
  have hmod : (a.val + b.val) % m = (a + b).val := (ZMod.val_add a b).symm
  have hdiv : m * ((a.val + b.val) / m) + (a + b).val = a.val + b.val := by
    rw [← hmod]
    exact Nat.div_add_mod (a.val + b.val) m
  calc ζ ^ ((a + b).val)
      = 1 ^ ((a.val + b.val) / m) * ζ ^ ((a + b).val) := by simp
    _ = (ζ ^ m) ^ ((a.val + b.val) / m) * ζ ^ ((a + b).val) := by rw [hζ.pow_eq_one]
    _ = ζ ^ (m * ((a.val + b.val) / m) + (a + b).val) := by rw [pow_add, pow_mul]
    _ = ζ ^ (a.val + b.val) := by rw [hdiv]
    _ = ζ ^ a.val * ζ ^ b.val := pow_add ζ a.val b.val

private theorem primitiveRoot_pow_val_add_nsmul {m : ℕ} [NeZero m] {A : Type*} [CommMonoid A]
    {ζ : A} (hζ : IsPrimitiveRoot ζ m) (a b : ZMod m) :
    ∀ t : ℕ, ζ ^ ((a + (t : ZMod m) * b).val) = ζ ^ a.val * (ζ ^ b.val) ^ t
  | 0 => by simp
  | t + 1 => by
    have heq : a + (((t + 1 : ℕ) : ZMod m) * b) = (a + (t : ZMod m) * b) + b := by
      push_cast
      ring
    rw [heq, primitiveRoot_pow_val_add hζ, primitiveRoot_pow_val_add_nsmul hζ a b t,
      pow_succ, mul_assoc]

private theorem dotProduct_add_nsmul {n m : ℕ} (u z v : Fin n → ZMod m) (t : ℕ) :
    u ⬝ᵥ (z + (t : ℕ) • v) = (u ⬝ᵥ z) + (t : ZMod m) * (u ⬝ᵥ v) := by
  rw [dotProduct_add, dotProduct_smul, nsmul_eq_mul]

private theorem mvCodeEncode_symm_add_nsmul {m n K N : ℕ} [NeZero m] {A : Type*} [Field A]
    (u : Fin K → Fin n → ZMod m) {ζ : A} (hζ : IsPrimitiveRoot ζ m)
    (e : Fin N ≃ (Fin n → ZMod m)) (x : Fin K → A) (v : Fin n → ZMod m)
    (z : Fin n → ZMod m) (t : ℕ) :
    mvCodeEncode u ζ e x (e.symm (z + (t : ℕ) • v)) =
      ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) * (ζ ^ ((u j ⬝ᵥ v).val)) ^ t := by
  rw [mvCodeEncode_apply, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_add_nsmul, primitiveRoot_pow_val_add_nsmul hζ, mul_assoc]

private theorem mvCode_three_query_reconstruct {m n K N : ℕ} [NeZero m] {A : Type*} [Field A]
    {u v : Fin K → Fin n → ZMod m} {α β : ZMod m}
    (hMVF : IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) u v)
    {ζ : A} (hζ : IsPrimitiveRoot ζ m) (e : Fin N ≃ (Fin n → ZMod m))
    (x : Fin K → A) (i : Fin K) (z : Fin n → ZMod m) :
    let lamA : A := ζ ^ α.val
    let lamB : A := ζ ^ β.val
    let c₀ : A := lamA * lamB
    let c₁ : A := -(lamA + lamB)
    let c₂ : A := 1
    let denom : A := (1 - lamA) * (1 - lamB) * ζ ^ ((u i ⬝ᵥ z).val)
    denom ≠ 0 ∧
      denom⁻¹ *
        (c₀ * mvCodeEncode u ζ e x (e.symm (z + (0 : ℕ) • v i)) +
         c₁ * mvCodeEncode u ζ e x (e.symm (z + (1 : ℕ) • v i)) +
         c₂ * mvCodeEncode u ζ e x (e.symm (z + (2 : ℕ) • v i))) = x i := by
  intro lamA lamB c₀ c₁ c₂ denom
  have hα_ne : α ≠ 0 := fun h0 ↦ hMVF.zero_notMem (h0 ▸ Finset.mem_insert_self α {β})
  have hβ_ne : β ≠ 0 := fun h0 ↦
    hMVF.zero_notMem (h0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self β))
  have hα_val_pos : α.val ≠ 0 := fun h0 ↦ hα_ne ((ZMod.val_eq_zero α).mp h0)
  have hβ_val_pos : β.val ≠ 0 := fun h0 ↦ hβ_ne ((ZMod.val_eq_zero β).mp h0)
  have hlamA_ne1 : lamA ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hα_val_pos (ZMod.val_lt α)
  have hlamB_ne1 : lamB ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hβ_val_pos (ZMod.val_lt β)
  have hζ_ne0 : ζ ≠ 0 := hζ.ne_zero (NeZero.ne m)
  have hdenom_ne : denom ≠ 0 := by
    dsimp [denom]
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (Ne.symm hlamA_ne1))
      (sub_ne_zero.mpr (Ne.symm hlamB_ne1))) (pow_ne_zero _ hζ_ne0)
  refine ⟨hdenom_ne, ?_⟩
  rw [mvCodeEncode_symm_add_nsmul u hζ e x (v i) z 0,
    mvCodeEncode_symm_add_nsmul u hζ e x (v i) z 1,
    mvCodeEncode_symm_add_nsmul u hζ e x (v i) z 2]
  have hlin : (c₀ * ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) * (ζ ^ ((u j ⬝ᵥ v i).val)) ^ 0) +
      (c₁ * ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) * (ζ ^ ((u j ⬝ᵥ v i).val)) ^ 1) +
      (c₂ * ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) * (ζ ^ ((u j ⬝ᵥ v i).val)) ^ 2) =
      ∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) *
        (c₀ + c₁ * (ζ ^ ((u j ⬝ᵥ v i).val)) + c₂ * (ζ ^ ((u j ⬝ᵥ v i).val)) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlin]
  have hsingle : (∑ j : Fin K, x j * ζ ^ ((u j ⬝ᵥ z).val) *
      (c₀ + c₁ * (ζ ^ ((u j ⬝ᵥ v i).val)) + c₂ * (ζ ^ ((u j ⬝ᵥ v i).val)) ^ 2)) =
      denom * x i := by
    rw [Finset.sum_eq_single i]
    · rw [hMVF.dotProduct_self i, ZMod.val_zero, pow_zero]
      dsimp [denom, c₀, c₁, c₂]
      ring
    · intro j _ hji
      have hmem := hMVF.dotProduct_mem_of_ne hji
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]
        have hpoly : c₀ + c₁ * lamA + c₂ * lamA ^ 2 = 0 := by
          dsimp [c₀, c₁, c₂]; ring
        rw [hpoly, mul_zero]
      · rw [hβ]
        have hpoly : c₀ + c₁ * lamB + c₂ * lamB ^ 2 = 0 := by
          dsimp [c₀, c₁, c₂]; ring
        rw [hpoly, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  rw [hsingle, inv_mul_cancel_left₀ hdenom_ne]

/-- Every `ThreeQueryMVCode` modulo `m ≥ 1` is `(3, δ, 3 * δ)`-locally decodable for all
`δ ≥ 0`, uniformly in both the alphabet universe `u` and the coin universe `v`. -/
theorem ThreeQueryMVCode.isLocallyDecodableCode.{v, u} {m n K N : ℕ} [NeZero m]
    {A : Type u} [Field A] [DecidableEq A]
    (M : ThreeQueryMVCode m n K N A) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsLocallyDecodableCode.{v, u} 3 δ (3 * δ) M.encode := by
  classical
  rcases M.isThreeRestricted with ⟨S, _, hSMVF⟩
  by_cases hK0 : K = 0
  · subst hK0
    exact (isLocallyDecodableCode_of_zero_msg.{v, u} M.encode).mono_query (by omega)
  · by_cases hm1 : m = 1
    · subst hm1
      have h0 : (0 : ZMod 1) ∉ S := hSMVF.zero_notMem
      rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · by_cases hK2 : 2 ≤ K
        · have hne : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := ne_of_beq_false rfl
          exact False.elim (Finset.notMem_empty _ (hSMVF.dotProduct_mem_of_ne hne))
        · let Coin := ULift.{v} (Fin n → ZMod 1)
          have hfinCoin : Fintype Coin := Fintype.ofEquiv (Fin n → ZMod 1) Equiv.ulift.symm
          rw [isLocallyDecodableCode_iff]
          refine ⟨{
            Coin := Coin
            fintypeCoin := hfinCoin
            nonemptyCoin := ⟨⟨0⟩⟩
            alg := fun _ c ↦
              OracleQueryAlg.ofThreeQueries
                (M.coordEquiv.symm c.down) (M.coordEquiv.symm c.down)
                (M.coordEquiv.symm c.down) fun a _ _ ↦ a
            prob_correct_ge := fun x y i hdist ↦ ?_
          }⟩
          have hcard1 : @Fintype.card Coin hfinCoin = 1 := by
            have h1 : @Fintype.card Coin hfinCoin = Fintype.card (Fin n → ZMod 1) :=
              @Fintype.card_congr _ _ hfinCoin _ Equiv.ulift
            rw [h1]
            simp
          have hN1 : N = 1 := by simp [M.codeword_length_eq]
          have hcard_pos : (0 : ℝ) < (@Fintype.card Coin hfinCoin : ℝ) := by
            rw [hcard1]; norm_num
          rw [le_div_iff₀ hcard_pos]
          by_cases hy : y (M.coordEquiv.symm 0) = M.encode x (M.coordEquiv.symm 0)
          · let good1 := (@Finset.univ Coin hfinCoin).filter fun c : Coin ↦
              (OracleQueryAlg.ofThreeQueries (M.coordEquiv.symm c.down)
                (M.coordEquiv.symm c.down) (M.coordEquiv.symm c.down)
                fun a _ _ ↦ a).run y = x i
            have h0_mem : (⟨0⟩ : Coin) ∈ good1 := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [OracleQueryAlg.run_ofThreeQueries]
              change y (M.coordEquiv.symm 0) = x i
              rw [hy, M.encode_apply]
              have hfin1 : ∀ j : Fin K, j = i := fun j ↦
                Fin.ext (by have := j.isLt; have := i.isLt; omega)
              rw [Finset.sum_eq_single i]
              · simp [ZMod.val_zero, pow_zero]
              · intro j _ hji; exact False.elim (hji (hfin1 j))
              · intro hi; exact False.elim (hi (Finset.mem_univ i))
            have hfilt : good1.card = 1 := by
              refine le_antisymm ?_ (Finset.card_pos.mpr ⟨⟨0⟩, h0_mem⟩)
              calc good1.card ≤ (@Finset.univ Coin hfinCoin).card := Finset.card_le_univ _
                _ = 1 := by rw [Finset.card_univ, hcard1]
            change (1 - 3 * δ) * (@Fintype.card Coin hfinCoin : ℝ) ≤ (good1.card : ℝ)
            rw [hfilt, hcard1]
            push_cast
            nlinarith
          · have hdist_pos : 0 < hammingDist y (M.encode x) := by
              rw [hammingDist_pos]
              intro heq
              exact hy (congrFun heq (M.coordEquiv.symm 0))
            have hδ_ge : 1 ≤ δ := by
              have h1 : (1 : ℝ) ≤ (hammingDist y (M.encode x) : ℝ) := by
                exact_mod_cast hdist_pos
              have hN_real : (N : ℝ) = 1 := by exact_mod_cast hN1
              rw [hN_real] at hdist
              linarith
            rw [hcard1]
            push_cast
            have hnonneg : (0 : ℝ) ≤ ((@Finset.univ Coin hfinCoin).filter fun c : Coin ↦
                (OracleQueryAlg.ofThreeQueries (M.coordEquiv.symm c.down)
                  (M.coordEquiv.symm c.down) (M.coordEquiv.symm c.down)
                  fun a _ _ ↦ a).run y = x i).card :=
              Nat.cast_nonneg _
            nlinarith
      · exact False.elim (h0 ((Subsingleton.elim s 0) ▸ hs))
    · have hex_nz : ∃ γ : ZMod m, γ ≠ 0 := by
        refine ⟨(1 : ZMod m), ?_⟩
        intro h1
        have hv1 : (1 : ZMod m).val = 1 := ZMod.val_one'' hm1
        rw [h1, ZMod.val_zero] at hv1
        exact absurd hv1 (by decide)
      rcases hex_nz with ⟨γ₀, hγ₀_ne⟩
      have hex_pair : ∃ α β : ZMod m,
          IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) M.u M.v := by
        rcases S.eq_empty_or_nonempty with rfl | ⟨α₀, hα₀_mem⟩
        · refine ⟨γ₀, γ₀, hSMVF.mono (Finset.empty_subset _) ?_⟩
          simp [Ne.symm hγ₀_ne]
        · have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hSMVF.zero_notMem (h0 ▸ hα₀_mem)
          by_cases hSc1 : (S.erase α₀).Nonempty
          · rcases hSc1 with ⟨β₀, hβ₀_mem⟩
            have hβ₀_S : β₀ ∈ S := Finset.mem_of_mem_erase hβ₀_mem
            have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ hSMVF.zero_notMem (h0 ▸ hβ₀_S)
            have hsub : S ⊆ {α₀, β₀} := by
              intro s hs
              by_cases hsα : s = α₀
              · simp [hsα]
              · have hs_er : s ∈ S.erase α₀ := Finset.mem_erase.mpr ⟨hsα, hs⟩
                have hcard_er : (S.erase α₀).card ≤ 1 := by
                  have := Finset.card_erase_of_mem hα₀_mem
                  omega
                have h_eq : s = β₀ := Finset.card_le_one.mp hcard_er s hs_er β₀ hβ₀_mem
                simp [h_eq]
            refine ⟨α₀, β₀, hSMVF.mono hsub ?_⟩
            simp [Ne.symm hα₀_ne, Ne.symm hβ₀_ne]
          · rw [Finset.not_nonempty_iff_eq_empty] at hSc1
            have hsub : S ⊆ {α₀, α₀} := by
              intro s hs
              by_cases hsα : s = α₀
              · simp [hsα]
              · exfalso
                have : s ∈ (∅ : Finset (ZMod m)) := hSc1 ▸ Finset.mem_erase.mpr ⟨hsα, hs⟩
                exact Finset.notMem_empty s this
            refine ⟨α₀, α₀, hSMVF.mono hsub ?_⟩
            simp [Ne.symm hα₀_ne]
      rcases hex_pair with ⟨α, β, hpair⟩
      let lamA : A := M.ζ ^ α.val
      let lamB : A := M.ζ ^ β.val
      let c₀ : A := lamA * lamB
      let c₁ : A := -(lamA + lamB)
      let c₂ : A := 1
      let denom (i : Fin K) (z : Fin n → ZMod m) : A :=
        (1 - lamA) * (1 - lamB) * M.ζ ^ ((M.u i ⬝ᵥ z).val)
      let Coin := ULift.{v} (Fin n → ZMod m)
      have hfinCoin : Fintype Coin := Fintype.ofEquiv (Fin n → ZMod m) Equiv.ulift.symm
      let mkAlg (i : Fin K) (c : Coin) : OracleQueryAlg N A 3 :=
        OracleQueryAlg.ofThreeQueries
          (M.coordEquiv.symm (c.down + (0 : ℕ) • M.v i))
          (M.coordEquiv.symm (c.down + (1 : ℕ) • M.v i))
          (M.coordEquiv.symm (c.down + (2 : ℕ) • M.v i))
          fun a₀ a₁ a₂ ↦ (denom i c.down)⁻¹ * (c₀ * a₀ + c₁ * a₁ + c₂ * a₂)
      rw [isLocallyDecodableCode_iff]
      refine ⟨{
        Coin := Coin
        fintypeCoin := hfinCoin
        nonemptyCoin := ⟨⟨0⟩⟩
        alg := mkAlg
        prob_correct_ge := fun x y i hdist ↦ ?_
      }⟩
      have hcard_pos : (0 : ℝ) < (@Fintype.card Coin hfinCoin : ℝ) :=
        Nat.cast_pos.mpr (@Fintype.card_pos Coin hfinCoin ⟨⟨0⟩⟩)
      rw [le_div_iff₀ hcard_pos]
      let badSet (t : ℕ) : Finset Coin :=
        (@Finset.univ Coin hfinCoin).filter fun c : Coin ↦
          y (M.coordEquiv.symm (c.down + (t : ℕ) • M.v i)) ≠
            M.encode x (M.coordEquiv.symm (c.down + (t : ℕ) • M.v i))
      have hbad_card : ∀ t : ℕ, (badSet t).card ≤ hammingDist y (M.encode x) := by
        intro t
        let shift : Coin ≃ Fin N :=
          Equiv.ulift.trans ((Equiv.addRight ((t : ℕ) • M.v i)).trans M.coordEquiv.symm)
        have hcard_eq : (badSet t).card =
            (Finset.univ.filter fun idx : Fin N ↦ y idx ≠ M.encode x idx).card := by
          refine Finset.card_bij (fun c _ ↦ shift c) ?_ ?_ ?_
          · intro c hc
            have hne := (Finset.mem_filter.mp hc).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          · intro c₁ _ c₂ _ heq
            exact shift.injective heq
          · intro idx hidx
            have hne := (Finset.mem_filter.mp hidx).2
            refine ⟨shift.symm idx, ?_, shift.apply_symm_apply idx⟩
            simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
            change y (shift (shift.symm idx)) ≠ M.encode x (shift (shift.symm idx))
            rw [shift.apply_symm_apply]
            exact hne
        rw [hcard_eq]
        simp [hammingDist]
      let allBad : Finset Coin := badSet 0 ∪ (badSet 1 ∪ badSet 2)
      have hallBad_card : allBad.card ≤ 3 * hammingDist y (M.encode x) := by
        calc allBad.card
            ≤ (badSet 0).card + (badSet 1 ∪ badSet 2).card := Finset.card_union_le _ _
          _ ≤ (badSet 0).card + ((badSet 1).card + (badSet 2).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ hammingDist y (M.encode x) +
                (hammingDist y (M.encode x) + hammingDist y (M.encode x)) :=
              Nat.add_le_add (hbad_card 0) (Nat.add_le_add (hbad_card 1) (hbad_card 2))
          _ = 3 * hammingDist y (M.encode x) := by ring
      let goodSet : Finset Coin :=
        (@Finset.univ Coin hfinCoin).filter fun c : Coin ↦ (mkAlg i c).run y = x i
      have hcompl_sub : (@Finset.univ Coin hfinCoin) \ goodSet ⊆ allBad := by
        intro c hc
        rw [Finset.mem_sdiff, Finset.mem_filter] at hc
        have hnot_good : (mkAlg i c).run y ≠ x i := fun h ↦ hc.2 ⟨hc.1, h⟩
        by_contra hnot_bad
        simp only [allBad, badSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, not_or, not_not] at hnot_bad
        rcases hnot_bad with ⟨h0, h1, h2⟩
        have hrec := (mvCode_three_query_reconstruct hpair M.isPrimitiveRoot
          M.coordEquiv x i c.down).2
        apply hnot_good
        dsimp [mkAlg]
        rw [OracleQueryAlg.run_ofThreeQueries, h0, h1, h2]
        exact hrec
      have hcard_univ : @Fintype.card Coin hfinCoin = N := by
        have h1 : @Fintype.card Coin hfinCoin = Fintype.card (Fin n → ZMod m) :=
          @Fintype.card_congr _ _ hfinCoin _ Equiv.ulift
        rw [h1, M.codeword_length_eq, Fintype.card_pi, ZMod.card]
        simp
      have hgood_ge : N ≤ goodSet.card + allBad.card := by
        have h1 : ((@Finset.univ Coin hfinCoin) \ goodSet).card + goodSet.card =
            (@Finset.univ Coin hfinCoin).card :=
          Finset.card_sdiff_add_card_eq_card fun _ _ ↦ Finset.mem_univ _
        have h2 := Finset.card_le_card hcompl_sub
        rw [@Finset.card_univ Coin hfinCoin, hcard_univ] at h1
        omega
      have hgood_real :
          (1 - 3 * δ) * (@Fintype.card Coin hfinCoin : ℝ) ≤ (goodSet.card : ℝ) := by
        rw [hcard_univ]
        have h1 : (N : ℝ) ≤ (goodSet.card : ℝ) + (allBad.card : ℝ) := by exact_mod_cast hgood_ge
        have h2 : (allBad.card : ℝ) ≤ 3 * (hammingDist y (M.encode x) : ℝ) := by
          exact_mod_cast hallBad_card
        nlinarith
      exact hgood_real

/-- Every `ThreeQueryMVCode` modulo `m ≥ 1` is `(3, 1 / 12, 1 / 4)`-locally decodable,
uniformly in both the alphabet universe `u` and the coin universe `v`. -/
theorem ThreeQueryMVCode.isLocallyDecodableCode_quarter.{v, u} {m n K N : ℕ} [NeZero m]
    {A : Type u} [Field A] [DecidableEq A]
    (M : ThreeQueryMVCode m n K N A) :
    IsLocallyDecodableCode.{v, u} 3 (1 / 12) (1 / 4) M.encode := by
  have h := M.isLocallyDecodableCode.{v, u} (by positivity : (0 : ℝ) ≤ 1 / 12)
  have hnorm : (3 : ℝ) * (1 / 12 : ℝ) = 1 / 4 := by norm_num
  rwa [hnorm] at h

end MatchingVectorCode

/-! ### Dirichlet prime-field existence and concrete witnesses -/

section ExistenceAndWitnesses

/-- **Dirichlet Prime-Field Instantiation**: Given `m ≥ 1` and any `3`-restricted matching
vector family `(u, v)` in `(ZMod m)^n` of size `K`, there exist a prime `p` and a
`ThreeQueryMVCode m n K (m ^ n) (ZMod p)` with underlying vector families `u` and `v`. -/
theorem exists_threeQueryMVCode_of_isRestrictedMVF {m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h3 : IsRestrictedMVF 3 u v) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (M : ThreeQueryMVCode m n K (m ^ n) (ZMod p)),
      M.u = u ∧ M.v = v := by
  obtain ⟨p, hp_gt, hp_prime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq 1 (NeZero.ne m) (Nat.coprime_one_left m)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hm_dvd : m ∣ p - 1 := (Nat.modEq_iff_dvd' hp_gt.le).mp hmod.symm
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := hg.trans hcard_units
  have hprim_unit : IsPrimitiveRoot (g ^ ((p - 1) / m)) m := by
    have hprim_g : IsPrimitiveRoot g (p - 1) := hord ▸ IsPrimitiveRoot.orderOf g
    exact hprim_g.pow (Nat.sub_pos_of_lt hp_gt) (Nat.div_mul_cancel hm_dvd).symm
  have hprim_zmod : IsPrimitiveRoot ((g ^ ((p - 1) / m) : (ZMod p)ˣ) : ZMod p) m :=
    IsPrimitiveRoot.coe_units_iff.mpr hprim_unit
  have hcard_fn : Fintype.card (Fin n → ZMod m) = m ^ n := by
    rw [Fintype.card_pi, ZMod.card]
    simp
  let e : Fin (m ^ n) ≃ (Fin n → ZMod m) :=
    ((Fintype.equivFin (Fin n → ZMod m)).trans (finCongr hcard_fn)).symm
  refine ⟨p, hfact, {
    u := u
    v := v
    ζ := ((g ^ ((p - 1) / m) : (ZMod p)ˣ) : ZMod p)
    coordEquiv := e
    isPrimitiveRoot := hprim_zmod
    isThreeRestricted := h3
    codeword_length_eq := rfl
  }, rfl, rfl⟩

/-- Concrete non-degenerate `3`-restricted matching vector family of size `K = 3` in
`(ZMod 6)^4` that is divisor-minimal modulo `6` (not a matching vector family modulo any proper
divisor of `6`). -/
theorem exists_minimal_threeRestrictedMVF_mod_six :
    ∃ u v : Fin 3 → Fin 4 → ZMod 6,
      IsRestrictedMVF 3 u v ∧
      (∀ m' : ℕ, m' ∣ 6 → m' < 6 →
        ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) := by
  let u : Fin 3 → Fin 4 → ZMod 6 := ![
    ![3, 0, 4, 0],
    ![3, 0, 0, 4],
    ![0, 3, 0, 0]
  ]
  let v : Fin 3 → Fin 4 → ZMod 6 := ![
    ![0, 3, 0, 4],
    ![0, 3, 4, 0],
    ![3, 0, 0, 0]
  ]
  refine ⟨u, v, ⟨{3, 4}, by decide, by rw [isSMatchingVectorFamily_iff]; decide⟩, ?_⟩
  intro m' hm'_dvd hm'_lt hmvf
  have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'_dvd (by decide)
  have hm'_le : m' ≤ 5 := by omega
  interval_cases m'
  · exact absurd hmvf (by rw [isMatchingVectorFamily_iff]; decide)
  · exact absurd hmvf (by rw [isMatchingVectorFamily_iff]; decide)
  · exact absurd hmvf (by rw [isMatchingVectorFamily_iff]; decide)
  · exact absurd hm'_dvd (by decide)
  · exact absurd hm'_dvd (by decide)

/-- Concrete instantiation over `ZMod 7`: the divisor-minimal `3`-restricted matching vector
family of size `3` in `(ZMod 6)^4` yields a `ThreeQueryMVCode 6 4 3 (6 ^ 4) (ZMod 7)` (with
primitive `6`-th root of unity `3 : ZMod 7`) that is `(3, 1 / 12, 1 / 4)`-locally decodable. -/
theorem exists_threeQueryMVCode_mod_six_zmod_seven.{v} :
    ∃ (_ : Fact (Nat.Prime 7)) (M : ThreeQueryMVCode 6 4 3 (6 ^ 4) (ZMod 7)),
      IsLocallyDecodableCode.{v} 3 (1 / 12) (1 / 4) M.encode := by
  let u : Fin 3 → Fin 4 → ZMod 6 := ![
    ![3, 0, 4, 0],
    ![3, 0, 0, 4],
    ![0, 3, 0, 0]
  ]
  let v : Fin 3 → Fin 4 → ZMod 6 := ![
    ![0, 3, 0, 4],
    ![0, 3, 4, 0],
    ![3, 0, 0, 0]
  ]
  have h3 : IsRestrictedMVF 3 u v :=
    ⟨{3, 4}, by decide, by rw [isSMatchingVectorFamily_iff]; decide⟩
  have hprim : IsPrimitiveRoot (3 : ZMod 7) 6 := by
    refine IsPrimitiveRoot.mk_of_lt (3 : ZMod 7) (by decide) (by decide) ?_
    intro l hl0 hl6
    interval_cases l <;> decide
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard_fn : Fintype.card (Fin 4 → ZMod 6) = 6 ^ 4 := by
    rw [Fintype.card_pi, ZMod.card]
    simp
  let e : Fin (6 ^ 4) ≃ (Fin 4 → ZMod 6) :=
    ((Fintype.equivFin (Fin 4 → ZMod 6)).trans (finCongr hcard_fn)).symm
  let M : ThreeQueryMVCode 6 4 3 (6 ^ 4) (ZMod 7) := {
    u := u
    v := v
    ζ := 3
    coordEquiv := e
    isPrimitiveRoot := hprim
    isThreeRestricted := h3
    codeword_length_eq := rfl
  }
  exact ⟨h7, M, M.isLocallyDecodableCode_quarter.{v}⟩

/-- Concrete non-matching-vector negative witness in `(ZMod 6)^4`: there exists a pair of
vector families `(u, v : Fin 3 → Fin 4 → ZMod 6)` that fails `IsMatchingVectorFamily` (and
hence fails `IsRestrictedMVF 3`). -/
theorem exists_not_isMatchingVectorFamily_mod_six :
    ∃ u v : Fin 3 → Fin 4 → ZMod 6,
      ¬ IsMatchingVectorFamily u v ∧ ¬ IsRestrictedMVF 3 u v := by
  let u : Fin 3 → Fin 4 → ZMod 6 := ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0]
  ]
  let v : Fin 3 → Fin 4 → ZMod 6 := ![
    ![0, 0, 0, 1],
    ![0, 0, 0, 1],
    ![0, 0, 0, 1]
  ]
  have hnot : ¬ IsMatchingVectorFamily u v := by
    intro h
    have h01 : u 0 ⬝ᵥ v 1 ≠ 0 := h.2 0 1 (by decide)
    exact h01 (by decide)
  exact ⟨u, v, hnot, fun h3 ↦ hnot h3.isMatchingVectorFamily⟩

/-- Concrete separation between unrestricted and `3`-restricted matching vector families in
`(ZMod 6)^4`: there exists a matching vector family of size `3` modulo `6` whose off-diagonal
inner products take three distinct nonzero residues (`1`, `2`, `3`), so it is not
`3`-restricted. -/
theorem exists_isMatchingVectorFamily_not_isRestrictedMVF_mod_six :
    ∃ u v : Fin 3 → Fin 4 → ZMod 6,
      IsMatchingVectorFamily u v ∧ ¬ IsRestrictedMVF 3 u v := by
  let u : Fin 3 → Fin 4 → ZMod 6 := ![
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0]
  ]
  let v : Fin 3 → Fin 4 → ZMod 6 := ![
    ![0, 1, 1, 1],
    ![1, 0, 1, 0],
    ![2, 3, 0, 1]
  ]
  refine ⟨u, v, by rw [isMatchingVectorFamily_iff]; decide, ?_⟩
  rintro ⟨S, hScard, hSMVF⟩
  have h1 : (1 : ZMod 6) ∈ S := by
    have := hSMVF.dotProduct_mem_of_ne (show (0 : Fin 3) ≠ 1 by decide)
    simpa [u, v, dotProduct, Fin.sum_univ_four] using this
  have h2 : (2 : ZMod 6) ∈ S := by
    have := hSMVF.dotProduct_mem_of_ne (show (0 : Fin 3) ≠ 2 by decide)
    simpa [u, v, dotProduct, Fin.sum_univ_four] using this
  have h3 : (3 : ZMod 6) ∈ S := by
    have := hSMVF.dotProduct_mem_of_ne (show (1 : Fin 3) ≠ 2 by decide)
    simpa [u, v, dotProduct, Fin.sum_univ_four] using this
  have hsub : ({1, 2, 3} : Finset (ZMod 6)) ⊆ S := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have hcard3 : 3 ≤ S.card := by
    calc 3 = ({1, 2, 3} : Finset (ZMod 6)).card := by decide
      _ ≤ S.card := Finset.card_le_card hsub
  omega

end ExistenceAndWitnesses

end InformationTheory
