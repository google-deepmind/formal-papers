module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Central

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Gowers' Polynomial Density Hales–Jewett and Power-Difference Conjectures

Defines the canonical `Prop` predicates for Gowers' polynomial density Hales–Jewett conjecture
(Gowers 2009), its `k = 2` last-factor specialization known as the power-difference conjecture
(Gowers 2009; Karam 2024), and the symmetric-difference power-difference conjecture (Karam 2024),
together with unconditional base cases, Sperner-type cylinder reductions, and boundary sharpness
witnesses proved under standard Lean axioms.

1. **Polynomial Density Hales–Jewett Subspaces and Conjecture**:
   `Combinatorics.IsPolyDHJSubspacePoint`, `Combinatorics.polyDHJPoint`,
   `Combinatorics.PolynomialDensityHalesJewettConjectureAt`, and
   `Combinatorics.PolynomialDensityHalesJewettConjecture`, with `_def`/`@[simp, grind =] _iff`
   unfoldings, constant-value parametrization
   `Combinatorics.isPolyDHJSubspacePoint_iff_exists_const`, and `k ^ d` subspace cardinality
   (`Combinatorics.card_image_polyDHJPoint`).
2. **Power-Difference and Symmetric Power-Difference Conjectures**:
   `Combinatorics.PowerDifferenceConjectureAt`, `Combinatorics.PowerDifferenceConjecture`,
   `Combinatorics.SymmPowerDifferenceConjectureAt`, and
   `Combinatorics.SymmPowerDifferenceConjecture`, together with
   `Combinatorics.ne_and_subset_and_sdiff_eq_piFinset_iff` showing `S.Nonempty` for `1 ≤ d`.
3. **Central Binomial Bound, Sperner Density Theorem, and Cylinder Reductions**:
   `Combinatorics.succ_mul_choose_half_sq_le_two_pow_sq`,
   `Combinatorics.exists_ssubset_of_card_ge_mul_two_pow`, unconditional cases
   `Combinatorics.polynomialDensityHalesJewettConjectureAt_one_left`,
   `Combinatorics.polynomialDensityHalesJewettConjectureAt_two_one`, and
   `Combinatorics.powerDifferenceConjectureAt_one`, plus Karam's first- and last-factor reductions
   and symmetric-difference implication.
4. **Boundary Refutations and Concrete Witnesses**:
   `n = 0` refutations at density `1`, `d = 0` refutations at density `1 / 2`, and concrete
   non-vacuity witnesses on `Fin 2`.

## Main declarations

* `Combinatorics.PolyDHJSpace`, `Combinatorics.card_polyDHJSpace`,
  `Combinatorics.IsPolyDHJSubspacePoint`, `Combinatorics.isPolyDHJSubspacePoint_def`,
  `Combinatorics.isPolyDHJSubspacePoint_iff`, `Combinatorics.polyDHJPoint`,
  `Combinatorics.polyDHJPoint_def`, `Combinatorics.polyDHJPoint_apply`,
  `Combinatorics.polyDHJPoint_apply_of_forall_mem`,
  `Combinatorics.polyDHJPoint_apply_of_not_forall_mem`,
  `Combinatorics.isPolyDHJSubspacePoint_polyDHJPoint`,
  `Combinatorics.isPolyDHJSubspacePoint_iff_exists_const`,
  `Combinatorics.polyDHJPoint_injective`, `Combinatorics.card_image_polyDHJPoint`.
* `Combinatorics.PolynomialDensityHalesJewettConjectureAt`,
  `Combinatorics.polynomialDensityHalesJewettConjectureAt_def`,
  `Combinatorics.polynomialDensityHalesJewettConjectureAt_iff`,
  `Combinatorics.PolynomialDensityHalesJewettConjecture`,
  `Combinatorics.polynomialDensityHalesJewettConjecture_def`,
  `Combinatorics.polynomialDensityHalesJewettConjecture_iff`,
  `Combinatorics.PolynomialDensityHalesJewettConjecture.at`.
* `Combinatorics.nonempty_of_ne_of_subset_of_sdiff_eq_piFinset`,
  `Combinatorics.ne_and_subset_and_sdiff_eq_piFinset_iff`,
  `Combinatorics.PowerDifferenceConjectureAt`, `Combinatorics.powerDifferenceConjectureAt_def`,
  `Combinatorics.powerDifferenceConjectureAt_iff`,
  `Combinatorics.powerDifferenceConjectureAt_iff_nonempty`,
  `Combinatorics.PowerDifferenceConjecture`, `Combinatorics.powerDifferenceConjecture_def`,
  `Combinatorics.powerDifferenceConjecture_iff`, `Combinatorics.PowerDifferenceConjecture.at`,
  `Combinatorics.SymmPowerDifferenceConjectureAt`,
  `Combinatorics.symmPowerDifferenceConjectureAt_def`,
  `Combinatorics.symmPowerDifferenceConjectureAt_iff`,
  `Combinatorics.SymmPowerDifferenceConjecture`, `Combinatorics.symmPowerDifferenceConjecture_def`,
  `Combinatorics.symmPowerDifferenceConjecture_iff`,
  `Combinatorics.SymmPowerDifferenceConjecture.at`.
* `Combinatorics.two_mul_add_one_mul_centralBinom_sq_le_sixteen_pow`,
  `Combinatorics.succ_mul_choose_half_sq_le_two_pow_sq`,
  `Combinatorics.exists_ssubset_of_card_ge_mul_two_pow`,
  `Combinatorics.exists_ne_and_subset_of_card_ge_mul_two_pow`,
  `Combinatorics.polynomialDensityHalesJewettConjectureAt_one_left`,
  `Combinatorics.polynomialDensityHalesJewettConjectureAt_zero_right`,
  `Combinatorics.firstFactorCylinder`, `Combinatorics.firstFactorCylinder_def`,
  `Combinatorics.mem_firstFactorCylinder`, `Combinatorics.density_firstFactorCylinder_iff`,
  `Combinatorics.exists_isPolyDHJSubspacePoint_firstFactorCylinder_of_card_ge`,
  `Combinatorics.exists_isPolyDHJSubspacePoint_firstFactorCylinder`,
  `Combinatorics.polynomialDensityHalesJewettConjectureAt_two_one`,
  `Combinatorics.powerDifferenceConjectureAt_of_polynomialDensityHalesJewettConjectureAt_two`,
  `Combinatorics.powerDifferenceConjecture_of_polynomialDensityHalesJewettConjecture`,
  `Combinatorics.powerDifferenceConjectureAt_one`,
  `Combinatorics.symmPowerDifferenceConjectureAt_of_powerDifferenceConjectureAt`,
  `Combinatorics.symmPowerDifferenceConjecture_of_powerDifferenceConjecture`,
  `Combinatorics.symmPowerDifferenceConjecture_of_polynomialDensityHalesJewettConjecture`,
  `Combinatorics.symmPowerDifferenceConjectureAt_one`.
* `Combinatorics.not_exists_polyDHJSubspace_fin_zero`,
  `Combinatorics.not_exists_powerDifference_fin_zero`,
  `Combinatorics.not_powerDifferenceConjectureAt_zero`,
  `Combinatorics.not_symmPowerDifferenceConjectureAt_zero`,
  `Combinatorics.card_polyDHJSubspace_fin_two_witness`,
  `Combinatorics.exists_powerDifference_fin_two_witness`.

## Source correspondence

Standalone canonical open-conjecture module in `PaperLib/Combinatorics/Ramsey/` following
W. T. Gowers, *The first unknown case of polynomial DHJ* (2009),
https://gowers.wordpress.com/2009/11/14/the-first-unknown-case-of-polynomial-dhj/, and
T. Karam, *Unions of intervals in codes based on powers of sets*, `arXiv:2408.15144` (2024).
-/

@[expose] public section

namespace Combinatorics

section PolyDHJDefs

/-- Ambient product space `∏_{m = 1}^d [k]^{[n]^m}` for Gowers' polynomial density Hales–Jewett
conjecture, represented transparently as `∀ m : Fin d, (Fin (m.1 + 1) → Fin n) → Fin k`. -/
abbrev PolyDHJSpace (k d n : ℕ) : Type := ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k

/-- Exact cardinality `∏_{m < d} k ^ (n ^ (m + 1))` of the ambient polynomial DHJ space. -/
theorem card_polyDHJSpace (k d n : ℕ) :
    Fintype.card (PolyDHJSpace k d n) = ∏ m : Fin d, k ^ (n ^ (m.val + 1)) := by
  simp [PolyDHJSpace, Fintype.card_pi, Fintype.card_fin]

/-- Predicate asserting that `x` lies in the combinatorial polynomial-DHJ subspace determined by
wildcard set `S ⊆ Fin n` and exterior assignment `y`: for every `m : Fin d`, `x m` is constant on
`S ^ (m + 1)` and agrees with `y m` outside `S ^ (m + 1)`. -/
def IsPolyDHJSubspacePoint {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) : Prop :=
  (∀ m : Fin d, ∃ c : Fin k, ∀ u : Fin (m.val + 1) → Fin n, (∀ i, u i ∈ S) → x m u = c) ∧
    (∀ (m : Fin d) (u : Fin (m.val + 1) → Fin n) (hu : ¬ ∀ i, u i ∈ S), x m u = y m ⟨u, hu⟩)

/-- Unfolding equality for `Combinatorics.IsPolyDHJSubspacePoint`. -/
lemma isPolyDHJSubspacePoint_def {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) :
    IsPolyDHJSubspacePoint S y x =
      ((∀ m : Fin d, ∃ c : Fin k, ∀ u : Fin (m.val + 1) → Fin n, (∀ i, u i ∈ S) → x m u = c) ∧
        (∀ (m : Fin d) (u : Fin (m.val + 1) → Fin n) (hu : ¬ ∀ i, u i ∈ S),
          x m u = y m ⟨u, hu⟩)) := rfl

/-- Logical characterization of `Combinatorics.IsPolyDHJSubspacePoint`. -/
@[simp, grind =]
lemma isPolyDHJSubspacePoint_iff {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) :
    IsPolyDHJSubspacePoint S y x ↔
      (∀ m : Fin d, ∃ c : Fin k, ∀ u : Fin (m.val + 1) → Fin n, (∀ i, u i ∈ S) → x m u = c) ∧
        (∀ (m : Fin d) (u : Fin (m.val + 1) → Fin n) (hu : ¬ ∀ i, u i ∈ S),
          x m u = y m ⟨u, hu⟩) := Iff.rfl

/-- Explicit constructor for the polynomial-DHJ subspace point taking constant value `c m` on
`S ^ (m + 1)` and agreeing with `y m` outside `S ^ (m + 1)`. -/
def polyDHJPoint {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k :=
  fun m u ↦ if h : ∀ i, u i ∈ S then c m else y m ⟨u, h⟩

/-- Unfolding equality for `Combinatorics.polyDHJPoint`. -/
lemma polyDHJPoint_def {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) :
    polyDHJPoint S y c = fun m u ↦ if h : ∀ i, u i ∈ S then c m else y m ⟨u, h⟩ := rfl

/-- Coordinate evaluation of `Combinatorics.polyDHJPoint`. -/
@[simp, grind =]
lemma polyDHJPoint_apply {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) (m : Fin d) (u : Fin (m.val + 1) → Fin n) :
    polyDHJPoint S y c m u = if h : ∀ i, u i ∈ S then c m else y m ⟨u, h⟩ := rfl

/-- Evaluation of `Combinatorics.polyDHJPoint` on a tuple in `S ^ (m + 1)`. -/
lemma polyDHJPoint_apply_of_forall_mem {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) (m : Fin d) {u : Fin (m.val + 1) → Fin n} (hu : ∀ i, u i ∈ S) :
    polyDHJPoint S y c m u = c m := by simp [polyDHJPoint, hu]

/-- Evaluation of `Combinatorics.polyDHJPoint` on a tuple outside `S ^ (m + 1)`. -/
lemma polyDHJPoint_apply_of_not_forall_mem {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) (m : Fin d) {u : Fin (m.val + 1) → Fin n} (hu : ¬ ∀ i, u i ∈ S) :
    polyDHJPoint S y c m u = y m ⟨u, hu⟩ := by simp [polyDHJPoint, hu]

/-- Every point constructed via `Combinatorics.polyDHJPoint` satisfies
`Combinatorics.IsPolyDHJSubspacePoint`. -/
theorem isPolyDHJSubspacePoint_polyDHJPoint {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (c : Fin d → Fin k) : IsPolyDHJSubspacePoint S y (polyDHJPoint S y c) :=
  ⟨fun m ↦ ⟨c m, fun _ hu ↦ polyDHJPoint_apply_of_forall_mem S y c m hu⟩,
    fun m _ hu ↦ polyDHJPoint_apply_of_not_forall_mem S y c m hu⟩

/-- Parametrization of polynomial-DHJ subspace points by their constant values `c : Fin d → Fin k`
on `S, S ^ 2, …, S ^ d`. -/
theorem isPolyDHJSubspacePoint_iff_exists_const {k d n : ℕ} (S : Finset (Fin n))
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k)
    (x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) :
    IsPolyDHJSubspacePoint S y x ↔ ∃ c : Fin d → Fin k, x = polyDHJPoint S y c := by
  refine ⟨fun ⟨hconst, hout⟩ ↦ ?_, fun ⟨c, h⟩ ↦ h ▸ isPolyDHJSubspacePoint_polyDHJPoint S y c⟩
  choose c hc using hconst
  refine ⟨c, funext fun m ↦ funext fun u ↦ ?_⟩
  rw [polyDHJPoint_apply]
  split_ifs with hu
  · exact hc m u hu
  · exact hout m u hu

/-- When `S` is nonempty, `Combinatorics.polyDHJPoint S y` injects `Fin d → Fin k` into the ambient
space. -/
theorem polyDHJPoint_injective {k d n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k) :
    Function.Injective (polyDHJPoint S y) := by
  obtain ⟨s₀, hs₀⟩ := hS
  exact fun c₁ c₂ h ↦ funext fun m ↦ by
    simpa [polyDHJPoint, hs₀] using congrArg (fun x ↦ x m (fun _ ↦ s₀)) h

/-- For nonempty `S`, the subspace image of `polyDHJPoint S y` has exact cardinality `k ^ d`. -/
theorem card_image_polyDHJPoint {k d n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k) :
    (Finset.univ.image (polyDHJPoint S y)).card = k ^ d := by
  rw [Finset.card_image_of_injective _ (polyDHJPoint_injective hS y), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Gowers' Polynomial Density Hales–Jewett Conjecture at alphabet size `k` and degree `d`**
(Gowers 2009): for every `δ > 0`, for sufficiently large `n`, every subset `𝒜` of
`∏_{m = 1}^d [k]^{[n]^m}` of density at least `δ` contains a full polynomial-DHJ subspace with
nonempty wildcard set `S ⊆ [n]`. -/
def PolynomialDensityHalesJewettConjectureAt (k d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k),
      δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k),
          ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ 𝒜

/-- Unfolding equality for `Combinatorics.PolynomialDensityHalesJewettConjectureAt`. -/
lemma polynomialDensityHalesJewettConjectureAt_def (k d : ℕ) :
    PolynomialDensityHalesJewettConjectureAt k d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k),
          δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k),
              ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ 𝒜) := rfl

/-- Logical characterization of `Combinatorics.PolynomialDensityHalesJewettConjectureAt`. -/
@[simp, grind =]
lemma polynomialDensityHalesJewettConjectureAt_iff (k d : ℕ) :
    PolynomialDensityHalesJewettConjectureAt k d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k),
          δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ S : Finset (Fin n), S.Nonempty ∧
            ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin k),
              ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ 𝒜 := Iff.rfl

/-- **Gowers' Polynomial Density Hales–Jewett Conjecture** (Gowers 2009):
`PolynomialDensityHalesJewettConjectureAt k d` holds for all positive integers `k, d ≥ 1`. -/
def PolynomialDensityHalesJewettConjecture : Prop :=
  ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → PolynomialDensityHalesJewettConjectureAt k d

/-- Unfolding equality for `Combinatorics.PolynomialDensityHalesJewettConjecture`. -/
lemma polynomialDensityHalesJewettConjecture_def :
    PolynomialDensityHalesJewettConjecture =
      (∀ k d : ℕ, 1 ≤ k → 1 ≤ d → PolynomialDensityHalesJewettConjectureAt k d) := rfl

/-- Logical characterization of `Combinatorics.PolynomialDensityHalesJewettConjecture`. -/
@[simp, grind =]
lemma polynomialDensityHalesJewettConjecture_iff :
    PolynomialDensityHalesJewettConjecture ↔
      ∀ k d : ℕ, 1 ≤ k → 1 ≤ d → PolynomialDensityHalesJewettConjectureAt k d := Iff.rfl

/-- Instantiation of `Combinatorics.PolynomialDensityHalesJewettConjecture` at `k, d ≥ 1`. -/
theorem PolynomialDensityHalesJewettConjecture.at (h : PolynomialDensityHalesJewettConjecture)
    {k d : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) : PolynomialDensityHalesJewettConjectureAt k d :=
  h k d hk hd

end PolyDHJDefs

section PowerDifferenceDefs

/-- For `1 ≤ d`, if `A ≠ B`, `A ⊆ B`, and `B \ A = S ^ d`, then `S` is automatically nonempty. -/
theorem nonempty_of_ne_of_subset_of_sdiff_eq_piFinset {d n : ℕ} (hd : 1 ≤ d)
    {A B : Finset (Fin d → Fin n)} {S : Finset (Fin n)} (hne : A ≠ B) (hsub : A ⊆ B)
    (hdiff : B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) : S.Nonempty := by
  by_contra hS
  rw [Finset.not_nonempty_iff_eq_empty] at hS
  have hpi : Fintype.piFinset (fun _ : Fin d ↦ S) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      have hm := Fintype.mem_piFinset.mp hu ⟨0, hd⟩
      simp [hS] at hm
  exact hne (Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp (hdiff.trans hpi)))

/-- For `1 ≤ d`, `A ≠ B ∧ A ⊆ B ∧ B \ A = S ^ d` is equivalent to
`A ⊆ B ∧ S.Nonempty ∧ B \ A = S ^ d`. -/
theorem ne_and_subset_and_sdiff_eq_piFinset_iff {d n : ℕ} (hd : 1 ≤ d)
    {A B : Finset (Fin d → Fin n)} {S : Finset (Fin n)} :
    (A ≠ B ∧ A ⊆ B ∧ B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) ↔
      (A ⊆ B ∧ S.Nonempty ∧ B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) := by
  refine ⟨fun ⟨hne, hsub, hdiff⟩ ↦
    ⟨hsub, nonempty_of_ne_of_subset_of_sdiff_eq_piFinset hd hne hsub hdiff, hdiff⟩, ?_⟩
  rintro ⟨hsub, ⟨s₀, hs₀⟩, hdiff⟩
  refine ⟨?_, hsub, hdiff⟩
  rintro rfl
  have hmem : (fun _ : Fin d ↦ s₀) ∈ A \ A := hdiff ▸ Fintype.mem_piFinset.mpr fun _ ↦ hs₀
  simp at hmem

/-- **Power-Difference Conjecture at degree `d`** (Gowers 2009; Karam 2024): for every `δ > 0`,
for sufficiently large `n`, every family `𝒜 ⊆ 𝒫([n]^d)` of density at least `δ` contains distinct
`A, B ∈ 𝒜` with `A ⊆ B` and `B \ A = S ^ d` for some `S ⊆ [n]`. -/
def PowerDifferenceConjectureAt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
      δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
        ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Unfolding equality for `Combinatorics.PowerDifferenceConjectureAt`. -/
lemma powerDifferenceConjectureAt_def (d : ℕ) :
    PowerDifferenceConjectureAt d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S)) := rfl

/-- Logical characterization of `Combinatorics.PowerDifferenceConjectureAt`. -/
@[simp, grind =]
lemma powerDifferenceConjectureAt_iff (d : ℕ) :
    PowerDifferenceConjectureAt d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
            ∃ S : Finset (Fin n), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := Iff.rfl

/-- Equivalent formulation of `Combinatorics.PowerDifferenceConjectureAt d` (`1 ≤ d`) making
`S.Nonempty` explicit. -/
theorem powerDifferenceConjectureAt_iff_nonempty {d : ℕ} (hd : 1 ≤ d) :
    PowerDifferenceConjectureAt d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ⊆ B ∧
            ∃ S : Finset (Fin n), S.Nonempty ∧ B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
  simp only [powerDifferenceConjectureAt_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ forall₂_congr fun _ _ ↦
    forall₂_congr fun _ _ ↦ exists_congr fun A ↦ and_congr_right fun _ ↦
    exists_congr fun B ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hne, hsub, S, hdiff⟩ ↦
      ⟨hsub, S, nonempty_of_ne_of_subset_of_sdiff_eq_piFinset hd hne hsub hdiff, hdiff⟩,
     fun ⟨hsub, S, hSne, hdiff⟩ ↦ by
      have h := (ne_and_subset_and_sdiff_eq_piFinset_iff hd).mpr ⟨hsub, hSne, hdiff⟩
      exact ⟨h.1, h.2.1, S, h.2.2⟩⟩

/-- **Power-Difference Conjecture** (Gowers 2009; Karam 2024): `PowerDifferenceConjectureAt d`
holds for every integer `d ≥ 1`. -/
def PowerDifferenceConjecture : Prop := ∀ d : ℕ, 1 ≤ d → PowerDifferenceConjectureAt d

/-- Unfolding equality for `Combinatorics.PowerDifferenceConjecture`. -/
lemma powerDifferenceConjecture_def :
    PowerDifferenceConjecture = (∀ d : ℕ, 1 ≤ d → PowerDifferenceConjectureAt d) := rfl

/-- Logical characterization of `Combinatorics.PowerDifferenceConjecture`. -/
@[simp, grind =]
lemma powerDifferenceConjecture_iff :
    PowerDifferenceConjecture ↔ ∀ d : ℕ, 1 ≤ d → PowerDifferenceConjectureAt d := Iff.rfl

/-- Instantiation of `Combinatorics.PowerDifferenceConjecture` at `d ≥ 1`. -/
theorem PowerDifferenceConjecture.at (h : PowerDifferenceConjecture) {d : ℕ} (hd : 1 ≤ d) :
    PowerDifferenceConjectureAt d := h d hd

/-- **Symmetric-Difference Power-Difference Conjecture at degree `d`** (Karam 2024): for every
`δ > 0`, for sufficiently large `n`, every family `𝒜 ⊆ 𝒫([n]^d)` of density at least `δ` contains
`A, B ∈ 𝒜` with `symmDiff A B = S ^ d` for some nonempty `S ⊆ [n]`. -/
def SymmPowerDifferenceConjectureAt (d : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
      δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
      ∃ A ∈ 𝒜, ∃ B ∈ 𝒜,
        ∃ S : Finset (Fin n), S.Nonempty ∧ symmDiff A B = Fintype.piFinset (fun _ : Fin d ↦ S)

/-- Unfolding equality for `Combinatorics.SymmPowerDifferenceConjectureAt`. -/
lemma symmPowerDifferenceConjectureAt_def (d : ℕ) :
    SymmPowerDifferenceConjectureAt d =
      (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S : Finset (Fin n),
            S.Nonempty ∧ symmDiff A B = Fintype.piFinset (fun _ : Fin d ↦ S)) := rfl

/-- Logical characterization of `Combinatorics.SymmPowerDifferenceConjectureAt`. -/
@[simp, grind =]
lemma symmPowerDifferenceConjectureAt_iff (d : ℕ) :
    SymmPowerDifferenceConjectureAt d ↔
      ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∀ 𝒜 : Finset (Finset (Fin d → Fin n)),
          δ * (Fintype.card (Finset (Fin d → Fin n)) : ℝ) ≤ (𝒜.card : ℝ) →
          ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, ∃ S : Finset (Fin n),
            S.Nonempty ∧ symmDiff A B = Fintype.piFinset (fun _ : Fin d ↦ S) := Iff.rfl

/-- **Symmetric-Difference Power-Difference Conjecture** (Karam 2024):
`SymmPowerDifferenceConjectureAt d` holds for every integer `d ≥ 1`. -/
def SymmPowerDifferenceConjecture : Prop := ∀ d : ℕ, 1 ≤ d → SymmPowerDifferenceConjectureAt d

/-- Unfolding equality for `Combinatorics.SymmPowerDifferenceConjecture`. -/
lemma symmPowerDifferenceConjecture_def :
    SymmPowerDifferenceConjecture = (∀ d : ℕ, 1 ≤ d → SymmPowerDifferenceConjectureAt d) := rfl

/-- Logical characterization of `Combinatorics.SymmPowerDifferenceConjecture`. -/
@[simp, grind =]
lemma symmPowerDifferenceConjecture_iff :
    SymmPowerDifferenceConjecture ↔ ∀ d : ℕ, 1 ≤ d → SymmPowerDifferenceConjectureAt d := Iff.rfl

/-- Instantiation of `Combinatorics.SymmPowerDifferenceConjecture` at `d ≥ 1`. -/
theorem SymmPowerDifferenceConjecture.at (h : SymmPowerDifferenceConjecture) {d : ℕ} (hd : 1 ≤ d) :
    SymmPowerDifferenceConjectureAt d := h d hd

end PowerDifferenceDefs

section CentralBinomAndSperner

/-- Quadratic upper bound `(2m + 1) C(2m, m)^2 ≤ 16^m` on the central binomial coefficient. -/
theorem two_mul_add_one_mul_centralBinom_sq_le_sixteen_pow (m : ℕ) :
    (2 * m + 1) * (Nat.centralBinom m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmul : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) :=
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2)
          = (2 * m + 3) * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.centralBinom m) ^ 2) := by
            rw [Nat.succ_mul_centralBinom_succ]; ring
        _ ≤ 4 * (2 * m + 3) * (2 * m + 1) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.succ_pos m))

/-- Elementary middle binomial coefficient bound `(n + 1) C(n, ⌊n / 2⌋)^2 ≤ (2^n)^2` for all
`n : ℕ`. -/
theorem succ_mul_choose_half_sq_le_two_pow_sq (n : ℕ) :
    (n + 1) * (n.choose (n / 2)) ^ 2 ≤ (2 ^ n) ^ 2 := by
  have hpow : (2 ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; rfl
  rw [hpow]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h16 : 16 ^ m = 4 ^ (2 * m) := by rw [show (16 : ℕ) = 4 ^ 2 by rfl, ← pow_mul]
    simpa [Nat.centralBinom_eq_two_mul_choose, h16] using
      two_mul_add_one_mul_centralBinom_sq_le_sixteen_pow m
  · rw [show (2 * m + 1) / 2 = m by omega]
    have habs : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
      have h := Nat.add_one_mul_choose_eq (2 * m) m
      have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        rw [show m + 1 = (2 * m + 1) - m by omega, Nat.choose_symm (by omega)]
      rw [hsymm] at h; linarith
    have h16 : 16 ^ m = 4 ^ (2 * m) := by rw [show (16 : ℕ) = 4 ^ 2 by rfl, ← pow_mul]
    have hmul : (m + 1) ^ 2 * ((2 * m + 1 + 1) * ((2 * m + 1).choose m) ^ 2) ≤
        (m + 1) ^ 2 * 4 ^ (2 * m + 1) :=
      calc (m + 1) ^ 2 * ((2 * m + 1 + 1) * ((2 * m + 1).choose m) ^ 2)
          = (2 * m + 2) * ((m + 1) * (2 * m + 1).choose m) ^ 2 := by ring
        _ = (2 * m + 2) * (2 * m + 1) * ((2 * m + 1) * (Nat.centralBinom m) ^ 2) := by
            rw [habs, Nat.centralBinom_eq_two_mul_choose]; ring
        _ ≤ (2 * m + 2) * (2 * m + 1) * 4 ^ (2 * m) :=
            Nat.mul_le_mul_left _ (h16 ▸ two_mul_add_one_mul_centralBinom_sq_le_sixteen_pow m)
        _ ≤ 4 * (m + 1) ^ 2 * 4 ^ (2 * m) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = (m + 1) ^ 2 * 4 ^ (2 * m + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (Nat.succ_pos m))

/-- Density corollary of Sperner's theorem (`IsAntichain.sperner`): for every `δ > 0`, every
family `𝒜 ⊆ 𝒫(Fin n)` of size at least `δ * 2 ^ n` with `n` sufficiently large contains `A ⊂ B`. -/
theorem exists_ssubset_of_card_ge_mul_two_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 : Finset (Finset (Fin n)),
      δ * (2 ^ n : ℝ) ≤ (𝒜.card : ℝ) → ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ⊂ B := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ ^ 2)
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  by_contra hno
  push Not at hno
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset (Fin n))) := fun A hA B hB hne hsub ↦
    hno A hA B hB (ssubset_of_subset_of_ne hsub hne)
  have hsperner : 𝒜.card ≤ n.choose (n / 2) := by simpa [Fintype.card_fin] using hanti.sperner
  have hsq : (δ * (2 : ℝ) ^ n) ^ 2 ≤ ((n.choose (n / 2) : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (hcard.trans (Nat.cast_le.mpr hsperner)) 2
  have hbinom : ((n : ℝ) + 1) * ((n.choose (n / 2) : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    exact_mod_cast succ_mul_choose_half_sq_le_two_pow_sq n
  have hmul : ((n : ℝ) + 1) * (δ * (2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hbinom
  have h2pos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hδle : ((n : ℝ) + 1) * δ ^ 2 ≤ 1 := by nlinarith
  have h1lt : 1 < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (by positivity)).mp hN
  have hNle : (N : ℝ) * δ ^ 2 ≤ ((n : ℝ) + 1) * δ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
      (by positivity)
  linarith

/-- Pairwise distinctness and inclusion reformulation of
`Combinatorics.exists_ssubset_of_card_ge_mul_two_pow`. -/
theorem exists_ne_and_subset_of_card_ge_mul_two_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜 : Finset (Finset (Fin n)),
      δ * (2 ^ n : ℝ) ≤ (𝒜.card : ℝ) → ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B := by
  obtain ⟨N, hN⟩ := exists_ssubset_of_card_ge_mul_two_pow hδ
  exact ⟨N, fun n hn 𝒜 hcard ↦
    let ⟨A, hA, B, hB, hAB⟩ := hN n hn 𝒜 hcard; ⟨A, hA, B, hB, hAB.ne, hAB.subset⟩⟩

end CentralBinomAndSperner

section CylinderReductionsAndBaseCases

private def finsetEquivFinTwoFun (α : Type*) [Fintype α] [DecidableEq α] :
    Finset α ≃ (α → Fin 2) where
  toFun A u := if u ∈ A then 1 else 0
  invFun f := Finset.univ.filter fun u ↦ f u = 1
  left_inv A := by ext u; simp
  right_inv f := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Fin.exists_fin_two.mp ⟨f u, rfl⟩ with h | h <;> simp [h]

private lemma density_cylinder_iff {d n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (m₀ : Fin d) (e : ((Fin (m₀.val + 1) → Fin n) → Fin 2) ≃ α) (𝒜' : Finset α) (δ : ℝ) :
    δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) : ℝ) ≤
        ((Finset.univ.filter
          (fun x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2 ↦ e (x m₀) ∈ 𝒜')).card : ℝ) ↔
      δ * (Fintype.card α : ℝ) ≤ (𝒜'.card : ℝ) := by
  let Rest := ∀ m : {m : Fin d // m ≠ m₀}, (Fin (m.val.val + 1) → Fin n) → Fin 2
  let Ψ : (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) ≃ α × Rest :=
    (Equiv.piSplitAt m₀ (fun m : Fin d ↦ (Fin (m.val + 1) → Fin n) → Fin 2)).trans
      (Equiv.prodCongr e (Equiv.refl Rest))
  have hcardX : Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) =
      Fintype.card α * Fintype.card Rest := by rw [Fintype.card_congr Ψ, Fintype.card_prod]
  have hcyl_eq : Finset.univ.filter
        (fun x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2 ↦ e (x m₀) ∈ 𝒜') =
      (𝒜' ×ˢ (Finset.univ : Finset Rest)).map Ψ.symm.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, Finset.mem_product, and_true]
    exact ⟨fun hx ↦ ⟨Ψ x, hx, Ψ.symm_apply_apply x⟩, fun ⟨_, hp, hpx⟩ ↦ hpx ▸ by simpa [Ψ] using hp⟩
  have hcardC : (Finset.univ.filter
        (fun x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2 ↦ e (x m₀) ∈ 𝒜')).card =
      𝒜'.card * Fintype.card Rest := by
    rw [hcyl_eq, Finset.card_map, Finset.card_product, Finset.card_univ]
  have hR_nonempty : Nonempty Rest := ⟨fun _ _ ↦ 0⟩
  have hR_pos : (0 : ℝ) < (Fintype.card Rest : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hcardX, hcardC]; push_cast; rw [← mul_assoc]
  exact mul_le_mul_iff_left₀ hR_pos

/-- Unconditional `k = 1` base case of Gowers' polynomial density Hales–Jewett conjecture:
when `k = 1`, the ambient product space is a singleton, so `N = 1` suffices for every `d : ℕ`. -/
theorem polynomialDensityHalesJewettConjectureAt_one_left (d : ℕ) :
    PolynomialDensityHalesJewettConjectureAt 1 d := by
  intro δ hδ
  refine ⟨1, fun n hn 𝒜 hcard ↦ ?_⟩
  have hcard1 : Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 1) = 1 := by simp
  rw [hcard1, Nat.cast_one, mul_one] at hcard
  have hpos : 0 < 𝒜.card := by exact_mod_cast hδ.trans_le hcard
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  exact ⟨{⟨0, hn⟩}, Finset.singleton_nonempty _, fun _ _ ↦ 0,
    fun x _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩

/-- Unconditional `d = 0` boundary case of `PolynomialDensityHalesJewettConjectureAt`: the empty
product over `Fin 0` is a singleton, so `N = 1` suffices for every `k : ℕ`. -/
theorem polynomialDensityHalesJewettConjectureAt_zero_right (k : ℕ) :
    PolynomialDensityHalesJewettConjectureAt k 0 := by
  intro δ hδ
  refine ⟨1, fun n hn 𝒜 hcard ↦ ?_⟩
  have hcard1 : Fintype.card (∀ m : Fin 0, (Fin (m.val + 1) → Fin n) → Fin k) = 1 := by simp
  rw [hcard1, Nat.cast_one, mul_one] at hcard
  have hpos : 0 < 𝒜.card := by exact_mod_cast hδ.trans_le hcard
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos
  exact ⟨{⟨0, hn⟩}, Finset.singleton_nonempty _, fun m ↦ Fin.elim0 m,
    fun x _ ↦ (funext fun m ↦ Fin.elim0 m : x = x₀) ▸ hx₀⟩

/-- First-factor cylinder family `{x | x₀ ∈ 𝒜'}` in `[2]^{[n]} × ⋯ × [2]^{[n]^d}` associated to
`𝒜' ⊆ [2]^{[n]}` for `1 ≤ d`. -/
def firstFactorCylinder {d n : ℕ} (hd : 1 ≤ d) (𝒜' : Finset (Fin n → Fin 2)) :
    Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) :=
  Finset.univ.filter fun x ↦ (fun i : Fin n ↦ x ⟨0, hd⟩ (fun _ ↦ i)) ∈ 𝒜'

/-- Unfolding equality for `Combinatorics.firstFactorCylinder`. -/
lemma firstFactorCylinder_def {d n : ℕ} (hd : 1 ≤ d) (𝒜' : Finset (Fin n → Fin 2)) :
    firstFactorCylinder hd 𝒜' =
      Finset.univ.filter fun x ↦ (fun i : Fin n ↦ x ⟨0, hd⟩ (fun _ ↦ i)) ∈ 𝒜' := rfl

/-- Membership characterization for `Combinatorics.firstFactorCylinder`. -/
@[simp, grind =]
lemma mem_firstFactorCylinder {d n : ℕ} (hd : 1 ≤ d) (𝒜' : Finset (Fin n → Fin 2))
    (x : ∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) :
    x ∈ firstFactorCylinder hd 𝒜' ↔ (fun i : Fin n ↦ x ⟨0, hd⟩ (fun _ ↦ i)) ∈ 𝒜' := by
  simp [firstFactorCylinder]

private def firstFactorCoordEquiv (n : ℕ) : ((Fin 1 → Fin n) → Fin 2) ≃ (Fin n → Fin 2) where
  toFun g i := g (fun _ ↦ i)
  invFun f u := f (u 0)
  left_inv g := funext fun u ↦ congrArg g (funext fun j ↦ congrArg u (Subsingleton.elim 0 j))
  right_inv _ := rfl

/-- Exact density preservation for `Combinatorics.firstFactorCylinder`. -/
theorem density_firstFactorCylinder_iff {d n : ℕ} (hd : 1 ≤ d)
    (𝒜' : Finset (Fin n → Fin 2)) (δ : ℝ) :
    δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) : ℝ) ≤
        ((firstFactorCylinder hd 𝒜').card : ℝ) ↔
      δ * (2 ^ n : ℝ) ≤ (𝒜'.card : ℝ) := by
  have h := density_cylinder_iff (⟨0, hd⟩ : Fin d) (firstFactorCoordEquiv n) 𝒜' δ
  have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) = (2 ^ n : ℝ) := by simp [Fintype.card_fin]
  change _ ≤ ((firstFactorCylinder hd 𝒜').card : ℝ) ↔ _ at h
  rwa [hcard] at h

/-- Karam's first-factor Sperner reduction (`k = 2`): for every `d ≥ 1` and `δ > 0`, there exists
`N : ℕ` such that for all `n ≥ N` and every `𝒜' : Finset (Fin n → Fin 2)` of size at least
`δ * 2 ^ n`, `firstFactorCylinder hd 𝒜'` contains a full polynomial-DHJ subspace. -/
theorem exists_isPolyDHJSubspacePoint_firstFactorCylinder_of_card_ge {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜' : Finset (Fin n → Fin 2),
      δ * (2 ^ n : ℝ) ≤ (𝒜'.card : ℝ) →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin 2),
          ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ firstFactorCylinder hd 𝒜' := by
  obtain ⟨N, hN⟩ := exists_ssubset_of_card_ge_mul_two_pow hδ
  refine ⟨N, fun n hn 𝒜' hcard ↦ ?_⟩
  let e := finsetEquivFinTwoFun (Fin n)
  let ℱ : Finset (Finset (Fin n)) := 𝒜'.map e.symm.toEmbedding
  obtain ⟨A, hA, B, hB, hAB⟩ := hN n hn ℱ (by simpa [ℱ] using hcard)
  have hA_mem : e A ∈ 𝒜' := by
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_map.mp hA
    exact (hfeq ▸ e.apply_symm_apply f : e A = f) ▸ hf
  have hB_mem : e B ∈ 𝒜' := by
    obtain ⟨f, hf, hfeq⟩ := Finset.mem_map.mp hB
    exact (hfeq ▸ e.apply_symm_apply f : e B = f) ▸ hf
  let S : Finset (Fin n) := B \ A
  have hSne : S.Nonempty := Finset.sdiff_nonempty.mpr hAB.2
  let y : ∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin 2 :=
    fun m u ↦ if m = ⟨0, hd⟩ then e A (u.val 0) else 0
  refine ⟨S, hSne, y, fun x hx ↦ ?_⟩
  rw [mem_firstFactorCylinder]
  obtain ⟨c, rfl⟩ := (isPolyDHJSubspacePoint_iff_exists_const S y x).mp hx
  rcases Fin.exists_fin_two.mp ⟨c ⟨0, hd⟩, rfl⟩ with hc0 | hc1
  · suffices h_eq : (fun i : Fin n ↦ polyDHJPoint S y c ⟨0, hd⟩ (fun _ ↦ i)) = e A from
      h_eq ▸ hA_mem
    ext i; rw [polyDHJPoint_apply]; split_ifs with hi
    · simp [e, finsetEquivFinTwoFun, (Finset.mem_sdiff.mp (hi 0)).2, hc0]
    · simp [y]
  · suffices h_eq : (fun i : Fin n ↦ polyDHJPoint S y c ⟨0, hd⟩ (fun _ ↦ i)) = e B from
      h_eq ▸ hB_mem
    ext i; rw [polyDHJPoint_apply]; split_ifs with hi
    · simp [e, finsetEquivFinTwoFun, (Finset.mem_sdiff.mp (hi 0)).1, hc1]
    · have hiS : i ∉ S := fun hmem ↦ hi fun _ ↦ hmem
      have hABi : i ∈ A ↔ i ∈ B :=
        ⟨fun hAi ↦ hAB.1 hAi, fun hBi ↦ by
          by_contra hAi; exact hiS (Finset.mem_sdiff.mpr ⟨hBi, hAi⟩)⟩
      simp [y, e, finsetEquivFinTwoFun, hABi]

/-- Ambient-density formulation of Karam's first-factor Sperner reduction (`k = 2`). -/
theorem exists_isPolyDHJSubspacePoint_firstFactorCylinder {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ 𝒜' : Finset (Fin n → Fin 2),
      δ * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) : ℝ) ≤
        ((firstFactorCylinder hd 𝒜').card : ℝ) →
      ∃ S : Finset (Fin n), S.Nonempty ∧
        ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin n // ¬ ∀ i, u i ∈ S} → Fin 2),
          ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ firstFactorCylinder hd 𝒜' := by
  obtain ⟨N, hN⟩ := exists_isPolyDHJSubspacePoint_firstFactorCylinder_of_card_ge hd hδ
  exact ⟨N, fun n hn 𝒜' hdens ↦
    hN n hn 𝒜' ((density_firstFactorCylinder_iff hd 𝒜' δ).mp hdens)⟩

/-- Unconditional `k = 2, d = 1` case of Gowers' polynomial density Hales–Jewett conjecture,
proved via Sperner's theorem and `exists_isPolyDHJSubspacePoint_firstFactorCylinder`. -/
theorem polynomialDensityHalesJewettConjectureAt_two_one :
    PolynomialDensityHalesJewettConjectureAt 2 1 := by
  intro δ hδ
  have hd1 : 1 ≤ 1 := le_rfl
  obtain ⟨N, hN⟩ := exists_isPolyDHJSubspacePoint_firstFactorCylinder hd1 hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  let φ : (∀ m : Fin 1, (Fin (m.val + 1) → Fin n) → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun x i ↦ x 0 (fun _ ↦ i)
      invFun := fun f _ u ↦ f (u 0)
      left_inv := fun x ↦ funext fun m ↦ by
        rcases Fin.eq_zero m with rfl
        exact funext fun u ↦ congrArg (x 0) (funext fun j ↦ congrArg u (Fin.eq_zero j).symm)
      right_inv := fun _ ↦ rfl }
  let 𝒜' : Finset (Fin n → Fin 2) := 𝒜.map φ.toEmbedding
  have hcyl : firstFactorCylinder hd1 𝒜' = 𝒜 := by
    ext x
    simp only [mem_firstFactorCylinder, 𝒜', Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨z, hz, hzx⟩ ↦ φ.injective hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hcyl] at hcard
  obtain ⟨S, hSne, y, hy⟩ := hN n hn 𝒜' hcard
  exact ⟨S, hSne, y, fun x hx ↦ hcyl ▸ hy x hx⟩

/-- Karam's last-factor reduction (`k = 2`): for every `d ≥ 1`, the `(2, d)` case of Gowers'
polynomial density Hales–Jewett conjecture implies `PowerDifferenceConjectureAt d`. -/
theorem powerDifferenceConjectureAt_of_polynomialDensityHalesJewettConjectureAt_two {d : ℕ}
    (hd : 1 ≤ d) (h : PolynomialDensityHalesJewettConjectureAt 2 d) :
    PowerDifferenceConjectureAt d := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn 𝒜' hcard ↦ ?_⟩
  let mLast : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  let σ : Fin (mLast.val + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd)
  let eLast : ((Fin (mLast.val + 1) → Fin n) → Fin 2) ≃ Finset (Fin d → Fin n) :=
    (Equiv.arrowCongr (Equiv.arrowCongr σ (Equiv.refl (Fin n))) (Equiv.refl (Fin 2))).trans
      (finsetEquivFinTwoFun (Fin d → Fin n)).symm
  let 𝒜 : Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin n) → Fin 2) :=
    Finset.univ.filter fun x ↦ eLast (x mLast) ∈ 𝒜'
  obtain ⟨S, hSne, y, hy⟩ :=
    hN n hn 𝒜 ((density_cylinder_iff mLast eLast 𝒜' δ).mpr hcard)
  let x₀ := polyDHJPoint S y (fun _ ↦ 0)
  let x₁ := polyDHJPoint S y (fun _ ↦ 1)
  let A : Finset (Fin d → Fin n) := eLast (x₀ mLast)
  let B : Finset (Fin d → Fin n) := eLast (x₁ mLast)
  have hA : A ∈ 𝒜' := (Finset.mem_filter.mp (hy x₀ (isPolyDHJSubspacePoint_polyDHJPoint S y _))).2
  have hB : B ∈ 𝒜' := (Finset.mem_filter.mp (hy x₁ (isPolyDHJSubspacePoint_polyDHJPoint S y _))).2
  have hmemA (v : Fin d → Fin n) : v ∈ A ↔ x₀ mLast (v ∘ σ) = 1 := by
    simp [A, eLast, finsetEquivFinTwoFun, Equiv.arrowCongr, Function.comp_def]
  have hmemB (v : Fin d → Fin n) : v ∈ B ↔ x₁ mLast (v ∘ σ) = 1 := by
    simp [B, eLast, finsetEquivFinTwoFun, Equiv.arrowCongr, Function.comp_def]
  have hall_iff (v : Fin d → Fin n) :
      (∀ i : Fin (mLast.val + 1), (v ∘ σ) i ∈ S) ↔ v ∈ Fintype.piFinset (fun _ : Fin d ↦ S) := by
    rw [Fintype.mem_piFinset]
    exact ⟨fun hv j ↦ by simpa using hv (σ.symm j), fun hv i ↦ hv (σ i)⟩
  have hsub : A ⊆ B := fun v hv ↦ by
    rw [hmemA] at hv; rw [hmemB]; dsimp only [x₀, x₁] at hv ⊢
    rw [polyDHJPoint_apply] at hv ⊢
    split_ifs at hv ⊢ with hall
    · simp at hv
    · exact hv
  have hdiff : B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) := by
    ext v; rw [Finset.mem_sdiff, hmemB, hmemA, ← hall_iff]; dsimp only [x₀, x₁]
    rw [polyDHJPoint_apply, polyDHJPoint_apply]
    split_ifs with hall
    · exact iff_of_true (by decide) hall
    · exact iff_of_false (fun ⟨h1, h2⟩ ↦ h2 h1) hall
  exact ⟨A, hA, B, hB,
    ((ne_and_subset_and_sdiff_eq_piFinset_iff hd).mpr ⟨hsub, hSne, hdiff⟩).1, hsub, S, hdiff⟩

/-- Global reduction from `Combinatorics.PolynomialDensityHalesJewettConjecture` to
`Combinatorics.PowerDifferenceConjecture`. -/
theorem powerDifferenceConjecture_of_polynomialDensityHalesJewettConjecture
    (h : PolynomialDensityHalesJewettConjecture) : PowerDifferenceConjecture :=
  fun d hd ↦
    powerDifferenceConjectureAt_of_polynomialDensityHalesJewettConjectureAt_two hd
      (h 2 d (by omega) hd)

/-- Unconditional degree-`1` case of the power-difference conjecture, deduced from Sperner's
theorem. -/
theorem powerDifferenceConjectureAt_one : PowerDifferenceConjectureAt 1 :=
  powerDifferenceConjectureAt_of_polynomialDensityHalesJewettConjectureAt_two le_rfl
    polynomialDensityHalesJewettConjectureAt_two_one

/-- For every `d ≥ 1`, `PowerDifferenceConjectureAt d` implies its symmetric-difference weakening
`SymmPowerDifferenceConjectureAt d`. -/
theorem symmPowerDifferenceConjectureAt_of_powerDifferenceConjectureAt {d : ℕ} (hd : 1 ≤ d)
    (h : PowerDifferenceConjectureAt d) : SymmPowerDifferenceConjectureAt d := by
  intro δ hδ
  obtain ⟨N, hN⟩ := h δ hδ
  refine ⟨N, fun n hn 𝒜 hcard ↦ ?_⟩
  obtain ⟨A, hA, B, hB, hne, hsub, S, hdiff⟩ := hN n hn 𝒜 hcard
  have hSne : S.Nonempty := nonempty_of_ne_of_subset_of_sdiff_eq_piFinset hd hne hsub hdiff
  have hsymm : symmDiff A B = B \ A := by
    rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.empty_union]
  exact ⟨A, hA, B, hB, S, hSne, hsymm.trans hdiff⟩

/-- Global reduction from `Combinatorics.PowerDifferenceConjecture` to
`Combinatorics.SymmPowerDifferenceConjecture`. -/
theorem symmPowerDifferenceConjecture_of_powerDifferenceConjecture
    (h : PowerDifferenceConjecture) : SymmPowerDifferenceConjecture :=
  fun d hd ↦ symmPowerDifferenceConjectureAt_of_powerDifferenceConjectureAt hd (h d hd)

/-- Global reduction from `Combinatorics.PolynomialDensityHalesJewettConjecture` to
`Combinatorics.SymmPowerDifferenceConjecture`. -/
theorem symmPowerDifferenceConjecture_of_polynomialDensityHalesJewettConjecture
    (h : PolynomialDensityHalesJewettConjecture) : SymmPowerDifferenceConjecture :=
  symmPowerDifferenceConjecture_of_powerDifferenceConjecture
    (powerDifferenceConjecture_of_polynomialDensityHalesJewettConjecture h)

/-- Unconditional degree-`1` case of the symmetric power-difference conjecture. -/
theorem symmPowerDifferenceConjectureAt_one : SymmPowerDifferenceConjectureAt 1 :=
  symmPowerDifferenceConjectureAt_of_powerDifferenceConjectureAt le_rfl
    powerDifferenceConjectureAt_one

end CylinderReductionsAndBaseCases

section BoundaryAndWitnesses

/-- Boundary refutation at `n = 0` and density `δ = 1` for polynomial-DHJ subspaces: `Finset.univ`
has full density `1`, yet no nonempty `S ⊆ Fin 0` exists, showing threshold `N ≥ 1` is required. -/
theorem not_exists_polyDHJSubspace_fin_zero (k d : ℕ) :
    ∃ 𝒜 : Finset (∀ m : Fin d, (Fin (m.val + 1) → Fin 0) → Fin k),
      (1 : ℝ) * (Fintype.card (∀ m : Fin d, (Fin (m.val + 1) → Fin 0) → Fin k) : ℝ) ≤ (𝒜.card : ℝ) ∧
      ¬ ∃ S : Finset (Fin 0), S.Nonempty ∧
        ∃ y : (∀ m : Fin d, {u : Fin (m.val + 1) → Fin 0 // ¬ ∀ i, u i ∈ S} → Fin k),
          ∀ x, IsPolyDHJSubspacePoint S y x → x ∈ 𝒜 :=
  ⟨Finset.univ, by simp, fun ⟨_, ⟨i, _⟩, _⟩ ↦ Fin.elim0 i⟩

/-- Boundary refutation at `n = 0` and density `δ = 1` for power differences (`1 ≤ d`):
`Finset.univ : Finset (Finset (Fin d → Fin 0))` has full density `1` and cardinality `1`, so no
distinct pair `A ≠ B` exists, showing threshold `N ≥ 1` is required. -/
theorem not_exists_powerDifference_fin_zero {d : ℕ} (hd : 1 ≤ d) :
    ∃ 𝒜 : Finset (Finset (Fin d → Fin 0)),
      (1 : ℝ) * (Fintype.card (Finset (Fin d → Fin 0)) : ℝ) ≤ (𝒜.card : ℝ) ∧
      ¬ ∃ A ∈ 𝒜, ∃ B ∈ 𝒜, A ≠ B ∧ A ⊆ B ∧
        ∃ S : Finset (Fin 0), B \ A = Fintype.piFinset (fun _ : Fin d ↦ S) :=
  ⟨Finset.univ, by simp, fun ⟨_, _, _, _, hne, _⟩ ↦ hne (by ext u; exact Fin.elim0 (u ⟨0, hd⟩))⟩

/-- Sharpness of `1 ≤ d` in `Combinatorics.PowerDifferenceConjecture`: at `d = 0`, `{∅}` has
density `1 / 2` for every `n : ℕ` while containing no distinct pair `A ≠ B`. -/
theorem not_powerDifferenceConjectureAt_zero : ¬ PowerDifferenceConjectureAt 0 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  obtain ⟨A, hA, B, hB, hne, _⟩ :=
    hN N le_rfl {∅} (by simp [Fintype.card_finset])
  exact hne ((Finset.mem_singleton.mp hA).trans (Finset.mem_singleton.mp hB).symm)

/-- Sharpness of `1 ≤ d` in `Combinatorics.SymmPowerDifferenceConjecture`: at `d = 0`, `{∅}` has
density `1 / 2` for every `n : ℕ` and empty symmetric differences, whereas `S ^ 0` is nonempty. -/
theorem not_symmPowerDifferenceConjectureAt_zero : ¬ SymmPowerDifferenceConjectureAt 0 := by
  intro h
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  obtain ⟨A, hA, B, hB, S, _, hsymm⟩ :=
    hN N le_rfl {∅} (by simp [Fintype.card_finset])
  rw [Finset.mem_singleton] at hA hB; subst hA hB
  have hmem : (Fin.elim0 : Fin 0 → Fin N) ∈ Fintype.piFinset (fun _ : Fin 0 ↦ S) :=
    Fintype.mem_piFinset.mpr fun i ↦ Fin.elim0 i
  rw [← hsymm] at hmem; simp at hmem

/-- Concrete non-vacuity witness on `Fin 2` (`k = 2, d = 2, n = 2`): the polynomial-DHJ subspace
with wildcard set `S = {0}` and zero exterior assignment has exact cardinality `4`. -/
theorem card_polyDHJSubspace_fin_two_witness :
    (Finset.univ.image
      (polyDHJPoint ({0} : Finset (Fin 2))
        (fun (_ : Fin 2) (_ : {u : Fin _ → Fin 2 // ¬ ∀ i, u i ∈ ({0} : Finset (Fin 2))}) ↦
          (0 : Fin 2)))).card = 4 :=
  card_image_polyDHJPoint (Finset.singleton_nonempty (0 : Fin 2)) _

/-- Concrete non-vacuity witness on `Fin 2` (`d = 2, n = 2`) exhibiting distinct subsets
`A ⊂ B ⊆ Fin 2 → Fin 2` with `B \ A = {0} ^ 2` and `symmDiff A B = {0} ^ 2`. -/
theorem exists_powerDifference_fin_two_witness :
    ∃ (A B : Finset (Fin 2 → Fin 2)) (S : Finset (Fin 2)),
      S.Nonempty ∧ A ≠ B ∧ A ⊆ B ∧
        B \ A = Fintype.piFinset (fun _ : Fin 2 ↦ S) ∧
        symmDiff A B = Fintype.piFinset (fun _ : Fin 2 ↦ S) := by
  let u₀ : Fin 2 → Fin 2 := fun _ ↦ 0
  let u₁ : Fin 2 → Fin 2 := fun _ ↦ 1
  let A : Finset (Fin 2 → Fin 2) := {u₁}
  let B : Finset (Fin 2 → Fin 2) := {u₀, u₁}
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by have h0 := congrFun h 0; simp [u₀, u₁] at h0
  have hsub : A ⊆ B := fun v hv ↦
    Finset.mem_singleton.mp hv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₁)
  have hdiff : B \ A = Fintype.piFinset (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) := by
    ext v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      Fintype.mem_piFinset]
    exact ⟨fun ⟨h, hv⟩ ↦ h.elim (fun hv0 ↦ hv0 ▸ fun _ ↦ rfl) (fun hv1 ↦ (hv hv1).elim),
      fun hv ↦ by have hv0 : v = u₀ := funext hv; exact ⟨Or.inl hv0, hv0 ▸ hu_ne⟩⟩
  have hne : A ≠ B :=
    ((ne_and_subset_and_sdiff_eq_piFinset_iff (by omega)).mpr
      ⟨hsub, Finset.singleton_nonempty 0, hdiff⟩).1
  have hsymm : symmDiff A B = Fintype.piFinset (fun _ : Fin 2 ↦ ({0} : Finset (Fin 2))) := by
    rw [Finset.symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr hsub, Finset.empty_union, hdiff]
  exact ⟨A, B, {0}, Finset.singleton_nonempty 0, hne, hsub, hdiff, hsymm⟩

end BoundaryAndWitnesses

end Combinatorics
