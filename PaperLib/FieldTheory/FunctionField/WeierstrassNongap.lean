/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Nth
public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.FieldTheory.FunctionField.ArtinSchreier
public import PaperLib.FieldTheory.FunctionField.WeierstrassSemigroup
public import TauCeti.FieldTheory.FunctionField.Consequences.WeierstrassGaps
public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
public import TauCeti.FieldTheory.FunctionField.Place.ConstantField

import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Weierstrass Nongap Sequences, Filtration Counting, and Subcanonical Places

For a place `P` of an algebraic function field `F / k`, building on the Weierstrass submonoid
`TauCeti.Place.weierstrassSemigroup P : AddSubmonoid ℕ`, Riemann–Roch shows that every integer
`n ≥ 2 g` belongs to `H(P)` over an exact constant field, giving conductor at most `2 g` and
filtration counting identities for `ℓ(m P)` at rational places. All results in this module (existing
API in `namespace TauCeti.Place` and additive API in `namespace PaperLib.Place`) are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Enumerating `P.weierstrassSemigroup` in increasing order yields the nongap sequence
`TauCeti.Place.weierstrassNongap P j` (`0 = n_0 < n_1 < n_2 < ⋯`), inverse to the counting index
`TauCeti.Place.weierstrassIndex P h = #{n < h | n ∈ H(P)}`. At a rational place, `ℓ(m P)` counts
nongaps up to `m`, so `ℓ(n_j P) = j + 1` and `L(m P) = L(n_j P)` for `n_j ≤ m < n_{j + 1}`.
Finally, when `g ≥ 1`, `H(P)` is a symmetric numerical semigroup (`c(H(P)) = 2 g`) if and only if
`2 g - 1` is a gap at `P`, equivalently if and only if `(2 g - 2) P` represents the canonical
class (i.e., `P` is a subcanonical point).

## Main definitions

In `namespace TauCeti.Place`:

* `weierstrassNongap`: strictly increasing enumeration `n_j` (`j : ℕ`) of the Weierstrass
  semigroup `P.weierstrassSemigroup`.
* `weierstrassIndex`: nongap counting function `#{n < h | n ∈ P.weierstrassSemigroup}`.

## Main results

In `namespace TauCeti.Place`:

* `notMem_weierstrassSemigroup_iff_isGap`, `mem_weierstrassSemigroup_iff_dim_lt`,
  `mem_weierstrassSemigroup_of_two_mul_genus_le`, `infinite_weierstrassSemigroup`,
  `numericalConductor_weierstrassSemigroup_le`: conductor, infinitude, and dimension-jump
  criteria for `P.weierstrassSemigroup`.
* `dim_natCast_zsmul_ofPoint_eq_card_filter`, `dim_zsmul_ofPoint_eq_ncard`,
  `dim_zsmul_ofPoint_sub_eq_ncard`: Riemann–Roch filtration counting identities at a rational
  place.
* `weierstrassNongap_zero`, `weierstrassNongap_strictMono`,
  `weierstrassNongap_lt_weierstrassNongap_iff`, `weierstrassNongap_le_weierstrassNongap_iff`,
  `weierstrassNongap_mem`, `range_weierstrassNongap`, `exists_weierstrassNongap_eq_iff`,
  `dim_weierstrassNongap`, `riemannRochSpace_eq_of_lt_weierstrassNongap`,
  `dim_eq_of_lt_weierstrassNongap`, `exists_ord_eq_neg_weierstrassNongap`,
  `weierstrassNongap_weierstrassIndex`, `weierstrassIndex_weierstrassNongap`: nongap enumeration,
  plateau behavior of `L(m P)`, and Galois/inverse identities.

In `namespace PaperLib.Place`:

* `weierstrassNongap_mono`, `weierstrassIndex_zero`, `weierstrassIndex_succ_of_mem`,
  `weierstrassIndex_succ_of_notMem`, `weierstrassIndex_mono`, `weierstrassIndex_succ_eq_dim`:
  monotonicity of nongaps and counting-index recurrence/dimension API.

In `namespace TauCeti.Place`:
* `isSymmetricNumerical_weierstrassSemigroup_iff_two_mul_genus_sub_one_mem_gaps`,
  `isSymmetricNumerical_weierstrassSemigroup_iff_divisorClass_eq_canonicalClass`,
  `numericalConductor_weierstrassSemigroup`,
  `mem_weierstrassSemigroup_iff_two_mul_genus_sub_one_sub_notMem`, `weierstrassIndex_eq_sub_genus`,
  `weierstrassNongap_eq_genus_add`, `two_mul_genus_le_weierstrassNongap_iff`,
  `weierstrassNongap_genus_sub_one`, `two_mul_genus_sub_two_lt_weierstrassNongap_iff`: symmetry of
  `H(P)`, subcanonical equivalence `(2 g - 2) P ~ K`, and exact nongap/index formulas.
* `weierstrassSemigroup_infty`, `weierstrassNongap_infty`,
  `isSymmetricNumerical_weierstrassSemigroup_infty`,
  `closure_mem_weierstrassSemigroup_artinSchreierPoly`,
  `isSymmetricNumerical_weierstrassSemigroup_artinSchreierPoly`, plus concrete witnesses on
  `RatFunc ℚ` (`Place.infty ℚ`) and on the genus-`3` Artin–Schreier function field
  `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in
  Mathematics 254, Springer, 2009, Section 1.6 (Weierstrass Points, Gap Theorem) and Section 3.7
  (Artin--Schreier Extensions), doi:10.1007/978-3-540-76878-4.
* E. Kunz, *The Value-Semigroup of a One-Dimensional Gorenstein Ring*, Proceedings of the
  American Mathematical Society (1970), doi:10.1090/s0002-9939-1970-0265353-7.
* J. W. P. Hirschfeld, G. Korchmáros, and F. Torres, *Algebraic Curves over a Finite Field*,
  Princeton University Press, 2008, doi:10.1515/9781400847419.
* [M. Rosen, *Number Theory in Function Fields*][rosen2002], Graduate Texts in Mathematics 210,
  Springer, 2002, Ch. 1 and Ch. 5, ISBN 978-0-387-95335-9.
* Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, Juan Carlos Jiménez-Cervantes,
  *Generalized Hamming Weights of AJ-Gorenstein One-Point Codes*, arXiv:2608.29508 (2026)
  (source licensed under CC BY 4.0).

## Tags

Weierstrass semigroup, Weierstrass nongap, Weierstrass gap, algebraic function field,
Riemann-Roch, subcanonical place, Artin-Schreier function field
-/

public section

open TauCeti TauCeti.AlgebraicGeometry
open scoped Polynomial

namespace TauCeti.Place

section SemigroupBasics

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

private lemma toNat_neg_ord_mem_weierstrassSemigroup {P : Place k F} {x : F} (hx0 : x ≠ 0)
    (hxP : P.ord x ≤ 0) (hxQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x) :
    (-P.ord x).toNat ∈ P.weierstrassSemigroup := by
  rw [mem_weierstrassSemigroup_iff, P.isPoleNumber_iff]
  exact ⟨x, hx0, by omega, hxQ⟩

/-- Non-membership in `P.weierstrassSemigroup` holds if and only if `P.IsGap n`. -/
@[grind =]
theorem notMem_weierstrassSemigroup_iff_isGap (P : Place k F) (n : ℕ) :
    n ∉ P.weierstrassSemigroup ↔ P.IsGap n := by
  rw [mem_weierstrassSemigroup_iff, P.isGap_iff_not_isPoleNumber]

/-- A positive integer belongs to `P.weierstrassSemigroup` if and only if the one-place
Riemann–Roch filtration has a strict dimension jump `ℓ((n - 1) P) < ℓ(n P)`. -/
theorem mem_weierstrassSemigroup_iff_dim_lt (hF : IsFunctionField k F) (P : Place k F)
    {n : ℕ} (hn : 0 < n) :
    n ∈ P.weierstrassSemigroup ↔
      Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
        Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P) := by
  rw [mem_weierstrassSemigroup_iff]
  exact P.isPoleNumber_iff_dim_lt hF hn

/-- Over an exact constant field, every natural number `n ≥ 2 g` belongs to
`P.weierstrassSemigroup`. -/
theorem mem_weierstrassSemigroup_of_two_mul_genus_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) {n : ℕ} (hn : 2 * genus k F ≤ n) :
    n ∈ P.weierstrassSemigroup := by
  rw [mem_weierstrassSemigroup_iff]
  exact (P.isPoleNumber_iff n).mpr (P.exists_ord_eq_neg_and_forall_ne_ord_nonneg hF hex hn)

/-- At any place `P` of an algebraic function field, `P.weierstrassSemigroup` is infinite. -/
theorem infinite_weierstrassSemigroup (hF : IsFunctionField k F) (P : Place k F) :
    (P.weierstrassSemigroup : Set ℕ).Infinite := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨z, hzP, hzQ⟩ := Place.exists_ord_neg_and_forall_ne_ord_nonneg hF P
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hzP
  set m : ℕ := (-P.ord z).toNat
  have hm_pos : 0 < m := by
    dsimp [m]
    omega
  have hm_mem : m ∈ P.weierstrassSemigroup :=
    toNat_neg_ord_mem_weierstrassSemigroup hz0 hzP.le hzQ
  have hmul_mem : (B + 1) * m ∈ P.weierstrassSemigroup := by
    simpa [smul_eq_mul] using nsmul_mem hm_mem (B + 1)
  have hle : (B + 1) * m ≤ B := hB hmul_mem
  have hge : B + 1 ≤ (B + 1) * m := Nat.le_mul_of_pos_right (B + 1) hm_pos
  omega

/-- Over an exact constant field, the conductor of `P.weierstrassSemigroup` is at most
`2 * genus k F`. -/
theorem numericalConductor_weierstrassSemigroup_le (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (P : Place k F) :
    P.weierstrassSemigroup.numericalConductor ≤ 2 * genus k F :=
  (AddSubmonoid.numericalConductor_le_iff
    (P.isNumericalSemigroup_weierstrassSemigroup hF hex)).mpr
    fun _ hn ↦ P.mem_weierstrassSemigroup_of_two_mul_genus_le hF hex hn

end SemigroupBasics

section FiltrationCounting

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Riemann–Roch dimension as a nongap count**: at a rational place `P` and for `m : ℕ`,
`ℓ(m P)` equals the number of elements of `P.weierstrassSemigroup` in `{0, …, m}`. -/
theorem dim_natCast_zsmul_ofPoint_eq_card_filter (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1) (m : ℕ) :
    Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P) =
      (@Finset.filter ℕ (· ∈ P.weierstrassSemigroup) (Classical.decPred _)
        (Finset.range (m + 1))).card := by
  classical
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hcount := P.card_gapNumbersUpTo_add_dim hF hex hP m
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (m + 1))
    (· ∈ P.weierstrassSemigroup)
  rw [Finset.card_range] at hpart
  have hgap_eq : (Finset.range (m + 1)).filter (· ∉ P.weierstrassSemigroup) =
      P.gapNumbersUpTo m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, mem_gapNumbersUpTo_iff,
      notMem_weierstrassSemigroup_iff_isGap]
    refine ⟨fun ⟨hn_lt, hgap⟩ ↦ ⟨Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_, Nat.le_of_lt_succ hn_lt,
        hgap⟩, fun ⟨_, hn_le, hgap⟩ ↦ ⟨Nat.lt_succ_of_le hn_le, hgap⟩⟩
    subst h0
    exact P.not_isGap_zero hgap
  rw [hgap_eq] at hpart
  have hfilter_eq :
      (@Finset.filter ℕ (· ∈ P.weierstrassSemigroup) (Classical.decPred _)
        (Finset.range (m + 1))) =
      (Finset.range (m + 1)).filter (· ∈ P.weierstrassSemigroup) := by
    ext n
    simp
  rw [hfilter_eq]
  omega

/-- Integer-level filtration count: at a rational place `P` and for any `h : ℤ`, `ℓ(h P)` equals
the cardinality of `{n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ h}`. -/
theorem dim_zsmul_ofPoint_eq_ncard (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) (h : ℤ) :
    Divisor.dim (h • WeilDivisor.ofPoint P) =
      {n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ h}.ncard := by
  classical
  rcases lt_or_ge h 0 with hh | hh
  · rw [Divisor.dim_eq_zero_of_lt_zero hF (WeilDivisor.zsmul_ofPoint_lt_zero P hh)]
    have hemp : {n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ h} = ∅ := by
      ext n
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      omega
    rw [hemp, Set.ncard_empty]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, h = m := ⟨h.toNat, (Int.toNat_of_nonneg hh).symm⟩
    rw [P.dim_natCast_zsmul_ofPoint_eq_card_filter hF hP m]
    have hset : {n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ (m : ℤ)} =
        ((@Finset.filter ℕ (· ∈ P.weierstrassSemigroup) (Classical.decPred _)
          (Finset.range (m + 1))) : Set ℕ) := by
      ext n
      simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      exact ⟨fun ⟨hnS, hnle⟩ ↦ ⟨Nat.lt_succ_of_le (Int.ofNat_le.mp hnle), hnS⟩,
        fun ⟨hnlt, hnS⟩ ↦ ⟨hnS, Int.ofNat_le.mpr (Nat.le_of_lt_succ hnlt)⟩⟩
    rw [hset, Set.ncard_coe_finset]

/-- Relative filtration dimension jump: at a rational place `P` and for integers `h₁ ≤ h₂`,
`ℓ(h₂ P) - ℓ(h₁ P)` equals the number of elements `n ∈ P.weierstrassSemigroup` with
`h₁ < n ≤ h₂`. -/
theorem dim_zsmul_ofPoint_sub_eq_ncard (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {h₁ h₂ : ℤ} (h : h₁ ≤ h₂) :
    Divisor.dim (h₂ • WeilDivisor.ofPoint P) - Divisor.dim (h₁ • WeilDivisor.ofPoint P) =
      {n : ℕ | n ∈ P.weierstrassSemigroup ∧ h₁ < (n : ℤ) ∧ (n : ℤ) ≤ h₂}.ncard := by
  let S₁ : Set ℕ := {n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ h₁}
  let S₂ : Set ℕ := {n : ℕ | n ∈ P.weierstrassSemigroup ∧ (n : ℤ) ≤ h₂}
  let S₁₂ : Set ℕ := {n : ℕ | n ∈ P.weierstrassSemigroup ∧ h₁ < (n : ℤ) ∧ (n : ℤ) ≤ h₂}
  have hfin₂ : S₂.Finite := by
    refine (Set.finite_le_nat h₂.toNat).subset fun n hn ↦ ?_
    simp only [S₂, Set.mem_ofPred_eq] at hn
    change n ≤ h₂.toNat
    omega
  have hfin₁ : S₁.Finite := hfin₂.subset fun n hn ↦ ⟨hn.1, hn.2.trans h⟩
  have hfin₁₂ : S₁₂.Finite := hfin₂.subset fun n hn ↦ ⟨hn.1, hn.2.2⟩
  have hunion : S₁ ∪ S₁₂ = S₂ := by
    ext n
    simp only [S₁, S₁₂, S₂, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hnS, hn₁⟩ | ⟨hnS, _, hn₂⟩)
      · exact ⟨hnS, hn₁.trans h⟩
      · exact ⟨hnS, hn₂⟩
    · rintro ⟨hnS, hn₂⟩
      rcases le_or_gt (n : ℤ) h₁ with hn₁ | hn₁
      · exact Or.inl ⟨hnS, hn₁⟩
      · exact Or.inr ⟨hnS, hn₁, hn₂⟩
  have hdisj : Disjoint S₁ S₁₂ := by
    rw [Set.disjoint_left]
    intro n hn₁ hn₁₂
    simp only [S₁, S₁₂, Set.mem_ofPred_eq] at hn₁ hn₁₂
    omega
  have hdim_le : Divisor.dim (h₁ • WeilDivisor.ofPoint P) ≤
      Divisor.dim (h₂ • WeilDivisor.ofPoint P) :=
    Divisor.dim_mono hF (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) h)
  have hcard := Set.ncard_union_eq hdisj hfin₁ hfin₁₂
  rw [hunion, ← P.dim_zsmul_ofPoint_eq_ncard hF hP h₁,
    ← P.dim_zsmul_ofPoint_eq_ncard hF hP h₂] at hcard
  dsimp only [S₁₂] at hcard
  omega

end FiltrationCounting

section NongapAndIndex

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The `j`-th **Weierstrass nongap** `n_j` (`j : ℕ`, zero-indexed) at `P`: the `j`-th element of
`P.weierstrassSemigroup` in increasing order, starting with `n_0 = 0`. -/
@[expose]
noncomputable def weierstrassNongap (P : Place k F) (j : ℕ) : ℕ :=
  Nat.nth (· ∈ P.weierstrassSemigroup) j

/-- Definitional unfolding of `TauCeti.Place.weierstrassNongap`. -/
theorem weierstrassNongap_def (P : Place k F) (j : ℕ) :
    P.weierstrassNongap j = Nat.nth (· ∈ P.weierstrassSemigroup) j :=
  rfl

/-- The `0`-th Weierstrass nongap at any place is `0`. -/
@[simp]
theorem weierstrassNongap_zero (P : Place k F) : P.weierstrassNongap 0 = 0 :=
  Nat.nth_zero_of_zero P.weierstrassSemigroup.zero_mem

/-- The Weierstrass nongap sequence `j ↦ P.weierstrassNongap j` is strictly increasing. -/
theorem weierstrassNongap_strictMono (hF : IsFunctionField k F) (P : Place k F) :
    StrictMono P.weierstrassNongap :=
  Nat.nth_strictMono (P.infinite_weierstrassSemigroup hF)

/-- Strict order comparison on Weierstrass nongaps: `n_i < n_j ↔ i < j`. -/
theorem weierstrassNongap_lt_weierstrassNongap_iff (hF : IsFunctionField k F) (P : Place k F)
    {i j : ℕ} :
    P.weierstrassNongap i < P.weierstrassNongap j ↔ i < j :=
  (P.weierstrassNongap_strictMono hF).lt_iff_lt

/-- Order comparison on Weierstrass nongaps: `n_i ≤ n_j ↔ i ≤ j`. -/
theorem weierstrassNongap_le_weierstrassNongap_iff (hF : IsFunctionField k F) (P : Place k F)
    {i j : ℕ} :
    P.weierstrassNongap i ≤ P.weierstrassNongap j ↔ i ≤ j :=
  (P.weierstrassNongap_strictMono hF).le_iff_le

/-- Every Weierstrass nongap `P.weierstrassNongap j` belongs to `P.weierstrassSemigroup`. -/
theorem weierstrassNongap_mem (hF : IsFunctionField k F) (P : Place k F) (j : ℕ) :
    P.weierstrassNongap j ∈ P.weierstrassSemigroup :=
  Nat.nth_mem_of_infinite (P.infinite_weierstrassSemigroup hF) j

/-- The range of `P.weierstrassNongap` is the underlying set of `P.weierstrassSemigroup`. -/
theorem range_weierstrassNongap (hF : IsFunctionField k F) (P : Place k F) :
    Set.range P.weierstrassNongap = (P.weierstrassSemigroup : Set ℕ) :=
  Nat.range_nth_of_infinite (P.infinite_weierstrassSemigroup hF)

/-- A natural number `n` equals `P.weierstrassNongap j` for some `j` if and only if
`n ∈ P.weierstrassSemigroup`. -/
theorem exists_weierstrassNongap_eq_iff (hF : IsFunctionField k F) (P : Place k F) (n : ℕ) :
    (∃ j : ℕ, P.weierstrassNongap j = n) ↔ n ∈ P.weierstrassSemigroup := by
  rw [← Set.mem_range, P.range_weierstrassNongap hF, SetLike.mem_coe]

/-- At a rational place `P`, the Riemann–Roch space `L(n_j P)` of the `j`-th nongap has dimension
`j + 1`. -/
theorem dim_weierstrassNongap (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1)
    (j : ℕ) :
    Divisor.dim ((P.weierstrassNongap j : ℤ) • WeilDivisor.ofPoint P) = j + 1 := by
  classical
  rw [P.dim_natCast_zsmul_ofPoint_eq_card_filter hF hP, ← Nat.count_eq_card_filter_range,
    weierstrassNongap_def]
  exact Nat.count_nth_succ_of_infinite (P.infinite_weierstrassSemigroup hF) j

/-- **Riemann–Roch plateau between consecutive nongaps**: for `n_j ≤ m < n_{j + 1}`,
`L(m P) = L(n_j P)`. -/
theorem riemannRochSpace_eq_of_lt_weierstrassNongap (P : Place k F)
    {j m : ℕ} (hle : P.weierstrassNongap j ≤ m) (hlt : m < P.weierstrassNongap (j + 1)) :
    riemannRochSpace ((m : ℤ) • WeilDivisor.ofPoint P) =
      riemannRochSpace ((P.weierstrassNongap j : ℤ) • WeilDivisor.ofPoint P) := by
  refine le_antisymm ?_ (riemannRochSpace_mono
    (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg P) (by exact_mod_cast hle)))
  intro x hx
  rcases eq_or_ne x 0 with hx0 | hx0
  · rw [hx0]
    exact zero_mem _
  obtain ⟨hm_ord, hQ⟩ := (mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mp hx
  refine (mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mpr ⟨?_, hQ⟩
  by_contra hlt_ord
  push Not at hlt_ord
  set n : ℕ := (-P.ord x).toNat
  have hn_mem : n ∈ P.weierstrassSemigroup :=
    toNat_neg_ord_mem_weierstrassSemigroup hx0 (by omega) hQ
  have hn_lt : n < P.weierstrassNongap (j + 1) := by
    have : n ≤ m := by
      dsimp [n]
      omega
    exact this.trans_lt hlt
  have hn_le : n ≤ P.weierstrassNongap j :=
    Nat.le_nth_of_lt_nth_succ hn_lt hn_mem
  dsimp [n] at hn_le
  omega

/-- At a rational place `P`, for `n_j ≤ m < n_{j + 1}`, `ℓ(m P) = j + 1`. -/
theorem dim_eq_of_lt_weierstrassNongap (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {j m : ℕ} (hle : P.weierstrassNongap j ≤ m)
    (hlt : m < P.weierstrassNongap (j + 1)) :
    Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P) = j + 1 := by
  rw [Divisor.dim_def, P.riemannRochSpace_eq_of_lt_weierstrassNongap hle hlt,
    ← Divisor.dim_def, P.dim_weierstrassNongap hF hP j]

/-- Every Weierstrass nongap `n_j` is witnessed by a nonzero function with order `-n_j` at `P`
and nonnegative order at every other place. -/
theorem exists_ord_eq_neg_weierstrassNongap (hF : IsFunctionField k F) (P : Place k F)
    (j : ℕ) :
    ∃ x : F, x ≠ 0 ∧ P.ord x = -(P.weierstrassNongap j : ℤ) ∧
      ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x :=
  (P.isPoleNumber_iff (P.weierstrassNongap j)).mp
    (P.mem_weierstrassSemigroup_iff.mp (P.weierstrassNongap_mem hF j))

/-- The **Weierstrass index** `I(P, h) = #{n < h | n ∈ H(P)}`: the number of Weierstrass nongaps
strictly below `h`. -/
@[expose]
noncomputable def weierstrassIndex (P : Place k F) (h : ℕ) : ℕ := by
  classical
  exact ((Finset.range h).filter (· ∈ P.weierstrassSemigroup)).card

/-- Definitional unfolding of `TauCeti.Place.weierstrassIndex`. -/
theorem weierstrassIndex_def (P : Place k F) (h : ℕ) :
    P.weierstrassIndex h =
      (@Finset.filter ℕ (· ∈ P.weierstrassSemigroup) (Classical.decPred _)
        (Finset.range h)).card :=
  rfl

private theorem weierstrassIndex_eq_count (P : Place k F) (h : ℕ) :
    P.weierstrassIndex h = @Nat.count (· ∈ P.weierstrassSemigroup) (Classical.decPred _) h := by
  classical
  rw [weierstrassIndex_def, Nat.count_eq_card_filter_range]

/-- Evaluating `weierstrassNongap` at `weierstrassIndex h` recovers `h` whenever
`h ∈ P.weierstrassSemigroup`. -/
@[simp]
theorem weierstrassNongap_weierstrassIndex (P : Place k F) {h : ℕ}
    (hh : h ∈ P.weierstrassSemigroup) :
    P.weierstrassNongap (P.weierstrassIndex h) = h := by
  classical
  rw [weierstrassIndex_eq_count, weierstrassNongap_def]
  exact @Nat.nth_count (· ∈ P.weierstrassSemigroup) (Classical.decPred _) h hh

/-- Evaluating `weierstrassIndex` at `weierstrassNongap j` recovers `j`. -/
theorem weierstrassIndex_weierstrassNongap (hF : IsFunctionField k F) (P : Place k F) (j : ℕ) :
    P.weierstrassIndex (P.weierstrassNongap j) = j := by
  classical
  rw [weierstrassIndex_eq_count, weierstrassNongap_def]
  exact @Nat.count_nth_of_infinite (· ∈ P.weierstrassSemigroup) (Classical.decPred _)
    (P.infinite_weierstrassSemigroup hF) j

end NongapAndIndex

end TauCeti.Place

namespace PaperLib.Place

section NongapAndIndexAPI

open TauCeti.Place

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- Monotonicity of Weierstrass nongaps: `i ≤ j → n_i ≤ n_j`. -/
@[gcongr]
theorem weierstrassNongap_mono (hF : IsFunctionField k F) (P : TauCeti.Place k F) {i j : ℕ}
    (hij : i ≤ j) :
    P.weierstrassNongap i ≤ P.weierstrassNongap j :=
  (P.weierstrassNongap_strictMono hF).monotone hij

/-- At `h = 0`, the Weierstrass index vanishes. -/
@[simp]
theorem weierstrassIndex_zero (P : TauCeti.Place k F) : P.weierstrassIndex 0 = 0 := by
  simp [weierstrassIndex_def]

/-- Recurrence step for the Weierstrass index when `h ∈ P.weierstrassSemigroup`. -/
theorem weierstrassIndex_succ_of_mem (P : TauCeti.Place k F) {h : ℕ}
    (hh : h ∈ P.weierstrassSemigroup) :
    P.weierstrassIndex (h + 1) = P.weierstrassIndex h + 1 := by
  classical
  rw [weierstrassIndex_eq_count, weierstrassIndex_eq_count]
  have hcnt := @Nat.count_succ (· ∈ P.weierstrassSemigroup) (Classical.decPred _) h
  rwa [ite_eq_left hh] at hcnt

/-- Recurrence step for the Weierstrass index when `h ∉ P.weierstrassSemigroup`. -/
theorem weierstrassIndex_succ_of_notMem (P : TauCeti.Place k F) {h : ℕ}
    (hh : h ∉ P.weierstrassSemigroup) :
    P.weierstrassIndex (h + 1) = P.weierstrassIndex h := by
  classical
  rw [weierstrassIndex_eq_count, weierstrassIndex_eq_count]
  have hcnt := @Nat.count_succ (· ∈ P.weierstrassSemigroup) (Classical.decPred _) h
  rwa [ite_eq_right hh, add_zero] at hcnt

/-- Monotonicity of the Weierstrass index: `a ≤ b → I(P, a) ≤ I(P, b)`. -/
@[gcongr]
theorem weierstrassIndex_mono (P : TauCeti.Place k F) {a b : ℕ} (hab : a ≤ b) :
    P.weierstrassIndex a ≤ P.weierstrassIndex b := by
  classical
  rw [weierstrassIndex_eq_count, weierstrassIndex_eq_count]
  exact @Nat.count_monotone (· ∈ P.weierstrassSemigroup) (Classical.decPred _) a b hab

/-- At a rational place `P`, `P.weierstrassIndex (m + 1) = ℓ(m P)`. -/
theorem weierstrassIndex_succ_eq_dim (hF : IsFunctionField k F) {P : TauCeti.Place k F}
    (hP : P.degree = 1) (m : ℕ) :
    P.weierstrassIndex (m + 1) = Divisor.dim ((m : ℤ) • WeilDivisor.ofPoint P) := by
  rw [P.dim_natCast_zsmul_ofPoint_eq_card_filter hF hP m, weierstrassIndex_def]

end NongapAndIndexAPI

end PaperLib.Place

namespace TauCeti.Place

section SymmetricAndSubcanonical

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Gap characterization of symmetric Weierstrass semigroups**: at a rational place `P` of a
function field of genus `g ≥ 1`, `P.weierstrassSemigroup` is symmetric (`c(H(P)) = 2 g`) if and
only if `2 g - 1` is a Weierstrass gap at `P`. -/
theorem isSymmetricNumerical_weierstrassSemigroup_iff_two_mul_genus_sub_one_mem_gaps
    (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1) (hg : 1 ≤ genus k F) :
    P.weierstrassSemigroup.IsSymmetricNumerical ↔ 2 * genus k F - 1 ∈ P.weierstrassGaps := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hS := P.isNumericalSemigroup_weierstrassSemigroup hF hex
  have hgen := P.numericalGenus_weierstrassSemigroup hF hP
  have hcle := P.numericalConductor_weierstrassSemigroup_le hF hex
  rw [AddSubmonoid.isSymmetricNumerical_iff, hgen]
  constructor
  · rintro ⟨_, hc⟩
    have hnot : P.weierstrassSemigroup.numericalConductor - 1 ∉ P.weierstrassSemigroup :=
      AddSubmonoid.numericalConductor_sub_one_notMem (by omega)
    rw [hc, notMem_weierstrassSemigroup_iff_isGap,
      ← P.mem_weierstrassGaps_iff_isGap hF hex] at hnot
    exact hnot
  · intro hgap
    refine ⟨hS, ?_⟩
    have hnot : 2 * genus k F - 1 ∉ P.weierstrassSemigroup := by
      rw [notMem_weierstrassSemigroup_iff_isGap, ← P.mem_weierstrassGaps_iff_isGap hF hex]
      exact hgap
    have hgt : 2 * genus k F - 1 < P.weierstrassSemigroup.numericalConductor := by
      by_contra hle
      push Not at hle
      exact hnot (AddSubmonoid.mem_of_numericalConductor_le hS hle)
    omega

/-- **Subcanonical characterization of symmetric Weierstrass semigroups**: at a rational place `P`
of a function field of genus `g ≥ 1`, `P.weierstrassSemigroup` is symmetric if and only if
`(2 g - 2) P` represents the canonical divisor class. -/
theorem isSymmetricNumerical_weierstrassSemigroup_iff_divisorClass_eq_canonicalClass
    (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1) (hg : 1 ≤ genus k F) :
    P.weierstrassSemigroup.IsSymmetricNumerical ↔
      (Place.orderSystem hF).divisorClass
        (((2 * genus k F - 2 : ℕ) : ℤ) • WeilDivisor.ofPoint P) =
        canonicalClass hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) := by
  classical
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  set D : Divisor k F := ((2 * genus k F - 2 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hdeg : Divisor.degree D = 2 * (genus k F : ℤ) - 2 := by
    simp only [D, Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
    omega
  rw [P.isSymmetricNumerical_weierstrassSemigroup_iff_two_mul_genus_sub_one_mem_gaps hF hP hg,
    divisorClass_eq_canonicalClass_iff hF hex D, and_iff_right hdeg]
  have hcount := P.card_gapNumbersUpTo_add_dim hF hex hP (2 * genus k F - 2)
  change (P.gapNumbersUpTo (2 * genus k F - 2)).card + Divisor.dim D =
    (2 * genus k F - 2) + 1 at hcount
  have hnotmem : 2 * genus k F - 1 ∉ P.gapNumbersUpTo (2 * genus k F - 2) := by
    simp only [mem_gapNumbersUpTo_iff]
    omega
  have hcard_gaps : P.weierstrassGaps.card = genus k F := P.card_weierstrassGaps hF hP
  by_cases hgap : P.IsGap (2 * genus k F - 1)
  · have hgaps_eq : P.weierstrassGaps =
        insert (2 * genus k F - 1) (P.gapNumbersUpTo (2 * genus k F - 2)) := by
      ext m
      rw [P.mem_weierstrassGaps_iff, Finset.mem_insert, mem_gapNumbersUpTo_iff]
      refine ⟨fun ⟨hm1, hmle, hm⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le hmle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hm1, by omega, hm⟩
      · rintro (rfl | ⟨hm1, hmle, hm⟩)
        · exact ⟨by omega, le_rfl, hgap⟩
        · exact ⟨hm1, by omega, hm⟩
    rw [hgaps_eq, Finset.card_insert_of_notMem hnotmem] at hcard_gaps
    have hmem : 2 * genus k F - 1 ∈ P.weierstrassGaps :=
      (P.mem_weierstrassGaps_iff_isGap hF hex (2 * genus k F - 1)).mpr hgap
    exact iff_of_true hmem (by omega)
  · have hgaps_eq : P.weierstrassGaps = P.gapNumbersUpTo (2 * genus k F - 2) := by
      ext m
      rw [P.mem_weierstrassGaps_iff, mem_gapNumbersUpTo_iff]
      constructor
      · rintro ⟨hm1, hmle, hm⟩
        have hne : m ≠ 2 * genus k F - 1 := fun heq ↦ hgap (heq ▸ hm)
        exact ⟨hm1, by omega, hm⟩
      · rintro ⟨hm1, hmle, hm⟩
        exact ⟨hm1, by omega, hm⟩
    rw [hgaps_eq] at hcard_gaps
    have hnot : 2 * genus k F - 1 ∉ P.weierstrassGaps := by
      rw [P.mem_weierstrassGaps_iff_isGap hF hex]
      exact hgap
    exact iff_of_false hnot (by omega)

/-- When `P.weierstrassSemigroup` is symmetric at a rational place `P`, its conductor equals
`2 * genus k F`. -/
theorem numericalConductor_weierstrassSemigroup (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) (hsym : P.weierstrassSemigroup.IsSymmetricNumerical) :
    P.weierstrassSemigroup.numericalConductor = 2 * genus k F := by
  rw [((AddSubmonoid.isSymmetricNumerical_iff _).mp hsym).2,
    P.numericalGenus_weierstrassSemigroup hF hP]

/-- **Symmetric nongap-gap duality**: when `P.weierstrassSemigroup` is symmetric at a rational
place `P`, for every `n < 2 g`, `n ∈ H(P) ↔ (2 g - 1) - n ∉ H(P)`. -/
theorem mem_weierstrassSemigroup_iff_two_mul_genus_sub_one_sub_notMem
    (hF : IsFunctionField k F) {P : Place k F} (hP : P.degree = 1)
    (hsym : P.weierstrassSemigroup.IsSymmetricNumerical) {n : ℕ} (hn : n < 2 * genus k F) :
    n ∈ P.weierstrassSemigroup ↔ 2 * genus k F - 1 - n ∉ P.weierstrassSemigroup := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have hS := P.isNumericalSemigroup_weierstrassSemigroup hF hex
  have hc := P.numericalConductor_weierstrassSemigroup hF hP hsym
  have hiff := ((AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem hS).mp hsym)
    n (hc ▸ hn)
  rwa [hc] at hiff

/-- At a rational place `P` of a function field of genus `g`, the Weierstrass index at `h`
for `h ≥ 2 g` equals `h - g`. -/
theorem weierstrassIndex_eq_sub_genus (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {h : ℕ} (hh : 2 * genus k F ≤ h) :
    P.weierstrassIndex h = h - genus k F := by
  rcases Nat.eq_zero_or_pos h with rfl | hh_pos
  · have hg0 : genus k F = 0 := by omega
    simp [hg0]
  · have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
    have hsub : (h - 1) + 1 = h := Nat.sub_add_cancel hh_pos
    have hdim_idx : P.weierstrassIndex h =
        Divisor.dim (((h - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
      rw [← PaperLib.Place.weierstrassIndex_succ_eq_dim hF hP (h - 1), hsub]
    have hdeg : 2 * (genus k F : ℤ) - 1 ≤
        Divisor.degree (((h - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) := by
      simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one]
      omega
    have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
      hF hex hdeg
    simp only [Divisor.degree_zsmul, Divisor.degree_ofPoint, hP, Nat.cast_one, mul_one] at hrr
    omega

/-- At a rational place `P` of a function field of genus `g`, the `j`-th nongap for `j ≥ g` is
`g + j`. -/
theorem weierstrassNongap_eq_genus_add (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) {j : ℕ} (hj : genus k F ≤ j) :
    P.weierstrassNongap j = genus k F + j := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have h2g : 2 * genus k F ≤ genus k F + j := by omega
  have hmem : genus k F + j ∈ P.weierstrassSemigroup :=
    P.mem_weierstrassSemigroup_of_two_mul_genus_le hF hex h2g
  have hidx : P.weierstrassIndex (genus k F + j) = j := by
    rw [P.weierstrassIndex_eq_sub_genus hF hP h2g]
    omega
  calc
    P.weierstrassNongap j = P.weierstrassNongap (P.weierstrassIndex (genus k F + j)) := by
      rw [hidx]
    _ = genus k F + j := P.weierstrassNongap_weierstrassIndex hmem

/-- At a rational place `P`, the `j`-th nongap satisfies `2 g ≤ n_j` if and only if `g ≤ j`. -/
theorem two_mul_genus_le_weierstrassNongap_iff (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) (j : ℕ) :
    2 * genus k F ≤ P.weierstrassNongap j ↔ genus k F ≤ j := by
  have hg : P.weierstrassNongap (genus k F) = 2 * genus k F := by
    rw [P.weierstrassNongap_eq_genus_add hF hP le_rfl]
    omega
  rw [← hg, P.weierstrassNongap_le_weierstrassNongap_iff hF]

/-- When `P.weierstrassSemigroup` is symmetric at a rational place `P` and `g ≥ 1`, the
`(g - 1)`-th nongap equals `2 g - 2`. -/
theorem weierstrassNongap_genus_sub_one (hF : IsFunctionField k F) {P : Place k F}
    (hP : P.degree = 1) (hsym : P.weierstrassSemigroup.IsSymmetricNumerical)
    (hg : 1 ≤ genus k F) :
    P.weierstrassNongap (genus k F - 1) = 2 * genus k F - 2 := by
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  have h1_notMem : 1 ∉ P.weierstrassSemigroup := by
    rw [notMem_weierstrassSemigroup_iff_isGap, ← P.mem_weierstrassGaps_iff_isGap hF hex]
    exact P.one_mem_weierstrassGaps hF hex hP hg
  have h2g2_mem : 2 * genus k F - 2 ∈ P.weierstrassSemigroup := by
    have hiff := P.mem_weierstrassSemigroup_iff_two_mul_genus_sub_one_sub_notMem
      hF hP hsym (n := 1) (by omega)
    have hsub : 2 * genus k F - 1 - 1 = 2 * genus k F - 2 := by omega
    rw [hsub] at hiff
    tauto
  have h2g1_notMem : 2 * genus k F - 1 ∉ P.weierstrassSemigroup := by
    rw [notMem_weierstrassSemigroup_iff_isGap, ← P.mem_weierstrassGaps_iff_isGap hF hex]
    exact (P.isSymmetricNumerical_weierstrassSemigroup_iff_two_mul_genus_sub_one_mem_gaps
      hF hP hg).mp hsym
  have hidx_2g : P.weierstrassIndex (2 * genus k F) = genus k F := by
    rw [P.weierstrassIndex_eq_sub_genus hF hP le_rfl]
    omega
  have hidx_step1 : P.weierstrassIndex (2 * genus k F) =
      P.weierstrassIndex (2 * genus k F - 1) := by
    have hsucc : (2 * genus k F - 1) + 1 = 2 * genus k F := by omega
    nth_rw 1 [← hsucc]
    exact PaperLib.Place.weierstrassIndex_succ_of_notMem P h2g1_notMem
  have hidx_step2 : P.weierstrassIndex (2 * genus k F - 1) =
      P.weierstrassIndex (2 * genus k F - 2) + 1 := by
    have hsucc : (2 * genus k F - 2) + 1 = 2 * genus k F - 1 := by omega
    nth_rw 1 [← hsucc]
    exact PaperLib.Place.weierstrassIndex_succ_of_mem P h2g2_mem
  have hidx_2g2 : P.weierstrassIndex (2 * genus k F - 2) = genus k F - 1 := by
    omega
  calc
    P.weierstrassNongap (genus k F - 1) =
        P.weierstrassNongap (P.weierstrassIndex (2 * genus k F - 2)) := by
      rw [hidx_2g2]
    _ = 2 * genus k F - 2 := P.weierstrassNongap_weierstrassIndex h2g2_mem

/-- When `P.weierstrassSemigroup` is symmetric at a rational place `P` and `g ≥ 1`, the `j`-th
nongap satisfies `2 g - 2 < n_j` if and only if `g ≤ j`. -/
theorem two_mul_genus_sub_two_lt_weierstrassNongap_iff (hF : IsFunctionField k F)
    {P : Place k F} (hP : P.degree = 1)
    (hsym : P.weierstrassSemigroup.IsSymmetricNumerical) (hg : 1 ≤ genus k F) (j : ℕ) :
    2 * genus k F - 2 < P.weierstrassNongap j ↔ genus k F ≤ j := by
  rw [← P.weierstrassNongap_genus_sub_one hF hP hsym hg,
    P.weierstrassNongap_lt_weierstrassNongap_iff hF]
  omega

end SymmetricAndSubcanonical

section ConcreteWitnesses

section RatFuncWitnesses

attribute [local instance 2000] RatFunc.instAlgebraOfPolynomial

/-- At the place at infinity of `RatFunc k`, every natural number is a pole number:
`H(P_∞) = ⊤`. -/
theorem weierstrassSemigroup_infty (k : Type*) [Field k] :
    (infty k).weierstrassSemigroup = ⊤ :=
  top_unique fun _ _ ↦ (infty k).mem_weierstrassSemigroup_of_two_mul_genus_le
    (IsFunctionField.ratFunc k)
    ((infty k).isIntegrallyClosedIn_of_degree_eq_one (degree_infty k)) (by simp)

/-- At the place at infinity of `RatFunc k`, the `j`-th Weierstrass nongap is `j`. -/
theorem weierstrassNongap_infty (k : Type*) [Field k] (j : ℕ) :
    (infty k).weierstrassNongap j = j := by
  rw [weierstrassNongap_def]
  exact Nat.nth_of_forall fun _ _ ↦ by rw [weierstrassSemigroup_infty]; trivial

/-- At the place at infinity of `RatFunc k`, the Weierstrass semigroup is symmetric. -/
theorem isSymmetricNumerical_weierstrassSemigroup_infty (k : Type*) [Field k] :
    (infty k).weierstrassSemigroup.IsSymmetricNumerical := by
  rw [weierstrassSemigroup_infty]
  exact AddSubmonoid.isSymmetricNumerical_top

/-- Concrete genus-`0` witness: at `Place.infty ℚ` on `RatFunc ℚ`, `H(P_∞) = ⊤`. -/
theorem weierstrassSemigroup_infty_rat :
    (infty ℚ).weierstrassSemigroup = ⊤ :=
  weierstrassSemigroup_infty ℚ

/-- Concrete genus-`0` witness: at `Place.infty ℚ` on `RatFunc ℚ`, the `j`-th nongap is `j`. -/
theorem weierstrassNongap_infty_rat (j : ℕ) :
    (infty ℚ).weierstrassNongap j = j :=
  weierstrassNongap_infty ℚ j

/-- Concrete genus-`0` witness: `Place.infty ℚ` on `RatFunc ℚ` has a symmetric Weierstrass
semigroup. -/
theorem isSymmetricNumerical_weierstrassSemigroup_infty_rat :
    (infty ℚ).weierstrassSemigroup.IsSymmetricNumerical :=
  isSymmetricNumerical_weierstrassSemigroup_infty ℚ

end RatFuncWitnesses

/-- In a polynomial Artin–Schreier function field `y ^ p - y = f(x)` (`p ∤ deg f`), the
Weierstrass semigroup at `P_∞` contains the submonoid generated by `p` and `f.natDegree`. -/
theorem closure_mem_weierstrassSemigroup_artinSchreierPoly
    {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    AddSubmonoid.closure {p, f.natDegree} ≤
      (ArtinSchreierPoly.inftyPlace k p f).weierstrassSemigroup := by
  rw [AddSubmonoid.closure_le]
  rintro n (hn | hn)
  · rw [hn, SetLike.mem_coe, mem_weierstrassSemigroup_iff, isPoleNumber_iff]
    refine ⟨ArtinSchreierPoly.genX k p f, ArtinSchreierPoly.genX_ne_zero k p f,
      ArtinSchreierPoly.ord_inftyPlace_genX k p f, fun Q hQ ↦ ?_⟩
    exact (mem_integers_iff_ord_nonneg Q).mp
      (ArtinSchreierPoly.genX_mem_integers_of_ne_inftyPlace k p f hQ)
  · rw [hn, SetLike.mem_coe, mem_weierstrassSemigroup_iff, isPoleNumber_iff]
    refine ⟨ArtinSchreierPoly.genY k p f, ArtinSchreierPoly.genY_ne_zero k p f,
      ArtinSchreierPoly.ord_inftyPlace_genY k p f, fun Q hQ ↦ ?_⟩
    exact (mem_integers_iff_ord_nonneg Q).mp
      (ArtinSchreierPoly.genY_mem_integers_of_ne_inftyPlace k p f hQ)

/-- The place at infinity `P_∞` of any polynomial Artin–Schreier function field `y ^ p - y = f(x)`
(`p ∤ deg f`) has a symmetric Weierstrass semigroup (`div(dx) = (2 g - 2) P_∞`). -/
theorem isSymmetricNumerical_weierstrassSemigroup_artinSchreierPoly
    {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (f : k[X]) [Fact (¬ p ∣ f.natDegree)] :
    (ArtinSchreierPoly.inftyPlace k p f).weierstrassSemigroup.IsSymmetricNumerical := by
  set F := ArtinSchreierPoly.FunctionField k p f
  set P := ArtinSchreierPoly.inftyPlace k p f
  have hF : IsFunctionField k F := ArtinSchreierPoly.isFunctionField k p f
  have hP : P.degree = 1 := ArtinSchreierPoly.degree_inftyPlace k p f
  rcases Nat.eq_zero_or_pos (genus k F) with hg0 | hg_pos
  · have htop : P.weierstrassSemigroup = ⊤ :=
      top_unique fun _ _ ↦ P.mem_weierstrassSemigroup_of_two_mul_genus_le hF
        (P.isIntegrallyClosedIn_of_degree_eq_one hP) (by omega)
    rw [htop]
    exact AddSubmonoid.isSymmetricNumerical_top
  · rw [P.isSymmetricNumerical_weierstrassSemigroup_iff_divisorClass_eq_canonicalClass
      hF hP hg_pos]
    have hdx := ArtinSchreierPoly.weilDifferentialDivisor_dx k p f
    have hcast : ((2 * genus k F - 2 : ℕ) : ℤ) = 2 * (genus k F : ℤ) - 2 := by omega
    rw [hcast, ← hdx]
    exact divisorClass_weilDifferentialDivisor hF _ _ _

private lemma notMem_closure_three_four_of_lt_three {n : ℕ} (hn0 : 0 < n) (hn3 : n < 3) :
    n ∉ AddSubmonoid.closure ({3, 4} : Set ℕ) := by
  intro hn
  rw [AddSubmonoid.mem_closure_pair] at hn
  obtain ⟨a, b, hab⟩ := hn
  simp only [smul_eq_mul] at hab
  rcases a with _ | a <;> rcases b with _ | b <;> omega

private lemma five_notMem_closure_three_four :
    (5 : ℕ) ∉ AddSubmonoid.closure ({3, 4} : Set ℕ) := by
  intro hn
  rw [AddSubmonoid.mem_closure_pair] at hn
  obtain ⟨a, b, hab⟩ := hn
  simp only [smul_eq_mul] at hab
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> omega

private lemma mem_closure_three_four_of_lt_six {n : ℕ} (hn : n < 6) :
    n ∈ AddSubmonoid.closure ({3, 4} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 4 := by
  interval_cases n
  · exact iff_of_true (zero_mem _) (Or.inl rfl)
  · exact iff_of_false (notMem_closure_three_four_of_lt_three (by omega) (by omega)) (by omega)
  · exact iff_of_false (notMem_closure_three_four_of_lt_three (by omega) (by omega)) (by omega)
  · exact iff_of_true (AddSubmonoid.subset_closure (by simp)) (Or.inr (Or.inl rfl))
  · exact iff_of_true (AddSubmonoid.subset_closure (by simp)) (Or.inr (Or.inr rfl))
  · exact iff_of_false five_notMem_closure_three_four (by omega)

/-- Concrete positive-genus witness (`g = 3`): at `P_∞` on `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over
`ZMod 3`, the Weierstrass semigroup is `⟨3, 4⟩`. -/
theorem weierstrassSemigroup_artinSchreierPoly_witnessPoly :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassSemigroup =
      AddSubmonoid.closure {3, 4} := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hF := ArtinSchreierPoly.isFunctionField (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hP := ArtinSchreierPoly.degree_inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hdeg : ArtinSchreierPoly.witnessPoly.natDegree = 4 := by
    rw [ArtinSchreierPoly.witnessPoly_def]
    compute_degree!
  have hle : AddSubmonoid.closure ({3, 4} : Set ℕ) ≤ P.weierstrassSemigroup := by
    simpa only [hdeg] using
      closure_mem_weierstrassSemigroup_artinSchreierPoly 3 ArtinSchreierPoly.witnessPoly
  have hsub : P.weierstrassSemigroup.numericalGaps ⊆
      (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalGaps := by
    intro n hn
    rw [AddSubmonoid.mem_numericalGaps] at hn ⊢
    exact fun hmem ↦ hn (hle hmem)
  have hfin : (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalGaps.Finite :=
    ((AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 4).mpr (by decide)).finite_numericalGaps
  have hcard : (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalGaps.ncard ≤
      P.weierstrassSemigroup.numericalGaps.ncard := by
    rw [← AddSubmonoid.numericalGenus_def, AddSubmonoid.numericalGenus_closure_three_four,
      ← AddSubmonoid.numericalGenus_def, P.numericalGenus_weierstrassSemigroup hF hP,
      ArtinSchreierPoly.genus_witnessPoly]
  have hgaps_eq : P.weierstrassSemigroup.numericalGaps =
      (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalGaps :=
    Set.eq_of_subset_of_ncard_le hsub hcard hfin
  ext n
  have hmem_iff : n ∈ P.weierstrassSemigroup.numericalGaps ↔
      n ∈ (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalGaps := by
    rw [hgaps_eq]
  simp only [AddSubmonoid.mem_numericalGaps] at hmem_iff
  exact not_iff_not.mp hmem_iff

/-- Concrete positive-genus witness (`g = 3`): `1` is a Weierstrass gap at `P_∞` on
`y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3`. -/
theorem one_mem_weierstrassGaps_artinSchreierPoly_witnessPoly :
    1 ∈
      (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassGaps := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hF := ArtinSchreierPoly.isFunctionField (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hP := ArtinSchreierPoly.degree_inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  exact P.one_mem_weierstrassGaps hF (P.isIntegrallyClosedIn_of_degree_eq_one hP) hP
    (by rw [ArtinSchreierPoly.genus_witnessPoly]; omega)

/-- Concrete positive-genus witness (`g = 3`): the Weierstrass gaps at `P_∞` on
`y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3` are `{1, 2, 5}`. -/
theorem weierstrassGaps_artinSchreierPoly_witnessPoly :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassGaps =
      {1, 2, 5} := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hF := ArtinSchreierPoly.isFunctionField (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hP := ArtinSchreierPoly.degree_inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hex := P.isIntegrallyClosedIn_of_degree_eq_one hP
  ext n
  rw [P.mem_weierstrassGaps_iff_isGap hF hex n, ← P.notMem_weierstrassSemigroup_iff_isGap n,
    weierstrassSemigroup_artinSchreierPoly_witnessPoly]
  by_cases hn6 : n < 6
  · rw [mem_closure_three_four_of_lt_six hn6]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · have hge : (AddSubmonoid.closure ({3, 4} : Set ℕ)).numericalConductor ≤ n := by
      rw [AddSubmonoid.numericalConductor_closure_three_four]
      omega
    have hmem : n ∈ AddSubmonoid.closure ({3, 4} : Set ℕ) :=
      AddSubmonoid.mem_of_numericalConductor_le
        ((AddSubmonoid.isNumericalSemigroup_closure_pair_iff 3 4).mpr (by decide)) hge
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact iff_of_false (not_not.mpr hmem) (by omega)

private lemma mem_weierstrassSemigroup_witnessPoly_iff {n : ℕ} (hn : n < 6) :
    n ∈ (ArtinSchreierPoly.inftyPlace (ZMod 3) 3
      ArtinSchreierPoly.witnessPoly).weierstrassSemigroup ↔ n = 0 ∨ n = 3 ∨ n = 4 := by
  rw [weierstrassSemigroup_artinSchreierPoly_witnessPoly, mem_closure_three_four_of_lt_six hn]

private lemma weierstrassIndex_witnessPoly_three :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassIndex 3 =
      1 := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have h0 : 0 ∈ P.weierstrassSemigroup := zero_mem _
  have h1 : 1 ∉ P.weierstrassSemigroup :=
    (mem_weierstrassSemigroup_witnessPoly_iff (by omega)).not.mpr (by omega)
  have h2 : 2 ∉ P.weierstrassSemigroup :=
    (mem_weierstrassSemigroup_witnessPoly_iff (by omega)).not.mpr (by omega)
  rw [PaperLib.Place.weierstrassIndex_succ_of_notMem P h2,
    PaperLib.Place.weierstrassIndex_succ_of_notMem P h1,
    PaperLib.Place.weierstrassIndex_succ_of_mem P h0, PaperLib.Place.weierstrassIndex_zero P]

/-- Concrete nongap jump witness: on `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3`, the first
positive Weierstrass nongap at `P_∞` is `3` (jumping past the gaps `1, 2`). -/
theorem weierstrassNongap_artinSchreierPoly_witnessPoly_one :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassNongap 1 =
      3 := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have h3 : 3 ∈ P.weierstrassSemigroup :=
    (mem_weierstrassSemigroup_witnessPoly_iff (by omega)).mpr (Or.inr (Or.inl rfl))
  calc
    P.weierstrassNongap 1 = P.weierstrassNongap (P.weierstrassIndex 3) := by
      rw [weierstrassIndex_witnessPoly_three]
    _ = 3 := P.weierstrassNongap_weierstrassIndex h3

/-- Concrete nongap jump witness: on `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3`, the second
positive Weierstrass nongap at `P_∞` is `4`. -/
theorem weierstrassNongap_artinSchreierPoly_witnessPoly_two :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassNongap 2 =
      4 := by
  set P := ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have h3 : 3 ∈ P.weierstrassSemigroup :=
    (mem_weierstrassSemigroup_witnessPoly_iff (by omega)).mpr (Or.inr (Or.inl rfl))
  have h4 : 4 ∈ P.weierstrassSemigroup :=
    (mem_weierstrassSemigroup_witnessPoly_iff (by omega)).mpr (Or.inr (Or.inr rfl))
  have hidx : P.weierstrassIndex 4 = 2 := by
    rw [PaperLib.Place.weierstrassIndex_succ_of_mem P h3, weierstrassIndex_witnessPoly_three]
  simpa only [hidx] using P.weierstrassNongap_weierstrassIndex h4

/-- Concrete nongap jump witness: on `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3`, the third
positive Weierstrass nongap at `P_∞` is `6` (jumping past the gap `5 = 2 g - 1`). -/
theorem weierstrassNongap_artinSchreierPoly_witnessPoly_three :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly).weierstrassNongap 3 =
      6 := by
  have hF := ArtinSchreierPoly.isFunctionField (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have hP := ArtinSchreierPoly.degree_inftyPlace (ZMod 3) 3 ArtinSchreierPoly.witnessPoly
  have h := (ArtinSchreierPoly.inftyPlace (ZMod 3) 3
    ArtinSchreierPoly.witnessPoly).weierstrassNongap_eq_genus_add hF hP
    (j := 3) (by rw [ArtinSchreierPoly.genus_witnessPoly])
  rw [ArtinSchreierPoly.genus_witnessPoly] at h
  exact h

/-- Concrete symmetry witness: `P_∞` on `y ^ 3 - y = x ^ 4 + x ^ 2 + 1` over `ZMod 3` has a
symmetric Weierstrass semigroup. -/
theorem isSymmetricNumerical_weierstrassSemigroup_artinSchreierPoly_witnessPoly :
    (ArtinSchreierPoly.inftyPlace (ZMod 3) 3
      ArtinSchreierPoly.witnessPoly).weierstrassSemigroup.IsSymmetricNumerical :=
  isSymmetricNumerical_weierstrassSemigroup_artinSchreierPoly 3 ArtinSchreierPoly.witnessPoly

end ConcreteWitnesses

end TauCeti.Place
