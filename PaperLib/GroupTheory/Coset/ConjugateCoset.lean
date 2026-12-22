module

public import PaperLib.GroupTheory.Finite.PrimePowerCovering
public import PaperLib.GroupTheory.Finite.UpperPSeries
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.Algebra.Group.Conj

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.RepresentationTheory.CharacterTable.PGroupExtension
import PaperLib.RepresentationTheory.CharacterTable.Thompson
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical
import TauCeti.RepresentationTheory.CharacterTable.Solvable

/-!
# Cosets Contained in a Single Conjugacy Class and the Guralnick–Navarro Theorems

This module studies left cosets $x N$ of a subgroup $N \le G$ whose elements all belong to a single
conjugacy class of $G$:

1. **Equivalent coset-conjugacy formulations and inheritance**: equivalence of
   $x \cdot N \subseteq x^G$, pairwise conjugacy across $x \cdot N$, pointwise conjugacy
   $\forall n \in N,\, x \sim_G x n$, and (when $N \trianglelefteq G$) right class absorption
   $x^G N = x^G$, together with subgroup inheritance, quotient inheritance, and triviality
   ($x = 1$ and $N = \bot$) whenever $x \in N$.
2. **Guralnick–Navarro solvability theorem**: canonical `megatheorem`
   `Subgroup.isSolvable_of_forall_mem_isConj_mul` establishing that if $N \trianglelefteq G$ is a
   normal subgroup of a finite group $G$ and $x \in G$ satisfies $\forall n \in N,\, x \sim_G x n$,
   then $N$ is solvable, together with `@[megatheorem_corollary]` interfaces for coset inclusion,
   right class absorption, and right-coset conjugacy.
3. **Guralnick–Navarro normal $p$-complement theorem**: proved under standard Lean axioms
   (`Subgroup.isPNilpotent_of_forall_mem_isConj_mul` and its coset/absorption interfaces) without
   the Classification of Finite Simple Groups, combining normal-subgroup coset character-sum
   vanishing, cyclotomic prime-power degree divisibility, and Thompson's character-degree normal
   $p$-complement theorem on $N P$ ($P \in \mathrm{Syl}_p(G)$).
4. **Solvable base cases and concrete witnesses under standard Lean axioms**:
   - Solvable base cases when $x \in N$ (`Subgroup.isSolvable_of_mem_of_forall_mem_isConj_mul`) and
     when $x$ is a $p$-element whose normal $p$-complement $O_{p'}(N)$ has order dividing
     $q^b r^c$ via Burnside's $p^a q^b$ theorem
     (`Subgroup.isSolvable_of_isPrimePowerElement_of_natCard_piCore_dvd`).
   - Positive witnesses on $\mathrm{Sym}(3)$ ($N = A_3$, $p = 2$), $A_4$ ($N = V_4$ non-cyclic,
     $p = 3$), and `DihedralGroup 4` ($N = Z(D_4)$ with $2 \mid |N|$, $p = 2$).
   - Hypothesis-sharpness counterexamples on $A_5$ (both for $N = \top$ and for generation by the
     conjugacy class of $3$-cycles) and on $\mathrm{Sym}(4)$ ($N = A_4$ at $p = 2$).

## Main declarations

- **Coset-conjugacy equivalences and inheritance**:
  `Subgroup.smul_subset_carrier_iff_forall_mem_isConj_mul`,
  `Subgroup.forall_mem_smul_isConj_iff_forall_mem_isConj_mul`,
  `Subgroup.carrier_mul_eq_iff_forall_mem_isConj_mul`,
  `Subgroup.forall_mem_isConj_mul_left_iff_forall_mem_isConj_mul`,
  `Subgroup.forall_mem_isConj_mul_of_le`,
  `Subgroup.forall_mem_isConj_mul_quotient`,
  `Subgroup.eq_one_and_eq_bot_of_mem_of_forall_mem_isConj_mul`.
- **Canonical Guralnick–Navarro solvability megatheorem and corollaries**:
  `Subgroup.isSolvable_of_forall_mem_isConj_mul`,
  `Subgroup.isSolvable_of_smul_subset_carrier`,
  `Subgroup.isSolvable_of_carrier_mul_eq`,
  `Subgroup.isSolvable_of_forall_mem_isConj_mul_left`.
- **Guralnick–Navarro normal $p$-complement theorem (under standard Lean axioms)**:
  `Subgroup.isPNilpotent_of_forall_mem_isConj_mul`,
  `Subgroup.isPNilpotent_of_smul_subset_carrier`,
  `Subgroup.isPNilpotent_of_carrier_mul_eq`,
  `Subgroup.isPNilpotent_of_forall_mem_isConj_mul_left`.
- **Base cases and concrete witnesses (under standard Lean axioms)**:
  `Subgroup.isSolvable_of_mem_of_forall_mem_isConj_mul`,
  `Subgroup.isSolvable_of_isPrimePowerElement_of_natCard_piCore_dvd`,
  `Equiv.Perm.coset_alternating_fin_three_witness`,
  `alternatingGroup.coset_kleinFour_fin_four_witness`,
  `DihedralGroup.coset_center_four_witness`,
  `alternatingGroup.not_forall_mem_isConj_mul_top_fin_five`,
  `alternatingGroup.three_cycle_conjClass_closure_fin_five_sharpness`,
  `Equiv.Perm.not_forall_mem_isConj_mul_alternating_fin_four_swap`.

## References

* Antonio Beltrán, María José Felipe, Carmen Melchor, *An Arad and Fisman's theorem on products
  of conjugacy classes revisited*, arXiv:2410.02393 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise IsMulCommutative

universe u

/-! ### 1. Equivalent Formulations and Inheritance of Coset Conjugacy -/

namespace Subgroup

section CosetEquiv

variable {G : Type u} [Group G]

/-- The left coset `x • (N : Set G)` is contained in `(ConjClasses.mk x).carrier` if and only if
`IsConj x (x * n)` holds for every `n ∈ N`. -/
theorem smul_subset_carrier_iff_forall_mem_isConj_mul (N : Subgroup G) (x : G) :
    x • (N : Set G) ⊆ (ConjClasses.mk x).carrier ↔ ∀ n ∈ N, IsConj x (x * n) := by
  constructor
  · intro h n hn
    have hmem : x * n ∈ (ConjClasses.mk x).carrier := h ⟨n, hn, rfl⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hmem)).symm
  · rintro h _ ⟨n, hn, rfl⟩
    exact ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr (h n hn).symm)

/-- All elements of `x • (N : Set G)` are pairwise conjugate in `G` if and only if
`IsConj x (x * n)` holds for every `n ∈ N`. -/
theorem forall_mem_smul_isConj_iff_forall_mem_isConj_mul (N : Subgroup G) (x : G) :
    (∀ y ∈ x • (N : Set G), ∀ z ∈ x • (N : Set G), IsConj y z) ↔
      ∀ n ∈ N, IsConj x (x * n) := by
  constructor
  · intro h n hn
    exact h x ⟨1, N.one_mem, mul_one x⟩ (x * n) ⟨n, hn, rfl⟩
  · rintro h _ ⟨n₁, hn₁, rfl⟩ _ ⟨n₂, hn₂, rfl⟩
    exact (h n₁ hn₁).symm.trans (h n₂ hn₂)

/-- For a normal subgroup `N ◁ G`, right absorption `(ConjClasses.mk x).carrier * N =
(ConjClasses.mk x).carrier` is equivalent to `∀ n ∈ N, IsConj x (x * n)`. -/
theorem carrier_mul_eq_iff_forall_mem_isConj_mul (N : Subgroup G) [N.Normal] (x : G) :
    (ConjClasses.mk x).carrier * (N : Set G) = (ConjClasses.mk x).carrier ↔
      ∀ n ∈ N, IsConj x (x * n) := by
  constructor
  · intro h n hn
    have hmem : x * n ∈ (ConjClasses.mk x).carrier := by
      rw [← h]
      exact ⟨x, ConjClasses.mem_carrier_mk, n, hn, rfl⟩
    exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hmem)).symm
  · intro h
    refine Set.Subset.antisymm ?_ fun y hy ↦ ⟨y, hy, 1, N.one_mem, mul_one y⟩
    rintro _ ⟨y, hy, n, hn, rfl⟩
    have hyx : IsConj x y :=
      (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hy)).symm
    obtain ⟨g, rfl⟩ := isConj_iff.mp hyx
    have hgn : g⁻¹ * n * g ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› n hn g
    have hconj : IsConj x (g * x * g⁻¹ * n) := by
      have heq : g * x * g⁻¹ * n = g * (x * (g⁻¹ * n * g)) * g⁻¹ := by group
      rw [heq]
      exact (h (g⁻¹ * n * g) hgn).trans (isConj_iff.mpr ⟨g, rfl⟩)
    exact ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj.symm)

/-- For a normal subgroup `N ◁ G`, right-coset conjugacy `∀ n ∈ N, IsConj x (n * x)` is equivalent
to left-coset conjugacy `∀ n ∈ N, IsConj x (x * n)`. -/
theorem forall_mem_isConj_mul_left_iff_forall_mem_isConj_mul (N : Subgroup G) [N.Normal] (x : G) :
    (∀ n ∈ N, IsConj x (n * x)) ↔ ∀ n ∈ N, IsConj x (x * n) := by
  constructor
  · intro h n hn
    have hxn : x * n * x⁻¹ ∈ N := ‹N.Normal›.conj_mem n hn x
    have hmul : x * n * x⁻¹ * x = x * n := by group
    simpa [hmul] using h (x * n * x⁻¹) hxn
  · intro h n hn
    have hxn : x⁻¹ * n * x ∈ N := Subgroup.Normal.conj_mem' ‹N.Normal› n hn x
    have hmul : x * (x⁻¹ * n * x) = n * x := by group
    simpa [hmul] using h (x⁻¹ * n * x) hxn

/-- Subgroup inheritance: if `M ≤ N` and `∀ n ∈ N, IsConj x (x * n)`, then
`∀ m ∈ M, IsConj x (x * m)`. -/
theorem forall_mem_isConj_mul_of_le {M N : Subgroup G} (hMN : M ≤ N) {x : G}
    (h : ∀ n ∈ N, IsConj x (x * n)) : ∀ m ∈ M, IsConj x (x * m) :=
  fun m hm ↦ h m (hMN hm)

/-- Quotient inheritance: if `K ◁ G` and `∀ n ∈ N, IsConj x (x * n)`, then in `G ⧸ K` every element
`y ∈ N.map (QuotientGroup.mk' K)` satisfies `IsConj (QuotientGroup.mk' K x)
(QuotientGroup.mk' K x * y)`. -/
theorem forall_mem_isConj_mul_quotient (N K : Subgroup G) [K.Normal] {x : G}
    (h : ∀ n ∈ N, IsConj x (x * n)) :
    ∀ y ∈ N.map (QuotientGroup.mk' K),
      IsConj (QuotientGroup.mk' K x) (QuotientGroup.mk' K x * y) := by
  rintro _ ⟨n, hn, rfl⟩
  rw [← map_mul]
  exact (QuotientGroup.mk' K).map_isConj (h n hn)

/-- Triviality when `x ∈ N`: if `x ∈ N` and `∀ n ∈ N, IsConj x (x * n)`, then `x = 1` and
`N = ⊥`. -/
theorem eq_one_and_eq_bot_of_mem_of_forall_mem_isConj_mul {N : Subgroup G} {x : G}
    (hx : x ∈ N) (h : ∀ n ∈ N, IsConj x (x * n)) : x = 1 ∧ N = ⊥ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp (by simpa using h x⁻¹ (N.inv_mem hx) : IsConj x 1)
  have hx_eq : x = 1 := by
    have hc' : c * x = c := by simpa [mul_inv_eq_iff_eq_mul] using hc
    exact mul_left_cancel (hc'.trans (mul_one c).symm)
  refine ⟨hx_eq, eq_bot_iff.mpr fun n hn ↦ ?_⟩
  obtain ⟨d, hd⟩ := isConj_iff.mp (by simpa [hx_eq] using h n hn : IsConj (1 : G) n)
  exact Subgroup.mem_bot.mpr (by simpa using hd.symm)

end CosetEquiv

/-! ### 2. Canonical Guralnick–Navarro Solvability Megatheorem and Corollaries -/

section SolvableMegatheorem

/-- **Guralnick–Navarro Solvability Theorem for Conjugate Cosets**: if $N$ is a normal subgroup of
a finite group $G$ and $x \in G$ is an element such that $x$ is conjugate in $G$ to $x n$ for
every $n \in N$ (equivalently, all elements of the coset $x N$ are conjugate in $G$), then $N$ is
solvable.

Reference: R. M. Guralnick and G. Navarro, *Squaring a conjugacy class and cosets of normal
subgroups*, Proc. Amer. Math. Soc. **144**(5) (2016), 1939–1945 (solvability criterion for cosets
of normal subgroups). -/
megatheorem isSolvable_of_forall_mem_isConj_mul
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : ∀ n ∈ N, IsConj x (x * n)) : Group.IsSolvable N

/-- Left-coset inclusion form of `Subgroup.isSolvable_of_forall_mem_isConj_mul`: if
`x • (N : Set G) ⊆ (ConjClasses.mk x).carrier` for a normal subgroup `N ◁ G` of a finite group `G`,
then `N` is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_smul_subset_carrier
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : x • (N : Set G) ⊆ (ConjClasses.mk x).carrier) : Group.IsSolvable N :=
  isSolvable_of_forall_mem_isConj_mul N x
    ((smul_subset_carrier_iff_forall_mem_isConj_mul N x).mp h)

/-- Right class-absorption form of `Subgroup.isSolvable_of_forall_mem_isConj_mul`: if
`(ConjClasses.mk x).carrier * N = (ConjClasses.mk x).carrier` for a normal subgroup `N ◁ G` of a
finite group `G`, then `N` is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_carrier_mul_eq
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : (ConjClasses.mk x).carrier * (N : Set G) = (ConjClasses.mk x).carrier) :
    Group.IsSolvable N :=
  isSolvable_of_forall_mem_isConj_mul N x
    ((carrier_mul_eq_iff_forall_mem_isConj_mul N x).mp h)

/-- Right-coset form of `Subgroup.isSolvable_of_forall_mem_isConj_mul`: if `∀ n ∈ N, IsConj x
(n * x)` for a normal subgroup `N ◁ G` of a finite group `G`, then `N` is solvable. -/
@[megatheorem_corollary]
theorem isSolvable_of_forall_mem_isConj_mul_left
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G)
    (h : ∀ n ∈ N, IsConj x (n * x)) : Group.IsSolvable N :=
  isSolvable_of_forall_mem_isConj_mul N x
    ((forall_mem_isConj_mul_left_iff_forall_mem_isConj_mul N x).mp h)

end SolvableMegatheorem

/-! ### 3. Guralnick–Navarro Normal $p$-Complement Theorem (Under Standard Lean Axioms) -/

section PNilpotent

/-- **Guralnick–Navarro Normal $p$-Complement Theorem for Conjugate Cosets**: if
$N \trianglelefteq G$ is a normal subgroup of a finite group $G$, $p$ is a prime, and $x \in G$ is
a $p$-element (`Group.IsPrimePowerElement p x`) such that $x$ is conjugate in $G$ to $x n$ for
every $n \in N$, then $N$ has a normal $p$-complement (`Group.IsPNilpotent p N`). Proved under
standard Lean axioms without appealing to the Classification of Finite Simple Groups. -/
theorem isPNilpotent_of_forall_mem_isConj_mul
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x) (h : ∀ n ∈ N, IsConj x (x * n)) :
    Group.IsPNilpotent p N := by
  refine N.isPNilpotent_of_forall_irreducible_not_le_ker_dvd_characterDegree hx.1 fun i hN_ker ↦ ?_
  let ρ := TauCeti.irreducibleRepresentation ℂ i
  have hzero : TauCeti.irreducibleCharacter ℂ i x = 0 := by
    rw [← TauCeti.character_irreducibleRepresentation]
    exact ρ.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker N hN_ker h
  exact Group.dvd_characterDegree_of_isPrimePowerElement_of_irreducibleCharacter_eq_zero hx hzero

/-- Left-coset inclusion form of `Subgroup.isPNilpotent_of_forall_mem_isConj_mul` (under standard
Lean axioms). -/
theorem isPNilpotent_of_smul_subset_carrier
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x)
    (h : x • (N : Set G) ⊆ (ConjClasses.mk x).carrier) :
    Group.IsPNilpotent p N :=
  isPNilpotent_of_forall_mem_isConj_mul N hx
    ((smul_subset_carrier_iff_forall_mem_isConj_mul N x).mp h)

/-- Right class-absorption form of `Subgroup.isPNilpotent_of_forall_mem_isConj_mul` (under
standard Lean axioms). -/
theorem isPNilpotent_of_carrier_mul_eq
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x)
    (h : (ConjClasses.mk x).carrier * (N : Set G) = (ConjClasses.mk x).carrier) :
    Group.IsPNilpotent p N :=
  isPNilpotent_of_forall_mem_isConj_mul N hx
    ((carrier_mul_eq_iff_forall_mem_isConj_mul N x).mp h)

/-- Right-coset form of `Subgroup.isPNilpotent_of_forall_mem_isConj_mul` (under standard Lean
axioms). -/
theorem isPNilpotent_of_forall_mem_isConj_mul_left
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal] {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x) (h : ∀ n ∈ N, IsConj x (n * x)) :
    Group.IsPNilpotent p N :=
  isPNilpotent_of_forall_mem_isConj_mul N hx
    ((forall_mem_isConj_mul_left_iff_forall_mem_isConj_mul N x).mp h)

end PNilpotent

/-! ### 4. Solvable Base Cases Under Standard Lean Axioms -/

section BaseCases

/-- Solvable base case under standard Lean axioms when `x ∈ N`: if `x ∈ N` and every `x * n`
(`n ∈ N`) is conjugate in `G` to `x`, then `N` is solvable. -/
theorem isSolvable_of_mem_of_forall_mem_isConj_mul
    {G : Type u} [Group G] {N : Subgroup G} {x : G}
    (hx : x ∈ N) (h : ∀ n ∈ N, IsConj x (x * n)) : Group.IsSolvable N := by
  rw [(eq_one_and_eq_bot_of_mem_of_forall_mem_isConj_mul hx h).2]
  infer_instance

/-- Solvable base case under standard Lean axioms via Burnside's $p^a q^b$ theorem: if `G` is
finite, `N ◁ G`, `x` is a $p$-element satisfying `∀ n ∈ N, IsConj x (x * n)`, and the normal
$p$-complement `piCore ({p}ᶜ) N` has order dividing `q ^ b * r ^ c` for primes `q, r` (in
particular, whenever `|N|` is divisible by at most three distinct primes), then `N` is solvable
without invoking `Subgroup.isSolvable_of_forall_mem_isConj_mul`. -/
theorem isSolvable_of_isPrimePowerElement_of_natCard_piCore_dvd
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p q r b c : ℕ} {x : G} (hx : Group.IsPrimePowerElement p x)
    (hq : q.Prime) (hr : r.Prime)
    (h : ∀ n ∈ N, IsConj x (x * n))
    (hdvd : Nat.card (piCore ({p}ᶜ : Set ℕ) N) ∣ q ^ b * r ^ c) :
    Group.IsSolvable N := by
  have hpnilp : Group.IsPNilpotent p N := isPNilpotent_of_forall_mem_isConj_mul N hx h
  have hquot_p : IsPGroup p (N ⧸ piCore ({p}ᶜ : Set ℕ) N) :=
    Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hpnilp
  have : Fact p.Prime := ⟨hx.1⟩
  have hquot_nilp : Group.IsNilpotent (N ⧸ piCore ({p}ᶜ : Set ℕ) N) := hquot_p.isNilpotent
  have hcore_solv : Group.IsSolvable (piCore ({p}ᶜ : Set ℕ) N) :=
    TauCeti.isSolvable_of_card_dvd_prime_pow_mul_prime_pow hq hr hdvd
  exact (Group.isSolvable_iff_subgroup_quotient (piCore ({p}ᶜ : Set ℕ) N)).mpr
    ⟨hcore_solv, inferInstance⟩

end BaseCases

end Subgroup

/-! ### 5. Concrete Positive Witnesses and Hypothesis-Sharpness Counterexamples -/

section Witnesses

private lemma isMulCommutative_of_exponent_two {H : Type*} [Group H]
    (hexp : Monoid.exponent H = 2) : IsMulCommutative H :=
  ⟨⟨fun a b ↦ by
    have ha : a ^ 2 = 1 := hexp ▸ Monoid.pow_exponent_eq_one a
    have hb : b ^ 2 = 1 := hexp ▸ Monoid.pow_exponent_eq_one b
    have hab : (a * b) ^ 2 = 1 := hexp ▸ Monoid.pow_exponent_eq_one (a * b)
    have ha' : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [sq] using ha)
    have hb' : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hb)
    have hab' : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right (by simpa [sq] using hab)
    calc a * b = (a * b)⁻¹ := hab'.symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [ha', hb']⟩⟩

private lemma not_isSolvable_alternatingGroup_fin_five :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hsolv
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  rcases hsimple.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5))) with hbot | htop
  · have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
      ⟨⟨fun a b ↦ by
        have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator (alternatingGroup (Fin 5)) :=
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
        rw [hbot, Subgroup.mem_bot] at hmem
        exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hmem)⟩⟩
    let x : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    let y : alternatingGroup (Fin 5) :=
      ⟨Equiv.swap 1 2 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hxy : x * y = y * x := mul_comm' x y
    have hne : x * y ≠ y * x := by decide
    exact hne hxy
  · have hnot_solv : ∀ k : ℕ, Subgroup.derivedSeries (alternatingGroup (Fin 5)) k = ⊤ := by
      intro k
      induction k with
      | zero => exact Subgroup.derivedSeries_zero _
      | succ k ih => rw [Subgroup.derivedSeries_succ, ih]; exact htop
    obtain ⟨n, hn⟩ := hsolv
    have hcard : Nat.card (⊤ : Subgroup (alternatingGroup (Fin 5))) = 1 := by
      rw [← hnot_solv n, hn, Subgroup.card_bot]
    rw [Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
    have h60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
    omega

/-- Positive witness in `Equiv.Perm (Fin 3)` at `p = 2` (under standard Lean axioms):
`N = alternatingGroup (Fin 3)` is a nontrivial normal subgroup, `x = Equiv.swap 0 1` is a
$2$-element satisfying `∀ n ∈ N, IsConj x (x * n)`, and `N` is both solvable and $2$-nilpotent. -/
theorem Equiv.Perm.coset_alternating_fin_three_witness :
    (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ ∧
      Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 3) 1) ∧
      (∀ n ∈ alternatingGroup (Fin 3),
        IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1 * n)) ∧
      Group.IsSolvable (alternatingGroup (Fin 3)) ∧
      Group.IsPNilpotent 2 (alternatingGroup (Fin 3)) := by
  have hne : (alternatingGroup (Fin 3) : Subgroup (Equiv.Perm (Fin 3))) ≠ ⊥ := by
    intro hbot
    have hmem : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 3) :=
      Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    rw [hbot, Subgroup.mem_bot] at hmem
    revert hmem; decide
  have hx : Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 3) 1) :=
    ⟨Nat.prime_two, 1, by rw [pow_one]; exact orderOf_eq_prime (by decide) (by decide)⟩
  have hconj : ∀ n ∈ alternatingGroup (Fin 3),
      IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 1 * n) := by
    have hdec : ∀ n : Equiv.Perm (Fin 3), Equiv.Perm.sign n = 1 →
        ∃ c : Equiv.Perm (Fin 3),
          c * Equiv.swap 0 1 * c⁻¹ = Equiv.swap 0 1 * n := by decide
    intro n hn
    exact isConj_iff.mpr (hdec n (Equiv.Perm.mem_alternatingGroup.mp hn))
  have hpnilp : Group.IsPNilpotent 2 (alternatingGroup (Fin 3)) :=
    Subgroup.isPNilpotent_of_forall_mem_isConj_mul (alternatingGroup (Fin 3)) hx hconj
  have hsolv : Group.IsSolvable (alternatingGroup (Fin 3)) :=
    Subgroup.isSolvable_of_isPrimePowerElement_of_natCard_piCore_dvd
      (alternatingGroup (Fin 3)) (b := 1) (c := 0) hx Nat.prime_three Nat.prime_two hconj
      (by
        have hcard : Nat.card (Subgroup.piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 3))) ∣
            Nat.card (alternatingGroup (Fin 3)) := Subgroup.card_subgroup_dvd_card _
        have ha3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
          rw [Nat.card_eq_fintype_card]; decide
        rw [ha3] at hcard
        simpa using hcard)
  exact ⟨hne, hx, hconj, hsolv, hpnilp⟩

private def altFourThreeCycle : alternatingGroup (Fin 4) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩

/-- Positive non-cyclic normal witness in `alternatingGroup (Fin 4)` at `p = 3` (under standard
Lean axioms): the Klein four subgroup `N = alternatingGroup.kleinFour (Fin 4)` is normal,
nontrivial, and non-cyclic, the $3$-cycle `altFourThreeCycle` is a $3$-element satisfying
`∀ n ∈ N, IsConj x (x * n)`, and `N` is both solvable and $3$-nilpotent. -/
theorem alternatingGroup.coset_kleinFour_fin_four_witness :
    ∃ x : alternatingGroup (Fin 4),
      (alternatingGroup.kleinFour (Fin 4)).Normal ∧
      alternatingGroup.kleinFour (Fin 4) ≠ ⊥ ∧
      ¬ IsCyclic (alternatingGroup.kleinFour (Fin 4)) ∧
      Group.IsPrimePowerElement 3 x ∧
      (∀ n ∈ alternatingGroup.kleinFour (Fin 4), IsConj x (x * n)) ∧
      Group.IsSolvable (alternatingGroup.kleinFour (Fin 4)) ∧
      Group.IsPNilpotent 3 (alternatingGroup.kleinFour (Fin 4)) := by
  let N := alternatingGroup.kleinFour (Fin 4)
  have hchar : N.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
  have hnorm : N.Normal := Subgroup.normal_of_characteristic N
  have hk4 : IsKleinFour N := alternatingGroup.kleinFour_isKleinFour (by simp)
  have hcardN : Nat.card N = 4 := hk4.card_four
  have hne : N ≠ ⊥ := by
    intro hbot; rw [hbot, Subgroup.card_bot] at hcardN; norm_num at hcardN
  have hnot_cyc : ¬ IsCyclic N := by
    intro hcyc
    obtain ⟨g, hg⟩ := hcyc
    have hg2 : g ^ 2 = 1 := hk4.exponent_two ▸ Monoid.pow_exponent_eq_one g
    have hord : orderOf g ≤ 2 := orderOf_le_of_pow_eq_one (by decide) hg2
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
    have hcard_le : Nat.card N ≤ 2 := by
      rw [← Subgroup.card_top (G := N), ← htop, Nat.card_zpowers]
      exact hord
    omega
  have hx_ord : orderOf altFourThreeCycle = 3 := orderOf_eq_prime (by decide) (by decide)
  have hx : Group.IsPrimePowerElement 3 altFourThreeCycle :=
    ⟨Nat.prime_three, 1, by rw [pow_one, hx_ord]⟩
  have hconj : ∀ n ∈ N, IsConj altFourThreeCycle (altFourThreeCycle * n) := by
    have hdec : ∀ n : alternatingGroup (Fin 4), n ^ 2 = 1 →
        ∃ c : alternatingGroup (Fin 4),
          c * altFourThreeCycle * c⁻¹ = altFourThreeCycle * n := by decide
    intro n hn
    have hn2 : n ^ 2 = 1 := by
      have hn' : (⟨n, hn⟩ : N) ^ 2 = 1 :=
        hk4.exponent_two ▸ Monoid.pow_exponent_eq_one (⟨n, hn⟩ : N)
      exact congrArg Subtype.val hn'
    exact isConj_iff.mpr (hdec n hn2)
  have hpnilp : Group.IsPNilpotent 3 N :=
    Subgroup.isPNilpotent_of_forall_mem_isConj_mul N hx hconj
  have hsolv : Group.IsSolvable N := by
    have : IsMulCommutative N := isMulCommutative_of_exponent_two hk4.exponent_two
    infer_instance
  exact ⟨altFourThreeCycle, hnorm, hne, hnot_cyc, hx, hconj, hsolv, hpnilp⟩

/-- Positive non-coprime witness in `DihedralGroup 4` at `p = 2` (under standard Lean axioms):
`N = Subgroup.center (DihedralGroup 4)` has even cardinality `2`, the reflection
`DihedralGroup.sr 0` is a $2$-element satisfying `∀ n ∈ N, IsConj (sr 0) (sr 0 * n)`, and `N` is
both solvable and $2$-nilpotent, showing that `p` may divide `|N|`. -/
theorem DihedralGroup.coset_center_four_witness :
    2 ∣ Nat.card (Subgroup.center (DihedralGroup 4)) ∧
      Group.IsPrimePowerElement 2 (DihedralGroup.sr (0 : ZMod 4)) ∧
      (∀ n ∈ Subgroup.center (DihedralGroup 4),
        IsConj (DihedralGroup.sr (0 : ZMod 4)) (DihedralGroup.sr 0 * n)) ∧
      Group.IsSolvable (Subgroup.center (DihedralGroup 4)) ∧
      Group.IsPNilpotent 2 (Subgroup.center (DihedralGroup 4)) := by
  have hmem_r2 : DihedralGroup.r (2 : ZMod 4) ∈ Subgroup.center (DihedralGroup 4) := by
    rw [Subgroup.mem_center_iff]
    intro g; rcases g with k | k <;> fin_cases k <;> decide
  have hcent_sub : ∀ z ∈ Subgroup.center (DihedralGroup 4),
      z = 1 ∨ z = DihedralGroup.r 2 := by
    intro z hz
    rw [Subgroup.mem_center_iff] at hz
    have h1 := hz (DihedralGroup.r 1)
    have h2 := hz (DihedralGroup.sr 0)
    rcases z with k | k <;> fin_cases k
    · exact Or.inl rfl
    · exfalso; revert h2; decide
    · exact Or.inr rfl
    · exfalso; revert h2; decide
    all_goals (exfalso; revert h1; decide)
  have hcard : Nat.card (Subgroup.center (DihedralGroup 4)) = 2 := by
    rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
    have hset : (Subgroup.center (DihedralGroup 4) : Set (DihedralGroup 4)) =
        {1, DihedralGroup.r 2} := by
      ext z; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨hcent_sub z, by rintro (rfl | rfl); exacts [Subgroup.one_mem _, hmem_r2]⟩
    rw [hset]
    exact Set.ncard_pair (by decide)
  have hx : Group.IsPrimePowerElement 2 (DihedralGroup.sr (0 : ZMod 4)) :=
    ⟨Nat.prime_two, 1, by rw [pow_one]; exact orderOf_eq_prime (by decide) (by decide)⟩
  have hconj : ∀ n ∈ Subgroup.center (DihedralGroup 4),
      IsConj (DihedralGroup.sr (0 : ZMod 4)) (DihedralGroup.sr 0 * n) := by
    intro n hn
    rcases hcent_sub n hn with rfl | rfl
    · rw [mul_one]
    · exact isConj_iff.mpr ⟨DihedralGroup.r 1, by decide⟩
  exact ⟨⟨1, by rw [hcard, mul_one]⟩, hx, hconj, inferInstance,
    Subgroup.isPNilpotent_of_forall_mem_isConj_mul _ hx hconj⟩

/-- Sharpness of the coset-conjugacy hypothesis in `Subgroup.isSolvable_of_forall_mem_isConj_mul`:
for the finite non-solvable group `alternatingGroup (Fin 5)` and normal subgroup `N = ⊤`, no
element `x` satisfies `∀ n ∈ ⊤, IsConj x (x * n)`. -/
theorem alternatingGroup.not_forall_mem_isConj_mul_top_fin_five :
    ¬ Group.IsSolvable (⊤ : Subgroup (alternatingGroup (Fin 5))) ∧
      ∀ x : alternatingGroup (Fin 5),
        ¬ ∀ n ∈ (⊤ : Subgroup (alternatingGroup (Fin 5))), IsConj x (x * n) := by
  refine ⟨fun hsolv ↦ not_isSolvable_alternatingGroup_fin_five
      (Subgroup.topEquiv.isSolvable_congr.mp hsolv), fun x h ↦ ?_⟩
  have hbot := (Subgroup.eq_one_and_eq_bot_of_mem_of_forall_mem_isConj_mul
    (Subgroup.mem_top x) h).2
  have hcard : Nat.card (⊤ : Subgroup (alternatingGroup (Fin 5))) = 1 := by
    rw [hbot, Subgroup.card_bot]
  rw [Subgroup.card_top, Nat.card_eq_fintype_card] at hcard
  have h60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
  omega

/-- Sharpness of requiring a coset `x N` rather than a conjugacy class of generators: in
`alternatingGroup (Fin 5)`, there exists a $3$-element `g` whose conjugacy class consists of
mutually conjugate $3$-elements and generates `⊤`, which is neither solvable nor $3$-nilpotent. -/
theorem alternatingGroup.three_cycle_conjClass_closure_fin_five_sharpness :
    ∃ g : alternatingGroup (Fin 5),
      Group.IsPrimePowerElement 3 g ∧
      (∀ y ∈ (ConjClasses.mk g).carrier, ∀ z ∈ (ConjClasses.mk g).carrier, IsConj y z) ∧
      Subgroup.closure (ConjClasses.mk g).carrier = ⊤ ∧
      ¬ Group.IsSolvable (Subgroup.closure (ConjClasses.mk g).carrier) ∧
      ¬ Group.IsPNilpotent 3 (Subgroup.closure (ConjClasses.mk g).carrier) := by
  let g : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hg_ne : g ≠ 1 := by decide
  have hg_ord : orderOf g = 3 := orderOf_eq_prime (by decide) hg_ne
  have hg_p : Group.IsPrimePowerElement 3 g := ⟨Nat.prime_three, 1, by rw [pow_one, hg_ord]⟩
  have hpair : ∀ y ∈ (ConjClasses.mk g).carrier, ∀ z ∈ (ConjClasses.mk g).carrier, IsConj y z := by
    intro y hy z hz
    exact ConjClasses.mk_eq_mk_iff_isConj.mp
      ((ConjClasses.mem_carrier_iff_mk_eq.mp hy).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hz).symm)
  let N := Subgroup.closure (ConjClasses.mk g).carrier
  have hN_norm : N.Normal := by
    refine ⟨fun n hn x ↦ ?_⟩
    induction hn using Subgroup.closure_induction with
    | mem y hy =>
      apply Subgroup.subset_closure
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hy ⊢
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨x, rfl⟩)).symm.trans hy
    | one => simp
    | mul u v _ _ ihu ihy => simpa [mul_assoc] using Subgroup.mul_mem _ ihu ihy
    | inv u _ ihu => convert Subgroup.inv_mem _ ihu using 1; group
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  have hN_top : N = ⊤ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal N with hbot | htop
    · exfalso
      have hgN : g ∈ N := Subgroup.subset_closure ConjClasses.mem_carrier_mk
      rw [hbot, Subgroup.mem_bot] at hgN
      exact hg_ne hgN
    · exact htop
  have hnot_solv : ¬ Group.IsSolvable N := fun hsolv ↦
    not_isSolvable_alternatingGroup_fin_five
      (Subgroup.topEquiv.isSolvable_congr.mp (hN_top ▸ hsolv))
  have hnot_pnilp : ¬ Group.IsPNilpotent 3 N := by
    intro hpnilp
    have hA5_pnilp : Group.IsPNilpotent 3 (alternatingGroup (Fin 5)) :=
      Subgroup.topEquiv.isPNilpotent_congr.mp (hN_top ▸ hpnilp)
    let K := Subgroup.piCore ({3}ᶜ : Set ℕ) (alternatingGroup (Fin 5))
    rcases hsimple.eq_bot_or_eq_top_of_normal K with hKbot | hKtop
    · have hp3 : IsPGroup 3 (alternatingGroup (Fin 5) ⧸ K) :=
        Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hA5_pnilp
      have hpA5 : IsPGroup 3 (alternatingGroup (Fin 5)) :=
        (hp3.of_equiv (QuotientGroup.quotientMulEquivOfEq hKbot)).of_equiv
          (QuotientGroup.quotientBot (G := alternatingGroup (Fin 5)))
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpA5
      rw [Nat.card_eq_fintype_card] at hk
      have h60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
      rw [h60] at hk
      have hdvd : 2 ∣ 3 ^ k := hk ▸ (by decide : 2 ∣ 60)
      exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd) (by decide)
    · have hpi : IsPiGroup ({3}ᶜ : Set ℕ) K := Subgroup.isPiGroup_piCore _ _
      have hgK : g ∈ K := hKtop ▸ Subgroup.mem_top g
      have h3not : 3 ∈ ({3}ᶜ : Set ℕ) :=
        (hpi ⟨g, hgK⟩).2 3 Nat.prime_three (by rw [Subgroup.orderOf_mk, hg_ord])
      exact h3not rfl
  exact ⟨g, hg_p, hpair, hN_top, hnot_solv, hnot_pnilp⟩

/-- Sharpness of the coset-conjugacy hypothesis in `Subgroup.isPNilpotent_of_forall_mem_isConj_mul`
on a solvable normal subgroup: in `Equiv.Perm (Fin 4)`, `N = alternatingGroup (Fin 4)` is normal
and solvable and `x = Equiv.swap 0 1` is a $2$-element, yet `N` is not $2$-nilpotent and
`¬ ∀ n ∈ N, IsConj x (x * n)`. -/
theorem Equiv.Perm.not_forall_mem_isConj_mul_alternating_fin_four_swap :
    (alternatingGroup (Fin 4)).Normal ∧
      Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 4) 1) ∧
      ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) ∧
      ¬ ∀ n ∈ alternatingGroup (Fin 4),
        IsConj (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1 * n) := by
  have hx : Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 4) 1) :=
    ⟨Nat.prime_two, 1, by rw [pow_one]; exact orderOf_eq_prime (by decide) (by decide)⟩
  have hsolv : Group.IsSolvable (alternatingGroup (Fin 4)) := by
    let V := alternatingGroup.kleinFour (Fin 4)
    have hVchar : V.Characteristic := alternatingGroup.characteristic_kleinFour (by simp)
    have hVnorm : V.Normal := Subgroup.normal_of_characteristic V
    have hk4 : IsKleinFour V := alternatingGroup.kleinFour_isKleinFour (by simp)
    have : IsMulCommutative V := isMulCommutative_of_exponent_two hk4.exponent_two
    have hcardQ : Nat.card (alternatingGroup (Fin 4) ⧸ V) = 3 := by
      have hmul := V.index_mul_card
      rw [V.index_eq_card, hk4.card_four, Nat.card_eq_fintype_card (α := alternatingGroup (Fin 4))]
        at hmul
      have h12 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by decide
      omega
    have : Fact (Nat.card (alternatingGroup (Fin 4) ⧸ V)).Prime :=
      ⟨hcardQ ▸ Nat.prime_three⟩
    have : IsCyclic (alternatingGroup (Fin 4) ⧸ V) := isCyclic_of_prime_card hcardQ
    exact (Group.isSolvable_iff_subgroup_quotient V).mpr ⟨inferInstance, inferInstance⟩
  have hnot_conj : ¬ ∀ n ∈ alternatingGroup (Fin 4),
      IsConj (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (0 : Fin 4) 1 * n) := by
    intro h
    let n : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    have hn : n ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    obtain ⟨c, hc⟩ := isConj_iff.mp (h n hn)
    have hsq : (Equiv.swap (0 : Fin 4) 1 * n) ^ 2 = 1 := by
      rw [← hc]
      have hswap2 : (Equiv.swap (0 : Fin 4) 1) ^ 2 = 1 := by decide
      calc (c * Equiv.swap 0 1 * c⁻¹) ^ 2
          = c * (Equiv.swap 0 1) ^ 2 * c⁻¹ := by simp only [sq]; group
        _ = 1 := by rw [hswap2]; group
    have hneq : (Equiv.swap (0 : Fin 4) 1 * n) ^ 2 ≠ 1 := by decide
    exact hneq hsq
  have hnot_pnilp : ¬ Group.IsPNilpotent 2 (alternatingGroup (Fin 4)) := by
    intro hpnilp
    classical
    let K := Subgroup.piCore ({2}ᶜ : Set ℕ) (alternatingGroup (Fin 4))
    let _ : Fintype K := Fintype.ofFinite K
    have hKpi : IsPiGroup ({2}ᶜ : Set ℕ) K := Subgroup.isPiGroup_piCore _ _
    have hQp : IsPGroup 2 (alternatingGroup (Fin 4) ⧸ K) :=
      Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hpnilp
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    have hmul := K.index_mul_card
    rw [K.index_eq_card, hk, Nat.card_eq_fintype_card (α := alternatingGroup (Fin 4))] at hmul
    have h12 : Fintype.card (alternatingGroup (Fin 4)) = 12 := by decide
    rw [h12] at hmul
    have hK_odd : ¬ 2 ∣ Fintype.card K := fun h2 ↦ by
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card 2 h2
      exact ((hKpi y).2 2 Nat.prime_two (by rw [hy])) rfl
    have hcardK : Fintype.card K = 3 := by
      rw [Nat.card_eq_fintype_card] at hmul
      have hpos : 0 < Fintype.card K := Fintype.card_pos
      have hk4 : k < 4 := by
        by_contra! hge
        have h16 : 16 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        nlinarith
      interval_cases k
      · exfalso; exact hK_odd ⟨6, by omega⟩
      · exfalso; exact hK_odd ⟨3, by omega⟩
      · omega
      · omega
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hcardK])
    have hy3 : (z : alternatingGroup (Fin 4)) ^ 3 = 1 := by
      have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
      exact congrArg Subtype.val hz3
    have hy1 : (z : alternatingGroup (Fin 4)) ≠ 1 := by
      intro h1
      have hz1 : z = 1 := Subtype.ext h1
      rw [hz1, orderOf_one] at hz; omega
    let g : alternatingGroup (Fin 4) :=
      ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
    have hfour : ∀ u : alternatingGroup (Fin 4), u ^ 3 = 1 → u ≠ 1 →
        g * u * g⁻¹ ≠ 1 ∧ g * u * g⁻¹ ≠ u ∧ g * u * g⁻¹ ≠ u ^ 2 ∧
          u ^ 2 ≠ 1 ∧ u ^ 2 ≠ u := by decide
    obtain ⟨hc1, hcu, hcu2, hu2_1, hu2_u⟩ := hfour (z : alternatingGroup (Fin 4)) hy3 hy1
    let w : K := ⟨g * (z : alternatingGroup (Fin 4)) * g⁻¹,
      (inferInstance : K.Normal).conj_mem z.val z.property g⟩
    let f : Fin 4 → K := fun
      | 0 => 1
      | 1 => z
      | 2 => z ^ 2
      | 3 => w
    have hfinj : Function.Injective f := by
      intro i j hij
      have hval : (f i : alternatingGroup (Fin 4)) = (f j : alternatingGroup (Fin 4)) :=
        congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals
        exfalso
        simp only [f, w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Subgroup.coe_one,
          Subgroup.coe_pow] at hval
      · exact hy1 hval.symm
      · exact hu2_1 hval.symm
      · exact hc1 hval.symm
      · exact hy1 hval
      · exact hu2_u hval.symm
      · exact hcu hval.symm
      · exact hu2_1 hval
      · exact hu2_u hval
      · exact hcu2 hval.symm
      · exact hc1 hval
      · exact hcu hval
      · exact hcu2 hval
    have hle4 : 4 ≤ Fintype.card K := by
      simpa using Fintype.card_le_of_injective f hfinj
    omega
  exact ⟨inferInstance, hsolv, hx, hnot_pnilp, hnot_conj⟩

end Witnesses

end
