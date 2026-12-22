module

public import PaperLib.GroupTheory.Finite.Hall.Basic
public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Finite.Hall.Solvable
public import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder.Basic

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification
import PaperLib.GroupTheory.LimitGroup.Baumslag
import PaperLib.Meta.Megatheorem
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# The Feit–Thompson Odd Order Theorem, Minimal Simple Groups, and $N$-Groups

Canonical pillar module for the Feit–Thompson Odd Order Theorem, re-exporting (Lean with standard
axioms) definitions,
small odd-order solvability, minimal simple subquotient reduction, and local $N$-group theory from
`PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder.Basic`, and developing:

1. **Universe invariance, four-way equivalence, and odd-order corollaries**: `Shrink.mulEquiv`
   universe invariance, four-way `List.TFAE`, derived-quotient, odd elementary abelian minimal
   normal subgroup, Hall $\pi$-subgroup, and odd-normal extension corollaries.
2. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   active odd-order
   witnesses on $\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$,
   $\mathrm{Multiplicative}(\mathbb{Z}/15\mathbb{Z})$, and
   $A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$, concrete nonabelian solvable
   dihedral witnesses $D_6$ and $D_{10}$, and sharpness counterexamples on $A_5$ (even finite
   order) and $F_2 = \mathrm{FreeGroup}(\mathrm{Fin}\,2)$ (infinite, no involutions, non-solvable).
3. **Feit–Thompson Odd Order Theorem and corollaries**: the theorem
   `Group.isSolvable_of_odd_natCard` (derived as a `@[megatheorem_corollary]` of the
   order-preserving Classification of Finite Simple Groups) and its `@[megatheorem_corollary]`
   consequences for nonabelian simple groups, minimal simple groups, abelianizations, minimal
   normal subgroups, Hall $\pi$-subgroups, and odd-normal extensions.

## Main declarations

- Re-exported from `OddOrder.Basic`: `Group.FeitThompsonOddOrderStatement`,
  `Group.IsMinimalSimple`, `Group.IsNGroup`, `Group.isSolvable_of_odd_natCard_lt_sixty`,
  `Group.exists_isMinimalSimple_subquotient_of_not_isSolvable`,
  `Group.isNGroup_iff_forall_prime_isPGroup`, `Group.instIsMinimalSimpleAlternatingGroupFinFive`.
- `Group.feitThompsonOddOrderStatement_iff_of_universe`, `Group.tfae_feitThompsonOddOrderStatement`,
  `Group.FeitThompsonOddOrderStatement.commutator_lt_top_and_three_le_natCard_quotient`,
  `Group.FeitThompsonOddOrderStatement.isMulCommutative_and_exists_odd_prime_of_isMinimalNormal`,
  `Group.FeitThompsonOddOrderStatement.exists_isHallPiSubgroup`,
  `Group.FeitThompsonOddOrderStatement.exists_conj_smul_eq_of_isHallPiSubgroup`,
  `Group.FeitThompsonOddOrderStatement.exists_isHallPiSubgroup_and_le_of_isPiGroup`,
  `Group.FeitThompsonOddOrderStatement.isSolvable_iff_quotient_of_odd_normal`,
  `Group.FeitThompsonOddOrderStatement.compositionMultiplicity_eq_quotient_of_odd_normal`.
- `Group.odd_natCard_and_isSolvable_multiplicative_zmod_fifteen`,
  `DihedralGroup.not_isMulCommutative_and_isSolvable_three`,
  `DihedralGroup.not_isMulCommutative_and_isSolvable_five`,
  `alternatingGroup.even_natCard_and_not_isSolvable_fin_five`,
  `FreeGroup.not_exists_orderOf_eq_two_and_not_isSolvable_fin_two`.
- `Group.isSolvable_of_odd_natCard`: Feit–Thompson Odd Order Theorem (`@[megatheorem_corollary]`).
- `Group.feitThompsonOddOrderStatement`, `Group.isSolvable_of_not_two_dvd_natCard`,
  `Group.IsNonabelianSimple.even_natCard`, `Group.IsNonabelianSimple.two_dvd_natCard`,
  `Group.IsNonabelianSimple.exists_orderOf_eq_two`, `Group.IsMinimalSimple.even_natCard`,
  `Group.commutator_lt_top_and_three_le_natCard_quotient_of_odd_natCard`,
  `PaperLib.Subgroup.IsMinimalNormal.isMulCommutative_and_exists_odd_prime_of_odd_natCard`,
  `Group.exists_isHallPiSubgroup_of_odd_natCard`,
  `Group.exists_conj_smul_eq_of_isHallPiSubgroup_of_odd_natCard`,
  `Group.exists_conj_smul_le_of_isHallPiSubgroup_of_odd_natCard`,
  `Group.exists_isHallPiSubgroup_and_le_of_isPiGroup_of_odd_natCard`,
  `Group.isSolvable_iff_quotient_of_odd_normal`,
  `Group.compositionMultiplicity_eq_quotient_of_odd_normal`.

## References

* Georges Gonthier et al. (2013), A Machine-Checked Proof of the Odd Order Theorem, ITP 2013 —
  landmark Coq/SSReflect mechanization of the Feit-Thompson Odd Order Theorem omitted from
  related formal work.
* Walter Feit & John G. Thompson (1963), Solvability of groups of odd order, Pacific J. Math.
  13(3) — described in annotations JSONL but with blank title/authors/year fields and missing ##
  References docstring.
* Standard finite group theory monographs (e.g., Gorenstein, Finite Groups; Aschbacher, Finite
  Group Theory) — referenced only anonymously with blank bibliographic fields in annotations
  JSONL.
* Related mechanization: Coq/SSReflect (Mathematical Components): Georges Gonthier et al.
  (2013), 'A Machine-Checked Proof of the Odd Order Theorem', ITP 2013.
* Standard finite group theory monographs (e.g., Gorenstein, Finite Groups; Aschbacher, Finite
  Group Theory) — referenced only anonymously with blank bibliographic fields in annotations
  JSONL.
-/

@[expose] public section

open scoped commutatorElement Pointwise IsMulCommutative

universe u v

/-! ### 4. Equivalent formulations and structural corollaries of the Odd Order Theorem -/

section OddOrderEquivalencesAndCorollaries

/-- Universe transfer for `Group.FeitThompsonOddOrderStatement` via `Shrink.mulEquiv`. -/
theorem Group.FeitThompsonOddOrderStatement.of_universe
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) :
    Group.FeitThompsonOddOrderStatement.{v} := by
  intro G _ _ hodd
  let e : Shrink.{u} G ≃* G := Shrink.mulEquiv
  have : Finite (Shrink.{u} G) := Finite.of_equiv G e.symm.toEquiv
  have hodd' : Odd (Nat.card (Shrink.{u} G)) := by rwa [Nat.card_congr e.toEquiv]
  have : Group.IsSolvable (Shrink.{u} G) := hFT (Shrink.{u} G) hodd'
  exact e.isSolvable_congr.mp inferInstance

/-- The Feit–Thompson odd-order solvability property is invariant across group universes. -/
theorem Group.feitThompsonOddOrderStatement_iff_of_universe :
    Group.FeitThompsonOddOrderStatement.{u} ↔ Group.FeitThompsonOddOrderStatement.{v} :=
  ⟨.of_universe, .of_universe⟩

/-- **Four-way equivalence of the Feit–Thompson Odd Order Property** (`List.TFAE`):
1. Every finite group of odd order is solvable (`Group.FeitThompsonOddOrderStatement`).
2. Every finite nonabelian simple group has even order.
3. Every finite nonabelian simple group contains an involution (an element of order $2$).
4. Every minimal simple group has even order. -/
theorem Group.tfae_feitThompsonOddOrderStatement :
    List.TFAE
      [Group.FeitThompsonOddOrderStatement.{u},
       ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T], Even (Nat.card T),
       ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T], ∃ t : T, orderOf t = 2,
       ∀ (M : Type u) [Group M] [Group.IsMinimalSimple M], Even (Nat.card M)] := by
  tfae_have 1 → 2 := fun hFT T _ _ _ ↦ by
    rcases Nat.even_or_odd (Nat.card T) with heven | hodd
    · exact heven
    · exact (Group.IsNonabelianSimple.not_isSolvable (T := T) (hFT T hodd)).elim
  tfae_have 2 → 3 := fun h2 T _ _ _ ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact exists_prime_orderOf_dvd_card' (G := T) 2 (even_iff_two_dvd.mp (h2 T))
  tfae_have 3 → 2 := fun h3 T _ _ _ ↦ by
    obtain ⟨t, ht⟩ := h3 T
    exact even_iff_two_dvd.mpr (ht ▸ orderOf_dvd_natCard t)
  tfae_have 2 → 4 := fun h2 M _ _ ↦ @h2 M _ inferInstance inferInstance
  tfae_have 4 → 1 := fun h4 G _ _ hodd ↦ by
    by_contra hnsolv
    obtain ⟨K, H, hKH, hmin⟩ := Group.exists_isMinimalSimple_subquotient_of_not_isSolvable hnsolv
    have := hKH.normal
    have heven : Even (Nat.card (↥H ⧸ K.subgroupOf H)) := @h4 (↥H ⧸ K.subgroupOf H) _ hmin
    have hdvd_H : Nat.card (↥H ⧸ K.subgroupOf H) ∣ Nat.card ↥H := by
      rw [← (K.subgroupOf H).index_eq_card]
      exact ⟨Nat.card ↥(K.subgroupOf H), ((K.subgroupOf H).index_mul_card).symm⟩
    have hdvd_G : Nat.card ↥H ∣ Nat.card G := ⟨H.index, H.card_mul_index.symm⟩
    have h2dvd : 2 ∣ Nat.card G :=
      (even_iff_two_dvd.mp heven).trans (hdvd_H.trans hdvd_G)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2dvd)
  tfae_finish

/-- Pairwise equivalence `(i) ↔ (ii)` of `Group.tfae_feitThompsonOddOrderStatement`: odd-order
solvability holds if and only if every finite nonabelian simple group has even order. -/
theorem Group.feitThompsonOddOrderStatement_iff_forall_isNonabelianSimple_even_natCard :
    Group.FeitThompsonOddOrderStatement.{u} ↔
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T], Even (Nat.card T) :=
  Group.tfae_feitThompsonOddOrderStatement.out 1 2

/-- Pairwise equivalence `(i) ↔ (iii)` of `Group.tfae_feitThompsonOddOrderStatement`: odd-order
solvability holds if and only if every finite nonabelian simple group contains an involution. -/
theorem Group.feitThompsonOddOrderStatement_iff_forall_exists_orderOf_eq_two :
    Group.FeitThompsonOddOrderStatement.{u} ↔
      ∀ (T : Type u) [Group T] [Finite T] [Group.IsNonabelianSimple T], ∃ t : T, orderOf t = 2 :=
  Group.tfae_feitThompsonOddOrderStatement.out 1 3

/-- Pairwise equivalence `(i) ↔ (iv)` of `Group.tfae_feitThompsonOddOrderStatement`: odd-order
solvability holds if and only if every minimal simple group has even order. -/
theorem Group.feitThompsonOddOrderStatement_iff_forall_isMinimalSimple_even_natCard :
    Group.FeitThompsonOddOrderStatement.{u} ↔
      ∀ (M : Type u) [Group M] [Group.IsMinimalSimple M], Even (Nat.card M) :=
  Group.tfae_feitThompsonOddOrderStatement.out 1 4

/-- In any solvable group $G$ (not necessarily finite), every nonabelian simple group $T$ has
Jordan–Hölder composition multiplicity $\mu_T(G) = 0$. -/
theorem Group.compositionMultiplicity_eq_zero_of_isSolvable_of_isNonabelianSimple
    (T G : Type*) [Group T] [Group.IsNonabelianSimple T] [Group G] [Group.IsSolvable G] :
    Group.compositionMultiplicity T G = 0 := by
  by_cases hG : Group.HasCompositionSeries G
  · obtain ⟨s, hs⟩ := hG
    rw [← s.factorMultiplicity_eq_compositionMultiplicity T hs,
      CompositionSeries.factorMultiplicity_def]
    have : IsEmpty { i : Fin s.length // Nonempty (s.StepFactor i ≃* T) } :=
      ⟨fun ⟨i, ⟨e⟩⟩ ↦ by
        have hcomm := s.isMulCommutative_stepFactor_of_isSolvable i
        exact Group.IsNonabelianSimple.not_isMulCommutative (G := T) <|
          .of_comm fun a b ↦ e.symm.injective (by simp [mul_comm'])⟩
    exact Nat.card_of_isEmpty
  · exact Group.compositionMultiplicity_eq_zero_of_not_hasCompositionSeries T hG

namespace Group.FeitThompsonOddOrderStatement

/-- Under `Group.FeitThompsonOddOrderStatement`, every nontrivial finite group $G$ of odd order has
proper commutator subgroup $[G, G] < \top$ and odd abelianization order $|G / [G, G]| \ge 3$. -/
theorem commutator_lt_top_and_three_le_natCard_quotient
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) {G : Type u} [Group G] [Finite G]
    [Nontrivial G] (hodd : Odd (Nat.card G)) :
    commutator G < ⊤ ∧ 3 ≤ Nat.card (G ⧸ commutator G) ∧ Odd (Nat.card (G ⧸ commutator G)) := by
  have : Group.IsSolvable G := hFT G hodd
  have hlt : commutator G < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  have hdvd : Nat.card (G ⧸ commutator G) ∣ Nat.card G := by
    rw [← (commutator G).index_eq_card]
    exact ⟨Nat.card ↥(commutator G), ((commutator G).index_mul_card).symm⟩
  have hodd_q : Odd (Nat.card (G ⧸ commutator G)) := Odd.of_dvd_nat hodd hdvd
  have : Nontrivial (G ⧸ commutator G) := QuotientGroup.nontrivial_iff.mpr hlt.ne
  have hgt1 : 1 < Nat.card (G ⧸ commutator G) := Finite.one_lt_card
  obtain ⟨k, hk⟩ := hodd_q
  exact ⟨hlt, by omega, ⟨k, hk⟩⟩

/-- Under `Group.FeitThompsonOddOrderStatement`, every minimal normal subgroup $N$ of a finite group
$G$ of odd order is an elementary abelian $p$-group of order $p^d$ for an odd prime $p$ and
$d \ge 1$. -/
theorem isMulCommutative_and_exists_odd_prime_of_isMinimalNormal
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    IsMulCommutative ↥N ∧ ∃ p d : ℕ,
      p.Prime ∧ Odd p ∧ 1 ≤ d ∧ IsPGroup p ↥N ∧ (∀ x ∈ N, x ^ p = 1) ∧ Nat.card ↥N = p ^ d := by
  have : Group.IsSolvable G := hFT G hodd
  obtain ⟨hcomm, p, hp, hNP, hexp⟩ := hN.exists_prime_isPGroup_exponent_of_isSolvable
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial ↥N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
  obtain ⟨d, hd_pos, hcardN⟩ := hNP.nontrivial_iff_card.mp inferInstance
  have hp_dvd_N : p ∣ Nat.card ↥N := hcardN ▸ dvd_pow_self p hd_pos.ne'
  have hN_dvd_G : Nat.card ↥N ∣ Nat.card G := ⟨N.index, N.card_mul_index.symm⟩
  have hp_odd : Odd p := Odd.of_dvd_nat hodd (hp_dvd_N.trans hN_dvd_G)
  exact ⟨hcomm, p, d, hp, hp_odd, hd_pos, hNP, hexp, hcardN⟩

/-- Under `Group.FeitThompsonOddOrderStatement`, every finite group $G$ of odd order possesses a
Hall $\pi$-subgroup for every set of natural numbers $\pi$. -/
theorem exists_isHallPiSubgroup (hFT : Group.FeitThompsonOddOrderStatement.{u}) {G : Type u}
    [Group G] [Finite G] (hodd : Odd (Nat.card G)) (π : Set ℕ) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π := by
  have : Group.IsSolvable G := hFT G hodd
  exact Group.IsSolvable.exists_isHallPiSubgroup π

/-- Under `Group.FeitThompsonOddOrderStatement`, any two Hall $\pi$-subgroups of a finite group $G$
of odd order are conjugate in $G$. -/
theorem exists_conj_smul_eq_of_isHallPiSubgroup (hFT : Group.FeitThompsonOddOrderStatement.{u})
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {π : Set ℕ}
    {H₁ H₂ : Subgroup G} (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ := by
  have : Group.IsSolvable G := hFT G hodd
  exact h₁.exists_conj_eq h₂

/-- Under `Group.FeitThompsonOddOrderStatement`, every $\pi$-subgroup $K$ of a finite group $G$ of
odd order has a $G$-conjugate contained in any given Hall $\pi$-subgroup $H$. -/
theorem exists_conj_smul_le_of_isHallPiSubgroup_of_isPiGroup
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {π : Set ℕ} {H K : Subgroup G}
    (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π ↥K) :
    ∃ g : G, MulAut.conj g • K ≤ H := by
  have : Group.IsSolvable G := hFT G hodd
  exact hH.exists_conj_le_of_isPiGroup hK

/-- Under `Group.FeitThompsonOddOrderStatement`, every $\pi$-subgroup $K$ of a finite group $G$ of
odd order is contained in a Hall $\pi$-subgroup of $G$. -/
theorem exists_isHallPiSubgroup_and_le_of_isPiGroup
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {π : Set ℕ} {K : Subgroup G} (hK : IsPiGroup π ↥K) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H := by
  have : Group.IsSolvable G := hFT G hodd
  obtain ⟨H₀, hH₀⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) π
  obtain ⟨g, hg⟩ := hH₀.exists_conj_le_of_isPiGroup hK
  refine ⟨MulAut.conj g⁻¹ • H₀, hH₀.conj_smul g⁻¹, fun x hx ↦ ?_⟩
  rw [map_inv, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
  exact hg (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) K hx)

/-- Under `Group.FeitThompsonOddOrderStatement`, for any group $E$ in `Type u` and normal subgroup
$K \trianglelefteq E$ of odd cardinality, $E$ is solvable if and only if $E / K$ is solvable. -/
theorem isSolvable_iff_quotient_of_odd_normal (hFT : Group.FeitThompsonOddOrderStatement.{u})
    {E : Type u} [Group E] {K : Subgroup E} [K.Normal] (hodd : Odd (Nat.card ↥K)) :
    Group.IsSolvable E ↔ Group.IsSolvable (E ⧸ K) := by
  have : Finite ↥K := Nat.finite_of_card_ne_zero hodd.pos.ne'
  have : Group.IsSolvable ↥K := hFT ↥K hodd
  exact (Group.isSolvable_iff_subgroup_quotient K).trans (and_iff_right inferInstance)

/-- Under `Group.FeitThompsonOddOrderStatement`, for any finite group $E$ in `Type u`, normal
subgroup $K \trianglelefteq E$ of odd cardinality, and nonabelian simple group $T$,
$\mu_T(E) = \mu_T(E / K)$. -/
theorem compositionMultiplicity_eq_quotient_of_odd_normal
    (hFT : Group.FeitThompsonOddOrderStatement.{u}) {E : Type u} [Group E] [Finite E]
    {K : Subgroup E} [K.Normal] (hodd : Odd (Nat.card ↥K))
    (T : Type*) [Group T] [Group.IsNonabelianSimple T] :
    Group.compositionMultiplicity T E = Group.compositionMultiplicity T (E ⧸ K) := by
  have : Group.IsSolvable ↥K := hFT ↥K hodd
  rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite T K,
    Group.compositionMultiplicity_eq_zero_of_isSolvable_of_isNonabelianSimple T ↥K, zero_add]

end Group.FeitThompsonOddOrderStatement

/-! ### 5. Unconditional active witnesses on concrete odd-order groups and extensions -/

/-- Unconditional active odd-order witness on $\mathrm{Multiplicative}(\mathbb{Z}/9\mathbb{Z})$:
it is a nontrivial finite group of odd order $9 < 60$, unconditionally solvable via
`Group.isSolvable_of_odd_natCard_lt_sixty`, an $N$-group, not minimal simple, with proper
commutator subgroup, odd abelianization order $\ge 3$, and a Hall $\{3\}$-subgroup. -/
theorem Group.odd_natCard_and_isSolvable_multiplicative_zmod_nine :
    Nontrivial (Multiplicative (ZMod 9)) ∧
      Odd (Nat.card (Multiplicative (ZMod 9))) ∧
      Group.IsSolvable (Multiplicative (ZMod 9)) ∧
      Group.IsNGroup (Multiplicative (ZMod 9)) ∧
      ¬ Group.IsMinimalSimple (Multiplicative (ZMod 9)) ∧
      commutator (Multiplicative (ZMod 9)) < ⊤ ∧
      3 ≤ Nat.card (Multiplicative (ZMod 9) ⧸ commutator (Multiplicative (ZMod 9))) ∧
      (∃ H : Subgroup (Multiplicative (ZMod 9)), H.IsHallPiSubgroup {3}) := by
  have hnt : Nontrivial (Multiplicative (ZMod 9)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hcard : Nat.card (Multiplicative (ZMod 9)) = 9 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 9)
  have hodd : Odd (Nat.card (Multiplicative (ZMod 9))) := by rw [hcard]; exact ⟨4, rfl⟩
  have hsolv := Group.isSolvable_of_odd_natCard_lt_sixty hodd (by omega)
  have hcomm_bot : commutator (Multiplicative (ZMod 9)) = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr fun x _ y _ ↦ mul_comm y x
  have hq_card : Nat.card (Multiplicative (ZMod 9) ⧸ commutator (Multiplicative (ZMod 9))) = 9 := by
    rw [← (commutator (Multiplicative (ZMod 9))).index_eq_card, hcomm_bot, Subgroup.index_bot,
      hcard]
  exact ⟨hnt, hodd, hsolv, Group.IsNGroup.of_isSolvable _,
    fun hm ↦ hm.not_isMulCommutative inferInstance, hcomm_bot ▸ bot_lt_top, by omega,
    Group.IsSolvable.exists_isHallPiSubgroup {3}⟩

/-- Unconditional active odd-normal extension witness on
$E = A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ with normal subgroup
$K = \{1\} \times \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ of odd order $3$: $E$ is
non-solvable and $\mu_{A_5}(E) = \mu_{A_5}(E / K) = 1$. -/
theorem Group.compositionMultiplicity_alternatingGroup_fin_five_prod_zmod_three :
    let K := (MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 3))).ker
    Odd (Nat.card ↥K) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5) × Multiplicative (ZMod 3)) ∧
      Group.compositionMultiplicity (alternatingGroup (Fin 5))
        (alternatingGroup (Fin 5) × Multiplicative (ZMod 3)) =
        Group.compositionMultiplicity (alternatingGroup (Fin 5))
          ((alternatingGroup (Fin 5) × Multiplicative (ZMod 3)) ⧸ K) ∧
      Group.compositionMultiplicity (alternatingGroup (Fin 5))
        (alternatingGroup (Fin 5) × Multiplicative (ZMod 3)) = 1 := by
  let E := alternatingGroup (Fin 5) × Multiplicative (ZMod 3)
  let fst := MonoidHom.fst (alternatingGroup (Fin 5)) (Multiplicative (ZMod 3))
  let K : Subgroup E := fst.ker
  have eK : ↥K ≃* Multiplicative (ZMod 3) :=
    ⟨⟨fun x ↦ x.val.2, fun z ↦ ⟨(1, z), rfl⟩, fun x ↦ Subtype.ext (Prod.ext x.property.symm rfl),
      fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcardK : Nat.card ↥K = 3 :=
    (Nat.card_congr (eK.toEquiv.trans Multiplicative.toAdd)).trans (Nat.card_zmod 3)
  have hoddK : Odd (Nat.card ↥K) := by rw [hcardK]; exact ⟨1, rfl⟩
  have hK_solv := Group.isSolvable_of_odd_natCard_lt_sixty hoddK (by omega)
  have hfst_surj : Function.Surjective fst := fun a ↦ ⟨(a, 1), rfl⟩
  have hnsolvE : ¬ Group.IsSolvable E := fun _ ↦
    alternatingGroup.not_isSolvable_fin_five (Group.isSolvable_of_surjective hfst_surj)
  have hmult_eq : Group.compositionMultiplicity (alternatingGroup (Fin 5)) E =
      Group.compositionMultiplicity (alternatingGroup (Fin 5)) (E ⧸ K) := by
    rw [Group.compositionMultiplicity_eq_add_of_normal_of_finite _ K,
      Group.compositionMultiplicity_eq_zero_of_isSolvable_of_isNonabelianSimple _ ↥K, zero_add]
  have eQ : (E ⧸ K) ≃* alternatingGroup (Fin 5) :=
    QuotientGroup.quotientKerEquivOfSurjective fst hfst_surj
  have hA5_mult : Group.compositionMultiplicity (alternatingGroup (Fin 5))
      (alternatingGroup (Fin 5)) = 1 := by
    have hstep : (⊥ : Subgroup (alternatingGroup (Fin 5))).IsCompositionStep ⊤ :=
      Subgroup.isCompositionStep_bot_top_iff.mpr inferInstance
    let s : CompositionSeries (Subgroup (alternatingGroup (Fin 5))) :=
      ⟨1, ![⊥, ⊤], fun i ↦ by fin_cases i; exact hstep⟩
    have hs : Subgroup.IsCompositionSeries s := ⟨rfl, rfl⟩
    rw [← s.factorMultiplicity_eq_compositionMultiplicity _ hs,
      CompositionSeries.factorMultiplicity_def]
    let i0 : Fin s.length := ⟨0, Nat.zero_lt_one⟩
    have eStep : s.StepFactor i0 ≃* alternatingGroup (Fin 5) :=
      (QuotientGroup.quotientMulEquivOfEq (Subgroup.bot_subgroupOf _)).trans
        (QuotientGroup.quotientBot.trans Subgroup.topEquiv)
    exact Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun ⟨i, _⟩ ⟨j, _⟩ ↦ Subtype.ext (Subsingleton.elim i j)⟩, ⟨⟨i0, ⟨eStep⟩⟩⟩⟩
  refine ⟨hoddK, hnsolvE, hmult_eq, ?_⟩
  rw [hmult_eq, Group.compositionMultiplicity_congr_right _ eQ, hA5_mult]

/-- Base-case (under standard Lean axioms) witness:
$\mathrm{Multiplicative}(\mathbb{Z}/15\mathbb{Z})$ is a nontrivial
abelian group of composite odd order $15$ and is unconditionally solvable. -/
theorem Group.odd_natCard_and_isSolvable_multiplicative_zmod_fifteen :
    Nontrivial (Multiplicative (ZMod 15)) ∧
      Odd (Nat.card (Multiplicative (ZMod 15))) ∧
      Group.IsSolvable (Multiplicative (ZMod 15)) := by
  have hnt : Nontrivial (Multiplicative (ZMod 15)) :=
    ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩
  have hcard : Nat.card (Multiplicative (ZMod 15)) = 15 :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod 15)
  exact ⟨hnt, by rw [hcard]; exact ⟨7, rfl⟩, inferInstance⟩

/-- Under standard Lean axioms, nonabelian solvable witness: the dihedral group $D_6 =
\mathrm{DihedralGroup}(3)$ is
nontrivial, nonabelian, of order $6$, and solvable. -/
theorem DihedralGroup.not_isMulCommutative_and_isSolvable_three :
    Nontrivial (DihedralGroup 3) ∧
      ¬ IsMulCommutative (DihedralGroup 3) ∧
      Nat.card (DihedralGroup 3) = 6 ∧
      Group.IsSolvable (DihedralGroup 3) :=
  ⟨inferInstance, DihedralGroup.not_commutative (by decide) (by decide),
    DihedralGroup.nat_card,
    Group.isSolvable_of_natCard_eq_prime_mul_prime (p := 2) (q := 3)
      Nat.prime_two Nat.prime_three DihedralGroup.nat_card⟩

/-- Under standard Lean axioms, nonabelian solvable witness: the dihedral group $D_{10} =
\mathrm{DihedralGroup}(5)$
is nontrivial, nonabelian, of order $10$, and solvable. -/
theorem DihedralGroup.not_isMulCommutative_and_isSolvable_five :
    Nontrivial (DihedralGroup 5) ∧
      ¬ IsMulCommutative (DihedralGroup 5) ∧
      Nat.card (DihedralGroup 5) = 10 ∧
      Group.IsSolvable (DihedralGroup 5) :=
  ⟨inferInstance, DihedralGroup.not_commutative (by decide) (by decide),
    DihedralGroup.nat_card,
    Group.isSolvable_of_natCard_eq_prime_mul_prime (p := 2) (q := 5)
      Nat.prime_two Nat.prime_five DihedralGroup.nat_card⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `Odd (Nat.card G)`):
the alternating
group $A_5$ is finite of even order $60$ and is not solvable. -/
theorem alternatingGroup.even_natCard_and_not_isSolvable_fin_five :
    Finite (alternatingGroup (Fin 5)) ∧
      Even (Nat.card (alternatingGroup (Fin 5))) ∧
      ¬ Odd (Nat.card (alternatingGroup (Fin 5))) ∧
      ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have heven : Even (Nat.card (alternatingGroup (Fin 5))) := by
    rw [alternatingGroup.natCard_fin_five]
    exact ⟨30, rfl⟩
  exact ⟨inferInstance, heven, Nat.not_odd_iff_even.mpr heven,
    alternatingGroup.not_isSolvable_fin_five⟩

/-- Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `[Finite G]` in the
no-involution
characterization): the free group `FreeGroup (Fin 2)` is infinite, contains no element of order
$2$ (being torsion-free), and is not solvable. -/
theorem FreeGroup.not_exists_orderOf_eq_two_and_not_isSolvable_fin_two :
    Infinite (FreeGroup (Fin 2)) ∧
      (∀ x : FreeGroup (Fin 2), orderOf x ≠ 2) ∧
      ¬ Group.IsSolvable (FreeGroup (Fin 2)) := by
  refine ⟨?_, ?_, FreeGroup.not_isSolvable_fin_two⟩
  · exact Infinite.of_surjective
      (FreeGroup.freeGroupUnitEquivInt ∘ FreeGroup.map (fun _ : Fin 2 ↦ ()))
      (FreeGroup.freeGroupUnitEquivInt.surjective.comp
        (FreeGroup.map_surjective fun () ↦ ⟨0, rfl⟩))
  · intro x hx
    have hsq : x ^ 2 = (1 : FreeGroup (Fin 2)) ^ 2 := by
      rw [one_pow]
      simpa [hx] using pow_orderOf_eq_one x
    have hx1 : x = 1 := pow_left_injective two_ne_zero hsq
    simp [hx1] at hx

end OddOrderEquivalencesAndCorollaries

/-! ### 6. Canonical Feit–Thompson Odd Order megatheorem and unconditional corollaries -/

section FeitThompsonMegatheorem

/-- **Feit–Thompson Odd Order Theorem** (Feit–Thompson, 1963): every finite group of odd order is
solvable. Derived here as a corollary of the order-preserving Classification of Finite Simple
Groups via `TauCeti.even_natCard_of_isNonabelianSimple`. -/
@[megatheorem_corollary]
theorem Group.isSolvable_of_odd_natCard {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : Group.IsSolvable G :=
  (Group.feitThompsonOddOrderStatement_iff_forall_isNonabelianSimple_even_natCard.mpr
    fun T _ _ _ ↦ TauCeti.even_natCard_of_isNonabelianSimple T) G hodd

/-- Unconditional bridge from the Feit–Thompson Odd Order megatheorem to
`Group.FeitThompsonOddOrderStatement`. -/
@[megatheorem_corollary]
theorem Group.feitThompsonOddOrderStatement : Group.FeitThompsonOddOrderStatement.{u} :=
  fun _ _ _ hodd ↦ Group.isSolvable_of_odd_natCard hodd

/-- Every finite group $G$ whose cardinality is not divisible by $2$ is solvable. -/
@[megatheorem_corollary]
theorem Group.isSolvable_of_not_two_dvd_natCard {G : Type u} [Group G] [Finite G]
    (hndvd : ¬ 2 ∣ Nat.card G) : Group.IsSolvable G :=
  Group.feitThompsonOddOrderStatement_iff_not_two_dvd.mp
    Group.feitThompsonOddOrderStatement G hndvd

/-- Every finite nonabelian simple group has even cardinality. -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.even_natCard (T : Type u) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : Even (Nat.card T) :=
  Group.feitThompsonOddOrderStatement_iff_forall_isNonabelianSimple_even_natCard.mp
    Group.feitThompsonOddOrderStatement T

/-- The cardinality of every finite nonabelian simple group is divisible by $2$. -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.two_dvd_natCard (T : Type u) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : 2 ∣ Nat.card T :=
  even_iff_two_dvd.mp (Group.IsNonabelianSimple.even_natCard T)

/-- Every finite nonabelian simple group contains an involution (an element of order $2$). -/
@[megatheorem_corollary]
theorem Group.IsNonabelianSimple.exists_orderOf_eq_two (T : Type u) [Group T] [Finite T]
    [Group.IsNonabelianSimple T] : ∃ t : T, orderOf t = 2 :=
  Group.feitThompsonOddOrderStatement_iff_forall_exists_orderOf_eq_two.mp
    Group.feitThompsonOddOrderStatement T

/-- Every minimal simple group has even cardinality. -/
@[megatheorem_corollary]
theorem Group.IsMinimalSimple.even_natCard (M : Type u) [Group M] [Group.IsMinimalSimple M] :
    Even (Nat.card M) :=
  Group.feitThompsonOddOrderStatement_iff_forall_isMinimalSimple_even_natCard.mp
    Group.feitThompsonOddOrderStatement M

/-- Every nontrivial finite group $G$ of odd order has proper commutator subgroup $[G, G] < \top$
and odd abelianization order $|G / [G, G]| \ge 3$. -/
@[megatheorem_corollary]
theorem Group.commutator_lt_top_and_three_le_natCard_quotient_of_odd_natCard {G : Type u} [Group G]
    [Finite G] [Nontrivial G] (hodd : Odd (Nat.card G)) :
    commutator G < ⊤ ∧ 3 ≤ Nat.card (G ⧸ commutator G) ∧ Odd (Nat.card (G ⧸ commutator G)) :=
  Group.feitThompsonOddOrderStatement.commutator_lt_top_and_three_le_natCard_quotient hodd

/-- Every minimal normal subgroup $N$ of a finite group $G$ of odd order is an elementary abelian
$p$-group of order $p^d$ for an odd prime $p$ and $d \ge 1$. -/
@[megatheorem_corollary]
theorem PaperLib.Subgroup.IsMinimalNormal.isMulCommutative_and_exists_odd_prime_of_odd_natCard
    {G : Type u} [Group G] [Finite G] (hodd : Odd (Nat.card G)) {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    IsMulCommutative ↥N ∧ ∃ p d : ℕ,
      p.Prime ∧ Odd p ∧ 1 ≤ d ∧ IsPGroup p ↥N ∧ (∀ x ∈ N, x ^ p = 1) ∧ Nat.card ↥N = p ^ d :=
  Group.feitThompsonOddOrderStatement.isMulCommutative_and_exists_odd_prime_of_isMinimalNormal
    hodd hN

/-- Every finite group $G$ of odd order possesses a Hall $\pi$-subgroup for every set of natural
numbers $\pi$. -/
@[megatheorem_corollary]
theorem Group.exists_isHallPiSubgroup_of_odd_natCard {G : Type u} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) (π : Set ℕ) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π :=
  Group.feitThompsonOddOrderStatement.exists_isHallPiSubgroup hodd π

/-- Any two Hall $\pi$-subgroups of a finite group $G$ of odd order are conjugate in $G$. -/
@[megatheorem_corollary]
theorem Group.exists_conj_smul_eq_of_isHallPiSubgroup_of_odd_natCard {G : Type u} [Group G]
    [Finite G] (hodd : Odd (Nat.card G)) {π : Set ℕ} {H₁ H₂ : Subgroup G}
    (h₁ : H₁.IsHallPiSubgroup π) (h₂ : H₂.IsHallPiSubgroup π) :
    ∃ g : G, MulAut.conj g • H₁ = H₂ :=
  Group.feitThompsonOddOrderStatement.exists_conj_smul_eq_of_isHallPiSubgroup hodd h₁ h₂

/-- Every $\pi$-subgroup $K$ of a finite group $G$ of odd order has a $G$-conjugate contained in
any given Hall $\pi$-subgroup $H$. -/
@[megatheorem_corollary]
theorem Group.exists_conj_smul_le_of_isHallPiSubgroup_of_odd_natCard {G : Type u} [Group G]
    [Finite G] (hodd : Odd (Nat.card G)) {π : Set ℕ} {H K : Subgroup G}
    (hH : H.IsHallPiSubgroup π) (hK : IsPiGroup π ↥K) :
    ∃ g : G, MulAut.conj g • K ≤ H :=
  Group.feitThompsonOddOrderStatement.exists_conj_smul_le_of_isHallPiSubgroup_of_isPiGroup
    hodd hH hK

/-- Every $\pi$-subgroup $K$ of a finite group $G$ of odd order is contained in a Hall
$\pi$-subgroup of $G$. -/
@[megatheorem_corollary]
theorem Group.exists_isHallPiSubgroup_and_le_of_isPiGroup_of_odd_natCard {G : Type u} [Group G]
    [Finite G] (hodd : Odd (Nat.card G)) {π : Set ℕ} {K : Subgroup G} (hK : IsPiGroup π ↥K) :
    ∃ H : Subgroup G, H.IsHallPiSubgroup π ∧ K ≤ H :=
  Group.feitThompsonOddOrderStatement.exists_isHallPiSubgroup_and_le_of_isPiGroup hodd hK

/-- For any group $E$ and normal subgroup $K \trianglelefteq E$ of odd cardinality, $E$ is solvable
if and only if $E / K$ is solvable. -/
@[megatheorem_corollary]
theorem Group.isSolvable_iff_quotient_of_odd_normal {E : Type u} [Group E] {K : Subgroup E}
    [K.Normal] (hodd : Odd (Nat.card ↥K)) :
    Group.IsSolvable E ↔ Group.IsSolvable (E ⧸ K) :=
  Group.feitThompsonOddOrderStatement.isSolvable_iff_quotient_of_odd_normal hodd

/-- For any finite group $E$, normal subgroup $K \trianglelefteq E$ of odd cardinality, and
nonabelian simple group $T$, $\mu_T(E) = \mu_T(E / K)$. -/
@[megatheorem_corollary]
theorem Group.compositionMultiplicity_eq_quotient_of_odd_normal {E : Type u} [Group E] [Finite E]
    {K : Subgroup E} [K.Normal] (hodd : Odd (Nat.card ↥K)) (T : Type*) [Group T]
    [Group.IsNonabelianSimple T] :
    Group.compositionMultiplicity T E = Group.compositionMultiplicity T (E ⧸ K) :=
  Group.feitThompsonOddOrderStatement.compositionMultiplicity_eq_quotient_of_odd_normal hodd T

end FeitThompsonMegatheorem
