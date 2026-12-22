module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherCriterion
public import TauCeti.Algebra.CrossedProduct.Cohomologous
public import TauCeti.GroupTheory.Perm.FinFour.Matching

import PaperLib.NumberTheory.GlobalBrauerAdmissibility.CyclicRealization
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Sylow-Metacyclic Groups, Normalized Cocycles, and Number-Field Fixed-Field Descent

This module packages the group-theoretic property of having metacyclic Sylow subgroups
(`Group.HasMetacyclicSylowSubgroups`), normalizes Galois `2`-cocycles for crossed-product
admissibility, establishes fixed-field degree and number-field subgroup descent for
Brauer-admissible groups (including the concrete $S_4$ subgroup chain $1 < C_2 < V_4 < A_4 < S_4$),
and records unconditional base cases under standard Lean axioms and hypothesis-sharpness
counterexamples for the
Schacher–Sonn characterization of $\mathbb{Q}$-admissible finite solvable groups.

1. **Groups with metacyclic Sylow subgroups** (`Group`):
   `HasMetacyclicSylowSubgroups G` asserts that every Sylow $p$-subgroup of $G$ is metacyclic for
   every prime $p$. It is closed under injective homomorphisms (subgroups), group isomorphisms, and
   coprime direct products, contains all metacyclic (in particular cyclic and trivial) groups, and
   collapses to `IsMetacyclic G` on $p$-groups. Every metacyclic group has commuting commutators,
   separating $S_4$ (which is Sylow-metacyclic, with dihedral Sylow $2$-subgroups $D_4$ and cyclic
   Sylow $3$-subgroups, yet not metacyclic) from `IsMetacyclic`, while $(\mathbb{Z}/p\mathbb{Z})^3$
   and $(\mathbb{Z}/2\mathbb{Z})^3 \simeq (\mathrm{Fin}\;3 \to \mathbb{Z}/2\mathbb{Z})$ fail
   `HasMetacyclicSylowSubgroups`.
2. **Normalized `2`-cocycles** (`TauCeti`):
   `TwoCocycle.IsNormalized c` asserts `c.toFun 1 1 = 1` (forcing `c(1, σ) = c(σ, 1) = 1`). Every
   `2`-cocycle is cohomologous to a normalized `2`-cocycle
   (`TwoCocycle.exists_cohomologous_isNormalized`), refining the crossed-product characterization
   of `IsBrauerAdmissibleExtension`.
3. **Fixed-field descent, $S_4$ subgroup chains, base cases, and sharpness** (`TauCeti.Algebra`):
   Every $\mathbb{Q}$-admissible group satisfies `Group.HasMetacyclicSylowSubgroups`. For any
   subgroup $H \le G$ of a $K$-admissible group over a number field $K$, Galois fixed-field descent
   produces a number-field extension $L/K$ of degree $[G : H]$ over which $H$ is $L$-admissible,
   with chain degrees computed by products of relative indices and explicit degrees $2, 6, 12$ for
   $A_4$, $V_4$, and $\langle (01)(23) \rangle$ inside $S_4$. Finally, we verify the equivalence
   `IsBrauerAdmissibleGroup ℚ G ↔ Group.HasMetacyclicSylowSubgroups G` unconditionally for trivial
   groups, all finite cyclic groups, $V_4$, $V_4 \times H$ ($|H|$ odd cyclic), and
   $(\mathbb{Z}/2\mathbb{Z})^3$, and prove sharpness counterexamples showing the necessity of
   finiteness (`Multiplicative ℤ`), Sylow metacyclicity (`(ℤ/2ℤ)^3`), and the global base field
   (`ℤ/3ℤ` over `ℝ`).

## Main declarations

- `Group.HasMetacyclicSylowSubgroups`, `Group.hasMetacyclicSylowSubgroups_iff`,
  `Group.HasMetacyclicSylowSubgroups.of_injective`, `Group.HasMetacyclicSylowSubgroups.subgroup`,
  `Group.HasMetacyclicSylowSubgroups.of_mulEquiv`, `MulEquiv.hasMetacyclicSylowSubgroups_iff`,
  `Group.IsMetacyclic.hasMetacyclicSylowSubgroups`,
  `Group.HasMetacyclicSylowSubgroups.prod_of_coprime`,
  `Group.hasMetacyclicSylowSubgroups_iff_of_isPGroup`: Sylow-metacyclic group class and permanence.
- `Group.IsMetacyclic.commutator_mul_comm`, `Group.instHasMetacyclicSylowSubgroupsPermFinFour`,
  `Group.not_isMetacyclic_perm_fin_four`,
  `Group.not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube`,
  `Group.not_isMetacyclic_fin_three_zmod_two`,
  `Group.not_hasMetacyclicSylowSubgroups_fin_three_zmod_two`,
  `Group.exists_nontrivial_hasMetacyclicSylowSubgroups_not_isMetacyclic`,
  `Group.exists_nontrivial_not_hasMetacyclicSylowSubgroups`: commutator commutativity, $S_4$ and
  rank-three elementary abelian witnesses.
- `TauCeti.TwoCocycle.IsNormalized`, `TauCeti.TwoCocycle.isNormalized_iff`,
  `TauCeti.TwoCocycle.toFun_one_left_of_isNormalized`,
  `TauCeti.TwoCocycle.toFun_one_right_of_isNormalized`,
  `TauCeti.TwoCocycle.exists_cohomologous_isNormalized`,
  `TauCeti.Algebra.isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit`:
  normalization of `2`-cocycles and crossed-product admissibility.
- `TauCeti.Algebra.IsBrauerAdmissibleGroup.hasMetacyclicSylowSubgroups_rat`,
  `TauCeti.Algebra.finrank_fixedField_map_eq_index`,
  `TauCeti.Algebra.finrank_fixedField_map_chain_eq_prod_relIndex`,
  `TauCeti.Algebra.exists_numberField_fixedField_of_isBrauerAdmissibleGroup`,
  `TauCeti.Algebra.exists_rat_numberField_fixedField_of_isBrauerAdmissibleGroup`,
  `TauCeti.Algebra.index_ker_symmetricGroupFourMatchingHom`,
  `TauCeti.Algebra.index_zpowers_symmetricGroupFourMatching_zero`,
  `TauCeti.Algebra.finrank_fixedField_alternating_perm_fin_four`,
  `TauCeti.Algebra.finrank_fixedField_klein_perm_fin_four`,
  `TauCeti.Algebra.finrank_fixedField_doubleSwap_perm_fin_four`:
  Sylow metacyclicity bridge, fixed-field degree formulas, number-field descent, and $S_4$ chain
  degrees.
- Inside `TauCeti.Algebra`: `isBrauerAdmissibleGroup_rat_iff_of_subsingleton`,
  `isBrauerAdmissibleGroup_rat_iff_of_isCyclic`, `isBrauerAdmissibleGroup_rat_zmod_two_iff`,
  `isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_iff`,
  `isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_iff_of_odd`,
  `not_isBrauerAdmissibleGroup_rat_fin_three_zmod_two`,
  `isBrauerAdmissibleGroup_rat_iff_multiplicative_zmod_cube`,
  `isBrauerAdmissibleGroup_rat_iff_fin_three_zmod_two`,
  `not_isBrauerAdmissibleGroup_multiplicative_int`,
  `not_exists_numberField_isBrauerAdmissibleGroup_multiplicative_int`,
  `not_isBrauerAdmissibleGroup_rat_multiplicative_int`,
  `isSolvable_and_hasMetacyclicSylowSubgroups_multiplicative_int`,
  `exists_finite_solvable_not_sylowMetacyclic_not_admissible_rat`,
  `exists_finite_solvable_sylowMetacyclic_not_admissible_real`:
  unconditional Schacher–Sonn base cases and hypothesis-sharpness counterexamples.
-/

public section

/-! ### Groups with metacyclic Sylow subgroups and concrete witnesses -/

namespace Group

/-- A group `G` has **metacyclic Sylow subgroups** if for every prime `p`, every Sylow
`p`-subgroup of `G` is metacyclic. -/
class HasMetacyclicSylowSubgroups (G : Type*) [Group G] : Prop where
  /-- Every Sylow `p`-subgroup of `G` is metacyclic. -/
  isMetacyclic_sylow : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsMetacyclic P

/-- Unfolded universal characterization of `Group.HasMetacyclicSylowSubgroups`. -/
@[simp, grind =]
theorem hasMetacyclicSylowSubgroups_iff {G : Type*} [Group G] :
    HasMetacyclicSylowSubgroups G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsMetacyclic P :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- Any group admitting an injective homomorphism into a group with metacyclic Sylow subgroups
itself has metacyclic Sylow subgroups. -/
theorem HasMetacyclicSylowSubgroups.of_injective {H G : Type*} [Group H] [Group G]
    [HasMetacyclicSylowSubgroups G] (f : H →* G) (hf : Function.Injective f) :
    HasMetacyclicSylowSubgroups H := by
  refine ⟨fun p _ P ↦ ?_⟩
  have hPmap : IsPGroup p (P.toSubgroup.map f) := P.isPGroup.map f
  obtain ⟨Q, hle⟩ := hPmap.exists_le_sylow
  have _ : IsMetacyclic Q := HasMetacyclicSylowSubgroups.isMetacyclic_sylow p Q
  let emb : P →* Q := (Subgroup.inclusion hle).comp (P.toSubgroup.equivMapOfInjective f hf)
  have hemb : Function.Injective emb :=
    (Subgroup.inclusion_injective hle).comp (P.toSubgroup.equivMapOfInjective f hf).injective
  exact IsMetacyclic.of_injective emb hemb

/-- Every subgroup of a group with metacyclic Sylow subgroups has metacyclic Sylow subgroups. -/
instance HasMetacyclicSylowSubgroups.subgroup {G : Type*} [Group G]
    [HasMetacyclicSylowSubgroups G] (H : Subgroup G) : HasMetacyclicSylowSubgroups H :=
  HasMetacyclicSylowSubgroups.of_injective H.subtype H.subtype_injective

/-- Having metacyclic Sylow subgroups transfers across multiplicative equivalences. -/
theorem HasMetacyclicSylowSubgroups.of_mulEquiv {G H : Type*} [Group G] [Group H]
    [HasMetacyclicSylowSubgroups G] (e : G ≃* H) : HasMetacyclicSylowSubgroups H :=
  HasMetacyclicSylowSubgroups.of_injective e.symm.toMonoidHom e.symm.injective

/-- Multiplicative equivalences preserve `Group.HasMetacyclicSylowSubgroups`. -/
theorem _root_.MulEquiv.hasMetacyclicSylowSubgroups_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : HasMetacyclicSylowSubgroups G ↔ HasMetacyclicSylowSubgroups H :=
  ⟨fun _ ↦ HasMetacyclicSylowSubgroups.of_mulEquiv e,
    fun _ ↦ HasMetacyclicSylowSubgroups.of_mulEquiv e.symm⟩

/-- Every metacyclic group has metacyclic Sylow subgroups. -/
instance (priority := 100) IsMetacyclic.hasMetacyclicSylowSubgroups {G : Type*} [Group G]
    [IsMetacyclic G] : HasMetacyclicSylowSubgroups G :=
  ⟨fun _ _ P ↦ IsMetacyclic.subgroup P.toSubgroup⟩

/-- Every cyclic group has metacyclic Sylow subgroups. -/
theorem HasMetacyclicSylowSubgroups.of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    HasMetacyclicSylowSubgroups G :=
  inferInstance

/-- Every subsingleton group has metacyclic Sylow subgroups. -/
theorem HasMetacyclicSylowSubgroups.of_subsingleton {G : Type*} [Group G] [Subsingleton G] :
    HasMetacyclicSylowSubgroups G :=
  inferInstance

/-- On a `p`-group `G`, having metacyclic Sylow subgroups is equivalent to being metacyclic. -/
theorem hasMetacyclicSylowSubgroups_iff_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsPGroup p G) : HasMetacyclicSylowSubgroups G ↔ IsMetacyclic G := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have htopP : IsPGroup p (⊤ : Subgroup G) := hG.to_subgroup ⊤
  obtain ⟨P, hle⟩ := htopP.exists_le_sylow
  have hPtop : P.toSubgroup = ⊤ := top_unique hle
  have _ : IsMetacyclic P := h.isMetacyclic_sylow p P
  exact IsMetacyclic.of_mulEquiv ((MulEquiv.subgroupCongr hPtop).trans Subgroup.topEquiv)

private lemma isMetacyclic_sylow_prod_of_not_dvd_left {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [HasMetacyclicSylowSubgroups G₂] {p : ℕ} [Fact p.Prime]
    (hndvd1 : ¬ p ∣ Nat.card G₁) (P : Sylow p (G₁ × G₂)) : IsMetacyclic P := by
  have hp : p.Prime := Fact.out
  let φ : P →* G₂ := (MonoidHom.snd G₁ G₂).comp P.toSubgroup.subtype
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hx2 : x.val.2 = 1 := hx
    obtain ⟨k, hk⟩ := P.isPGroup x
    have hpow1 : x.val.1 ^ p ^ k = 1 := by
      have := congrArg (fun g : P ↦ g.val.1) hk
      simpa using this
    have hdvd_p : orderOf x.val.1 ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow1
    have hdvd_c : orderOf x.val.1 ∣ Nat.card G₁ := orderOf_dvd_natCard x.val.1
    have hcop_pk : Nat.Coprime (p ^ k) (Nat.card G₁) :=
      (hp.coprime_iff_not_dvd.mpr hndvd1).pow_left k
    have hx1 : x.val.1 = 1 := orderOf_eq_one_iff.mp <|
      Nat.eq_one_of_dvd_one (hcop_pk.gcd_eq_one ▸ Nat.dvd_gcd hdvd_p hdvd_c)
    exact Subtype.ext (Prod.ext hx1 hx2)
  have hP : HasMetacyclicSylowSubgroups P := HasMetacyclicSylowSubgroups.of_injective φ hφ_inj
  exact (hasMetacyclicSylowSubgroups_iff_of_isPGroup P.isPGroup).mp hP

/-- **Coprime direct product closure**: if `G₁` and `G₂` have metacyclic Sylow subgroups and
satisfy `Nat.Coprime (Nat.card G₁) (Nat.card G₂)`, then `G₁ × G₂` has metacyclic Sylow
subgroups. -/
theorem HasMetacyclicSylowSubgroups.prod_of_coprime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [HasMetacyclicSylowSubgroups G₁] [HasMetacyclicSylowSubgroups G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    HasMetacyclicSylowSubgroups (G₁ × G₂) := by
  by_cases h1 : Nat.card G₁ = 0
  · rw [h1, Nat.coprime_zero_left] at hcop
    have _ : Subsingleton G₂ := (Nat.card_eq_one_iff_unique.mp hcop).1
    exact HasMetacyclicSylowSubgroups.of_injective (MonoidHom.fst G₁ G₂) fun _ _ hxy ↦
      Prod.ext hxy (Subsingleton.elim _ _)
  · by_cases h2 : Nat.card G₂ = 0
    · rw [h2, Nat.coprime_zero_right] at hcop
      have _ : Subsingleton G₁ := (Nat.card_eq_one_iff_unique.mp hcop).1
      exact HasMetacyclicSylowSubgroups.of_injective (MonoidHom.snd G₁ G₂) fun _ _ hxy ↦
        Prod.ext (Subsingleton.elim _ _) hxy
    · have _ : Finite G₁ := Nat.finite_of_card_ne_zero h1
      have _ : Finite G₂ := Nat.finite_of_card_ne_zero h2
      refine ⟨fun p _ P ↦ ?_⟩
      have hp : p.Prime := Fact.out
      by_cases hdvd2 : p ∣ Nat.card G₂
      · exact isMetacyclic_sylow_prod_of_not_dvd_left
          (fun hdvd1 ↦ hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd1 hdvd2)) P
      · let e : G₁ × G₂ ≃* G₂ × G₁ := MulEquiv.prodComm
        have hPmap : IsPGroup p (P.toSubgroup.map e.toMonoidHom) := P.isPGroup.map e.toMonoidHom
        obtain ⟨Q, hle⟩ := hPmap.exists_le_sylow
        have _ : IsMetacyclic Q := isMetacyclic_sylow_prod_of_not_dvd_left hdvd2 Q
        let emb : P →* Q := (Subgroup.inclusion hle).comp
          (P.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective)
        exact IsMetacyclic.of_injective emb
          ((Subgroup.inclusion_injective hle).comp
            (P.toSubgroup.equivMapOfInjective e.toMonoidHom e.injective).injective)

open scoped commutatorElement in
/-- In any metacyclic group `G`, any two commutators commute because `[G, G]` is cyclic. -/
theorem IsMetacyclic.commutator_mul_comm {G : Type*} [Group G] [IsMetacyclic G]
    (a b c d : G) : ⁅a, b⁆ * ⁅c, d⁆ = ⁅c, d⁆ * ⁅a, b⁆ := by
  have hcyc : IsCyclic (commutator G) := IsMetacyclic.isCyclic_commutator G
  have hcomm := hcyc.isMulCommutative.is_comm.comm
    ⟨⁅a, b⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩
    ⟨⁅c, d⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top c) (Subgroup.mem_top d)⟩
  exact congrArg Subtype.val hcomm

/-- Faithful action of `DihedralGroup 4` on the vertices `Fin 4` of a square, embedding `D₄`
into `Equiv.Perm (Fin 4)` as a Sylow `2`-subgroup of order `8`. -/
private def dihedralFourToPermFinFour : DihedralGroup 4 →* Equiv.Perm (Fin 4) where
  toFun
    | DihedralGroup.r i => Equiv.subRight i
    | DihedralGroup.sr i => Equiv.subLeft i
  map_one' := Equiv.ext fun (x : ZMod 4) ↦ sub_zero x
  map_mul' := by
    rintro (i | i) (j | j)
    · exact Equiv.ext fun (x : ZMod 4) ↦ by change x - (i + j) = (x - j) - i; ring
    · exact Equiv.ext fun (x : ZMod 4) ↦ by change (j - i) - x = (j - x) - i; ring
    · exact Equiv.ext fun (x : ZMod 4) ↦ by change (i + j) - x = i - (x - j); ring
    · exact Equiv.ext fun (x : ZMod 4) ↦ by change x - (j - i) = i - (j - x); ring

private theorem dihedralFourToPermFinFour_injective :
    Function.Injective dihedralFourToPermFinFour := by
  rintro (i | i) (j | j) h
  · have h0 : (0 : ZMod 4) - i = 0 - j := Equiv.congr_fun h 0
    have hij : i = j := by
      have := congrArg Neg.neg (by simpa using h0 : -i = -j)
      simpa using this
    rw [hij]
  · have h0 : (0 : ZMod 4) - i = j - 0 := Equiv.congr_fun h 0
    have h1 : (1 : ZMod 4) - i = j - 1 := Equiv.congr_fun h 1
    have hji : j = -i := by simpa using h0.symm
    rw [hji] at h1
    have h2 : (2 : ZMod 4) = 0 := by
      have := congrArg (· + (i + 1)) h1
      ring_nf at this
      simpa using this
    exact absurd h2 (by decide)
  · have h0 : i - (0 : ZMod 4) = 0 - j := Equiv.congr_fun h 0
    have h1 : i - (1 : ZMod 4) = 1 - j := Equiv.congr_fun h 1
    have hij : i = -j := by simpa using h0
    rw [hij] at h1
    have h2 : (2 : ZMod 4) = 0 := by
      have := congrArg (· + (j + 1)) h1
      ring_nf at this
      simpa using this.symm
    exact absurd h2 (by decide)
  · have h0 : i - (0 : ZMod 4) = j - 0 := Equiv.congr_fun h 0
    simpa using h0

/-- **The symmetric group `S₄` has metacyclic Sylow subgroups**: its Sylow `2`-subgroups are
isomorphic to `DihedralGroup 4` (order `8`), its Sylow `3`-subgroups have prime order `3`, and
all other Sylow subgroups are trivial. -/
instance instHasMetacyclicSylowSubgroupsPermFinFour :
    HasMetacyclicSylowSubgroups (Equiv.Perm (Fin 4)) := by
  refine ⟨fun p _ P ↦ ?_⟩
  have hp : p.Prime := Fact.out
  have hcardS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardP : Nat.card P = p ^ (24 : ℕ).factorization p := by
    rw [Sylow.card_eq_multiplicity P, hcardS4]
  by_cases hp2 : p = 2
  · subst hp2
    let eD4 : DihedralGroup 4 ≃* dihedralFourToPermFinFour.range :=
      MulEquiv.ofBijective dihedralFourToPermFinFour.rangeRestrict
        ⟨dihedralFourToPermFinFour.rangeRestrict_injective_iff.mpr
          dihedralFourToPermFinFour_injective,
         dihedralFourToPermFinFour.rangeRestrict_surjective⟩
    have hcardD4 : Nat.card dihedralFourToPermFinFour.range = 8 := by
      rw [Nat.card_congr eD4.symm.toEquiv, Nat.card_eq_fintype_card]
      decide
    have hP2 : IsPGroup 2 dihedralFourToPermFinFour.range :=
      IsPGroup.of_card (n := 3) (by rw [hcardD4]; norm_num)
    obtain ⟨P₀, hle⟩ := hP2.exists_le_sylow
    have hcardP₀ : Nat.card P₀ = 8 := by
      rw [Sylow.card_eq_multiplicity P₀, hcardS4]
      have hfac2 : (24 : ℕ).factorization 2 = 3 := by
        have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
        rw [h24, Nat.factorization_mul (by norm_num) (by norm_num), FunLike.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.Prime.factorization (by decide : Nat.Prime 3), Finsupp.single_eq_of_ne (by decide),
          add_zero]
      rw [hfac2]
      norm_num
    have hEq : dihedralFourToPermFinFour.range = P₀.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcardD4, hcardP₀])
    have _ : IsMetacyclic dihedralFourToPermFinFour.range :=
      IsMetacyclic.of_mulEquiv eD4
    have _ : IsMetacyclic P₀ := IsMetacyclic.of_mulEquiv (MulEquiv.subgroupCongr hEq)
    exact IsMetacyclic.of_mulEquiv (P₀.equiv P)
  · by_cases hp3 : p = 3
    · subst hp3
      have hfac3 : (24 : ℕ).factorization 3 = 1 := by
        have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
        rw [h24, Nat.factorization_mul (by norm_num) (by norm_num), FunLike.coe_add, Pi.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne (by decide),
          Nat.Prime.factorization (by decide : Nat.Prime 3), Finsupp.single_eq_same, zero_add]
      rw [hfac3, pow_one] at hcardP
      have _ : IsCyclic P := isCyclic_of_prime_card hcardP
      exact IsMetacyclic.of_isCyclic
    · have hndvd : ¬ p ∣ 24 := by
        intro hdvd
        have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
        rw [h24] at hdvd
        rcases hp.dvd_mul.mp hdvd with h2 | h3
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3)
      have hfac0 : (24 : ℕ).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      rw [hfac0, pow_zero] at hcardP
      have _ : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcardP).1
      exact IsMetacyclic.of_subsingleton

/-- The symmetric group `S₄` is not metacyclic, since the commutators `[(01), (12)]` and
`[(01), (13)]` do not commute. -/
theorem not_isMetacyclic_perm_fin_four : ¬ IsMetacyclic (Equiv.Perm (Fin 4)) := by
  intro hmeta
  have hcomm := IsMetacyclic.commutator_mul_comm
    (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (1 : Fin 4) 2)
    (Equiv.swap (0 : Fin 4) 1) (Equiv.swap (1 : Fin 4) 3)
  exact absurd hcomm (by decide)

/-- For every prime `p`, the elementary abelian `p`-group
`Multiplicative (ZMod p × ZMod p × ZMod p)` does not have metacyclic Sylow subgroups. -/
theorem not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube {p : ℕ} (hp : p.Prime) :
    ¬ HasMetacyclicSylowSubgroups (Multiplicative (ZMod p × ZMod p × ZMod p)) := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have hP : IsPGroup p (Multiplicative (ZMod p × ZMod p × ZMod p)) := by
    intro g
    refine ⟨1, ?_⟩
    rw [pow_one]
    change Multiplicative.ofAdd (p • Multiplicative.toAdd g) = Multiplicative.ofAdd 0
    congr 1
    rcases Multiplicative.toAdd g with ⟨a, b, c⟩
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  rw [hasMetacyclicSylowSubgroups_iff_of_isPGroup hP]
  exact not_isMetacyclic_multiplicative_zmod_cube hp

/-- Explicit multiplicative isomorphism `(Fin 3 → Multiplicative (ZMod 2)) ≃*
Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`. -/
private def finThreeZModTwoEquiv :
    (Fin 3 → Multiplicative (ZMod 2)) ≃* Multiplicative (ZMod 2 × ZMod 2 × ZMod 2) where
  toFun f := Multiplicative.ofAdd
    (Multiplicative.toAdd (f 0), Multiplicative.toAdd (f 1), Multiplicative.toAdd (f 2))
  invFun x :=
    ![Multiplicative.ofAdd (Multiplicative.toAdd x).1,
      Multiplicative.ofAdd (Multiplicative.toAdd x).2.1,
      Multiplicative.ofAdd (Multiplicative.toAdd x).2.2]
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- The elementary abelian `2`-group `Fin 3 → Multiplicative (ZMod 2)` is not metacyclic. -/
theorem not_isMetacyclic_fin_three_zmod_two :
    ¬ IsMetacyclic (Fin 3 → Multiplicative (ZMod 2)) := by
  rw [finThreeZModTwoEquiv.isMetacyclic_iff]
  exact not_isMetacyclic_multiplicative_zmod_cube Nat.prime_two

/-- The elementary abelian `2`-group `Fin 3 → Multiplicative (ZMod 2)` does not have metacyclic
Sylow subgroups. -/
theorem not_hasMetacyclicSylowSubgroups_fin_three_zmod_two :
    ¬ HasMetacyclicSylowSubgroups (Fin 3 → Multiplicative (ZMod 2)) := by
  rw [finThreeZModTwoEquiv.hasMetacyclicSylowSubgroups_iff]
  exact not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube Nat.prime_two

/-- Non-vacuity and separation witness: there exists a finite nontrivial group (`S₄`) that has
metacyclic Sylow subgroups yet is not metacyclic. -/
theorem exists_nontrivial_hasMetacyclicSylowSubgroups_not_isMetacyclic :
    ∃ (G : Type) (_ : Group G),
      Finite G ∧ Nontrivial G ∧ HasMetacyclicSylowSubgroups G ∧ ¬ IsMetacyclic G :=
  ⟨Equiv.Perm (Fin 4), inferInstance, inferInstance, inferInstance, inferInstance,
    not_isMetacyclic_perm_fin_four⟩

/-- Non-tautology witness: there exists a finite nontrivial commutative group
(`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`) that does not have metacyclic Sylow subgroups. -/
theorem exists_nontrivial_not_hasMetacyclicSylowSubgroups :
    ∃ (G : Type) (_ : CommGroup G), Finite G ∧ Nontrivial G ∧ ¬ HasMetacyclicSylowSubgroups G :=
  ⟨Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), inferInstance, inferInstance, inferInstance,
    not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube Nat.prime_two⟩

end Group

/-! ### Normalized `2`-cocycles and crossed-product admissibility -/

namespace TauCeti

universe u v

section NormalizedTwoCocycle

variable {K : Type u} [CommSemiring K] {L : Type v} [CommRing L] [Algebra K L]

/-- A Galois `2`-cocycle `c : TwoCocycle K L` is **normalized** if `c(1, 1) = 1` (which
automatically implies `c(1, σ) = 1` and `c(σ, 1) = 1` for all `σ`). -/
def TwoCocycle.IsNormalized (c : TwoCocycle K L) : Prop :=
  c.toFun 1 1 = 1

/-- Unfolded characterization of `TwoCocycle.IsNormalized`. -/
@[simp, grind =]
theorem TwoCocycle.isNormalized_iff (c : TwoCocycle K L) :
    c.IsNormalized ↔ c.toFun 1 1 = 1 :=
  Iff.rfl

/-- Every normalized `2`-cocycle satisfies `c(1, σ) = 1` for all `σ`. -/
theorem TwoCocycle.toFun_one_left_of_isNormalized {c : TwoCocycle K L} (hc : c.IsNormalized)
    (σ : L ≃ₐ[K] L) : c.toFun 1 σ = 1 := by
  rw [c.toFun_one_left σ, (TwoCocycle.isNormalized_iff c).mp hc]

/-- Every normalized `2`-cocycle satisfies `c(σ, 1) = 1` for all `σ`. -/
theorem TwoCocycle.toFun_one_right_of_isNormalized {c : TwoCocycle K L} (hc : c.IsNormalized)
    (σ : L ≃ₐ[K] L) : c.toFun σ 1 = 1 := by
  apply Units.ext
  rw [c.toFun_one_right σ, (TwoCocycle.isNormalized_iff c).mp hc, Units.val_one, map_one]

/-- **Normalization of `2`-cocycles**: every `2`-cocycle `c : TwoCocycle K L` is cohomologous to
a normalized `2`-cocycle `w : TwoCocycle K L` with `w(1, 1) = 1`. -/
theorem TwoCocycle.exists_cohomologous_isNormalized (c : TwoCocycle K L) :
    ∃ w : TwoCocycle K L, w.IsNormalized ∧ c.Cohomologous w := by
  classical
  let b : (L ≃ₐ[K] L) → Lˣ := fun σ ↦ if σ = 1 then (c.toFun 1 1)⁻¹ else 1
  let d : TwoCocycle K L :=
    { toFun := fun σ τ ↦ σ • b τ / b (σ * τ) * b σ
      isMulCocycle₂ := fun σ τ ρ ↦ by
        dsimp only
        rw [mul_smul, smul_mul', smul_div', mul_assoc σ τ ρ]
        have h1 : b (σ * τ) * (b (σ * τ))⁻¹ = 1 := mul_inv_cancel _
        have h2 : (σ • b (τ * ρ))⁻¹ * (σ • b (τ * ρ)) = 1 := inv_mul_cancel _
        simp only [div_eq_mul_inv]
        calc σ • τ • b ρ * (b (σ * (τ * ρ)))⁻¹ * b (σ * τ) * (σ • b τ * (b (σ * τ))⁻¹ * b σ)
            = σ • τ • b ρ * (b (σ * (τ * ρ)))⁻¹ * (σ • b τ * b σ) *
                (b (σ * τ) * (b (σ * τ))⁻¹) := by ac_rfl
          _ = σ • τ • b ρ * (b (σ * (τ * ρ)))⁻¹ * (σ • b τ * b σ) *
                ((σ • b (τ * ρ))⁻¹ * (σ • b (τ * ρ))) := by rw [h1, h2]
          _ = σ • τ • b ρ * (σ • b (τ * ρ))⁻¹ * σ • b τ *
                (σ • b (τ * ρ) * (b (σ * (τ * ρ)))⁻¹ * b σ) := by ac_rfl }
  let w : TwoCocycle K L := c * d
  refine ⟨w, ?_, ?_⟩
  · rw [TwoCocycle.isNormalized_iff]
    change c.toFun 1 1 * (1 • b 1 / b (1 * 1) * b 1) = 1
    rw [one_smul, mul_one, div_self', one_mul]
    simp [b]
  · refine TwoCocycle.cohomologous_iff.mpr ⟨b, fun σ τ ↦ ?_⟩
    change ((c.toFun σ τ * (σ • b τ / b (σ * τ) * b σ) : Lˣ) : L) =
      c.toFun σ τ * σ (b τ : L) * (↑(b (σ * τ))⁻¹ : L) * b σ
    simp only [Units.val_mul, AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass,
      div_eq_mul_inv]
    ring

end NormalizedTwoCocycle

/-- **Normalized crossed-product characterization of Brauer admissibility**: a finite Galois
extension `L/K` is Brauer-admissible if and only if there exists a normalized `2`-cocycle
`c : TwoCocycle K L` whose crossed-product algebra `CrossedProduct c` is a division ring. -/
theorem Algebra.isBrauerAdmissibleExtension_iff_exists_normalized_twoCocycle_isUnit
    {K L : Type u} [Field K] [Field L] [_root_.Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] :
    Algebra.IsBrauerAdmissibleExtension K L ↔
      ∃ c : TwoCocycle K L, c.IsNormalized ∧ ∀ z : CrossedProduct c, z ≠ 0 → IsUnit z := by
  rw [Algebra.isBrauerAdmissibleExtension_iff_exists_twoCocycle_isUnit]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨w, hw_norm, hcw⟩ := c.exists_cohomologous_isNormalized
    obtain ⟨e⟩ := CrossedProduct.nonempty_algEquiv_of_cohomologous hcw
    refine ⟨w, hw_norm, fun z hz ↦ ?_⟩
    have hz' : e.symm z ≠ 0 := fun h0 ↦ hz <| by
      rw [← e.apply_symm_apply z, h0, map_zero]
    have hu : IsUnit (e (e.symm z)) := (hc (e.symm z) hz').map e.toMulEquiv.toMonoidHom
    rwa [e.apply_symm_apply] at hu
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc⟩

end TauCeti

/-! ### Fixed-field descent, $S_4$ subgroup chains, and Schacher–Sonn base cases & sharpness -/

namespace TauCeti.Algebra

universe u v

/-- **Sylow metacyclicity bridge over `ℚ`**: every `ℚ`-admissible group has metacyclic Sylow
subgroups. -/
theorem IsBrauerAdmissibleGroup.hasMetacyclicSylowSubgroups_rat
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup ℚ G] :
    Group.HasMetacyclicSylowSubgroups G :=
  ⟨fun _ _ P ↦ IsBrauerAdmissibleGroup.isMetacyclic_sylow_rat P⟩

/-- **Fixed-field degree equals subgroup index**: for a finite Galois extension `M/F` with Galois
group identified via `e : G ≃* (M ≃ₐ[F] M)`, the fixed field of `H.map e` has degree `H.index`
over `F`. -/
theorem finrank_fixedField_map_eq_index
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] {G : Type*} [Group G] (e : G ≃* (M ≃ₐ[F] M)) (H : Subgroup G) :
    Module.finrank F (IntermediateField.fixedField (H.map e.toMonoidHom)) = H.index := by
  let K : Subgroup (M ≃ₐ[F] M) := H.map e.toMonoidHom
  have hmul : Module.finrank F (IntermediateField.fixedField K) * Nat.card K =
      Nat.card (M ≃ₐ[F] M) := by
    rw [← IntermediateField.finrank_fixedField_eq_card K,
      Module.finrank_mul_finrank F (IntermediateField.fixedField K) M,
      IsGalois.card_aut_eq_finrank F M]
  have hidx : K.index * Nat.card K = Nat.card (M ≃ₐ[F] M) := K.index_mul_card
  exact (Nat.eq_of_mul_eq_mul_right Nat.card_pos (hmul.trans hidx.symm)).trans
    (H.index_map_equiv e)

private lemma index_chain_eq_prod_relIndex {G : Type*} [Group G]
    (C : ℕ → Subgroup G) {k : ℕ} (hmono : ∀ j < k, C j ≤ C (j + 1)) (htop : C k = ⊤) :
    ∀ {d : ℕ} {i : ℕ}, i + d = k →
      (C i).index = ∏ j ∈ Finset.Ico i k, (C j).relIndex (C (j + 1))
  | 0, i, hid => by
    have hik : i = k := by omega
    subst hik
    rw [htop, Subgroup.index_top, Finset.Ico_self, Finset.prod_empty]
  | d + 1, i, hid => by
    have hik : i < k := by omega
    have hih : (C (i + 1)).index = ∏ j ∈ Finset.Ico (i + 1) k, (C j).relIndex (C (j + 1)) :=
      index_chain_eq_prod_relIndex C hmono htop (d := d) (i := i + 1) (by omega)
    have hIco : Finset.Ico i k = insert i (Finset.Ico (i + 1) k) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [← (C i).relIndex_mul_index (hmono i hik), hih, hIco, Finset.prod_insert (by simp)]

/-- **Chain fixed-field degree formula**: along any ascending chain of subgroups
`C 0 ≤ C 1 ≤ ... ≤ C k = ⊤`, the fixed field of `(C i).map e` has degree over `F` equal to the
product of the relative indices `(C j).relIndex (C (j + 1))` for `j ∈ Finset.Ico i k`. -/
theorem finrank_fixedField_map_chain_eq_prod_relIndex
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] {G : Type*} [Group G] (e : G ≃* (M ≃ₐ[F] M))
    (C : ℕ → Subgroup G) {k : ℕ} (hmono : ∀ j < k, C j ≤ C (j + 1)) (htop : C k = ⊤)
    {i : ℕ} (hi : i ≤ k) :
    Module.finrank F (IntermediateField.fixedField ((C i).map e.toMonoidHom)) =
      ∏ j ∈ Finset.Ico i k, (C j).relIndex (C (j + 1)) :=
  (finrank_fixedField_map_eq_index e (C i)).trans
    (index_chain_eq_prod_relIndex C hmono htop (d := k - i) (by omega))

/-- **Number-field fixed-field subgroup descent**: if `G` is `K`-admissible over a number field
`K` and `H : Subgroup G`, then there exists a simple finite number-field extension `L/K` of degree
`H.index` over which `H` is `L`-admissible. -/
theorem exists_numberField_fixedField_of_isBrauerAdmissibleGroup
    (K : Type u) [Field K] [NumberField K] {G : Type v} [Group G] [hG : IsBrauerAdmissibleGroup K G]
    (H : Subgroup G) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : _root_.Algebra K L)
      (_ : FiniteDimensional K L),
      Module.finrank K L = H.index ∧
      (∃ α : L, IntermediateField.adjoin K {α} = ⊤) ∧
      IsBrauerAdmissibleGroup L H := by
  obtain ⟨M, hMf, hMa, hM, ⟨eG⟩⟩ := hG.exists_extension
  let _ := hMf; let _ := hMa
  have _ : FiniteDimensional K M := hM.finiteDimensional
  have _ : IsGalois K M := hM.isGalois
  have _ : NumberField M := NumberField.of_module_finite K M
  let H' : Subgroup (M ≃ₐ[K] M) := H.map eG.symm.toMonoidHom
  let L := IntermediateField.fixedField H'
  have _ : NumberField L := NumberField.of_tower ℚ M L
  have hdeg : Module.finrank K L = H.index := finrank_fixedField_map_eq_index eG.symm H
  have hLH' : IsBrauerAdmissibleGroup L H' :=
    IsBrauerAdmissibleExtension.isBrauerAdmissibleGroup_fixedField (hKL := hM) H'
  let eH : H' ≃* H := (H.equivMapOfInjective eG.symm.toMonoidHom eG.symm.injective).symm
  have hLH : IsBrauerAdmissibleGroup L H :=
    IsBrauerAdmissibleGroup.of_ringEquiv_of_mulEquiv (hG := hLH') (RingEquiv.refl L) eH
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, hdeg,
    Field.exists_primitive_element K L, hLH⟩

/-- **Rational fixed-field subgroup descent**: specialization of
`exists_numberField_fixedField_of_isBrauerAdmissibleGroup` to `K = ℚ`, canonically identifying
the `ℚ`-algebra structure on `L` with `DivisionRing.toRatAlgebra`. -/
theorem exists_rat_numberField_fixedField_of_isBrauerAdmissibleGroup
    {G : Type v} [Group G] [IsBrauerAdmissibleGroup ℚ G] (H : Subgroup G) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L),
      Module.finrank ℚ L = H.index ∧
      (∃ α : L, IntermediateField.adjoin ℚ {α} = ⊤) ∧
      IsBrauerAdmissibleGroup L H := by
  obtain ⟨L, hLf, hLnf, hLa, _, hdeg, hprim, hLH⟩ :=
    exists_numberField_fixedField_of_isBrauerAdmissibleGroup ℚ H
  let _ := hLf; let _ := hLnf
  have hEq : hLa = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst hEq
  exact ⟨L, inferInstance, inferInstance, hdeg, hprim, hLH⟩

/-- The Klein four-subgroup `TauCeti.symmetricGroupFourMatchingHom.ker` has index `6` in `S₄`. -/
theorem index_ker_symmetricGroupFourMatchingHom :
    TauCeti.symmetricGroupFourMatchingHom.ker.index = 6 := by
  rw [Subgroup.index_eq_card,
    Nat.card_congr TauCeti.symmetricGroupFourQuotientMatchingEquiv.toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

/-- The cyclic subgroup generated by the double transposition `(01)(23)` has index `12` in `S₄`. -/
theorem index_zpowers_symmetricGroupFourMatching_zero :
    (Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0)).index = 12 := by
  have hsq : TauCeti.symmetricGroupFourMatching 0 ^ 2 = 1 := by
    rw [TauCeti.symmetricGroupFourMatching_zero]
    decide
  have hne : TauCeti.symmetricGroupFourMatching 0 ≠ 1 := by
    rw [TauCeti.symmetricGroupFourMatching_zero]
    decide
  have hord : orderOf (TauCeti.symmetricGroupFourMatching 0) = 2 := by
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd (orderOf_eq_one_iff.mp h1) hne
    · exact h2
  have hmul := Subgroup.index_mul_card (Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0))
  rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hmul
  have h24 : Nat.factorial 4 = 24 := by decide
  omega

/-- For any `S₄`-Galois extension `M/F`, the fixed field of `A₄` is a quadratic extension of `F`. -/
theorem finrank_fixedField_alternating_perm_fin_four
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] (e : Equiv.Perm (Fin 4) ≃* (M ≃ₐ[F] M)) :
    Module.finrank F
      (IntermediateField.fixedField ((alternatingGroup (Fin 4)).map e.toMonoidHom)) = 2 :=
  (finrank_fixedField_map_eq_index e (alternatingGroup (Fin 4))).trans
    (alternatingGroup.index_eq_two (α := Fin 4))

/-- For any `S₄`-Galois extension `M/F`, the fixed field of the Klein four-group `V₄` has degree
`6` over `F`. -/
theorem finrank_fixedField_klein_perm_fin_four
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] (e : Equiv.Perm (Fin 4) ≃* (M ≃ₐ[F] M)) :
    Module.finrank F
      (IntermediateField.fixedField
        (TauCeti.symmetricGroupFourMatchingHom.ker.map e.toMonoidHom)) = 6 :=
  (finrank_fixedField_map_eq_index e TauCeti.symmetricGroupFourMatchingHom.ker).trans
    index_ker_symmetricGroupFourMatchingHom

/-- For any `S₄`-Galois extension `M/F`, the fixed field of `⟨(01)(23)⟩` has degree `12` over
`F`. -/
theorem finrank_fixedField_doubleSwap_perm_fin_four
    {F M : Type*} [Field F] [Field M] [_root_.Algebra F M] [FiniteDimensional F M]
    [IsGalois F M] (e : Equiv.Perm (Fin 4) ≃* (M ≃ₐ[F] M)) :
    Module.finrank F
      (IntermediateField.fixedField
        ((Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0)).map e.toMonoidHom)) = 12 :=
  (finrank_fixedField_map_eq_index e
    (Subgroup.zpowers (TauCeti.symmetricGroupFourMatching 0))).trans
    index_zpowers_symmetricGroupFourMatching_zero

/-! ### Unconditional (under standard Lean axioms) Schacher–Sonn base cases and sharpness
counterexamples -/

/-- Unconditional Schacher–Sonn base case: every subsingleton group is both `ℚ`-admissible and
Sylow-metacyclic. -/
theorem isBrauerAdmissibleGroup_rat_iff_of_subsingleton (G : Type v) [Group G] [Subsingleton G] :
    IsBrauerAdmissibleGroup ℚ G ↔ Group.HasMetacyclicSylowSubgroups G :=
  iff_of_true (IsBrauerAdmissibleGroup.of_subsingleton ℚ G)
    Group.HasMetacyclicSylowSubgroups.of_subsingleton

/-- Unconditional Schacher–Sonn base case: every finite cyclic group is both `ℚ`-admissible and
Sylow-metacyclic. -/
theorem isBrauerAdmissibleGroup_rat_iff_of_isCyclic (G : Type v) [Group G] [Finite G]
    [IsCyclic G] :
    IsBrauerAdmissibleGroup ℚ G ↔ Group.HasMetacyclicSylowSubgroups G :=
  iff_of_true (PaperLib.Algebra.isBrauerAdmissibleGroup_of_isCyclic ℚ G)
    Group.HasMetacyclicSylowSubgroups.of_isCyclic

/-- Unconditional Schacher–Sonn base case for `Multiplicative (ZMod 2)`. -/
theorem isBrauerAdmissibleGroup_rat_zmod_two_iff :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2)) ↔
      Group.HasMetacyclicSylowSubgroups (Multiplicative (ZMod 2)) :=
  isBrauerAdmissibleGroup_rat_iff_of_isCyclic (Multiplicative (ZMod 2))

/-- Unconditional Schacher–Sonn base case for the Klein four-group
`Multiplicative (ZMod 2 × ZMod 2)`. -/
theorem isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_iff :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2)) ↔
      Group.HasMetacyclicSylowSubgroups (Multiplicative (ZMod 2 × ZMod 2)) :=
  iff_of_true PaperLib.Algebra.isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod
    inferInstance

/-- Unconditional Schacher–Sonn base case for `Multiplicative (ZMod 2 × ZMod 2) × H` with `H`
finite cyclic of odd order. -/
theorem isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_iff_of_odd
    (H : Type v) [Group H] [Finite H] [IsCyclic H] (hodd : Odd (Nat.card H)) :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod 2 × ZMod 2) × H) ↔
      Group.HasMetacyclicSylowSubgroups (Multiplicative (ZMod 2 × ZMod 2) × H) := by
  have hcard4 : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  have hcop : Nat.Coprime (Nat.card (Multiplicative (ZMod 2 × ZMod 2))) (Nat.card H) := by
    rw [hcard4]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat).pow_left 2
  exact iff_of_true
    (PaperLib.Algebra.isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_prod_prod_of_odd H hodd)
    (Group.HasMetacyclicSylowSubgroups.prod_of_coprime hcop)

/-- Unconditional Schacher–Sonn negative base case: for every prime `p`, both `ℚ`-admissibility
and Sylow metacyclicity fail for `Multiplicative (ZMod p × ZMod p × ZMod p)`. -/
theorem isBrauerAdmissibleGroup_rat_iff_multiplicative_zmod_cube {p : ℕ} (hp : p.Prime) :
    IsBrauerAdmissibleGroup ℚ (Multiplicative (ZMod p × ZMod p × ZMod p)) ↔
      Group.HasMetacyclicSylowSubgroups (Multiplicative (ZMod p × ZMod p × ZMod p)) :=
  iff_of_false (not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_cube hp)
    (Group.not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube hp)

/-- The rank-three elementary abelian `2`-group `Fin 3 → Multiplicative (ZMod 2)` is not
`ℚ`-admissible. -/
theorem not_isBrauerAdmissibleGroup_rat_fin_three_zmod_two :
    ¬ IsBrauerAdmissibleGroup ℚ (Fin 3 → Multiplicative (ZMod 2)) := fun hG ↦
  Group.not_hasMetacyclicSylowSubgroups_fin_three_zmod_two
    (@IsBrauerAdmissibleGroup.hasMetacyclicSylowSubgroups_rat _ _ hG)

/-- Unconditional Schacher–Sonn negative base case: for `Fin 3 → Multiplicative (ZMod 2)`, both
`ℚ`-admissibility and Sylow metacyclicity fail. -/
theorem isBrauerAdmissibleGroup_rat_iff_fin_three_zmod_two :
    IsBrauerAdmissibleGroup ℚ (Fin 3 → Multiplicative (ZMod 2)) ↔
      Group.HasMetacyclicSylowSubgroups (Fin 3 → Multiplicative (ZMod 2)) :=
  iff_of_false not_isBrauerAdmissibleGroup_rat_fin_three_zmod_two
    Group.not_hasMetacyclicSylowSubgroups_fin_three_zmod_two

/-- **Finiteness-sharpness counterexample over any field**: the infinite cyclic group
`Multiplicative ℤ` is not `K`-admissible over any field `K`. -/
theorem not_isBrauerAdmissibleGroup_multiplicative_int (K : Type u) [Field K] :
    ¬ IsBrauerAdmissibleGroup K (Multiplicative ℤ) := fun hAdm ↦ by
  have _ : Finite (Multiplicative ℤ) := IsBrauerAdmissibleGroup.finite K (Multiplicative ℤ)
  exact not_finite (Multiplicative ℤ)

/-- **Finiteness-sharpness counterexample over all number fields**: the infinite cyclic group
`Multiplicative ℤ` is not `K`-admissible over any number field `K`. -/
theorem not_exists_numberField_isBrauerAdmissibleGroup_multiplicative_int :
    ¬ ∃ (K : Type) (_ : Field K) (_ : NumberField K),
      IsBrauerAdmissibleGroup K (Multiplicative ℤ) := by
  rintro ⟨K, hKf, -, hAdm⟩
  let _ := hKf
  exact not_isBrauerAdmissibleGroup_multiplicative_int K hAdm

/-- **Finiteness-sharpness counterexample over `ℚ`**: `Multiplicative ℤ` is not `ℚ`-admissible. -/
theorem not_isBrauerAdmissibleGroup_rat_multiplicative_int :
    ¬ IsBrauerAdmissibleGroup ℚ (Multiplicative ℤ) :=
  not_isBrauerAdmissibleGroup_multiplicative_int ℚ

/-- **Explicit sharpness witness for finiteness**: `Multiplicative ℤ` is solvable (in fact cyclic)
and has metacyclic Sylow subgroups, yet fails to be `ℚ`-admissible. -/
theorem isSolvable_and_hasMetacyclicSylowSubgroups_multiplicative_int :
    Group.IsSolvable (Multiplicative ℤ) ∧
      Group.HasMetacyclicSylowSubgroups (Multiplicative ℤ) ∧
      ¬ IsBrauerAdmissibleGroup ℚ (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, not_isBrauerAdmissibleGroup_rat_multiplicative_int⟩

/-- **Sylow-metacyclicity sharpness counterexample**: there exists a finite nontrivial solvable
group (`Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)`) that does not have metacyclic Sylow subgroups
and is not `ℚ`-admissible. -/
theorem exists_finite_solvable_not_sylowMetacyclic_not_admissible_rat :
    ∃ (G : Type) (_ : CommGroup G),
      Finite G ∧ Nontrivial G ∧ Group.IsSolvable G ∧
        ¬ Group.HasMetacyclicSylowSubgroups G ∧ ¬ IsBrauerAdmissibleGroup ℚ G :=
  ⟨Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), inferInstance, inferInstance, inferInstance,
    inferInstance, Group.not_hasMetacyclicSylowSubgroups_multiplicative_zmod_cube Nat.prime_two,
    not_isBrauerAdmissibleGroup_rat_multiplicative_zmod_two_cube⟩

/-- **Base-field sharpness counterexample**: there exists a finite nontrivial solvable group with
metacyclic Sylow subgroups (`Multiplicative (ZMod 3)`) that is not `ℝ`-admissible. -/
theorem exists_finite_solvable_sylowMetacyclic_not_admissible_real :
    ∃ (G : Type) (_ : CommGroup G),
      Finite G ∧ Nontrivial G ∧ Group.IsSolvable G ∧
        Group.HasMetacyclicSylowSubgroups G ∧ ¬ IsBrauerAdmissibleGroup ℝ G :=
  ⟨Multiplicative (ZMod 3), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_isBrauerAdmissibleGroup_real_zmod_three⟩

end TauCeti.Algebra
