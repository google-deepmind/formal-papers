module

public import TauCeti.GroupTheory.NormalSubgroup.Socle

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.Finite.Fitting
public import PaperLib.GroupTheory.GroupExtension.StemExtension
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.DerivedCentralQuotient
import TauCeti.GroupTheory.Perm.FinFour.Alternating

/-!
# Nonabelian Simple Groups, the Group Socle, and Almost Simple Groups

This module develops prime-order cyclic versus nonabelian simple groups, the group socle
$\mathrm{Soc}(G)$ and characteristically simple groups at arbitrary group generality, and the
automorphism sandwich theorem $\mathrm{Inn}(S) \le \theta(G) \le \mathrm{Aut}(S)$ for almost
simple groups, with concrete separating witnesses on $A_5$, $\mathrm{Sym}(5)$,
$\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$, $\mathrm{Sym}(3)$, $A_4$, and
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$.

## Main declarations

- `Group.IsPrimeCyclicSimple`, `Group.IsNonabelianSimple`,
  `Group.isPrimeCyclicSimple_iff_isSimpleGroup_and_isMulCommutative`,
  `IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple`,
  `Group.IsNonabelianSimple.instIsPerfect`, `Group.IsNonabelianSimple.center_eq_bot`:
  abelian–nonabelian dichotomy and perfection/centerlessness of nonabelian simple groups.
- `MulEquiv.map_socle`, `Subgroup.le_socle_of_isMinimalNormal`, `Subgroup.instNormalSocle`,
  `Subgroup.socle_multiplicative_int`, `Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot`,
  `Subgroup.socle_ne_bot_of_finite`: companion results for `Subgroup.socle`
  (`TauCeti.GroupTheory.NormalSubgroup.Socle`).
- `Group.IsCharacteristicallySimple`,
  `PaperLib.Subgroup.IsMinimalNormal.isCharacteristicallySimple`,
  `PaperLib.Subgroup.IsMinimalNormal.isMulCommutative_or_isPerfect_and_center_eq_bot`,
  `PaperLib.Subgroup.IsMinimalNormal.commutator_eq_bot_of_ne`: characteristically simple groups.
- `Subgroup.IsAlmostSimpleSocle`, `Group.IsAlmostSimple`, `Subgroup.socleConjHom`,
  `Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle`,
  `Subgroup.IsAlmostSimpleSocle.quotientToOutAut_injective`,
  `MulAut.isAlmostSimpleSocle_innerAut_subgroupOf`: almost simple groups and sandwich theorem.
-/

@[expose] public section

open scoped commutatorElement

section SimpleDichotomy

/-- $G$ is *prime-order cyclic simple* if $G \simeq \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$
for a prime $p$. -/
def Group.IsPrimeCyclicSimple (G : Type*) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))

/-- Definitional equality unfolding `Group.IsPrimeCyclicSimple`. -/
theorem Group.isPrimeCyclicSimple_def (G : Type*) [Group G] :
    Group.IsPrimeCyclicSimple G = ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) := rfl

/-- Characterization of `Group.IsPrimeCyclicSimple` as an isomorphism to a prime-order cyclic
group. -/
@[simp, grind =]
theorem Group.isPrimeCyclicSimple_iff {G : Type*} [Group G] :
    Group.IsPrimeCyclicSimple G ↔ ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p)) :=
  Iff.rfl

/-- Isomorphic groups are simultaneously prime-order cyclic simple groups. -/
theorem MulEquiv.isPrimeCyclicSimple_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsPrimeCyclicSimple G₁ ↔ Group.IsPrimeCyclicSimple G₂ :=
  exists_congr fun _ ↦ and_congr_right' ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- A group $G$ is a *nonabelian simple group* if $G$ is simple and not commutative. -/
class Group.IsNonabelianSimple (G : Type*) [Group G] : Prop extends IsSimpleGroup G where
  /-- A nonabelian simple group is not multiplicatively commutative. -/
  not_isMulCommutative : ¬ IsMulCommutative G

/-- Characterization of `Group.IsNonabelianSimple` as simplicity together with
noncommutativity. -/
@[simp, grind =]
theorem Group.isNonabelianSimple_iff {G : Type*} [Group G] :
    Group.IsNonabelianSimple G ↔ IsSimpleGroup G ∧ ¬ IsMulCommutative G :=
  ⟨fun h ↦ ⟨h.toIsSimpleGroup, h.not_isMulCommutative⟩, fun ⟨h₁, h₂⟩ ↦ @IsNonabelianSimple.mk _ _
      h₁ h₂⟩

/-- Group isomorphisms preserve `Group.IsNonabelianSimple`. -/
theorem Group.IsNonabelianSimple.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [h : Group.IsNonabelianSimple G₁] (e : G₁ ≃* G₂) : Group.IsNonabelianSimple G₂ := by
  have : IsSimpleGroup G₂ := e.symm.isSimpleGroup
  exact ⟨fun hc ↦ h.not_isMulCommutative <|
    .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm])⟩

/-- Two isomorphic groups are simultaneously nonabelian simple groups. -/
theorem MulEquiv.isNonabelianSimple_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsNonabelianSimple G₁ ↔ Group.IsNonabelianSimple G₂ :=
  ⟨fun h ↦ @Group.IsNonabelianSimple.of_mulEquiv _ _ _ _ h e,
    fun h ↦ @Group.IsNonabelianSimple.of_mulEquiv _ _ _ _ h e.symm⟩

namespace Group.IsPrimeCyclicSimple
section Props
variable {G : Type*} [Group G]
/-- Every prime-order cyclic simple group is finite. -/
theorem finite (h : Group.IsPrimeCyclicSimple G) : Finite G := by
  obtain ⟨p, hp, ⟨e⟩⟩ := h; have : NeZero p := ⟨hp.ne_zero⟩; exact Finite.of_equiv _ e.symm.toEquiv

/-- Every prime-order cyclic simple group is cyclic. -/
theorem isCyclic (h : Group.IsPrimeCyclicSimple G) : IsCyclic G := by
  obtain ⟨_, _, ⟨e⟩⟩ := h; exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Every prime-order cyclic simple group is commutative. -/
theorem isMulCommutative (h : Group.IsPrimeCyclicSimple G) : IsMulCommutative G :=
  have := h.isCyclic; IsCyclic.isMulCommutative

/-- Every prime-order cyclic simple group has prime `Nat.card`. -/
theorem prime_natCard (h : Group.IsPrimeCyclicSimple G) : (Nat.card G).Prime :=
  let ⟨_, hp, ⟨e⟩⟩ := h
  by rwa [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every prime-order cyclic simple group is a simple group. -/
theorem isSimpleGroup (h : Group.IsPrimeCyclicSimple G) : IsSimpleGroup G :=
  have : Fact (Nat.card G).Prime := ⟨h.prime_natCard⟩; isSimpleGroup_of_prime_card rfl
end Props
end Group.IsPrimeCyclicSimple

/-- A group $G$ is prime-order cyclic simple if and only if $G$ is simple and commutative. -/
theorem Group.isPrimeCyclicSimple_iff_isSimpleGroup_and_isMulCommutative {G : Type*} [Group G] :
    Group.IsPrimeCyclicSimple G ↔ IsSimpleGroup G ∧ IsMulCommutative G := by
  refine ⟨fun h ↦ ⟨h.isSimpleGroup, h.isMulCommutative⟩, fun ⟨_, hC⟩ ↦ ?_⟩
  let _ : CommGroup G := { mul_comm := hC.is_comm.comm }
  exact ⟨Nat.card G, IsSimpleGroup.prime_card, ⟨(zmodCyclicMulEquiv inferInstance).symm⟩⟩

/-- **Abelian–nonabelian dichotomy**: every simple group $T$ is prime-order cyclic or nonabelian. -/
theorem IsSimpleGroup.isPrimeCyclicSimple_or_isNonabelianSimple (T : Type*) [Group T]
    [hT : IsSimpleGroup T] : Group.IsPrimeCyclicSimple T ∨ Group.IsNonabelianSimple T :=
  (em (IsMulCommutative T)).imp
    (fun hC ↦ Group.isPrimeCyclicSimple_iff_isSimpleGroup_and_isMulCommutative.mpr ⟨hT, hC⟩)
    Group.IsNonabelianSimple.mk

/-- Prime-order cyclic simplicity and nonabelian simplicity are mutually exclusive. -/
theorem Group.not_isPrimeCyclicSimple_and_isNonabelianSimple (T : Type*) [Group T] :
    ¬ (Group.IsPrimeCyclicSimple T ∧ Group.IsNonabelianSimple T) :=
  fun ⟨h₁, h₂⟩ ↦ h₂.not_isMulCommutative h₁.isMulCommutative
namespace Group.IsNonabelianSimple
section NonabelianProps
variable {T : Type*} [Group T] [hT : Group.IsNonabelianSimple T]
/-- Every nonabelian simple group is perfect ($[T, T] = T$). -/
instance instIsPerfect : Group.IsPerfect T :=
  TauCeti.IsSimpleGroup.isPerfect_of_not_isMulCommutative hT.not_isMulCommutative

/-- The commutator subgroup of a nonabelian simple group $T$ equals $\top$. -/
theorem commutator_eq_top : commutator T = ⊤ := Group.IsPerfect.commutator_eq_top

/-- Every nonabelian simple group is centerless ($Z(T) = \bot$). -/
@[simp]
theorem center_eq_bot : Subgroup.center T = ⊥ :=
  TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative hT.not_isMulCommutative

/-- Every nonabelian simple group is quasisimple. -/
instance instIsQuasisimple : Group.IsQuasisimple T :=
  Group.IsQuasisimple.of_isSimpleGroup hT.not_isMulCommutative

/-- No nonabelian simple group is solvable. -/
theorem not_isSolvable : ¬ Group.IsSolvable T := Group.IsPerfect.not_isSolvable T

/-- The derived series of a nonabelian simple group $T$ stabilizes identically at $\top$. -/
theorem derivedSeries_eq_top (n : ℕ) : Subgroup.derivedSeries T n = ⊤ :=
  Group.IsPerfect.derivedSeries_eq_top T n
end NonabelianProps
end Group.IsNonabelianSimple

end SimpleDichotomy
section SocleAndMinimalNormal

private lemma isMinimalNormal_iff_paperLib {G : Type*} [Group G] {N : Subgroup G} :
    N.IsMinimalNormal ↔ PaperLib.Subgroup.IsMinimalNormal N :=
  ⟨fun h ↦ ⟨h.normal, h.ne_bot, fun _ hnorm hle ↦ h.eq_bot_or_eq hnorm hle⟩,
    fun h ↦ Subgroup.isMinimalNormal_iff.mpr
      ⟨h.normal, h.ne_bot, fun _ hle hnorm ↦ h.eq_bot_or_eq_self hnorm hle⟩⟩

section GeneralSocle
variable {G G' : Type*} [Group G] [Group G']

/-- Every minimal normal subgroup of $G$ is contained in `Subgroup.socle G`. -/
theorem Subgroup.le_socle_of_isMinimalNormal {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    N ≤ Subgroup.socle G :=
  Subgroup.le_socle (isMinimalNormal_iff_paperLib.mpr hN)

/-- The socle of a subsingleton group is trivial. -/
@[simp, grind =]
theorem Subgroup.socle_eq_bot_of_subsingleton [Subsingleton G] : Subgroup.socle G = ⊥ :=
  Subsingleton.elim _ _

/-- Group isomorphisms transport minimal normal subgroups to minimal normal subgroups. -/
theorem PaperLib.Subgroup.IsMinimalNormal.map_mulEquiv {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (e : G ≃* G') : PaperLib.Subgroup.IsMinimalNormal (N.map (e : G →* G')) :=
  isMinimalNormal_iff_paperLib.mp ((isMinimalNormal_iff_paperLib.mpr hN).map_mulEquiv e)

/-- `N.map e` is minimal normal in $G'$ if and only if $N$ is minimal normal in $G$. -/
@[simp, grind =]
theorem MulEquiv.isMinimalNormal_map_iff (e : G ≃* G') {N : Subgroup G} :
    PaperLib.Subgroup.IsMinimalNormal (N.map (e : G →* G')) ↔
      PaperLib.Subgroup.IsMinimalNormal N :=
  ⟨fun h ↦ by
    have hsymm := h.map_mulEquiv e.symm
    have heq : (N.map (e : G →* G')).map (e.symm : G' →* G) = N := by ext x; simp
    rwa [heq] at hsymm, fun h ↦ h.map_mulEquiv e⟩

/-- Group isomorphisms preserve the group socle: $e(\mathrm{Soc}(G)) = \mathrm{Soc}(G')$. -/
@[simp, grind =]
theorem MulEquiv.map_socle (e : G ≃* G') :
    (Subgroup.socle G).map (e : G →* G') = Subgroup.socle G' :=
  Subgroup.map_socle e

namespace Subgroup

/-- The socle $\mathrm{Soc}(G)$ is a normal subgroup of $G$. -/
instance instNormalSocle : (socle G).Normal := normal_of_characteristic _

end Subgroup

end GeneralSocle

/-- $\mathrm{Multiplicative}(\mathbb{Z})$ possesses no minimal normal subgroups. -/
theorem Subgroup.not_isMinimalNormal_multiplicative_int
    (N : Subgroup (Multiplicative ℤ)) : ¬ PaperLib.Subgroup.IsMinimalNormal N := fun hN ↦ by
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq N).mp inferInstance
  have hg1 : g ≠ 1 := by rintro rfl; exact hN.ne_bot (by simpa using hg.symm)
  let K : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (g ^ 2)
  have hKN : K ≤ N := hg ▸ Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers g 2)
  have h0 : Multiplicative.toAdd g = 0 := by
    rcases hN.eq_bot_or_eq_self (Subgroup.normal_of_isMulCommutative K) hKN with hbot | heq
    · have hg2 : g ^ 2 = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (g ^ 2))
      have hadd : Multiplicative.toAdd g + Multiplicative.toAdd g = 0 := by
        simpa [pow_two] using congrArg Multiplicative.toAdd hg2
      omega
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (heq.symm ▸ hg ▸ Subgroup.mem_zpowers g)
      have hadd : k * (Multiplicative.toAdd g + Multiplicative.toAdd g) =
          Multiplicative.toAdd g := by
        simpa [pow_two, zsmul_eq_mul] using congrArg Multiplicative.toAdd hk
      by_contra hne; have : 2 * k = 1 := mul_right_cancel₀ hne (by linarith); omega
  exact hg1 (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))

/-- The socle of the infinite cyclic group $\mathrm{Multiplicative}(\mathbb{Z})$ is trivial. -/
@[simp]
theorem Subgroup.socle_multiplicative_int : Subgroup.socle (Multiplicative ℤ) = ⊥ :=
  le_bot_iff.mp <| Subgroup.socle_le_iff.mpr fun N hN ↦
    (Subgroup.not_isMinimalNormal_multiplicative_int N (isMinimalNormal_iff_paperLib.mp hN)).elim

section FiniteSocle
variable {G : Type*} [Group G] [Finite G]

/-- In a finite group $G$, every nontrivial normal subgroup contains a minimal normal subgroup. -/
theorem Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot {K : Subgroup G} [hK : K.Normal]
    (hne : K ≠ ⊥) : ∃ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N ∧ N ≤ K := by
  obtain ⟨N, hN, hNK⟩ := Subgroup.exists_isMinimalNormal_le hne
  exact ⟨N, isMinimalNormal_iff_paperLib.mp hN, hNK⟩

/-- The socle of any nontrivial finite group $G$ is nontrivial ($\mathrm{Soc}(G) \neq \bot$). -/
theorem Subgroup.socle_ne_bot_of_finite [Nontrivial G] : Subgroup.socle G ≠ ⊥ :=
  Subgroup.socle_eq_bot_iff.not.mpr (not_subsingleton G)

end FiniteSocle
/-- $G$ is *characteristically simple* if $G$ is nontrivial with no proper characteristic
subgroups. -/
class Group.IsCharacteristicallySimple (G : Type*) [Group G] : Prop extends Nontrivial G where
  /-- Every characteristic subgroup of a characteristically simple group is `⊥` or `⊤`. -/
  eq_bot_or_eq_top_of_characteristic : ∀ C : Subgroup G, C.Characteristic → C = ⊥ ∨ C = ⊤

/-- Characterization of `Group.IsCharacteristicallySimple` via nontriviality and triviality of
proper characteristic subgroups. -/
@[simp, grind =]
theorem Group.isCharacteristicallySimple_iff {G : Type*} [Group G] :
    Group.IsCharacteristicallySimple G ↔
      Nontrivial G ∧ ∀ C : Subgroup G, C.Characteristic → C = ⊥ ∨ C = ⊤ :=
  ⟨fun h ↦ ⟨h.toNontrivial, h.eq_bot_or_eq_top_of_characteristic⟩, fun ⟨h₁, h₂⟩ ↦
      @IsCharacteristicallySimple.mk _ _ h₁ h₂⟩

/-- Group isomorphisms preserve characteristic simplicity. -/
theorem Group.IsCharacteristicallySimple.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [h : Group.IsCharacteristicallySimple G₁] (e : G₁ ≃* G₂) :
    Group.IsCharacteristicallySimple G₂ where
  exists_pair_ne := e.symm.toEquiv.nontrivial.exists_pair_ne
  eq_bot_or_eq_top_of_characteristic C hC := by
    have hC₁ : (C.comap (e : G₁ →* G₂)).Characteristic :=
      Subgroup.characteristic_iff_comap_le.mpr fun φ x hx ↦
        Subgroup.characteristic_iff_comap_le.mp hC ((e.symm.trans φ).trans e)
          (by change ((e.symm.trans φ).trans e) (e x) ∈ C; simpa using hx)
    have hmap := Subgroup.map_comap_eq_self_of_surjective (f := (e : G₁ →* G₂)) e.surjective C
    exact (h.eq_bot_or_eq_top_of_characteristic _ hC₁).imp
      (fun hbot ↦ by rw [← hmap, hbot, Subgroup.map_bot])
      (fun htop ↦ by rw [← hmap, htop]; exact Subgroup.map_top_of_surjective _ e.surjective)

/-- Two isomorphic groups are simultaneously characteristically simple. -/
theorem MulEquiv.isCharacteristicallySimple_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : Group.IsCharacteristicallySimple G₁ ↔ Group.IsCharacteristicallySimple G₂ :=
  ⟨fun h ↦ @Group.IsCharacteristicallySimple.of_mulEquiv _ _ _ _ h e,
    fun h ↦ @Group.IsCharacteristicallySimple.of_mulEquiv _ _ _ _ h e.symm⟩

namespace Group

namespace IsSimpleGroup

/-- Every simple group is characteristically simple. -/
instance isCharacteristicallySimple (G : Type*) [Group G] [IsSimpleGroup G] :
    IsCharacteristicallySimple G where
  eq_bot_or_eq_top_of_characteristic C _ := C.normal_of_characteristic.eq_bot_or_eq_top

end IsSimpleGroup

end Group
/-- Every characteristically simple group $G$ is commutative or perfect with $Z(G) = \bot$. -/
theorem Group.IsCharacteristicallySimple.isMulCommutative_or_isPerfect_and_center_eq_bot
    (G : Type*) [Group G] [hG : Group.IsCharacteristicallySimple G] :
    IsMulCommutative G ∨ (Group.IsPerfect G ∧ Subgroup.center G = ⊥) := by
  rcases hG.eq_bot_or_eq_top_of_characteristic (commutator G) inferInstance with hbot | htop
  · exact Or.inl ((commutator_eq_bot_iff G).mp hbot)
  · have hperf : Group.IsPerfect G := ⟨htop⟩
    refine Or.inr ⟨hperf, (hG.eq_bot_or_eq_top_of_characteristic (Subgroup.center G)
      inferInstance).resolve_right fun hctop ↦
        Group.IsPerfect.not_isMulCommutative G (Subgroup.center_eq_top_iff.mp hctop)⟩

/-- In any nontrivial group $G$, commutativity and perfection are mutually exclusive. -/
theorem Group.not_isMulCommutative_and_isPerfect_of_nontrivial (G : Type*) [Group G]
    [Nontrivial G] : ¬ (IsMulCommutative G ∧ Group.IsPerfect G) :=
  fun ⟨hcomm, _⟩ ↦ Group.IsPerfect.not_isMulCommutative G hcomm

section MinimalNormalProps
variable {G : Type*} [Group G]

/-- Every minimal normal subgroup $N$ of a group $G$ is characteristically simple. -/
theorem PaperLib.Subgroup.IsMinimalNormal.isCharacteristicallySimple {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) : Group.IsCharacteristicallySimple N where
  exists_pair_ne := ((Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot).exists_pair_ne
  eq_bot_or_eq_top_of_characteristic C _ := by
    have := hN.normal
    rcases hN.eq_bot_or_eq_self ConjAct.normal_of_characteristic_of_normal
        (Subgroup.map_subtype_le C) with hbot | hself
    · exact Or.inl (Subgroup.map_subtype_inj.mp (hbot.trans (Subgroup.map_bot N.subtype).symm))
    · right; apply Subgroup.map_subtype_inj.mp; rw [hself, Subgroup.map_top, Subgroup.range_subtype]

/-- Every minimal normal subgroup $N$ of $G$ is either abelian or perfect with $Z(N) = \bot$. -/
theorem PaperLib.Subgroup.IsMinimalNormal.isMulCommutative_or_isPerfect_and_center_eq_bot
    {N : Subgroup G} (hN : PaperLib.Subgroup.IsMinimalNormal N) :
    IsMulCommutative N ∨ (Group.IsPerfect N ∧ Subgroup.center N = ⊥) :=
  have := hN.isCharacteristicallySimple
  Group.IsCharacteristicallySimple.isMulCommutative_or_isPerfect_and_center_eq_bot N

/-- Commutativity and perfection of any minimal normal subgroup $N$ are mutually exclusive. -/
theorem PaperLib.Subgroup.IsMinimalNormal.not_isMulCommutative_and_isPerfect {N : Subgroup G}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) : ¬ (IsMulCommutative N ∧ Group.IsPerfect N) :=
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN.ne_bot
  Group.not_isMulCommutative_and_isPerfect_of_nontrivial N

/-- Distinct minimal normal subgroups $M \neq N$ intersect trivially ($M \sqcap N = \bot$). -/
theorem PaperLib.Subgroup.IsMinimalNormal.inf_eq_bot_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : M ⊓ N = ⊥ := by
  have := hM.normal; have := hN.normal
  have hMN : (M ⊓ N).Normal := Subgroup.normal_inf_normal M N
  exact (hM.eq_bot_or_eq_self hMN inf_le_left).elim id fun heqM ↦
    (hN.eq_bot_or_eq_self hMN inf_le_right).elim id fun heqN ↦ (hne (heqM.symm.trans heqN)).elim

/-- Distinct minimal normal subgroups $M \neq N$ of $G$ are lattice-disjoint. -/
theorem PaperLib.Subgroup.IsMinimalNormal.disjoint_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : Disjoint M N :=
  disjoint_iff.mpr (hM.inf_eq_bot_of_ne hN hne)

/-- Distinct minimal normal subgroups $M \neq N$ of $G$ satisfy $[M, N] = \bot$. -/
theorem PaperLib.Subgroup.IsMinimalNormal.commutator_eq_bot_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) : ⁅M, N⁆ = ⊥ := by
  have := hM.normal; have := hN.normal; rw [← le_bot_iff, ← hM.inf_eq_bot_of_ne hN hne]
  exact le_inf (Subgroup.commutator_le_left M N) (Subgroup.commutator_le_right M N)

/-- Distinct minimal normal subgroups $M \neq N$ of $G$ centralize one another ($N \le C_G(M)$). -/
theorem PaperLib.Subgroup.IsMinimalNormal.le_centralizer_of_ne {M N : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) :
    N ≤ Subgroup.centralizer (M : Set G) :=
  Subgroup.commutator_eq_bot_iff_le_centralizer.mp (hN.commutator_eq_bot_of_ne hM hne.symm)

end MinimalNormalProps
end SocleAndMinimalNormal

section AlmostSimple

/-- $G$ is *almost simple with socle $S$* if $S \trianglelefteq G$ is nonabelian simple with
$C_G(S) = \bot$. -/
def Subgroup.IsAlmostSimpleSocle {G : Type*} [Group G] (S : Subgroup G) : Prop :=
  S.Normal ∧ Group.IsNonabelianSimple S ∧ Subgroup.centralizer (S : Set G) = ⊥

/-- Definitional equality unfolding `Subgroup.IsAlmostSimpleSocle`. -/
theorem Subgroup.isAlmostSimpleSocle_def {G : Type*} [Group G] (S : Subgroup G) :
    S.IsAlmostSimpleSocle =
      (S.Normal ∧ Group.IsNonabelianSimple S ∧ Subgroup.centralizer (S : Set G) = ⊥) := rfl

/-- Characterization of `Subgroup.IsAlmostSimpleSocle`. -/
@[simp, grind =]
theorem Subgroup.isAlmostSimpleSocle_iff {G : Type*} [Group G] {S : Subgroup G} :
    S.IsAlmostSimpleSocle ↔
      S.Normal ∧ Group.IsNonabelianSimple S ∧ Subgroup.centralizer (S : Set G) = ⊥ := Iff.rfl

/-- An almost-simple socle $S \le G$ is normal in $G$. -/
theorem Subgroup.IsAlmostSimpleSocle.normal {G : Type*} [Group G] {S : Subgroup G}
    (hS : S.IsAlmostSimpleSocle) : S.Normal := hS.1

/-- An almost-simple socle $S \le G$ is a nonabelian simple group. -/
theorem Subgroup.IsAlmostSimpleSocle.isNonabelianSimple {G : Type*} [Group G] {S : Subgroup G}
    (hS : S.IsAlmostSimpleSocle) : Group.IsNonabelianSimple S := hS.2.1

/-- An almost-simple socle $S \le G$ has trivial centralizer in $G$. -/
theorem Subgroup.IsAlmostSimpleSocle.centralizer_eq_bot {G : Type*} [Group G] {S : Subgroup G}
    (hS : S.IsAlmostSimpleSocle) : Subgroup.centralizer (S : Set G) = ⊥ := hS.2.2

/-- Group isomorphisms transport almost-simple socles to almost-simple socles. -/
theorem Subgroup.IsAlmostSimpleSocle.map_mulEquiv {G G' : Type*} [Group G] [Group G']
    {S : Subgroup G} (hS : S.IsAlmostSimpleSocle) (e : G ≃* G') :
    (S.map (e : G →* G')).IsAlmostSimpleSocle := by
  have := hS.isNonabelianSimple
  refine ⟨e.normal_map_iff.mpr hS.normal,
    Group.IsNonabelianSimple.of_mulEquiv (e.subgroupMap S), eq_bot_iff.mpr fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  have hx : x ∈ Subgroup.centralizer (S : Set G) := Subgroup.mem_centralizer_iff.mpr fun s hs ↦
    e.injective (by simpa only [map_mul] using
      Subgroup.mem_centralizer_iff.mp hy (e s) (Subgroup.mem_map_of_mem _ hs))
  rw [hS.centralizer_eq_bot, Subgroup.mem_bot] at hx; simp [hx]

/-- `S.map e` is an almost-simple socle of $G'$ iff $S$ is an almost-simple socle of $G$. -/
@[grind =]
theorem MulEquiv.isAlmostSimpleSocle_map_iff {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    {S : Subgroup G} : (S.map (e : G →* G')).IsAlmostSimpleSocle ↔ S.IsAlmostSimpleSocle :=
  ⟨fun h ↦ by
    have hsymm := h.map_mulEquiv e.symm
    have heq : (S.map (e : G →* G')).map (e.symm : G' →* G) = S := by ext x; simp
    rwa [heq] at hsymm, fun h ↦ h.map_mulEquiv e⟩

/-- A group $G$ is *almost simple* if it admits an almost-simple socle $S \le G$. -/
class Group.IsAlmostSimple (G : Type*) [Group G] : Prop where
  /-- Existence of an almost-simple socle $S \le G$. -/
  exists_isAlmostSimpleSocle : ∃ S : Subgroup G, S.IsAlmostSimpleSocle

/-- Characterization of `Group.IsAlmostSimple` via existence of an almost-simple socle. -/
@[simp, grind =]
theorem Group.isAlmostSimple_iff {G : Type*} [Group G] :
    Group.IsAlmostSimple G ↔ ∃ S : Subgroup G, S.IsAlmostSimpleSocle :=
  ⟨fun h ↦ h.exists_isAlmostSimpleSocle, fun h ↦ ⟨h⟩⟩

/-- Group isomorphisms preserve `Group.IsAlmostSimple`. -/
theorem Group.IsAlmostSimple.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [h : Group.IsAlmostSimple G₁] (e : G₁ ≃* G₂) : Group.IsAlmostSimple G₂ :=
  let ⟨S, hS⟩ := h.exists_isAlmostSimpleSocle; ⟨⟨S.map (e : G₁ →* G₂), hS.map_mulEquiv e⟩⟩

/-- Two isomorphic groups are simultaneously almost simple. -/
theorem MulEquiv.isAlmostSimple_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsAlmostSimple G₁ ↔ Group.IsAlmostSimple G₂ :=
  ⟨fun h ↦ @Group.IsAlmostSimple.of_mulEquiv _ _ _ _ h e,
    fun h ↦ @Group.IsAlmostSimple.of_mulEquiv _ _ _ _ h e.symm⟩

/-- In any nonabelian simple group $T$, $\top$ is an almost-simple socle. -/
theorem Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple (T : Type*) [Group T]
    [Group.IsNonabelianSimple T] : (⊤ : Subgroup T).IsAlmostSimpleSocle :=
  ⟨Subgroup.normal_top, Group.IsNonabelianSimple.of_mulEquiv Subgroup.topEquiv.symm, by
    rw [Subgroup.coe_top, Subgroup.centralizer_univ, Group.IsNonabelianSimple.center_eq_bot]⟩

/-- Every nonabelian simple group $T$ is almost simple, with socle $\top$. -/
theorem Group.IsAlmostSimple.of_isNonabelianSimple (T : Type*) [Group T]
    [Group.IsNonabelianSimple T] : Group.IsAlmostSimple T :=
  ⟨⟨⊤, Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple T⟩⟩

/-- Canonical conjugation homomorphism $\Theta_G \colon G \to \mathrm{Aut}(\mathrm{Soc}(G))$. -/
def Subgroup.socleConjHom (G : Type*) [Group G] : G →* MulAut (Subgroup.socle G) :=
  MulAut.conjNormal

/-- Definitional equality unfolding `Subgroup.socleConjHom`. -/
theorem Subgroup.socleConjHom_def (G : Type*) [Group G] :
    Subgroup.socleConjHom G = MulAut.conjNormal := rfl

/-- Action of `Subgroup.socleConjHom G g` on an element of $\mathrm{Soc}(G)$ by conjugation. -/
@[simp, grind =]
theorem Subgroup.socleConjHom_apply_coe {G : Type*} [Group G] (g : G) (x : Subgroup.socle G) :
    (Subgroup.socleConjHom G g x : G) = g * x * g⁻¹ := rfl

/-- The kernel of `Subgroup.socleConjHom G` equals $C_G(\mathrm{Soc}(G))$. -/
@[simp]
theorem Subgroup.ker_socleConjHom (G : Type*) [Group G] :
    (Subgroup.socleConjHom G).ker = Subgroup.centralizer (Subgroup.socle G : Set G) := by
  ext g; rw [MonoidHom.mem_ker, MulEquiv.ext_iff, Subgroup.mem_centralizer_iff]
  exact ⟨fun h x hx ↦ (mul_inv_eq_iff_eq_mul.mp (congrArg Subtype.val (h ⟨x, hx⟩))).symm,
    fun h ⟨x, hx⟩ ↦ Subtype.ext (mul_inv_eq_iff_eq_mul.mpr (h x hx).symm)⟩

namespace Subgroup.IsAlmostSimpleSocle
section Sandwich
variable {G : Type*} [Group G] {S : Subgroup G}

/-- If $G$ is almost simple with socle $S$, then $S$ is a minimal normal subgroup of $G$. -/
theorem isMinimalNormal (hS : S.IsAlmostSimpleSocle) : PaperLib.Subgroup.IsMinimalNormal S := by
  have := hS.normal; have := hS.isNonabelianSimple
  refine ⟨hS.normal, (Subgroup.nontrivial_iff_ne_bot S).mp inferInstance, fun K hK hKS ↦ ?_⟩
  have hKsub : (K.subgroupOf S).Normal := Subgroup.normal_subgroupOf
  rcases Subgroup.Normal.eq_bot_or_eq_top (K.subgroupOf S) with hbot | htop
  · left; rw [← Subgroup.map_subgroupOf_eq_of_le hKS, hbot, Subgroup.map_bot]
  · right
    rw [← Subgroup.map_subgroupOf_eq_of_le hKS, htop, Subgroup.map_top, Subgroup.range_subtype]

/-- Every nontrivial normal subgroup $N \trianglelefteq G$ contains an almost-simple socle $S$. -/
theorem le_of_normal_of_ne_bot (hS : S.IsAlmostSimpleSocle) {N : Subgroup G} [hN : N.Normal]
    (hne : N ≠ ⊥) : S ≤ N := by
  have := hS.normal
  rcases hS.isMinimalNormal.eq_bot_or_eq_self (Subgroup.normal_inf_normal N S) inf_le_right
    with hbot | heq
  · exfalso
    have hcomm : ⁅N, S⁆ = ⊥ := le_bot_iff.mp <| hbot ▸
      le_inf (Subgroup.commutator_le_left N S) (Subgroup.commutator_le_right N S)
    have hleC := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
    rw [hS.centralizer_eq_bot, le_bot_iff] at hleC; exact hne hleC
  · exact inf_eq_right.mp heq

/-- An almost-simple socle $S$ is the unique minimal normal subgroup of $G$. -/
theorem eq_of_isMinimalNormal (hS : S.IsAlmostSimpleSocle) {M : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M) : M = S := by
  have := hM.normal
  exact (hM.eq_bot_or_eq_self hS.normal (hS.le_of_normal_of_ne_bot hM.ne_bot)).resolve_left
    hS.isMinimalNormal.ne_bot |>.symm

/-- If $G$ is almost simple with socle $S$, then $\mathrm{Soc}(G) = S$. -/
theorem socle_eq (hS : S.IsAlmostSimpleSocle) : Subgroup.socle G = S :=
  have := hS.normal
  have := hS.isNonabelianSimple.toIsSimpleGroup
  Subgroup.socle_eq_of_centralizer_eq_bot hS.centralizer_eq_bot

/-- Conjugation homomorphism $\theta \colon G \to \mathrm{Aut}(S)$ on an almost-simple socle $S$. -/
def conjHom (hS : S.IsAlmostSimpleSocle) : G →* MulAut S := @MulAut.conjNormal G _ S hS.normal

/-- Definitional equality unfolding `Subgroup.IsAlmostSimpleSocle.conjHom`. -/
theorem conjHom_def (hS : S.IsAlmostSimpleSocle) :
    hS.conjHom = @MulAut.conjNormal G _ S hS.normal := rfl

/-- Action of `hS.conjHom g` on an element of $S$ by conjugation. -/
@[simp, grind =]
theorem conjHom_apply_coe (hS : S.IsAlmostSimpleSocle) (g : G) (s : S) :
    (hS.conjHom g s : G) = g * s * g⁻¹ := rfl

/-- Conjugation $\theta \colon G \to \mathrm{Aut}(S)$ on an almost-simple socle $S$ is injective. -/
theorem conjHom_injective (hS : S.IsAlmostSimpleSocle) : Function.Injective hS.conjHom := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, ← hS.centralizer_eq_bot]
  refine fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun s hs ↦ ?_
  have hgs : g * s * g⁻¹ = s := by
    change (hS.conjHom g ⟨s, hs⟩ : G) = s; rw [MonoidHom.mem_ker.mp hg]; rfl
  exact (mul_inv_eq_iff_eq_mul.mp hgs).symm

/-- Under $\theta \colon G \to \mathrm{Aut}(S)$, the socle $S$ maps onto $\mathrm{Inn}(S)$. -/
@[simp]
theorem map_conjHom_self (hS : S.IsAlmostSimpleSocle) : S.map hS.conjHom = MulAut.innerAut S := by
  let _ := hS.normal; ext φ; rw [Subgroup.mem_map, MulAut.mem_innerAut_iff]
  exact ⟨fun ⟨g, hg, hφ⟩ ↦ ⟨⟨g, hg⟩, (MulAut.conjNormal_val (h := ⟨g, hg⟩)).symm.trans hφ⟩,
    fun ⟨s, hs⟩ ↦ ⟨s.val, s.property, (MulAut.conjNormal_val (h := s)).trans hs⟩⟩

/-- **Automorphism sandwich inclusion**: $\mathrm{Inn}(S) \le \theta(G) \le \mathrm{Aut}(S)$. -/
theorem innerAut_le_range_conjHom (hS : S.IsAlmostSimpleSocle) :
    MulAut.innerAut S ≤ hS.conjHom.range := by
  rw [← hS.map_conjHom_self, MonoidHom.range_eq_map]; exact Subgroup.map_mono le_top

/-- Canonical isomorphism $S \simeq \mathrm{Inn}(S)$ on an almost-simple socle $S$. -/
noncomputable def mulEquivInnerAut (hS : S.IsAlmostSimpleSocle) : S ≃* MulAut.innerAut S :=
  QuotientGroup.quotientBot.symm.trans <|
    (QuotientGroup.quotientMulEquivOfEq
      (@Group.IsNonabelianSimple.center_eq_bot S _ hS.isNonabelianSimple).symm).trans
        (MulAut.quotientCenterMulEquivInnerAut S)

/-- Evaluation of `hS.mulEquivInnerAut` on $s \in S$ as inner conjugation. -/
@[simp]
theorem mulEquivInnerAut_apply_coe (hS : S.IsAlmostSimpleSocle) (s : S) :
    (hS.mulEquivInnerAut s : MulAut S) = MulAut.conj s := rfl

/-- Canonical homomorphism $G / S \to \mathrm{Out}(S)$ induced by conjugation on $S$. -/
def quotientToOutAut [S.Normal] (hS : S.IsAlmostSimpleSocle) : G ⧸ S →* MulAut.OutAut S :=
  QuotientGroup.lift S ((MulAut.outAutMk S).comp hS.conjHom) fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    change MulAut.outAutMk S (MulAut.conjNormal x) = 1
    rw [MulAut.conjNormal_val (h := ⟨x, hx⟩), MulAut.outAutMk_conj]

/-- Evaluation of `hS.quotientToOutAut` on a coset in $G / S$. -/
@[simp]
theorem quotientToOutAut_mk [S.Normal] (hS : S.IsAlmostSimpleSocle) (g : G) :
    hS.quotientToOutAut (g : G ⧸ S) = MulAut.outAutMk S (hS.conjHom g) := rfl

/-- The induced homomorphism $G / S \hookrightarrow \mathrm{Out}(S)$ is injective. -/
theorem quotientToOutAut_injective [S.Normal] (hS : S.IsAlmostSimpleSocle) :
    Function.Injective hS.quotientToOutAut := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro q hq
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [MonoidHom.mem_ker, hS.quotientToOutAut_mk, ← MonoidHom.mem_ker, MulAut.ker_outAutMk,
    ← hS.map_conjHom_self, Subgroup.mem_map] at hq
  obtain ⟨s, hs, hgs⟩ := hq
  have hg_eq : g = s := hS.conjHom_injective hgs.symm
  subst hg_eq; rwa [Subgroup.mem_bot, QuotientGroup.eq_one_iff]

/-- Every group $G$ admitting an almost-simple socle $S$ is non-solvable. -/
theorem not_isSolvable (hS : S.IsAlmostSimpleSocle) : ¬ Group.IsSolvable G := by
  have := hS.isNonabelianSimple
  exact fun _ ↦ Group.IsNonabelianSimple.not_isSolvable (T := S) inferInstance

/-- In any finite almost simple group $G$ with socle $S$, $\mathrm{Sol}(G) = \bot$. -/
theorem solvableRadical_eq_bot [Finite G] (hS : S.IsAlmostSimpleSocle) :
    Subgroup.solvableRadical G = ⊥ := by
  have := hS.isNonabelianSimple; by_contra hne
  exact Group.IsNonabelianSimple.not_isSolvable (Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective (hS.le_of_normal_of_ne_bot hne)))

/-- In an almost simple group $G$ with socle $S$, $|S| = |\mathrm{Soc}(G)|$ divides $|G|$. -/
theorem natCard_dvd (hS : S.IsAlmostSimpleSocle) : Nat.card S ∣ Nat.card G := by
  rw [← hS.socle_eq]; exact Subgroup.card_subgroup_dvd_card _

/-- In an almost simple group $G$ with socle $S$, $|G|$ divides $|\mathrm{Aut}(S)|$. -/
theorem natCard_dvd_natCard_mulAut (hS : S.IsAlmostSimpleSocle) :
    Nat.card G ∣ Nat.card (MulAut S) := by
  rw [Nat.card_congr (Equiv.ofInjective hS.conjHom hS.conjHom_injective)]
  exact Subgroup.card_subgroup_dvd_card hS.conjHom.range

end Sandwich
end Subgroup.IsAlmostSimpleSocle

/-- $G$ is almost simple iff $\mathrm{Soc}(G)$ satisfies `Subgroup.IsAlmostSimpleSocle`. -/
theorem Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle {G : Type*} [Group G] :
    Group.IsAlmostSimple G ↔ (Subgroup.socle G).IsAlmostSimpleSocle :=
  ⟨fun ⟨⟨_, hS⟩⟩ ↦ hS.socle_eq ▸ hS, fun h ↦ ⟨⟨Subgroup.socle G, h⟩⟩⟩

section ConverseSandwich
variable {T : Type*} [Group T] [Group.IsNonabelianSimple T]

/-- If $\mathrm{Inn}(T) \le A \le \mathrm{Aut}(T)$, $\mathrm{Inn}(T) \le A$ is isomorphic to $T$. -/
noncomputable def MulAut.innerAutSubgroupOfMulEquiv {A : Subgroup (MulAut T)}
    (hA : MulAut.innerAut T ≤ A) : ↥((MulAut.innerAut T).subgroupOf A) ≃* T :=
  (Subgroup.subgroupOfEquivOfLe hA).trans <|
    (MulAut.quotientCenterMulEquivInnerAut T).symm.trans <|
      (QuotientGroup.quotientMulEquivOfEq Group.IsNonabelianSimple.center_eq_bot).trans
        QuotientGroup.quotientBot

/-- Evaluation of the inverse of `MulAut.innerAutSubgroupOfMulEquiv` as inner conjugation. -/
@[simp]
theorem MulAut.innerAutSubgroupOfMulEquiv_symm_apply_coe {A : Subgroup (MulAut T)}
    (hA : MulAut.innerAut T ≤ A) (t : T) :
    (((MulAut.innerAutSubgroupOfMulEquiv hA).symm t : A) : MulAut T) = MulAut.conj t := rfl

/-- **Converse sandwich theorem**: for $\mathrm{Inn}(T) \le A \le \mathrm{Aut}(T)$, $A$ is almost
simple with socle $\mathrm{Inn}(T)$. -/
theorem MulAut.isAlmostSimpleSocle_innerAut_subgroupOf {A : Subgroup (MulAut T)}
    (hA : MulAut.innerAut T ≤ A) : ((MulAut.innerAut T).subgroupOf A).IsAlmostSimpleSocle := by
  refine ⟨Subgroup.normal_subgroupOf,
    Group.IsNonabelianSimple.of_mulEquiv (MulAut.innerAutSubgroupOfMulEquiv hA).symm,
    eq_bot_iff.mpr fun ⟨α, hα⟩ hcent_α ↦ Subgroup.mem_bot.mpr <| Subtype.ext <| ?_⟩
  ext t
  have hcomm : MulAut.conj t * α = α * MulAut.conj t :=
    congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp hcent_α)
      ⟨MulAut.conj t, hA ⟨t, rfl⟩⟩ (Subgroup.mem_subgroupOf.mpr ⟨t, rfl⟩))
  have hconj_eq : MulAut.conj (α t) = MulAut.conj t := by
    rw [← MulAut.mul_conj_mul_inv α t, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hmem_ker : t⁻¹ * α t ∈ (MulAut.conj (G := T)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hconj_eq, inv_mul_cancel]
  rw [MulAut.ker_conj_eq_center, Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot,
    inv_mul_eq_one] at hmem_ker
  exact hmem_ker.symm

/-- Every subgroup $A \le \mathrm{Aut}(T)$ containing $\mathrm{Inn}(T)$ is almost simple. -/
theorem MulAut.isAlmostSimple_of_innerAut_le {A : Subgroup (MulAut T)}
    (hA : MulAut.innerAut T ≤ A) : Group.IsAlmostSimple A :=
  ⟨⟨(MulAut.innerAut T).subgroupOf A, MulAut.isAlmostSimpleSocle_innerAut_subgroupOf hA⟩⟩

variable (T) in
/-- For nonabelian simple $T$, $\mathrm{Inn}(T)$ is an almost-simple socle of $\mathrm{Aut}(T)$. -/
theorem MulAut.isAlmostSimpleSocle_innerAut : (MulAut.innerAut T).IsAlmostSimpleSocle := by
  let eTop : ↥(⊤ : Subgroup (MulAut T)) ≃* MulAut T := Subgroup.topEquiv
  have hmap :=
    (MulAut.isAlmostSimpleSocle_innerAut_subgroupOf (T := T) (A := ⊤) le_top).map_mulEquiv eTop
  have heq : ((MulAut.innerAut T).subgroupOf ⊤).map
      (eTop : ↥(⊤ : Subgroup (MulAut T)) →* MulAut T) = MulAut.innerAut T := by
    ext φ; exact ⟨fun ⟨⟨_, _⟩, hψ, hφ⟩ ↦ hφ ▸ hψ, fun hφ ↦ ⟨⟨φ, Subgroup.mem_top φ⟩, hφ, rfl⟩⟩
  rwa [heq] at hmap

namespace MulAut

variable (T) in
/-- The automorphism group $\mathrm{Aut}(T)$ of any nonabelian simple group $T$ is almost simple. -/
instance instIsAlmostSimple : Group.IsAlmostSimple (MulAut T) :=
  ⟨⟨innerAut T, isAlmostSimpleSocle_innerAut T⟩⟩

end MulAut

end ConverseSandwich

namespace Group.IsAlmostSimple
section AlmostSimpleProps
variable {G : Type*} [Group G] [Group.IsAlmostSimple G]
/-- Every almost simple group is non-solvable. -/
theorem not_isSolvable : ¬ Group.IsSolvable G :=
  (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp ‹_›).not_isSolvable

/-- Every finite almost simple group has trivial solvable radical ($\mathrm{Sol}(G) = \bot$). -/
@[simp]
theorem solvableRadical_eq_bot [Finite G] : Subgroup.solvableRadical G = ⊥ :=
  (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp ‹_›).solvableRadical_eq_bot

/-- In any almost simple group $G$, $|\mathrm{Soc}(G)|$ divides $|G|$. -/
theorem natCard_socle_dvd : Nat.card (Subgroup.socle G) ∣ Nat.card G :=
  (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp ‹_›).natCard_dvd

/-- In any almost simple group $G$, $|G|$ divides $|\mathrm{Aut}(\mathrm{Soc}(G))|$. -/
theorem natCard_dvd_natCard_mulAut_socle :
    Nat.card G ∣ Nat.card (MulAut (Subgroup.socle G)) :=
  (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp ‹_›).natCard_dvd_natCard_mulAut
end AlmostSimpleProps
end Group.IsAlmostSimple

end AlmostSimple

section ConcreteWitnesses

namespace Group

/-- The alternating group $A_5$ on $5$ letters is a nonabelian simple group. -/
instance instIsNonabelianSimpleAlternatingGroupFinFive :
    IsNonabelianSimple (alternatingGroup (Fin 5)) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact ⟨fun hc ↦ by
    have hle := alternatingGroup.isMulCommutative_iff_card_le_three.mp hc; simp at hle⟩

end Group

/-- In $A_5$, the top subgroup $\top$ is an almost-simple socle. -/
theorem Subgroup.isAlmostSimpleSocle_top_alternatingGroup_fin_five :
    (⊤ : Subgroup (alternatingGroup (Fin 5))).IsAlmostSimpleSocle :=
  Subgroup.isAlmostSimpleSocle_top_of_isNonabelianSimple _

namespace Group

/-- The alternating group $A_5$ is an almost simple group. -/
instance instIsAlmostSimpleAlternatingGroupFinFive :
    IsAlmostSimple (alternatingGroup (Fin 5)) := IsAlmostSimple.of_isNonabelianSimple _

end Group

/-- The socle of $A_5$ is the full group $\top$. -/
@[simp]
theorem Subgroup.socle_alternatingGroup_fin_five :
    Subgroup.socle (alternatingGroup (Fin 5)) = ⊤ :=
  Subgroup.isAlmostSimpleSocle_top_alternatingGroup_fin_five.socle_eq

/-- In $\mathrm{Sym}(5)$, the alternating subgroup $A_5$ is an almost-simple socle. -/
theorem Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five :
    (alternatingGroup (Fin 5)).IsAlmostSimpleSocle := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  by_contra hne
  have hle : alternatingGroup (Fin 5) ≤
      Subgroup.centralizer (alternatingGroup (Fin 5) : Set (Equiv.Perm (Fin 5))) :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simp) ((Subgroup.nontrivial_iff_ne_bot _).mpr hne)
  exact Group.IsNonabelianSimple.not_isMulCommutative (G := alternatingGroup (Fin 5)) <|
    .of_comm fun a b ↦ Subtype.ext ((Subgroup.mem_centralizer_iff.mp
        (hle b.property)) a.val a.property)

namespace Group

/-- The symmetric group $\mathrm{Sym}(5)$ is an almost simple group. -/
instance instIsAlmostSimplePermFinFive : IsAlmostSimple (Equiv.Perm (Fin 5)) :=
  ⟨⟨alternatingGroup (Fin 5), Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five⟩⟩

end Group

/-- The socle of $\mathrm{Sym}(5)$ is the alternating group $A_5$. -/
@[simp]
theorem Subgroup.socle_perm_fin_five :
    Subgroup.socle (Equiv.Perm (Fin 5)) = alternatingGroup (Fin 5) :=
  Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.socle_eq

/-- The symmetric group $\mathrm{Sym}(5)$ is not a simple group. -/
theorem Equiv.Perm.not_isSimpleGroup_fin_five : ¬ IsSimpleGroup (Equiv.Perm (Fin 5)) := fun _ ↦
  (Subgroup.Normal.eq_bot_or_eq_top (alternatingGroup (Fin 5))).elim
    Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five.isMinimalNormal.ne_bot fun htop ↦ by
      have hidx := congrArg Subgroup.index htop
      rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

/-- The symmetric group $\mathrm{Sym}(5)$ is not quasisimple. -/
theorem Equiv.Perm.not_isQuasisimple_fin_five : ¬ Group.IsQuasisimple (Equiv.Perm (Fin 5)) := by
  intro hQ
  have htop : commutator (Equiv.Perm (Fin 5)) = ⊤ := hQ.isPerfect.commutator_eq_top
  rw [alternatingGroup.commutator_perm_eq (by simp)] at htop
  have hidx := congrArg Subgroup.index htop
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is prime-order cyclic simple. -/
theorem Group.isPrimeCyclicSimple_multiplicative_zmod_two :
    Group.IsPrimeCyclicSimple (Multiplicative (ZMod 2)) := ⟨2, Nat.prime_two, ⟨MulEquiv.refl _⟩⟩

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not a nonabelian simple group. -/
theorem Group.not_isNonabelianSimple_multiplicative_zmod_two :
    ¬ Group.IsNonabelianSimple (Multiplicative (ZMod 2)) :=
  fun h ↦ h.not_isMulCommutative inferInstance

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not a perfect group. -/
theorem Group.not_isPerfect_multiplicative_zmod_two :
    ¬ Group.IsPerfect (Multiplicative (ZMod 2)) :=
  have := Group.isPrimeCyclicSimple_multiplicative_zmod_two.isSimpleGroup.toNontrivial
  fun _ ↦ Group.IsPerfect.not_isMulCommutative (Multiplicative (ZMod 2)) inferInstance

/-- $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ is not an almost simple group. -/
theorem Group.not_isAlmostSimple_multiplicative_zmod_two :
    ¬ Group.IsAlmostSimple (Multiplicative (ZMod 2)) :=
  fun _ ↦ Group.IsAlmostSimple.not_isSolvable (G := Multiplicative (ZMod 2)) inferInstance

/-- The socle of $\mathrm{Sym}(3)$ is the alternating subgroup $A_3$. -/
@[simp]
theorem Subgroup.socle_perm_fin_three :
    Subgroup.socle (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) := by
  refine le_antisymm (Subgroup.socle_le_iff.mpr fun M hM ↦ ?_)
    (Subgroup.le_socle_of_isMinimalNormal
      PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three)
  have := hM.normal
  have hMA : (M ⊓ alternatingGroup (Fin 3)).Normal := Subgroup.normal_inf_normal M _
  rcases PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.eq_bot_or_eq_self hMA
      inf_le_right
    with hbot | heq
  · exfalso
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcomm : ⁅M, (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ ≤ M ⊓ alternatingGroup (Fin 3) :=
      le_inf (Subgroup.commutator_le_left M ⊤) <| (Subgroup.commutator_mono le_top le_top).trans <|
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
          (isCyclic_of_prime_card alternatingGroup.index_eq_two).isMulCommutative
    rw [hbot, le_bot_iff, Subgroup.commutator_top_right_eq_bot_iff_le_center] at hcomm
    obtain ⟨g, hgM, hg1⟩ := M.bot_or_exists_ne_one.resolve_left hM.ne_bot
    have hno : ∀ σ : Equiv.Perm (Fin 3), Equiv.swap 0 1 * σ = σ * Equiv.swap 0 1 →
        Equiv.swap 0 2 * σ = σ * Equiv.swap 0 2 → σ = 1 := by decide
    exact hg1 (hno g (Subgroup.mem_center_iff.mp (hcomm hgM) _)
      (Subgroup.mem_center_iff.mp (hcomm hgM) _))
  · have hne : M ⊓ alternatingGroup (Fin 3) ≠ ⊥ := by
      rw [heq]; exact PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.ne_bot
    exact inf_eq_left.mp ((hM.eq_bot_or_eq hMA inf_le_left).resolve_left hne)

namespace Subgroup

/-- The socle $\mathrm{Soc}(\mathrm{Sym}(3)) = A_3$ of $\mathrm{Sym}(3)$ is commutative. -/
instance instIsMulCommutativeSoclePermFinThree :
    IsMulCommutative (socle (Equiv.Perm (Fin 3))) :=
  have := alternatingGroup.isMulCommutative_of_card_le_three (α := Fin 3) (by simp)
  let e := MulEquiv.subgroupCongr socle_perm_fin_three
  .of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])

end Subgroup
/-- The symmetric group $\mathrm{Sym}(3)$ is not a simple group. -/
theorem Equiv.Perm.not_isSimpleGroup_fin_three : ¬ IsSimpleGroup (Equiv.Perm (Fin 3)) := fun _ ↦
  (Subgroup.Normal.eq_bot_or_eq_top (alternatingGroup (Fin 3))).elim
    PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three.ne_bot fun htop ↦ by
      have hidx := congrArg Subgroup.index htop
      rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

/-- The symmetric group $\mathrm{Sym}(3)$ is not quasisimple. -/
theorem Equiv.Perm.not_isQuasisimple_fin_three : ¬ Group.IsQuasisimple (Equiv.Perm (Fin 3)) :=
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨1, Equiv.swap 0 1, by decide⟩
  have hsolv := Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  fun hQ ↦ @Group.IsPerfect.not_isSolvable _ _ hnt hQ.isPerfect hsolv

/-- The symmetric group $\mathrm{Sym}(3)$ is not almost simple. -/
theorem Equiv.Perm.not_isAlmostSimple_fin_three : ¬ Group.IsAlmostSimple (Equiv.Perm (Fin 3)) :=
  have hsolv := Subgroup.solvableRadical_eq_top_iff.mp Subgroup.solvableRadical_perm_fin_three
  fun _ ↦ Group.IsAlmostSimple.not_isSolvable hsolv

/-- The alternating group $A_4$ is not simple. -/
theorem alternatingGroup.not_isSimpleGroup_fin_four :
    ¬ IsSimpleGroup (alternatingGroup (Fin 4)) := by
  intro _
  have hcard : Nat.card (Fin 4) = 4 := by simp
  have hVcard := alternatingGroup.kleinFour_card_of_card_eq_four hcard
  rcases (alternatingGroup.normal_kleinFour hcard).eq_bot_or_eq_top with hbot | htop
  · rw [hbot, Subgroup.card_bot] at hVcard; omega
  · rw [htop, Subgroup.card_top, alternatingGroup.card_of_card_eq_four hcard] at hVcard; omega

/-- In $A_4$, the Klein four-subgroup $V_4$ is a minimal normal subgroup. -/
theorem Subgroup.isMinimalNormal_kleinFour_fin_four :
    PaperLib.Subgroup.IsMinimalNormal (alternatingGroup.kleinFour (Fin 4)) := by
  have hcard : Nat.card (Fin 4) = 4 := by simp
  have hVcard := alternatingGroup.kleinFour_card_of_card_eq_four hcard
  refine ⟨alternatingGroup.normal_kleinFour hcard,
    fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hVcard; omega, fun K hK hKV ↦ ?_⟩
  refine (em (K = ⊥)).imp_right fun hKbot ↦ Subgroup.eq_of_le_of_card_ge hKV ?_
  rw [hVcard]; by_contra hlt
  have hdvd : Nat.card K ∣ 4 := by have h := Subgroup.card_dvd_of_le hKV; rwa [hVcard] at h
  have hK1 : Nat.card K ≠ 1 := by rwa [ne_eq, Subgroup.card_eq_one]
  have hK2 : Nat.card K = 2 := by
    have := Nat.card_pos (α := K); have : Nat.card K ≤ 3 := by omega
    interval_cases hck : Nat.card K <;> omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hkK, hk1⟩ := K.bot_or_exists_ne_one.resolve_left hKbot
  have hKzpow := zpowers_eq_top_of_prime_card hK2 (g := (⟨k, hkK⟩ : K)) (Subtype.coe_ne_coe.mp hk1)
  have hsq : (⟨k, hkK⟩ : K) ^ (2 : ℤ) = 1 := by
    let _ := Fintype.ofFinite K
    exact_mod_cast (hK2.symm.trans Nat.card_eq_fintype_card) ▸ pow_card_eq_one
  have hK_two : ∀ x ∈ K, x = 1 ∨ x = k := fun x hx ↦ by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hKzpow ▸ Subgroup.mem_top (⟨x, hx⟩ : K))
    have hx_eq : (⟨x, hx⟩ : K) = (⟨k, hkK⟩ : K) ^ (n % 2) := by
      conv_lhs => rw [← hn, show n = 2 * (n / 2) + n % 2 by omega]
      rw [zpow_add, zpow_mul, hsq, one_zpow, one_mul]
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · rw [h0, zpow_zero] at hx_eq; exact Or.inl (congrArg Subtype.val hx_eq)
    · rw [h1, zpow_one] at hx_eq; exact Or.inr (congrArg Subtype.val hx_eq)
  have hcent : k ∈ Subgroup.center (alternatingGroup (Fin 4)) :=
    Subgroup.mem_center_iff.mpr fun g ↦ (hK_two (g * k * g⁻¹) (hK.conj_mem k hkK g)).elim
      (fun h1 ↦ (hk1 <| by simpa [mul_assoc] using congrArg (fun y ↦ g⁻¹ * y * g) h1).elim)
      mul_inv_eq_iff_eq_mul.mp
  rw [alternatingGroup.center_eq_bot hcard.ge, Subgroup.mem_bot] at hcent; exact hk1 hcent

/-- The Klein four-subgroup $V_4$ is the unique minimal normal subgroup of $A_4$. -/
theorem Subgroup.eq_kleinFour_of_isMinimalNormal_fin_four
    {M : Subgroup (alternatingGroup (Fin 4))} (hM : PaperLib.Subgroup.IsMinimalNormal M) :
    M = alternatingGroup.kleinFour (Fin 4) := by
  have := hM.normal; have := alternatingGroup.normal_kleinFour (α := Fin 4) (by simp)
  let κ := TauCeti.alternatingGroupFourZModThreeHom
  have hmap_norm :=
    Subgroup.Normal.map hM.normal κ TauCeti.alternatingGroupFourZModThreeHom_surjective
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsSimpleGroup (Multiplicative (ZMod 3)) := isSimpleGroup_of_prime_card <| by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rcases hmap_norm.eq_bot_or_eq_top with hbot | htop
  · rw [Subgroup.map_eq_bot_iff, TauCeti.ker_alternatingGroupFourZModThreeHom] at hbot
    exact (Subgroup.isMinimalNormal_kleinFour_fin_four.eq_bot_or_eq_self
      hM.normal hbot).resolve_left hM.ne_bot
  · exfalso
    have hMV := Subgroup.normal_inf_normal M (alternatingGroup.kleinFour (Fin 4))
    rcases hM.eq_bot_or_eq_self hMV inf_le_left with hinf_bot | hinf_eq
    · have hcomm_le : ⁅M, (⊤ : Subgroup (alternatingGroup (Fin 4)))⁆ ≤
          M ⊓ alternatingGroup.kleinFour (Fin 4) :=
        le_inf (Subgroup.commutator_le_left M ⊤) <|
          alternatingGroup.kleinFour_eq_commutator (α := Fin 4) (by simp) ▸
            Subgroup.commutator_mono le_top le_top
      rw [hinf_bot, le_bot_iff, Subgroup.commutator_top_right_eq_bot_iff_le_center,
        alternatingGroup.center_eq_bot (by simp), le_bot_iff] at hcomm_le
      exact hM.ne_bot hcomm_le
    · have hMV : M ≤ alternatingGroup.kleinFour (Fin 4) := inf_eq_left.mp hinf_eq
      rw [← TauCeti.ker_alternatingGroupFourZModThreeHom, ← Subgroup.map_eq_bot_iff] at hMV
      exact top_ne_bot (htop.symm.trans hMV)

/-- The socle of $A_4$ equals its Klein four-subgroup $V_4$. -/
@[simp]
theorem Subgroup.socle_alternatingGroup_fin_four :
    Subgroup.socle (alternatingGroup (Fin 4)) = alternatingGroup.kleinFour (Fin 4) :=
  le_antisymm (Subgroup.socle_le_iff.mpr fun _ hM ↦
      (Subgroup.eq_kleinFour_of_isMinimalNormal_fin_four
        (isMinimalNormal_iff_paperLib.mp hM)).le)
    (Subgroup.le_socle_of_isMinimalNormal Subgroup.isMinimalNormal_kleinFour_fin_four)

/-- The Klein four-subgroup $V_4 \le A_4$ is characteristically simple (though not simple). -/
theorem Group.isCharacteristicallySimple_kleinFour_fin_four :
    Group.IsCharacteristicallySimple (alternatingGroup.kleinFour (Fin 4)) :=
  Subgroup.isMinimalNormal_kleinFour_fin_four.isCharacteristicallySimple

/-- $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ is nontrivial and not characteristically
simple. -/
theorem Group.not_isCharacteristicallySimple_multiplicative_zmod_four :
    Nontrivial (Multiplicative (ZMod 4)) ∧
      ¬ Group.IsCharacteristicallySimple (Multiplicative (ZMod 4)) := by
  refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩, fun hcs ↦ ?_⟩
  let C : Subgroup (Multiplicative (ZMod 4)) := (powMonoidHom 2).ker
  have hC : C.Characteristic := Subgroup.characteristic_iff_comap_le.mpr fun φ x hx ↦ by
    change φ x ^ 2 = 1 at hx; change x ^ 2 = 1
    exact φ.injective ((map_pow φ x 2).trans (hx.trans (map_one φ).symm))
  rcases hcs.eq_bot_or_eq_top_of_characteristic C hC with hbot | htop
  · have hg1 : Multiplicative.ofAdd (2 : ZMod 4) = 1 :=
      Subgroup.mem_bot.mp (hbot ▸ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ∈ C))
    revert hg1; decide
  · have h1C : Multiplicative.ofAdd (1 : ZMod 4) ∈ C := htop.symm ▸ Subgroup.mem_top _
    revert h1C; decide

end ConcreteWitnesses
