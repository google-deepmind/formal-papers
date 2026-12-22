module

public import Mathlib.GroupTheory.Frattini

import PaperLib.GroupTheory.Finite.Carter
import PaperLib.GroupTheory.Finite.Hall.Solvable
import PaperLib.GroupTheory.PGroup.Frattini

/-!
# Minimal Non-Nilpotent (Schmidt) Groups: Solvability and Sylow Structure

This module defines minimal non-nilpotent groups (`PaperLib.Group.IsSchmidtGroup`)—groups that are
not nilpotent while every proper subgroup is nilpotent—and proves their permanence properties,
central-quotient preservation, existence inside finite non-nilpotent groups, elementary solvability
via maximal-subgroup intersections and disjoint conjugate counting (without Burnside's $p^a q^b$
theorem), and Schmidt's Sylow and commutator structure theorem (Schmidt 1924, Iwasawa 1941,
Golfand 1948), under standard Lean axioms.

## Main definitions

- `PaperLib.Group.IsSchmidtGroup`: predicate for minimal non-nilpotent (Schmidt) groups.

## Main results

- `PaperLib.Group.isSchmidtGroup_iff`, `PaperLib.Group.IsSchmidtGroup.not_isNilpotent`,
  `PaperLib.Group.IsSchmidtGroup.isNilpotent_of_lt_top`: definitional characterization and
  projections.
- `PaperLib.MulEquiv.isSchmidtGroup_iff`, `PaperLib.Group.IsSchmidtGroup.of_mulEquiv`:
  invariance under multiplicative group isomorphisms.
- `PaperLib.Group.IsSchmidtGroup.nontrivial`,
  `PaperLib.Group.IsSchmidtGroup.not_isMulCommutative`,
  `PaperLib.Group.IsSchmidtGroup.not_isCyclic`, `PaperLib.Group.IsSchmidtGroup.not_isPGroup`:
  elementary exclusions.
- `PaperLib.Group.IsSchmidtGroup.quotient_center`,
  `PaperLib.Group.exists_isSchmidtGroup_subgroup_of_not_isNilpotent`: central-quotient preservation
  and existence of Schmidt subgroups in finite non-nilpotent groups.
- `PaperLib.Group.IsSchmidtGroup.exists_normal_proper_nontrivial`,
  `PaperLib.Group.IsSchmidtGroup.isSolvable`: elementary existence of nontrivial proper normal
  subgroups and solvability.
- `PaperLib.Group.IsSchmidtGroup.exists_sylow_structure`,
  `PaperLib.Group.IsSchmidtGroup.sylow_structure_of_normal`: Schmidt's Sylow and commutator
  structure theorem.

## References

- A. Ballester-Bolinches, R. Esteban-Romero, and D. J. S. Robinson, *On finite minimal
  non-nilpotent groups*, Proc. Amer. Math. Soc. 133 (2005), 3455–3462,
  `doi:10.1090/s0002-9939-05-07996-7`.
- D. Gorenstein, *Finite Groups*, 2nd ed., AMS Chelsea Publishing, 2007, ISBN 978-0-8218-4342-0.
- B. Huppert, *Endliche Gruppen I*, Grundlehren der mathematischen Wissenschaften 134,
  Springer-Verlag, Berlin, 1967, `doi:10.1007/978-3-642-64981-3`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer-Verlag, New York, 1996, `doi:10.1007/978-1-4419-8594-1`.
* Marius Tărnăuceanu, *On a group-theoretical generalization of the Euler's totient function*,
  arXiv:2110.13320 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise IsMulCommutative

namespace PaperLib

/-! ### 1. Definition, Permanence Properties, Central Quotients, and Minimal Subgroups -/

section BasicDefs

/-- A group `G` is a *Schmidt group* (or *minimal non-nilpotent group*) if `G` is not nilpotent and
every proper subgroup `H < ⊤` of `G` is nilpotent. -/
@[expose]
def Group.IsSchmidtGroup (G : Type*) [Group G] : Prop :=
  ¬ Group.IsNilpotent G ∧ ∀ H : Subgroup G, H < ⊤ → Group.IsNilpotent H

/-- Logical characterization of `PaperLib.Group.IsSchmidtGroup` as non-nilpotency together with
nilpotency of all proper subgroups. -/
@[grind =]
theorem Group.isSchmidtGroup_iff {G : Type*} [Group G] :
    Group.IsSchmidtGroup G ↔
      ¬ Group.IsNilpotent G ∧ ∀ H : Subgroup G, H < ⊤ → Group.IsNilpotent H := Iff.rfl

/-- A Schmidt group is not nilpotent. -/
theorem Group.IsSchmidtGroup.not_isNilpotent {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) : ¬ Group.IsNilpotent G := hG.1

/-- Every proper subgroup `H < ⊤` of a Schmidt group `G` is nilpotent. -/
theorem Group.IsSchmidtGroup.isNilpotent_of_lt_top {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) {H : Subgroup G} (hH : H < ⊤) : Group.IsNilpotent H :=
  hG.2 H hH

private lemma isNilpotent_congr_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsNilpotent G₁ ↔ Group.IsNilpotent G₂ :=
  ⟨fun _ ↦ Group.nilpotent_of_surjective e.toMonoidHom e.surjective,
    fun _ ↦ Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Transport of `Group.IsSchmidtGroup` along a multiplicative isomorphism `G₁ ≃* G₂`. -/
theorem Group.IsSchmidtGroup.of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (hG : Group.IsSchmidtGroup G₁) (e : G₁ ≃* G₂) : Group.IsSchmidtGroup G₂ := by
  let f : G₁ →* G₂ := e.toMonoidHom
  have hf : Function.Surjective f := e.surjective
  refine ⟨fun hnil ↦ hG.not_isNilpotent ((isNilpotent_congr_mulEquiv e).mpr hnil), fun H hH ↦ ?_⟩
  have hlt : H.comap f < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hH.ne <| by
    rw [← Subgroup.map_comap_eq_self_of_surjective hf H, htop, Subgroup.map_top_of_surjective f hf]
  have : Group.IsNilpotent ↥(H.comap f) := hG.isNilpotent_of_lt_top hlt
  let ψ : ↥(H.comap f) →* ↥H := (f.comp (H.comap f).subtype).codRestrict H fun x ↦ x.property
  exact Group.nilpotent_of_surjective ψ fun ⟨y, hy⟩ ↦
    ⟨⟨e.symm y, by simpa [f] using hy⟩, Subtype.ext (e.apply_symm_apply y)⟩

/-- Group isomorphisms preserve and reflect `Group.IsSchmidtGroup`. -/
theorem MulEquiv.isSchmidtGroup_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Group.IsSchmidtGroup G₁ ↔ Group.IsSchmidtGroup G₂ :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every Schmidt group is nontrivial. -/
theorem Group.IsSchmidtGroup.nontrivial {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) : Nontrivial G := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hG.not_isNilpotent inferInstance

/-- Every Schmidt group is non-commutative. -/
theorem Group.IsSchmidtGroup.not_isMulCommutative {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) : ¬ IsMulCommutative G := fun _ ↦ by
  have : Subsingleton (G ⧸ Subgroup.center G) := ⟨Quotient.ind₂ fun a b ↦
    QuotientGroup.eq.mpr (Subgroup.mem_center_iff.mpr fun g ↦ mul_comm' g (a⁻¹ * b))⟩
  exact hG.not_isNilpotent (Group.of_quotient_center_nilpotent inferInstance)

/-- Every Schmidt group is non-cyclic. -/
theorem Group.IsSchmidtGroup.not_isCyclic {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) : ¬ IsCyclic G :=
  fun _ ↦ hG.not_isMulCommutative inferInstance

/-- No finite Schmidt group is a `p`-group for a prime `p`. -/
theorem Group.IsSchmidtGroup.not_isPGroup {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p : ℕ} [Fact p.Prime] : ¬ IsPGroup p G :=
  fun hp ↦ hG.not_isNilpotent hp.isNilpotent

private lemma isNilpotent_proper_quotient {G : Type*} [Group G]
    (hprop : ∀ H : Subgroup G, H < ⊤ → Group.IsNilpotent H)
    (N : Subgroup G) [N.Normal] {H : Subgroup (G ⧸ N)} (hH : H < ⊤) :
    Group.IsNilpotent H := by
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hlt : H.comap π < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hH.ne <| by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ H, htop, Subgroup.map_top_of_surjective π hπ]
  have : Group.IsNilpotent ↥(H.comap π) := hprop (H.comap π) hlt
  let ψ : ↥(H.comap π) →* ↥H := (π.comp (H.comap π).subtype).codRestrict H fun x ↦ x.property
  refine Group.nilpotent_of_surjective ψ fun ⟨q, hq⟩ ↦ ?_
  obtain ⟨g, rfl⟩ := hπ q
  exact ⟨⟨g, hq⟩, rfl⟩

/-- For any (not necessarily finite) Schmidt group `G`, the central quotient
`G ⧸ Subgroup.center G` is again a Schmidt group. -/
theorem Group.IsSchmidtGroup.quotient_center {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) : Group.IsSchmidtGroup (G ⧸ Subgroup.center G) :=
  ⟨mt Group.of_quotient_center_nilpotent hG.not_isNilpotent,
    fun _ hH ↦ isNilpotent_proper_quotient hG.2 (Subgroup.center G) hH⟩

/-- Every finite non-nilpotent group `G` contains a subgroup `S` that is a Schmidt group. -/
theorem Group.exists_isSchmidtGroup_subgroup_of_not_isNilpotent {G : Type*} [Group G] [Finite G]
    (hG : ¬ Group.IsNilpotent G) : ∃ S : Subgroup G, Group.IsSchmidtGroup S := by
  classical
  have hex : ∃ n : ℕ, ∃ S : Subgroup G, ¬ Group.IsNilpotent S ∧ Nat.card S = n :=
    ⟨Nat.card ↥(⊤ : Subgroup G), ⊤,
      fun htop ↦ hG ((isNilpotent_congr_mulEquiv Subgroup.topEquiv).mp htop), rfl⟩
  obtain ⟨S, hS_not, hS_card⟩ := Nat.find_spec hex
  refine ⟨S, hS_not, fun H hH ↦ ?_⟩
  let H' : Subgroup G := H.map S.subtype
  have hequiv : H ≃* H' := H.equivMapOfInjective S.subtype S.subtype_injective
  have hidx_gt : 1 < H.index :=
    Nat.lt_of_le_of_ne H.index_pos (Ne.symm (mt Subgroup.index_eq_one.mp hH.ne))
  have hcard_lt : Nat.card H' < Nat.find hex := by
    rw [← Nat.card_congr hequiv.toEquiv, ← hS_card]
    have hm := H.card_mul_index
    have hc_pos : 0 < Nat.card H := Nat.card_pos
    nlinarith
  by_contra hH_not
  exact Nat.find_min hex hcard_lt ⟨H', mt (isNilpotent_congr_mulEquiv hequiv).mpr hH_not, rfl⟩

end BasicDefs

/-! ### 2. Elementary Normal-Subgroup Existence and Solvability -/

section ElementarySolvability

private lemma ne_bot_of_isCoatom {G : Type*} [Group G] (hG : Group.IsSchmidtGroup G)
    {M : Subgroup G} (hM : IsCoatom M) : M ≠ ⊥ := by
  intro hbot
  have : Nontrivial G := hG.nontrivial
  obtain ⟨x, hx1⟩ := exists_ne (1 : G)
  have hlt : M < Subgroup.zpowers x := hbot ▸ lt_of_le_of_ne bot_le
    fun heq ↦ hx1 (Subgroup.mem_bot.mp (heq ▸ Subgroup.mem_zpowers x))
  exact hG.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hM.2 _ hlt⟩)

private lemma exists_pair_isCoatom_ne {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) :
    ∃ M₁ M₂ : Subgroup G, IsCoatom M₁ ∧ IsCoatom M₂ ∧ M₁ ≠ M₂ := by
  have ex_coatom : ∀ x : G, ∃ M : Subgroup G, IsCoatom M ∧ x ∈ M := fun x ↦ by
    have hzx : Subgroup.zpowers x ≠ ⊤ := fun htop ↦
      hG.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
    obtain ⟨M, hM, hxM⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hzx
    exact ⟨M, hM, hxM (Subgroup.mem_zpowers x)⟩
  obtain ⟨M₁, hM₁, -⟩ := ex_coatom 1
  have hex_y : ∃ y : G, y ∉ M₁ := by
    by_contra hall; push Not at hall; exact hM₁.1 (eq_top_iff.mpr fun z _ ↦ hall z)
  obtain ⟨y, hyM₁⟩ := hex_y
  obtain ⟨M₂, hM₂, hyM₂⟩ := ex_coatom y
  exact ⟨M₁, M₂, hM₁, hM₂, fun heq ↦ hyM₁ (heq ▸ hyM₂)⟩

private lemma card_lt_card_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hlt : A < B) : Nat.card A < Nat.card B := by
  by_contra hge
  exact hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le (Nat.not_lt.mp hge))

private lemma conj_smul_eq_self_of_mem {G : Type*} [Group G] (K : Subgroup G) {k : G}
    (hk : k ∈ K) : MulAut.conj k • K = K := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
  exact ⟨fun hx ↦ by simpa [mul_assoc] using K.mul_mem (K.mul_mem hk hx) (K.inv_mem hk),
    fun hx ↦ by simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hk) hx) hk⟩

private def cosetConjSubgroup {G : Type*} [Group G] (K : Subgroup G) (q : G ⧸ K) : Subgroup G :=
  Quotient.liftOn' q (fun g ↦ MulAut.conj g • K) fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.leftRel_apply.mp hrel
    calc
      MulAut.conj g₁ • K = MulAut.conj g₁ • (MulAut.conj (g₁⁻¹ * g₂) • K) :=
        congrArg (MulAut.conj g₁ • ·) (conj_smul_eq_self_of_mem K hmem).symm
      _ = MulAut.conj (g₁ * (g₁⁻¹ * g₂)) • K := by rw [← mul_smul, ← map_mul]
      _ = MulAut.conj g₂ • K := by rw [mul_inv_cancel_left]

@[simp]
private lemma cosetConjSubgroup_mk {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    cosetConjSubgroup K (g : G ⧸ K) = MulAut.conj g • K := rfl

@[simp]
private lemma cosetConjSubgroup_mk'' {G : Type*} [Group G] (K : Subgroup G) (g : G) :
    cosetConjSubgroup K (Quotient.mk'' g) = MulAut.conj g • K := rfl

private lemma isCoatom_conj_smul {G : Type*} [Group G] {K : Subgroup G} (hK : IsCoatom K)
    (g : G) : IsCoatom (MulAut.conj g • K) := by
  refine ⟨fun htop ↦ hK.1 (by simpa using congrArg ((MulAut.conj g)⁻¹ • ·) htop), fun U hU ↦ ?_⟩
  have hlt : K < (MulAut.conj g)⁻¹ • U := by
    refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hU.ne ?_
    · rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
      exact hU.le (Subgroup.smul_mem_pointwise_smul x (MulAut.conj g) K hx)
    · simpa using congrArg (MulAut.conj g • ·) heq
  simpa using congrArg (MulAut.conj g • ·) (hK.2 _ hlt)

private lemma isCoatom_cosetConjSubgroup {G : Type*} [Group G] {K : Subgroup G} (hK : IsCoatom K)
    (q : G ⧸ K) : IsCoatom (cosetConjSubgroup K q) :=
  Quotient.inductionOn q fun g ↦ isCoatom_conj_smul hK g

private lemma cosetConjSubgroup_injective {G : Type*} [Group G] {K : Subgroup G}
    (hnorm : Subgroup.normalizer (K : Set G) = K) :
    Function.Injective (cosetConjSubgroup K) := by
  intro q₁ q₂
  refine Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ heq ↦ ?_
  rw [cosetConjSubgroup_mk'', cosetConjSubgroup_mk''] at heq
  have hsmul : MulAut.conj (g₁⁻¹ * g₂) • K = K := by
    simpa [← map_inv, ← mul_smul, ← map_mul] using (congrArg ((MulAut.conj g₁)⁻¹ • ·) heq).symm
  have hmem_norm : g₁⁻¹ * g₂ ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨fun hx ↦ hsmul ▸ Subgroup.smul_mem_pointwise_smul x (MulAut.conj (g₁⁻¹ * g₂)) K hx,
      fun hx ↦ ?_⟩
    have hx' : (g₁⁻¹ * g₂) * x * (g₁⁻¹ * g₂)⁻¹ ∈ MulAut.conj (g₁⁻¹ * g₂) • K := hsmul.symm ▸ hx
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] at hx'
    simpa [mul_assoc] using hx'
  rw [hnorm] at hmem_norm
  exact Quotient.sound' (QuotientGroup.leftRel_apply.mpr hmem_norm)

private lemma false_of_ti_nonnormal_coatoms {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G)
    (hti : ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → M₁ ≠ M₂ → M₁ ⊓ M₂ = ⊥)
    (hnonnorm : ∀ M : Subgroup G, IsCoatom M → ¬ M.Normal) : False := by
  classical
  let fG : Fintype G := Fintype.ofFinite G
  have hnorm_eq : ∀ {K : Subgroup G}, IsCoatom K → Subgroup.normalizer (K : Set G) = K :=
    fun {K} hK ↦ (eq_or_lt_of_le (Subgroup.le_normalizer (H := K))).elim Eq.symm fun hlt ↦
      (hnonnorm K hK (Subgroup.normalizer_eq_top_iff.mp (hK.2 _ hlt))).elim
  let U : Subgroup G → Finset G := fun K ↦
    let fQ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    (@Finset.univ (G ⧸ K) fQ).biUnion fun q ↦
      ((@Finset.univ G fG).filter (· ∈ cosetConjSubgroup K q)).erase 1
  have hU_mem : ∀ {K : Subgroup G} {x : G},
      x ∈ U K ↔ x ≠ 1 ∧ ∃ g : G, x ∈ MulAut.conj g • K := by
    intro K x
    simp only [U, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_filter]
    exact ⟨fun ⟨q, hx1, hxq⟩ ↦
        ⟨hx1, Quotient.inductionOn q (fun g hg ↦ ⟨g, by simpa using hg⟩) hxq⟩,
      fun ⟨hx1, g, hxg⟩ ↦ ⟨(g : G ⧸ K), hx1, by simpa using hxg⟩⟩
  have hU_card : ∀ {K : Subgroup G}, IsCoatom K →
      Nat.card G ≤ 2 * (U K).card ∧ 1 + (U K).card < Nat.card G := by
    intro K hK
    let fQ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
    let A : (G ⧸ K) → Finset G := fun q ↦
      ((@Finset.univ G fG).filter (· ∈ cosetConjSubgroup K q)).erase 1
    have hinj := cosetConjSubgroup_injective (hnorm_eq hK)
    have hdisj : Set.PairwiseDisjoint (↑(@Finset.univ (G ⧸ K) fQ) : Set (G ⧸ K)) A := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hx₁ hx₂
      have hbot := hti _ _ (isCoatom_cosetConjSubgroup hK q₁)
        (isCoatom_cosetConjSubgroup hK q₂) (hinj.ne hne)
      have hx_inf : x ∈ cosetConjSubgroup K q₁ ⊓ cosetConjSubgroup K q₂ := ⟨hx₁.2.2, hx₂.2.2⟩
      exact hx₁.1 (Subgroup.mem_bot.mp (hbot ▸ hx_inf))
    have hA_card : ∀ q : G ⧸ K, (A q).card = Nat.card K - 1 := by
      intro q
      refine Quotient.inductionOn q fun g ↦ ?_
      let S := (@Finset.univ G fG).filter (· ∈ MulAut.conj g • K)
      have h1 : (1 : G) ∈ S := by simp [S]
      have hA_eq : A (Quotient.mk'' g) = S.erase 1 := rfl
      rw [hA_eq, Finset.card_erase_of_mem h1]
      have hcard_f : S.card = Nat.card ↥(MulAut.conj g • K) := by
        rw [← Fintype.card_coe S, Nat.card_eq_fintype_card]
        exact Fintype.card_congr ⟨fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩,
          fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩, fun _ ↦ rfl, fun
              _ ↦ rfl⟩
      have hcs : Nat.card ↥(MulAut.conj g • K) = Nat.card K :=
        Subgroup.card_map_of_injective (f := (MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
      rw [hcard_f, hcs]
    have hbi : (U K).card = K.index * (Nat.card K - 1) := by
      change ((@Finset.univ (G ⧸ K) fQ).biUnion A).card = K.index * (Nat.card K - 1)
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl fun q _ ↦ hA_card q,
        Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        ← Subgroup.index_eq_card]
    have hK_ge2 : 2 ≤ Nat.card K :=
      (Subgroup.one_lt_card_iff_ne_bot K).mpr (ne_bot_of_isCoatom hG hK)
    have hidx_ge2 : 2 ≤ K.index :=
      Nat.lt_of_le_of_ne K.index_pos (Ne.symm (mt Subgroup.index_eq_one.mp hK.1))
    have hsum : (U K).card + K.index = Nat.card G := by
      rw [hbi]
      have hdist : K.index * (Nat.card K - 1) + K.index = K.index * Nat.card K := by
        cases hck : Nat.card K with
        | zero => omega
        | succ m => simp [Nat.mul_add]
      exact hdist.trans ((mul_comm K.index (Nat.card K)).trans K.card_mul_index)
    have hle_u : K.index ≤ (U K).card := by
      rw [hbi]; exact Nat.le_mul_of_pos_right K.index (by omega)
    exact ⟨by omega, by omega⟩
  obtain ⟨M, -, hM, -, -⟩ := exists_pair_isCoatom_ne hG
  obtain ⟨hG_le_M, hlt_M⟩ := hU_card hM
  have h1_not_UM : (1 : G) ∉ U M := fun h ↦ (hU_mem.mp h).1 rfl
  have hins_lt : (insert (1 : G) (U M)).card < (@Finset.univ G fG).card := by
    rw [Finset.card_insert_of_notMem h1_not_UM, Finset.card_univ, ← Nat.card_eq_fintype_card]; omega
  obtain ⟨x, _, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hins_lt
  rw [Finset.mem_insert, not_or] at hx_not
  obtain ⟨hx1, hx_not_UM⟩ := hx_not
  have hzx : Subgroup.zpowers x ≠ ⊤ := fun htop ↦
    hG.not_isCyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)
  obtain ⟨M', hM', hxM'⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left hzx
  obtain ⟨hG_le_M', -⟩ := hU_card hM'
  have hdisj_MM' : Disjoint (U M) (U M') := Finset.disjoint_left.mpr fun z hzM hzM' ↦ by
    obtain ⟨hz1, g, hzg⟩ := hU_mem.mp hzM
    obtain ⟨-, h, hzh⟩ := hU_mem.mp hzM'
    have hne_conj : MulAut.conj g • M ≠ MulAut.conj h • M' := fun heq ↦ by
      have hM'_eq : M' = MulAut.conj (h⁻¹ * g) • M := by
        simpa [← map_inv, ← mul_smul, ← map_mul] using (congrArg ((MulAut.conj h)⁻¹ • ·) heq).symm
      exact hx_not_UM (hU_mem.mpr ⟨hx1, h⁻¹ * g, hM'_eq ▸ hxM' (Subgroup.mem_zpowers x)⟩)
    have hbot := hti _ _ (isCoatom_conj_smul hM g) (isCoatom_conj_smul hM' h) hne_conj
    have hz_inf : z ∈ MulAut.conj g • M ⊓ MulAut.conj h • M' := ⟨hzg, hzh⟩
    exact hz1 (Subgroup.mem_bot.mp (hbot ▸ hz_inf))
  have h1_not_union : (1 : G) ∉ U M ∪ U M' :=
    Finset.mem_union.not.mpr (not_or.mpr ⟨h1_not_UM, fun h ↦ (hU_mem.mp h).1 rfl⟩)
  have hsub_le : (insert (1 : G) (U M ∪ U M')).card ≤ Nat.card G := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_insert_of_notMem h1_not_union, Finset.card_union_of_disjoint hdisj_MM'] at hsub_le
  omega

/-- **Iwasawa–Schmidt Normal-Subgroup Theorem**: every finite Schmidt group `G` possesses a
nontrivial proper normal subgroup `N` (`N.Normal`, `N ≠ ⊥`, and `N < ⊤`). -/
theorem Group.IsSchmidtGroup.exists_normal_proper_nontrivial {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N < ⊤ := by
  classical
  let fS : Fintype (Subgroup G × Subgroup G) := Fintype.ofFinite _
  let Pset : Finset (Subgroup G × Subgroup G) :=
    (@Finset.univ (Subgroup G × Subgroup G) fS).filter
      fun p ↦ IsCoatom p.1 ∧ IsCoatom p.2 ∧ p.1 ≠ p.2
  obtain ⟨M₁₀, M₂₀, hM₁₀, hM₂₀, hne₀⟩ := exists_pair_isCoatom_ne hG
  obtain ⟨⟨M₁, M₂⟩, hmem, hmax⟩ :=
    Pset.exists_max_image (fun p : Subgroup G × Subgroup G ↦ Nat.card ↥(p.1 ⊓ p.2))
      ⟨(M₁₀, M₂₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM₁₀, hM₂₀, hne₀⟩⟩
  obtain ⟨hM₁, hM₂, hM₁₂⟩ := (Finset.mem_filter.mp hmem).2
  let D : Subgroup G := M₁ ⊓ M₂
  by_cases hD_bot : D = ⊥
  · by_cases hex_norm : ∃ M : Subgroup G, IsCoatom M ∧ M.Normal
    · obtain ⟨M, hM, hMn⟩ := hex_norm
      exact ⟨M, hMn, ne_bot_of_isCoatom hG hM, hM.lt_top⟩
    · push Not at hex_norm
      refine (false_of_ti_nonnormal_coatoms hG ?_ hex_norm).elim
      intro K₁ K₂ hK₁ hK₂ hne
      have hle := hmax (K₁, K₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₁, hK₂, hne⟩)
      change Nat.card ↥(K₁ ⊓ K₂) ≤ Nat.card D at hle
      rw [hD_bot, Subgroup.card_bot] at hle
      have hpos : 0 < Nat.card ↥(K₁ ⊓ K₂) := Nat.card_pos
      exact Subgroup.card_eq_one.mp (by omega)
  · have lt_coatom : ∀ {K₁ K₂ : Subgroup G}, IsCoatom K₁ → IsCoatom K₂ → K₁ ≠ K₂ → K₁ ⊓ K₂ < K₁ :=
      fun {K₁ K₂} h₁ h₂ hne ↦ lt_of_le_of_ne inf_le_left fun heq ↦ hne <|
        (eq_or_lt_of_le (heq ▸ inf_le_right : K₁ ≤ K₂)).elim id fun hlt ↦ (h₂.1 (h₁.2 _ hlt)).elim
    have hD_lt_M₁ : D < M₁ := lt_coatom hM₁ hM₂ hM₁₂
    have hD_lt_M₂ : D < M₂ := by
      change M₁ ⊓ M₂ < M₂; rw [inf_comm]; exact lt_coatom hM₂ hM₁ hM₁₂.symm
    have : Group.IsNilpotent M₁ := hG.isNilpotent_of_lt_top hM₁.lt_top
    have : Group.IsNilpotent M₂ := hG.isNilpotent_of_lt_top hM₂.lt_top
    have hnorm_top : Subgroup.normalizer (D : Set G) = ⊤ := by
      by_contra hne_top
      obtain ⟨M₃, hM₃, hNM₃⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hne_top
      have eq_M₃ : ∀ {K : Subgroup G} [Group.IsNilpotent K], IsCoatom K → D < K → K = M₃ :=
        fun {K} _ hK hDK ↦ by
          by_contra hne
          have hgt := card_lt_card_of_lt
            ((Subgroup.lt_inf_normalizer_of_isNilpotent hDK).trans_le (inf_le_inf_left K hNM₃))
          exact hgt.not_ge (hmax (K, M₃) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hM₃, hne⟩))
      exact hM₁₂ ((eq_M₃ hM₁ hD_lt_M₁).trans (eq_M₃ hM₂ hD_lt_M₂).symm)
    exact ⟨D, Subgroup.normalizer_eq_top_iff.mp hnorm_top, hD_bot, hD_lt_M₁.trans hM₁.lt_top⟩

/-- **Elementary Solvability of Finite Schmidt Groups**: every finite Schmidt group is solvable. -/
theorem Group.IsSchmidtGroup.isSolvable {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) : Group.IsSolvable G := by
  suffices ∀ (c : ℕ) (K : Type _) [Group K] [Finite K], Nat.card K = c →
      Group.IsSchmidtGroup K → Group.IsSolvable K from this (Nat.card G) G rfl hG
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro K _ _ hc hK
    obtain ⟨N, hNn, hN_ne_bot, hN_lt_top⟩ := hK.exists_normal_proper_nontrivial
    have : N.Normal := hNn
    have : Group.IsNilpotent N := hK.isNilpotent_of_lt_top hN_lt_top
    have hlt_c : Nat.card (K ⧸ N) < c := hc ▸ Subgroup.card_eq_card_quotient_mul_card_subgroup N ▸
      lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne_bot)
    have : Group.IsSolvable (K ⧸ N) := by
      by_cases hQ_nil : Group.IsNilpotent (K ⧸ N)
      · infer_instance
      · exact ih (Nat.card (K ⧸ N)) hlt_c (K ⧸ N) rfl
          ⟨hQ_nil, fun _ hH ↦ isNilpotent_proper_quotient hK.2 N hH⟩
    exact Group.isSolvable_of_subgroup_quotient N

end ElementarySolvability

/-! ### 3. Schmidt's Sylow Structure Theorem (1924) -/

section SylowStructure

private lemma orderOf_dvd_card_of_mem {G : Type*} [Group G] {H : Subgroup G}
    {x : G} (hx : x ∈ H) : orderOf x ∣ Nat.card H :=
  Subgroup.orderOf_mk x hx ▸ orderOf_dvd_natCard (⟨x, hx⟩ : H)

private lemma prime_index_of_isCoatom_of_commutator_le {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCoatom M) (hcomm : _root_.commutator G ≤ M) :
    M.Normal ∧ M.index.Prime := by
  have hMn : M.Normal := ⟨fun m hm g ↦ by
    have hc : ⁅g, m⁆ ∈ M :=
      hcomm (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m))
    simpa [commutatorElement_def, mul_assoc] using M.mul_mem hc hm⟩
  refine ⟨hMn, ?_⟩
  let π := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  have hgt1 : 1 < Nat.card (G ⧸ M) := M.index_eq_card ▸
    Nat.lt_of_le_of_ne M.index_pos (Ne.symm (mt Subgroup.index_eq_one.mp hM.1))
  let q := (Nat.card (G ⧸ M)).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (ne_of_gt hgt1)
  have : Fact q.Prime := ⟨hq_prime⟩
  obtain ⟨u, hu_ord⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) q (Nat.minFac_dvd _)
  have hu_ne1 : u ≠ 1 := fun h1 ↦ hq_prime.ne_one ((h1 ▸ hu_ord).symm.trans orderOf_one)
  obtain ⟨g, rfl⟩ := hπ u
  have hlt : M < (Subgroup.zpowers (π g)).comap π :=
    lt_of_le_of_ne ((QuotientGroup.ker_mk' M).symm.le.trans (Subgroup.comap_mono bot_le))
      fun heq ↦ hu_ne1 ((QuotientGroup.eq_one_iff g).mpr (heq ▸ Subgroup.mem_zpowers (π g)))
  have hzpow_top : Subgroup.zpowers (π g) = ⊤ := by
    rw [← Subgroup.map_comap_eq_self_of_surjective hπ (Subgroup.zpowers (π g)), hM.2 _ hlt,
      Subgroup.map_top_of_surjective π hπ]
  have hcardQ : Nat.card (G ⧸ M) = q := by
    rw [← Subgroup.card_top (G := G ⧸ M), ← hzpow_top, Nat.card_zpowers, hu_ord]
  rwa [M.index_eq_card, hcardQ]

private lemma commute_of_le_coprime_of_sup_lt_top {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) {P₁ Q₁ N K : Subgroup G}
    (hcop : (Nat.card P₁).Coprime (Nat.card Q₁))
    (hN : N ≤ P₁) (hK : K ≤ Q₁) (hlt : N ⊔ K < ⊤) :
    ∀ x ∈ N, ∀ y ∈ K, Commute x y := by
  have : Group.IsNilpotent ↥(N ⊔ K) := hG.isNilpotent_of_lt_top hlt
  intro x hx y hy
  have hc := Group.IsNilpotent.commute_of_orderOf_coprime
    (x := (⟨x, Subgroup.mem_sup_left hx⟩ : ↥(N ⊔ K)))
    (y := (⟨y, Subgroup.mem_sup_right hy⟩ : ↥(N ⊔ K))) <| by
      rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
      exact (hcop.coprime_dvd_left (orderOf_dvd_card_of_mem (hN hx))).coprime_dvd_right
        (orderOf_dvd_card_of_mem (hK hy))
  exact congrArg Subtype.val hc

private lemma not_forall_commute_of_normal_sup_eq_top {G : Type*} [Group G]
    (hG : Group.IsSchmidtGroup G) {P₁ Q₁ : Subgroup G} [P₁.Normal]
    (hP₁_lt : P₁ < ⊤) (hQ₁_lt : Q₁ < ⊤) (hsup : P₁ ⊔ Q₁ = ⊤) :
    ¬ (∀ x ∈ P₁, ∀ y ∈ Q₁, Commute x y) := by
  intro hall
  have hQ₁_norm : Q₁.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    refine top_le_iff.mp (hsup ▸ sup_le ?_ Subgroup.le_normalizer)
    intro x hx y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · have hc : x * y * x⁻¹ = y := by rw [(hall x hx y hy).eq, mul_inv_cancel_right]
      exact hc.symm ▸ hy
    · have hc : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      have hc' : x⁻¹ * (x * y * x⁻¹) * x = x * y * x⁻¹ := by
        rw [(hall x⁻¹ (P₁.inv_mem hx) (x * y * x⁻¹) hy).eq, inv_mul_cancel_right]
      exact (hc'.symm.trans hc) ▸ hy
  have : Group.IsNilpotent P₁ := hG.isNilpotent_of_lt_top hP₁_lt
  have : Group.IsNilpotent Q₁ := hG.isNilpotent_of_lt_top hQ₁_lt
  have : Group.IsNilpotent ↥(P₁ ⊔ Q₁) := Subgroup.isNilpotent_sup_of_normal P₁ Q₁
  rw [hsup] at this
  exact hG.not_isNilpotent ((isNilpotent_congr_mulEquiv Subgroup.topEquiv).mp this)

private lemma card_sup_eq_mul_of_le_normalizer_of_disjoint {G : Type*} [Group G]
    {N K : Subgroup G} (hnorm : K ≤ Subgroup.normalizer (N : Set G)) (hinf : N ⊓ K = ⊥) :
    Nat.card ↥(N ⊔ K) = Nat.card N * Nat.card K := by
  let H := N ⊔ K
  let N' := N.subgroupOf H
  let K' := K.subgroupOf H
  have hH_norm : H ≤ Subgroup.normalizer (N : Set G) := sup_le Subgroup.le_normalizer hnorm
  have : N'.Normal := ⟨fun n hn h ↦
    (Subgroup.mem_normalizer_iff.mp (hH_norm h.property) n.val).mp hn⟩
  have hdisj' : Disjoint N' K' := disjoint_iff.mpr (eq_bot_iff.mpr fun x hx ↦ by
    have hx_inf : (x : G) ∈ N ⊓ K := ⟨hx.1, hx.2⟩
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hinf ▸ hx_inf))))
  have hsup' : N' ⊔ K' = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hmap : (N' ⊔ K').map H.subtype = H := by
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le le_sup_left,
        Subgroup.map_subgroupOf_eq_of_le le_sup_right]
    have hx_mem : (x : G) ∈ (N' ⊔ K').map H.subtype := by rw [hmap]; exact x.property
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp hx_mem
    exact (H.subtype_injective hux : u = x) ▸ hu
  have hcomp : N'.IsComplement' K' :=
    Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj'
      (by rw [← Subgroup.normal_mul, hsup', Subgroup.coe_top])
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (H := N) le_sup_left).toEquiv,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (H := K) le_sup_right).toEquiv,
    ← hcomp.index_eq_card, mul_comm, K'.card_mul_index]

private lemma commutator_sylow_eq_and_frattini_le_center {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal]
    (hP_ne : (P : Subgroup G) ≠ ⊥) (Q : Subgroup G) [IsCyclic Q]
    (hsup : (P : Subgroup G) ⊔ Q = ⊤) (hcommG : _root_.commutator G = (P : Subgroup G))
    (hact : ∀ N : Subgroup G, N < (P : Subgroup G) → Q ≤ Subgroup.normalizer (N : Set G) →
      ∀ x ∈ N, ∀ y ∈ Q, Commute x y) :
    ⁅(P : Subgroup G), Q⁆ = (P : Subgroup G) ∧
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ≤ Subgroup.center G := by
  let P₀ : Subgroup G := P
  let ΦP : Subgroup G := (frattini P₀).map P₀.subtype
  have : Nontrivial P₀ := (Subgroup.nontrivial_iff_ne_bot P₀).mpr hP_ne
  have htop_ne : (⊤ : Subgroup P₀) ≠ ⊥ := fun h ↦
    let ⟨x, hx1⟩ := exists_ne (1 : P₀); hx1 (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_top x))
  obtain ⟨M₀, hM₀, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Subgroup P₀)).resolve_left
    htop_ne.symm
  have hΦP_lt : ΦP < P₀ := lt_of_le_of_ne (Subgroup.map_subtype_le _) fun heq ↦
    (lt_of_le_of_lt (frattini_le_coatom hM₀) hM₀.lt_top).ne <| eq_top_iff.mpr fun x _ ↦ by
      obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp (by rw [heq]; exact x.property : (x : G) ∈ ΦP)
      exact (P₀.subtype_injective hux : u = x) ▸ hu
  have : ΦP.Normal := ConjAct.normal_of_characteristic_of_normal
  have hQ_cent_ΦP := hact ΦP hΦP_lt Subgroup.le_normalizer_of_normal
  have hcomm_Q_ΦP : ⁅Q, ΦP⁆ = ⊥ := eq_bot_iff.mpr (Subgroup.commutator_le.mpr fun y hy x hx ↦
    Subgroup.mem_bot.mpr (commutatorElement_eq_one_iff_commute.mpr (hQ_cent_ΦP x hx y hy).symm))
  have hcomm_PP_le : ⁅P₀, P₀⁆ ≤ ΦP := by
    have hmap : (_root_.commutator P₀).map P₀.subtype = ⁅P₀, P₀⁆ := by
      rw [commutator_def, Subgroup.map_commutator]
      have ht : (⊤ : Subgroup P₀).map P₀.subtype = P₀ := by ext x; simp
      rw [ht]
    exact hmap ▸ Subgroup.map_mono P.isPGroup.commutator_le_frattini
  let S : Subgroup G := ⁅P₀, Q⁆
  let L : Subgroup G := ΦP ⊔ S
  have hS_le_P : S ≤ P₀ := Subgroup.commutator_le_left P₀ Q
  have hL_le_P : L ≤ P₀ := sup_le hΦP_lt.le hS_le_P
  have hP_norm_L : P₀ ≤ Subgroup.normalizer (L : Set G) := fun u hu z ↦
    ⟨fun hz ↦ by
      have hc : ⁅u, z⁆ ∈ L := Subgroup.mem_sup_left
        (hcomm_PP_le (Subgroup.commutator_mem_commutator hu (hL_le_P hz)))
      simpa [commutatorElement_def, mul_assoc] using L.mul_mem hc hz,
     fun hz ↦ by
      have hc : ⁅u⁻¹, u * z * u⁻¹⁆ ∈ L := Subgroup.mem_sup_left
        (hcomm_PP_le (Subgroup.commutator_mem_commutator (P₀.inv_mem hu) (hL_le_P hz)))
      have heq : ⁅u⁻¹, u * z * u⁻¹⁆ * (u * z * u⁻¹) = z := by
        simp [commutatorElement_def, mul_assoc]
      exact heq ▸ L.mul_mem hc hz⟩
  have hQ_smul_L : ∀ y ∈ Q, MulAut.conj y • L = L := fun y hy ↦ by
    have h2 : MulAut.conj y • S = S := by
      change (⁅P₀, Q⁆).map (MulAut.conj y).toMonoidHom = ⁅P₀, Q⁆; rw [Subgroup.map_commutator]
      exact congrArg₂ (⁅·, ·⁆) (Subgroup.Normal.conj_smul_eq_self y P₀)
        (conj_smul_eq_self_of_mem Q hy)
    change (ΦP ⊔ S).map (MulAut.conj y).toMonoidHom = ΦP ⊔ S; rw [Subgroup.map_sup]
    exact congrArg₂ (· ⊔ ·) (Subgroup.Normal.conj_smul_eq_self y ΦP) h2
  have hL_norm : L.Normal := Subgroup.normalizer_eq_top_iff.mp <| top_le_iff.mp <|
    hsup ▸ sup_le hP_norm_L fun y hy z ↦
      ⟨fun hz ↦ hQ_smul_L y hy ▸ Subgroup.smul_mem_pointwise_smul z (MulAut.conj y) L hz,
       fun hz ↦ by
        have hz' : y * z * y⁻¹ ∈ MulAut.conj y • L := (hQ_smul_L y hy).symm ▸ hz
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply] at hz'; simpa [mul_assoc] using hz'⟩
  have hQbar_comm : IsMulCommutative (G ⧸ L) := by
    let πL := QuotientGroup.mk' L
    have hsup_map : P₀.map πL ⊔ Q.map πL = ⊤ := by
      rw [← Subgroup.map_sup, hsup,
        Subgroup.map_top_of_surjective πL (QuotientGroup.mk'_surjective L)]
    have hPP_c : ∀ x₁ ∈ P₀, ∀ x₂ ∈ P₀, Commute (πL x₁) (πL x₂) := fun x₁ hx₁ x₂ hx₂ ↦
      commutatorElement_eq_one_iff_commute.mp <| by
        rw [← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_sup_left (hcomm_PP_le (Subgroup.commutator_mem_commutator hx₁ hx₂)))
    have hPQ_c : ∀ x ∈ P₀, ∀ y ∈ Q, Commute (πL x) (πL y) := fun x hx y hy ↦
      commutatorElement_eq_one_iff_commute.mp <| by
        rw [← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).mpr
          (Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator hx hy))
    have hQQ_c : ∀ y₁ ∈ Q, ∀ y₂ ∈ Q, Commute (πL y₁) (πL y₂) := fun y₁ hy₁ y₂ hy₂ ↦ by
      change πL y₁ * πL y₂ = πL y₂ * πL y₁; rw [← map_mul, ← map_mul]
      exact congrArg πL (congrArg Subtype.val (mul_comm' (⟨y₁, hy₁⟩ : Q) ⟨y₂, hy₂⟩))
    have hcent_le : ∀ {w : G ⧸ L}, (∀ x ∈ P₀, Commute (πL x) w) →
        (∀ y ∈ Q, Commute (πL y) w) → w ∈ Subgroup.center (G ⧸ L) := fun {w} h1 h2 ↦ by
      have hc : P₀.map πL ⊔ Q.map πL ≤ Subgroup.centralizer ({w} : Set (G ⧸ L)) := sup_le
        (by rintro _ ⟨x, hx, rfl⟩
            exact Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ (h1 x hx).symm.eq)
        (by rintro _ ⟨y, hy, rfl⟩
            exact Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ (h2 y hy).symm.eq)
      rw [hsup_map] at hc
      exact Subgroup.mem_center_iff.mpr fun q ↦
        (Subgroup.mem_centralizer_iff.mp (hc (Subgroup.mem_top q)) w rfl).symm
    have hcent_top : Subgroup.center (G ⧸ L) = ⊤ := top_le_iff.mp <| hsup_map ▸ sup_le
      (by rintro _ ⟨x, hx, rfl⟩; exact hcent_le (fun x' hx' ↦ hPP_c x' hx' x hx)
            (fun y hy ↦ (hPQ_c x hx y hy).symm))
      (by rintro _ ⟨y, hy, rfl⟩; exact hcent_le (fun x hx ↦ hPQ_c x hx y hy)
            (fun y' hy' ↦ hQQ_c y' hy' y hy))
    exact ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (hcent_top ▸ Subgroup.mem_top b) a⟩⟩
  have hL_eq_P : ΦP ⊔ S = P₀ := le_antisymm hL_le_P <| by
    change (P : Subgroup G) ≤ L; rw [← hcommG]
    exact Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hQbar_comm
  have hS_eq_P : S = P₀ := le_antisymm hS_le_P <| by
    have hsub_top : frattini P₀ ⊔ S.subgroupOf P₀ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hmap_sup : (frattini P₀ ⊔ S.subgroupOf P₀).map P₀.subtype = ΦP ⊔ S := by
        rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hS_le_P]
      obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp (by rw [hmap_sup, hL_eq_P]; exact x.property)
      exact (P₀.subtype_injective hux : u = x) ▸ hu
    have hsub_eq_top : S.subgroupOf P₀ = ⊤ := by
      by_contra hne_t
      obtain ⟨M', hM', hle_M'⟩ := (IsCoatomic.eq_top_or_exists_le_coatom _).resolve_left hne_t
      exact hM'.1 (top_le_iff.mp (hsub_top ▸ sup_le (frattini_le_coatom hM') hle_M'))
    exact fun x hxP ↦ Subgroup.mem_subgroupOf.mp (hsub_eq_top ▸ Subgroup.mem_top (⟨x, hxP⟩ : P₀))
  have h3sub : ⁅S, ΦP⁆ = ⊥ := Subgroup.commutator_commutator_eq_bot_of_rotate
    (by rw [hcomm_Q_ΦP, Subgroup.commutator_bot_left])
    (le_bot_iff.mp ((Subgroup.commutator_mono_left (Subgroup.commutator_le_left ΦP P₀)).trans
      (by rw [Subgroup.commutator_comm, hcomm_Q_ΦP])))
  rw [hS_eq_P] at h3sub
  refine ⟨hS_eq_P, fun z hz ↦ ?_⟩
  have hz_cent : P₀ ⊔ Q ≤ Subgroup.centralizer ({z} : Set G) := sup_le
    (fun u hu ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸
      (commutatorElement_eq_one_iff_commute.mp
        (Subgroup.mem_bot.mp (h3sub ▸ Subgroup.commutator_mem_commutator hu hz))).symm.eq)
    (fun y hy ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ (hQ_cent_ΦP z hz y hy).eq)
  rw [hsup] at hz_cent
  exact Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_iff.mp (hz_cent (Subgroup.mem_top g)) z rfl).symm

private lemma exists_normal_sylow_prime {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) :
    ∃ (p q : ℕ) (P : Sylow p G),
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧
      ∀ Q : Sylow q G, (Q : Subgroup G) ≠ ⊥ ∧
        (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ ∧
        (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ ∧
        Nat.card G = Nat.card P * Nat.card Q := by
  have : Nontrivial G := hG.nontrivial
  have : Group.IsSolvable G := hG.isSolvable
  have hcomm_lt : _root_.commutator G < ⊤ := Group.IsSolvable.commutator_lt_top_of_nontrivial G
  obtain ⟨M, hM, hcomm_M⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (_root_.commutator G)).resolve_left hcomm_lt.ne
  obtain ⟨hM_norm, hq_prime⟩ := prime_index_of_isCoatom_of_commutator_le hM hcomm_M
  let q : ℕ := M.index
  let hq : Fact q.Prime := ⟨hq_prime⟩
  have : Group.IsNilpotent M := hG.isNilpotent_of_lt_top hM.lt_top
  let P₀ : Subgroup M := Subgroup.piCore ({q}ᶜ : Set ℕ) M
  let Q₀ : Subgroup M := Subgroup.piCore ({q} : Set ℕ) M
  have hP₀_hall : P₀.IsHallPiSubgroup ({q}ᶜ : Set ℕ) :=
    Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({q}ᶜ : Set ℕ) M
  have hcomp_M : Q₀.IsComplement' P₀ := by
    simpa [compl_compl] using
      Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({q} : Set ℕ) M
  have hcard_M : Nat.card P₀ * Nat.card Q₀ = Nat.card M := by
    rw [← hcomp_M.symm.index_eq_card]
    exact (mul_comm Q₀.index (Nat.card Q₀)).trans Q₀.card_mul_index
  obtain ⟨k, hk⟩ := (isPiGroup_singleton_iff_isPGroup.mp
    (Subgroup.isPiGroup_piCore ({q} : Set ℕ) M)).exists_card_eq
  let P₁ : Subgroup G := P₀.map M.subtype
  have hP₁_norm : P₁.Normal := ConjAct.normal_of_characteristic_of_normal
  have hcard_P₁ : Nat.card P₁ = Nat.card P₀ := Subgroup.card_map_of_injective M.subtype_injective
  have hq_not_dvd_P₁ : ¬ q ∣ Nat.card P₁ := fun hdvd ↦
    ((isPiGroup_iff_prime_dvd_card.mp (hP₀_hall.1.map M.subtype)) q hq_prime hdvd) rfl
  have hcardG_split : Nat.card G = Nat.card P₁ * q ^ (k + 1) := by
    rw [← M.card_mul_index, ← hcard_M, hcard_P₁, hk, mul_assoc, pow_succ]
  have hP₁_ne_bot : P₁ ≠ ⊥ := fun hbot ↦ by
    have hc1 : Nat.card P₁ = 1 := Subgroup.card_eq_one.mpr hbot
    rw [hc1, one_mul] at hcardG_split
    exact hG.not_isPGroup (IsPGroup.iff_card.mpr ⟨k + 1, hcardG_split⟩)
  have hQ_props : ∀ Q : Sylow q G, (Q : Subgroup G) ≠ ⊥ ∧ P₁ ⊓ (Q : Subgroup G) = ⊥ ∧
      P₁ ⊔ (Q : Subgroup G) = ⊤ ∧ Nat.card G = Nat.card P₁ * Nat.card Q := fun Q ↦ by
    obtain ⟨m, hm⟩ := Q.isPGroup.exists_card_eq
    have hmulQ := (Q : Subgroup G).card_mul_index.trans hcardG_split
    have hdvd1 : q ^ m ∣ q ^ (k + 1) :=
      ((hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_P₁).pow_left m).dvd_of_dvd_mul_left
        ⟨(Q : Subgroup G).index, by rw [← hm, hmulQ]⟩
    have hdvd2 : q ^ (k + 1) ∣ q ^ m :=
      ((hq_prime.coprime_iff_not_dvd.mpr (Sylow.not_dvd_index Q)).pow_left
        (k + 1)).dvd_of_dvd_mul_right ⟨Nat.card P₁, by rw [← hm, hmulQ, mul_comm]⟩
    have hcardQ_eq : Nat.card Q = q ^ (k + 1) := hm.trans (Nat.dvd_antisymm hdvd1 hdvd2)
    have hcop_P₁Q : (Nat.card P₁).Coprime (Nat.card Q) :=
      hcardQ_eq ▸ ((hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_P₁).pow_left (k + 1)).symm
    have hQ_ne_bot : (Q : Subgroup G) ≠ ⊥ := fun hbot ↦ by
      have hc1 : Nat.card Q = 1 := Subgroup.card_eq_one.mpr hbot
      have hge := Nat.le_self_pow (by omega : k + 1 ≠ 0) q; have := hq_prime.one_lt; omega
    have hcardG_PQ : Nat.card G = Nat.card P₁ * Nat.card Q := by rw [hcardG_split, hcardQ_eq]
    have hinf : P₁ ⊓ (Q : Subgroup G) = ⊥ := eq_bot_iff.mpr fun x ⟨hxP, hxQ⟩ ↦
      Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop_P₁Q
        (orderOf_dvd_card_of_mem hxP) (orderOf_dvd_card_of_mem hxQ)))
    exact ⟨hQ_ne_bot, hinf, (Subgroup.isComplement'_of_card_mul_and_disjoint hcardG_PQ.symm
      (disjoint_iff.mpr hinf)).sup_eq_top, hcardG_PQ⟩
  let Q₁ : Sylow q G := Classical.arbitrary (Sylow q G)
  obtain ⟨hQ₁_ne, hinf₁, hsup₁, hcardG₁⟩ := hQ_props Q₁
  have hcop₁ : (Nat.card P₁).Coprime (Nat.card Q₁) := by
    obtain ⟨m, hm'⟩ := Q₁.isPGroup.exists_card_eq; rw [hm']
    exact ((hq_prime.coprime_iff_not_dvd.mpr hq_not_dvd_P₁).pow_left m).symm
  have hP₁_gt1 : 1 < Nat.card P₁ := (Subgroup.one_lt_card_iff_ne_bot P₁).mpr hP₁_ne_bot
  have hQ₁_gt1 : 1 < Nat.card Q₁ := (Subgroup.one_lt_card_iff_ne_bot _).mpr hQ₁_ne
  have hP₁_lt : P₁ < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.card_top] at hcardG₁; have := Nat.card_pos (α := G); nlinarith
  have hQ₁_lt : (Q₁ : Subgroup G) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.card_top] at hcardG₁; have := Nat.card_pos (α := G); nlinarith
  let p : ℕ := (Nat.card P₁).minFac
  have hp_prime : p.Prime := Nat.minFac_prime (ne_of_gt hP₁_gt1)
  let hp : Fact p.Prime := ⟨hp_prime⟩
  have hp_dvd_P₁ : p ∣ Nat.card P₁ := Nat.minFac_dvd _
  have hpq : p ≠ q := fun heq ↦ hq_not_dvd_P₁ (heq ▸ hp_dvd_P₁)
  have : Group.IsNilpotent P₁ := hG.isNilpotent_of_lt_top hP₁_lt
  let A₀ : Subgroup P₁ := Subgroup.piCore ({p} : Set ℕ) P₁
  let B₀ : Subgroup P₁ := Subgroup.piCore ({p}ᶜ : Set ℕ) P₁
  have hcomp_P₁ := Subgroup.isComplement'_piCore_piCore_compl_of_isNilpotent ({p} : Set ℕ) P₁
  let A : Subgroup G := A₀.map P₁.subtype
  let B : Subgroup G := B₀.map P₁.subtype
  have : A.Normal := ConjAct.normal_of_characteristic_of_normal
  have : B.Normal := ConjAct.normal_of_characteristic_of_normal
  have hAB_sup : A ⊔ B = P₁ := by rw [← Subgroup.map_sup, hcomp_P₁.sup_eq_top]; ext x; simp
  have hcard_AB : Nat.card A * Nat.card B = Nat.card P₁ := by
    rw [Subgroup.card_map_of_injective P₁.subtype_injective,
      Subgroup.card_map_of_injective P₁.subtype_injective,
      ← hcomp_P₁.index_eq_card, mul_comm, B₀.card_mul_index]
  have hp_not_dvd_B : ¬ p ∣ Nat.card B := by
    rw [Subgroup.card_map_of_injective P₁.subtype_injective]
    exact fun hd ↦ ((isPiGroup_iff_prime_dvd_card.mp
      (Subgroup.isPiGroup_piCore ({p}ᶜ : Set ℕ) P₁)) p hp_prime hd) rfl
  have hA_gt1 : 1 < Nat.card A := lt_of_lt_of_le hp_prime.one_lt (Nat.le_of_dvd Nat.card_pos
    ((hp_prime.dvd_mul.mp (hcard_AB.symm ▸ hp_dvd_P₁)).resolve_right hp_not_dvd_B))
  have hB_eq_bot : B = ⊥ := by
    by_contra hB_ne
    have hB_gt1 : 1 < Nat.card B := (Subgroup.one_lt_card_iff_ne_bot B).mpr hB_ne
    have hsub_lt : ∀ {U : Subgroup P₁} [(U.map P₁.subtype).Normal],
        Nat.card ↥(U.map P₁.subtype) < Nat.card P₁ →
        U.map P₁.subtype ⊔ (Q₁ : Subgroup G) < ⊤ := fun {U} _ hlt_c ↦
      lt_top_iff_ne_top.mpr fun htop ↦ by
        have hc := card_sup_eq_mul_of_le_normalizer_of_disjoint Subgroup.le_normalizer_of_normal
          (eq_bot_iff.mpr ((inf_le_inf_right _ (Subgroup.map_subtype_le U)).trans hinf₁.le))
        rw [htop, Subgroup.card_top, hcardG₁] at hc
        exact hlt_c.ne (Nat.eq_of_mul_eq_mul_right Nat.card_pos hc).symm
    have hcA := commute_of_le_coprime_of_sup_lt_top hG hcop₁ (Subgroup.map_subtype_le A₀) le_rfl
      (hsub_lt (by rw [← hcard_AB]; exact lt_mul_of_one_lt_right Nat.card_pos hB_gt1))
    have hcB := commute_of_le_coprime_of_sup_lt_top hG hcop₁ (Subgroup.map_subtype_le B₀) le_rfl
      (hsub_lt (by rw [← hcard_AB]; exact lt_mul_of_one_lt_left Nat.card_pos hA_gt1))
    refine not_forall_commute_of_normal_sup_eq_top hG hP₁_lt hQ₁_lt hsup₁ fun x hx y hy ↦ ?_
    have hle_cent : P₁ ≤ Subgroup.centralizer ({y} : Set G) := hAB_sup ▸ sup_le
      (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ (hcA a ha y hy).symm.eq)
      (fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ (hcB b hb y hy).symm.eq)
    exact (Subgroup.mem_centralizer_iff.mp (hle_cent hx) y rfl).symm
  have hA_eq_P₁ : A = P₁ := by simpa [hB_eq_bot] using hAB_sup
  have hA₀_p : IsPGroup p A₀ :=
    isPiGroup_singleton_iff_isPGroup.mp (Subgroup.isPiGroup_piCore ({p} : Set ℕ) P₁)
  have hP₁_p : IsPGroup p P₁ := hA_eq_P₁ ▸ hA₀_p.map P₁.subtype
  have hp_not_dvd_P₁idx : ¬ p ∣ P₁.index := by
    have hm_idx := P₁.card_mul_index; rw [hcardG_split] at hm_idx
    rw [Nat.eq_of_mul_eq_mul_left Nat.card_pos hm_idx]
    exact fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp
      (hp_prime.dvd_of_dvd_pow hd))
  exact ⟨p, q, hP₁_p.toSylow hp_not_dvd_P₁idx, hp_prime, hq_prime, hpq, hP₁_norm, hP₁_ne_bot,
    hQ_props⟩

private lemma sylow_properties_of_complement {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP_ne : (P : Subgroup G) ≠ ⊥)
    (Q : Sylow q G) (hQ_ne : (Q : Subgroup G) ≠ ⊥)
    (hinf : (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥)
    (hsup : (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤)
    (hcardG : Nat.card G = Nat.card P * Nat.card Q) :
    IsCyclic (Q : Subgroup G) ∧
      (∀ y ∈ (Q : Subgroup G), y ^ q ∈ Subgroup.center G) ∧
      _root_.commutator G = (P : Subgroup G) ∧
      ⁅(P : Subgroup G), (Q : Subgroup G)⁆ = (P : Subgroup G) ∧
      (∀ N : Subgroup G, N < (P : Subgroup G) →
        (Q : Subgroup G) ≤ Subgroup.normalizer (N : Set G) →
        ∀ x ∈ N, ∀ y ∈ (Q : Subgroup G), Commute x y) ∧
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ≤ Subgroup.center G := by
  obtain ⟨a, ha⟩ := P.isPGroup.exists_card_eq
  obtain ⟨b, hb⟩ := Q.isPGroup.exists_card_eq
  have hcop : (Nat.card ↥(P : Subgroup G)).Coprime (Nat.card Q) := by
    rw [ha, hb]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h)).pow a b
  have hP_gt1 : 1 < Nat.card ↥(P : Subgroup G) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hP_ne
  have hQ_gt1 : 1 < Nat.card Q := (Subgroup.one_lt_card_iff_ne_bot _).mpr hQ_ne
  have hP_lt : (P : Subgroup G) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hc := hcardG; rw [htop, Subgroup.card_top] at hc; have := Nat.card_pos (α := G); nlinarith
  have hQ_lt : (Q : Subgroup G) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hc := hcardG; rw [htop, Subgroup.card_top] at hc; have := Nat.card_pos (α := G); nlinarith
  have hnot_all_comm := not_forall_commute_of_normal_sup_eq_top hG hP_lt hQ_lt hsup
  have hQ_cyc : IsCyclic (Q : Subgroup G) := by
    by_contra hnot_cyc
    refine hnot_all_comm fun x hx y hy ↦ ?_
    have hlt : (P : Subgroup G) ⊔ Subgroup.zpowers y < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hnot_cyc <| by
        have hc := card_sup_eq_mul_of_le_normalizer_of_disjoint Subgroup.le_normalizer_of_normal
          (eq_bot_iff.mpr ((inf_le_inf_left _ (Subgroup.zpowers_le.mpr hy)).trans hinf.le))
        rw [htop, Subgroup.card_top, hcardG] at hc
        have hzy := Nat.eq_of_mul_eq_mul_left Nat.card_pos hc
        refine isCyclic_of_orderOf_eq_card (⟨y, hy⟩ : (Q : Subgroup G)) ?_
        rw [Subgroup.orderOf_mk, ← Nat.card_zpowers, hzy]
    exact commute_of_le_coprime_of_sup_lt_top hG hcop le_rfl (Subgroup.zpowers_le.mpr hy) hlt
      x hx y (Subgroup.mem_zpowers y)
  have hyq_cent : ∀ y ∈ (Q : Subgroup G), y ^ q ∈ Subgroup.center G := by
    intro y hy
    by_cases hy1 : y = 1
    · rw [hy1, one_pow]; exact (Subgroup.center G).one_mem
    have hu_ne1 : (⟨y, hy⟩ : (Q : Subgroup G)) ≠ 1 := fun h ↦ hy1 (congrArg Subtype.val h)
    have hq_dvd_ord : q ∣ orderOf y := Subgroup.orderOf_mk y hy ▸ Q.isPGroup.dvd_orderOf hu_ne1
    have hord_pos : 0 < orderOf y :=
      Subgroup.orderOf_mk y hy ▸ orderOf_pos (⟨y, hy⟩ : (Q : Subgroup G))
    have hord_yq : orderOf (y ^ q) < Nat.card Q := by
      rw [orderOf_pow' y (Fact.out : q.Prime).ne_zero, Nat.gcd_eq_right hq_dvd_ord]
      exact lt_of_lt_of_le (Nat.div_lt_self hord_pos (Fact.out : q.Prime).one_lt)
        (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_card_of_mem hy))
    let K := Subgroup.zpowers (y ^ q)
    have hK_le : K ≤ (Q : Subgroup G) := Subgroup.zpowers_le.mpr ((Q : Subgroup G).pow_mem hy q)
    have hPK_lt : (P : Subgroup G) ⊔ K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have hc := card_sup_eq_mul_of_le_normalizer_of_disjoint Subgroup.le_normalizer_of_normal
        (eq_bot_iff.mpr ((inf_le_inf_left _ hK_le).trans hinf.le))
      rw [htop, Subgroup.card_top, hcardG, Nat.card_zpowers] at hc
      exact hord_yq.ne (Nat.eq_of_mul_eq_mul_left Nat.card_pos hc.symm)
    have hc_P := commute_of_le_coprime_of_sup_lt_top hG hcop le_rfl hK_le hPK_lt
    have hcent_top : (P : Subgroup G) ⊔ (Q : Subgroup G) ≤ Subgroup.centralizer ({y ^ q} : Set G) :=
      sup_le
        (fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦
          hm ▸ (hc_P x hx (y ^ q) (Subgroup.mem_zpowers _)).symm.eq)
        (fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ hm ▸ congrArg Subtype.val
          (mul_comm' (⟨y ^ q, (Q : Subgroup G).pow_mem hy q⟩ : (Q : Subgroup G)) ⟨z, hz⟩))
    rw [hsup] at hcent_top
    exact Subgroup.mem_center_iff.mpr fun g ↦
      (Subgroup.mem_centralizer_iff.mp (hcent_top (Subgroup.mem_top g)) (y ^ q) rfl).symm
  have hact : ∀ N : Subgroup G, N < (P : Subgroup G) →
      (Q : Subgroup G) ≤ Subgroup.normalizer (N : Set G) →
      ∀ x ∈ N, ∀ y ∈ (Q : Subgroup G), Commute x y := fun N hN_lt hN_norm ↦ by
    have hNQ_lt : N ⊔ (Q : Subgroup G) < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
      have hc := card_sup_eq_mul_of_le_normalizer_of_disjoint hN_norm
        (eq_bot_iff.mpr ((inf_le_inf_right _ hN_lt.le).trans hinf.le))
      rw [htop, Subgroup.card_top, hcardG] at hc
      exact (card_lt_card_of_lt hN_lt).ne (Nat.eq_of_mul_eq_mul_right Nat.card_pos hc.symm)
    exact commute_of_le_coprime_of_sup_lt_top hG hcop hN_lt.le le_rfl hNQ_lt
  have hcommG_eq : _root_.commutator G = (P : Subgroup G) := by
    let πP := QuotientGroup.mk' (P : Subgroup G)
    have hcomp_PQ :=
      Subgroup.isComplement'_of_card_mul_and_disjoint hcardG.symm (disjoint_iff.mpr hinf)
    have hφ_surj : ∀ qbar : G ⧸ (P : Subgroup G), ∃ y ∈ (Q : Subgroup G), πP y = qbar :=
      fun qbar ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (P : Subgroup G) qbar
        obtain ⟨x, hxP, y, hyQ, rfl⟩ := Set.mem_mul.mp (hcomp_PQ.mul_eq ▸ Set.mem_univ g)
        have hx1 : πP x = 1 := (QuotientGroup.eq_one_iff x).mpr hxP
        exact ⟨y, hyQ, by rw [map_mul, hx1, one_mul]⟩
    have : IsMulCommutative (G ⧸ (P : Subgroup G)) := ⟨⟨fun u v ↦ by
      obtain ⟨y₁, hy₁, rfl⟩ := hφ_surj u; obtain ⟨y₂, hy₂, rfl⟩ := hφ_surj v
      rw [← map_mul, ← map_mul]
      exact congrArg πP
        (congrArg Subtype.val (mul_comm' (⟨y₁, hy₁⟩ : (Q : Subgroup G)) ⟨y₂, hy₂⟩))⟩⟩
    have hcomm_le : _root_.commutator G ≤ (P : Subgroup G) :=
      Subgroup.Normal.quotient_commutative_iff_commutator_le.mp inferInstance
    refine (eq_or_lt_of_le hcomm_le).resolve_right fun hlt_C ↦ ?_
    have hc_CQ := hact (_root_.commutator G) hlt_C Subgroup.le_normalizer_of_normal
    refine hnot_all_comm fun x _ y hy ↦ commutatorElement_eq_one_iff_commute.mp ?_
    let c : G := ⁅x, y⁆
    have hcC : c ∈ _root_.commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
    have hy_pow : y ^ Nat.card Q = 1 :=
      congrArg Subtype.val (pow_card_eq_one' (x := (⟨y, hy⟩ : (Q : Subgroup G))))
    have hc_pow : c ^ Nat.card Q = 1 := by
      calc c ^ Nat.card Q = (c * y) ^ Nat.card Q := by
            rw [(hc_CQ c hcC y hy).mul_pow, hy_pow, mul_one]
        _ = (x * y * x⁻¹) ^ Nat.card Q := by congr 1; simp [c, commutatorElement_def, mul_assoc]
        _ = 1 := by rw [conj_pow, hy_pow, mul_one, mul_inv_cancel]
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop
      (orderOf_dvd_card_of_mem (hcomm_le hcC)) (orderOf_dvd_of_pow_eq_one hc_pow))
  obtain ⟨hPQ_eq, hfrat_cent⟩ :=
    commutator_sylow_eq_and_frattini_le_center P hP_ne (Q : Subgroup G) hsup hcommG_eq hact
  exact ⟨hQ_cyc, hyq_cent, hcommG_eq, hPQ_eq, hact, hfrat_cent⟩

/-- **Schmidt's Sylow Structure Theorem (1924)**: for every finite Schmidt group `G`, there exist
distinct primes `p` and `q`, a normal nontrivial Sylow `p`-subgroup `P` of `G`, and a cyclic
nontrivial Sylow `q`-subgroup `Q` of `G` such that `P ⊓ Q = ⊥`, `P ⊔ Q = ⊤`,
`Nat.card G = Nat.card P * Nat.card Q`, `y ^ q ∈ Subgroup.center G` for all `y ∈ Q`,
`commutator G = P`, every proper `Q`-normalized subgroup `N < P` is centralized by `Q`, and
`(frattini P).map P.subtype ≤ Subgroup.center G`. -/
theorem Group.IsSchmidtGroup.exists_sylow_structure {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) :
    ∃ (p q : ℕ) (P : Sylow p G) (Q : Sylow q G),
      p.Prime ∧ q.Prime ∧ p ≠ q ∧
      (P : Subgroup G).Normal ∧ (P : Subgroup G) ≠ ⊥ ∧
      IsCyclic (Q : Subgroup G) ∧ (Q : Subgroup G) ≠ ⊥ ∧
      (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ ∧
      (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ ∧
      Nat.card G = Nat.card P * Nat.card Q ∧
      (∀ y ∈ (Q : Subgroup G), y ^ q ∈ Subgroup.center G) ∧
      _root_.commutator G = (P : Subgroup G) ∧
      (∀ N : Subgroup G, N < (P : Subgroup G) →
        (Q : Subgroup G) ≤ Subgroup.normalizer (N : Set G) →
        ∀ x ∈ N, ∀ y ∈ (Q : Subgroup G), Commute x y) ∧
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ≤ Subgroup.center G := by
  obtain ⟨p, q, P, hp_p, hq_p, hpq, hP_norm, hP_ne, hQ_all⟩ := exists_normal_sylow_prime hG
  have : Fact p.Prime := ⟨hp_p⟩; have : Fact q.Prime := ⟨hq_p⟩
  let Q : Sylow q G := Classical.arbitrary (Sylow q G)
  obtain ⟨hQ_ne, hinf, hsup, hcard⟩ := hQ_all Q
  obtain ⟨hQ_cyc, hyq, hcomm, -, hact, hfrat⟩ :=
    sylow_properties_of_complement hG hpq P hP_ne Q hQ_ne hinf hsup hcard
  exact ⟨p, q, P, Q, hp_p, hq_p, hpq, hP_norm, hP_ne, hQ_cyc, hQ_ne,
    hinf, hsup, hcard, hyq, hcomm, hact, hfrat⟩

/-- **Uniqueness and Conjugacy Transfer for Schmidt Sylow Pairs**: if `G` is a finite Schmidt
group, `p ≠ q` are distinct primes, `P` is a nontrivial normal Sylow `p`-subgroup of `G`, and `Q`
is a nontrivial Sylow `q`-subgroup of `G`, then `(P, Q)` satisfies all properties of Schmidt's
Sylow structure theorem together with `⁅(P : Subgroup G), (Q : Subgroup G)⁆ = (P : Subgroup G)`. -/
theorem Group.IsSchmidtGroup.sylow_structure_of_normal {G : Type*} [Group G] [Finite G]
    (hG : Group.IsSchmidtGroup G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    (P : Sylow p G) [(P : Subgroup G).Normal] (hP : (P : Subgroup G) ≠ ⊥)
    (Q : Sylow q G) (hQ : (Q : Subgroup G) ≠ ⊥) :
    IsCyclic (Q : Subgroup G) ∧
      (P : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ ∧
      (P : Subgroup G) ⊔ (Q : Subgroup G) = ⊤ ∧
      Nat.card G = Nat.card P * Nat.card Q ∧
      (∀ y ∈ (Q : Subgroup G), y ^ q ∈ Subgroup.center G) ∧
      _root_.commutator G = (P : Subgroup G) ∧
      ⁅(P : Subgroup G), (Q : Subgroup G)⁆ = (P : Subgroup G) ∧
      (∀ N : Subgroup G, N < (P : Subgroup G) →
        (Q : Subgroup G) ≤ Subgroup.normalizer (N : Set G) →
        ∀ x ∈ N, ∀ y ∈ (Q : Subgroup G), Commute x y) ∧
      (frattini (P : Subgroup G)).map (P : Subgroup G).subtype ≤ Subgroup.center G := by
  obtain ⟨p₀, q₀, P₀, hp₀, hq₀, hpq₀, hP₀_norm, hP₀_ne, hQ₀_all⟩ := exists_normal_sylow_prime hG
  have : Fact p₀.Prime := ⟨hp₀⟩; have : Fact q₀.Prime := ⟨hq₀⟩
  let Q₀ : Sylow q₀ G := Classical.arbitrary (Sylow q₀ G)
  obtain ⟨-, -, hsup₀, hcard₀⟩ := hQ₀_all Q₀
  have prime_dvd_of_ne_bot : ∀ {r : ℕ} [Fact r.Prime] (S : Sylow r G),
      (S : Subgroup G) ≠ ⊥ → r = p₀ ∨ r = q₀ := fun {r} _ S hS ↦ by
    obtain ⟨m, hm⟩ := S.isPGroup.exists_card_eq
    have hm0 : m ≠ 0 := fun h0 ↦ hS (Subgroup.card_eq_one.mp (by rw [hm, h0, pow_zero]))
    have hd : r ∣ Nat.card G :=
      (dvd_pow_self r hm0).trans (hm ▸ Subgroup.card_subgroup_dvd_card (S : Subgroup G))
    obtain ⟨a₀, ha₀⟩ := P₀.isPGroup.exists_card_eq
    obtain ⟨b₀, hb₀⟩ := Q₀.isPGroup.exists_card_eq
    rw [hcard₀, ha₀, hb₀] at hd
    exact ((Fact.out : r.Prime).dvd_mul.mp hd).imp
      (fun h1 ↦ (Nat.prime_dvd_prime_iff_eq Fact.out hp₀).mp
        ((Fact.out : r.Prime).dvd_of_dvd_pow h1))
      (fun h2 ↦ (Nat.prime_dvd_prime_iff_eq Fact.out hq₀).mp
        ((Fact.out : r.Prime).dvd_of_dvd_pow h2))
  have hp_eq : p = p₀ := (prime_dvd_of_ne_bot P hP).resolve_right fun hp_q₀ ↦ by
    subst hp_q₀
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q₀
    rw [Sylow.smul_eq_of_normal] at hg
    have : (Q₀ : Subgroup G).Normal := hg ▸ ‹(P : Subgroup G).Normal›
    have : Group.IsNilpotent ↥(P₀ : Subgroup G) := P₀.isPGroup.isNilpotent
    have : Group.IsNilpotent ↥(Q₀ : Subgroup G) := Q₀.isPGroup.isNilpotent
    have : Group.IsNilpotent ↥((P₀ : Subgroup G) ⊔ (Q₀ : Subgroup G)) :=
      Subgroup.isNilpotent_sup_of_normal (P₀ : Subgroup G) (Q₀ : Subgroup G)
    rw [hsup₀] at this
    exact hG.not_isNilpotent ((isNilpotent_congr_mulEquiv Subgroup.topEquiv).mp this)
  subst hp_eq
  have hP_eq : P = P₀ := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P₀; rwa [Sylow.smul_eq_of_normal] at hg
  subst hP_eq
  have hq_eq : q = q₀ := (prime_dvd_of_ne_bot Q hQ).resolve_left hpq.symm
  subst hq_eq
  obtain ⟨-, hinf, hsup, hcard⟩ := hQ₀_all Q
  obtain ⟨hQ_cyc, hyq, hcomm, hPQ, hact, hfrat⟩ :=
    sylow_properties_of_complement hG hpq P hP Q hQ hinf hsup hcard
  exact ⟨hQ_cyc, hinf, hsup, hcard, hyq, hcomm, hPQ, hact, hfrat⟩

end SylowStructure

end PaperLib

end
