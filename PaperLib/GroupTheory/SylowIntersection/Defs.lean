module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import PaperLib.GroupTheory.Nilpotent.Hypercenter
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.SemidirectProduct

import PaperLib.GroupTheory.Finite.PCriterion
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Sylow Intersections, Baer's Hypercenter Theorem, and Synchronization

Foundational definitions, Baer's hypercenter characterizations, metanilpotent groups, Sylow
core-intersection properties, good elements, conjugate-intersection probabilities, Brodkey's
abelian Sylow theorem, direct-power formulas, canonical open synchronization conjectures, and
`[Nontrivial]` separation witnesses.

## Main declarations

- `Group.nonNormalSylowPrimes`, `Group.DistinctSylowProduct`,
  `Group.instMulActionDistinctSylowProduct`, `Subgroup.IsMaximalNilpotent`,
  `Group.IsMetanilpotent`.
- `Subgroup.hypercenter_eq_sInf_isMaximalNilpotent`,
  `Subgroup.hypercenter_eq_iInf_normalizer_sylow`,
  `Subgroup.hypercenter_eq_ker_mulAction_distinctSylowProduct`,
  `Subgroup.fittingSubgroup_quotient_hypercenter`.
- `Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup`,
  `Group.IsMetanilpotent.isSolvable`, `Group.IsMetanilpotent.quotient`,
  `Group.IsMetanilpotent.subgroup`,
  `Group.IsMetanilpotent.isHallPiSubgroup_fittingSubgroup_of_eq_pCore`.
- `Group.HasSylowCoreIntersectionAt`, `Group.HasSylowCoreIntersection`, `Sylow.goodElements`,
  `Subgroup.conjInterNeBotProb`, `Group.hasSylowCoreIntersectionAt_iff_forall_sylow`,
  `Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt`,
  `Sylow.mul_mem_goodElements_of_mem_normalizer`, `Sylow.natCard_goodElements_eq`,
  `Subgroup.conjInterNeBotProb_conj_eq`,
  `Group.hasSylowCoreIntersectionAt_of_isMulCommutative_sylow`,
  `Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint`, `Subgroup.normalCore_le_piCore`,
  `Subgroup.normalCore_le_inf_fittingSubgroup`, `Subgroup.normalCore_eq_piCore_of_le`,
  `Subgroup.inf_conj_le_fittingSubgroup_iff_forall_prime_pCore`, `Sylow.pi`,
  `Sylow.goodElements_pi`, `Sylow.natCard_goodElements_pi`.
- `Group.SylowSynchronizationFor`, `Group.SylowSynchronizationConjecture`,
  `Group.CoreSylowSynchronizationFor`, `Group.CoreSylowSynchronizationConjecture`,
  `Group.OddOrderNilpotentFittingConjecture`,
  `Group.sylowSynchronizationFor_of_isPretransitive_distinctSylowProduct`,
  `Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor`,
  `Group.coreSylowSynchronizationConjecture_of_sylowSynchronizationConjecture`,
  `Group.exists_conj_inf_le_fittingSubgroup_of_coreSylowSynchronizationFor`.
- `Group.isMetanilpotent_perm_fin_three`, `Group.hasSylowCoreIntersection_perm_fin_three`,
  `Sylow.natCard_goodElements_two_perm_fin_three`, `Sylow.goodElements_ratio_two_perm_fin_three`,
  `Group.f3SqD8Action`, `Group.F3SqSemidirectD8`, `Subgroup.pCore_two_f3SqSemidirectD8_eq_bot`,
  `Group.not_hasSylowCoreIntersectionAt_two_f3SqSemidirectD8`,
  `Group.not_hasSylowCoreIntersection_f3SqSemidirectD8`.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise commutatorElement
/-! ### 1. Non-normal Sylow primes, distinct-Sylow product, maximal nilpotent, and metanilpotent -/

/-- The set $\rho(G)$ of primes $p$ for which $G$ has a non-normal Sylow $p$-subgroup. -/
def Group.nonNormalSylowPrimes (G : Type*) [Group G] : Set ℕ :=
  {p | p.Prime ∧ ∃ P : Sylow p G, ¬ (P : Subgroup G).Normal}

theorem Group.nonNormalSylowPrimes_def (G : Type*) [Group G] :
    Group.nonNormalSylowPrimes G = {p | p.Prime ∧ ∃ P : Sylow p G, ¬ (P : Subgroup G).Normal} := rfl

/-- The *distinct-Sylow product* $\mathcal{DS}(G) = \prod_{p \in \rho(G)} \mathrm{Syl}_p(G)$. -/
def Group.DistinctSylowProduct (G : Type*) [Group G] :=
  ∀ p : Group.nonNormalSylowPrimes G, Sylow p.val G

theorem Group.distinctSylowProduct_def (G : Type*) [Group G] :
    Group.DistinctSylowProduct G = ∀ p : Group.nonNormalSylowPrimes G, Sylow p.val G := rfl

/-- A group $G$ is *metanilpotent* if it has a normal nilpotent subgroup $N$ with $G / N$
nilpotent. -/
def Group.IsMetanilpotent (G : Type*) [Group G] : Prop :=
  ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N)

theorem Group.isMetanilpotent_def (G : Type*) [Group G] : Group.IsMetanilpotent G =
    ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N) := rfl

@[simp, grind =]
theorem Group.isMetanilpotent_iff (G : Type*) [Group G] : Group.IsMetanilpotent G ↔
    ∃ (N : Subgroup G) (_ : N.Normal), Group.IsNilpotent N ∧ Group.IsNilpotent (G ⧸ N) := Iff.rfl

section DistinctSylowAndMetanilpotent
variable {G H : Type*} [Group G] [Group H]

/-- Transport a Sylow $p$-subgroup along a group isomorphism $e : G \simeq_* H$. -/
def Sylow.mapEquiv {p : ℕ} (e : G ≃* H) : Sylow p G ≃ Sylow p H where
  toFun P := P.comapOfInjective e.symm.toMonoidHom e.symm.injective
    fun x _ ↦ ⟨e x, e.symm_apply_apply x⟩
  invFun Q := Q.comapOfInjective e.toMonoidHom e.injective
    fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩
  left_inv P := by ext x; simp [Sylow.coe_comapOfInjective]
  right_inv Q := by ext y; simp [Sylow.coe_comapOfInjective]

@[simp, grind =]
theorem Sylow.coe_mapEquiv {p : ℕ} (e : G ≃* H) (P : Sylow p G) :
    ((Sylow.mapEquiv e P : Sylow p H) : Subgroup H) = (P : Subgroup G).map (e : G →* H) := by
  ext y; change e.symm y ∈ (P : Subgroup G) ↔ ∃ x ∈ (P : Subgroup G), e x = y
  exact ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩,
    fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx⟩

@[simp, grind =]
theorem Sylow.mapEquiv_smul {p : ℕ} (e : G ≃* H) (g : G) (P : Sylow p G) :
    Sylow.mapEquiv e (g • P) = e g • Sylow.mapEquiv e P := by
  apply Sylow.ext
  rw [Sylow.coe_mapEquiv, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul, Sylow.coe_mapEquiv]
  change ((P : Subgroup G).map (MulAut.conj g).toMonoidHom).map (e : G →* H) =
    ((P : Subgroup G).map (e : G →* H)).map (MulAut.conj (e g)).toMonoidHom
  rw [Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply]

@[simp, grind =]
theorem Group.mem_nonNormalSylowPrimes_iff {p : ℕ} :
    p ∈ Group.nonNormalSylowPrimes G ↔ p.Prime ∧ ∃ P : Sylow p G, ¬ (P : Subgroup G).Normal :=
  Iff.rfl

/-- Group isomorphisms preserve `Group.nonNormalSylowPrimes`. -/
theorem MulEquiv.nonNormalSylowPrimes_eq (e : G ≃* H) :
    Group.nonNormalSylowPrimes G = Group.nonNormalSylowPrimes H := by
  ext p; simp only [Group.mem_nonNormalSylowPrimes_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨P, hP⟩ ↦ ⟨Sylow.mapEquiv e P, ?_⟩,
    fun ⟨Q, hQ⟩ ↦ ⟨Sylow.mapEquiv e.symm Q, ?_⟩⟩
  · rw [Sylow.coe_mapEquiv]; exact fun h ↦ hP (e.normal_map_iff.mp h)
  · rw [Sylow.coe_mapEquiv]; exact fun h ↦ hQ (e.symm.normal_map_iff.mp h)

namespace Group

/-- Coordinatewise left conjugation action of $G$ on `Group.DistinctSylowProduct G`. -/
instance instMulActionDistinctSylowProduct : MulAction G (DistinctSylowProduct G) where
  smul g P := fun p ↦ g • P p
  one_smul P := funext fun p ↦ one_smul G (P p)
  mul_smul g₁ g₂ P := funext fun p ↦ mul_smul g₁ g₂ (P p)

@[simp, grind =]
theorem distinctSylowProduct_smul_apply (g : G) (P : DistinctSylowProduct G)
    (p : nonNormalSylowPrimes G) : (g • P) p = g • P p := rfl

/-- `Group.DistinctSylowProduct G` is always nonempty. -/
instance instNonemptyDistinctSylowProduct : Nonempty (DistinctSylowProduct G) :=
  ⟨fun p ↦ p.property.2.choose⟩
end Group

/-- Group isomorphisms induce a bijection between distinct-Sylow products. -/
def MulEquiv.distinctSylowProductEquiv (e : G ≃* H) :
    Group.DistinctSylowProduct G ≃ Group.DistinctSylowProduct H where
  toFun P q := Sylow.mapEquiv e (P ⟨q.val, e.nonNormalSylowPrimes_eq.symm ▸ q.property⟩)
  invFun Q p := Sylow.mapEquiv e.symm (Q ⟨p.val, e.nonNormalSylowPrimes_eq ▸ p.property⟩)
  left_inv P := funext fun p ↦ by ext x; simp [Sylow.coe_mapEquiv, Subgroup.map_map]
  right_inv Q := funext fun q ↦ by ext y; simp [Sylow.coe_mapEquiv, Subgroup.map_map]

@[simp, grind =]
theorem MulEquiv.distinctSylowProductEquiv_apply (e : G ≃* H)
    (P : Group.DistinctSylowProduct G) (q : Group.nonNormalSylowPrimes H) :
    e.distinctSylowProductEquiv P q =
      Sylow.mapEquiv e (P ⟨q.val, e.nonNormalSylowPrimes_eq.symm ▸ q.property⟩) := rfl

@[simp, grind =]
theorem MulEquiv.distinctSylowProductEquiv_smul (e : G ≃* H) (g : G)
    (P : Group.DistinctSylowProduct G) :
    e.distinctSylowProductEquiv (g • P) = e g • e.distinctSylowProductEquiv P :=
  funext fun _ ↦ Sylow.mapEquiv_smul e g _

/-- A subgroup $K \le G$ is *maximal nilpotent* if it is nilpotent and maximal among nilpotent
subgroups of $G$. -/
def Subgroup.IsMaximalNilpotent (K : Subgroup G) : Prop :=
  Group.IsNilpotent K ∧ ∀ M : Subgroup G, Group.IsNilpotent M → K ≤ M → M = K

theorem Subgroup.isMaximalNilpotent_def (K : Subgroup G) : K.IsMaximalNilpotent =
    (Group.IsNilpotent K ∧ ∀ M : Subgroup G, Group.IsNilpotent M → K ≤ M → M = K) := rfl

@[simp, grind =]
theorem Subgroup.isMaximalNilpotent_iff {K : Subgroup G} : K.IsMaximalNilpotent ↔
    Group.IsNilpotent K ∧ ∀ M : Subgroup G, Group.IsNilpotent M → K ≤ M → M = K := Iff.rfl

private lemma isMaximalNilpotent_map_of (e : G ≃* H) {K : Subgroup G}
    (hK : K.IsMaximalNilpotent) : (K.map (e : G →* H)).IsMaximalNilpotent := by
  refine ⟨(Group.isNilpotent_congr (e.subgroupMap K)).mp hK.1, fun M hM hKM ↦ ?_⟩
  let M' : Subgroup G := M.map (e.symm : H →* G)
  have hM' : Group.IsNilpotent M' := (Group.isNilpotent_congr (e.symm.subgroupMap M)).mp hM
  have hKM' : K ≤ M' := by
    simpa [M', Subgroup.map_map] using Subgroup.map_mono (f := (e.symm : H →* G)) hKM
  calc M = M'.map (e : G →* H) := by simp [M', Subgroup.map_map]
    _ = K.map (e : G →* H) := congrArg (Subgroup.map (e : G →* H)) (hK.2 M' hM' hKM')

/-- Group isomorphisms preserve maximal nilpotent subgroups. -/
@[grind =]
theorem MulEquiv.isMaximalNilpotent_map_iff (e : G ≃* H) {K : Subgroup G} :
    (K.map (e : G →* H)).IsMaximalNilpotent ↔ K.IsMaximalNilpotent :=
  ⟨fun h ↦ by simpa [Subgroup.map_map] using isMaximalNilpotent_map_of e.symm h,
    isMaximalNilpotent_map_of e⟩

/-- In a finite group $G$, every nilpotent subgroup lies in a maximal nilpotent subgroup. -/
theorem Subgroup.exists_le_isMaximalNilpotent [Finite G] {K : Subgroup G} [Group.IsNilpotent K] :
    ∃ M : Subgroup G, K ≤ M ∧ M.IsMaximalNilpotent := by
  obtain ⟨M, hM, hmax⟩ := Set.Finite.exists_maximal
    (Set.toFinite {L : Subgroup G | K ≤ L ∧ Group.IsNilpotent L}) ⟨K, le_rfl, inferInstance⟩
  exact ⟨M, hM.1, hM.2, fun L hL hML ↦ le_antisymm (hmax ⟨hM.1.trans hML, hL⟩ hML) hML⟩

/-- Every nilpotent group is metanilpotent. -/
theorem Group.IsNilpotent.isMetanilpotent [Group.IsNilpotent G] : Group.IsMetanilpotent G :=
  ⟨⊥, inferInstance, inferInstance,
    (Group.isNilpotent_congr (QuotientGroup.quotientBot (G := G))).mpr inferInstance⟩

/-- Every metanilpotent group is solvable. -/
theorem Group.IsMetanilpotent.isSolvable (hG : Group.IsMetanilpotent G) : Group.IsSolvable G := by
  obtain ⟨N, _, _, _⟩ := hG
  exact (Group.isSolvable_iff_subgroup_quotient N).mpr ⟨inferInstance, inferInstance⟩

/-- Surjective homomorphisms preserve metanilpotency. -/
theorem Group.IsMetanilpotent.of_surjective (hG : Group.IsMetanilpotent G) (f : G →* H)
    (hf : Function.Surjective f) : Group.IsMetanilpotent H := by
  obtain ⟨N, hN, _, _⟩ := hG
  let M : Subgroup H := N.map f; have hM_norm : M.Normal := Subgroup.Normal.map hN f hf
  let φ : N →* M := (f.domRestrict N).codRestrict M fun x ↦ ⟨x.val, x.property, rfl⟩
  let ψ : G ⧸ N →* H ⧸ M := QuotientGroup.lift N ((QuotientGroup.mk' M).comp f) fun x hx ↦ by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨x, hx, rfl⟩
  refine ⟨M, hM_norm,
    Group.nilpotent_of_surjective φ fun ⟨_, ⟨x, hx, hfx⟩⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hfx⟩,
    Group.nilpotent_of_surjective ψ fun q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective M q; obtain ⟨x, rfl⟩ := hf y
  exact ⟨QuotientGroup.mk' N x, rfl⟩

/-- Every quotient of a metanilpotent group is metanilpotent. -/
theorem Group.IsMetanilpotent.quotient (hG : Group.IsMetanilpotent G) (N : Subgroup G)
    [N.Normal] : Group.IsMetanilpotent (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

/-- Group isomorphisms preserve metanilpotency. -/
theorem MulEquiv.isMetanilpotent_congr (e : G ≃* H) :
    Group.IsMetanilpotent G ↔ Group.IsMetanilpotent H :=
  ⟨fun h ↦ h.of_surjective e.toMonoidHom e.surjective,
    fun h ↦ h.of_surjective e.symm.toMonoidHom e.symm.surjective⟩

/-- Every subgroup of a metanilpotent group is metanilpotent. -/
theorem Group.IsMetanilpotent.subgroup (hG : Group.IsMetanilpotent G) (K : Subgroup G) :
    Group.IsMetanilpotent K := by
  obtain ⟨N, _, _, _⟩ := hG
  let M : Subgroup K := N.subgroupOf K; have hM_norm : M.Normal := Subgroup.normal_subgroupOf
  let ι : M →* N := ⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, rfl⟩, fun _ _ ↦ rfl⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : N ↦ (z : G)) h))
  let φ : K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hφ_ker : φ.ker = M := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  exact ⟨M, hM_norm,
    (Group.isNilpotent_congr (MonoidHom.ofInjective hι_inj)).mpr (Subgroup.isNilpotent ι.range),
    (Group.isNilpotent_congr ((QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ))).mpr (Subgroup.isNilpotent φ.range)⟩
end DistinctSylowAndMetanilpotent
/-! ### 2. Baer's hypercenter characterizations and finite metanilpotent groups -/

section BaerHypercenterAndMetanilpotent
variable {G : Type*} [Group G] [Finite G]

private lemma hypercenter_le_sInf_isMaximalNilpotent :
    Subgroup.hypercenter G ≤ sInf {M : Subgroup G | M.IsMaximalNilpotent} := by
  refine le_sInf fun M hM ↦ ?_
  let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
  have : Group.IsNilpotent M := hM.1
  let φ : M →* (H ⊔ M).map π :=
    (π.comp M.subtype).codRestrict _ fun x ↦ ⟨x.val, (le_sup_right : M ≤ H ⊔ M) x.property, rfl⟩
  have hφ_surj : Function.Surjective φ := fun ⟨y, hy⟩ ↦ by
    have hmap_eq : (H ⊔ M).map π = M.map π := by
      rw [Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr (QuotientGroup.ker_mk' H).symm.le,
        bot_sup_eq]
    obtain ⟨m, hm, hmy⟩ := Subgroup.mem_map.mp (hmap_eq ▸ hy)
    exact ⟨⟨m, hm⟩, Subtype.ext hmy⟩
  have : Group.IsNilpotent ↥((H ⊔ M).map π) := Group.nilpotent_of_surjective φ hφ_surj
  have hHM_nil : Group.IsNilpotent ↥(H ⊔ M) :=
    Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_isHypercentral
      (Subgroup.isHypercentral_iff.mpr le_rfl)
  exact le_sup_left.trans (hM.2 (H ⊔ M) hHM_nil le_sup_right).le

private lemma sInf_isMaximalNilpotent_le_iInf_normalizer_sylow :
    sInf {M : Subgroup G | M.IsMaximalNilpotent} ≤
      ⨅ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) := by
  refine le_iInf fun p ↦ le_iInf fun hp ↦ le_iInf fun P ↦ ?_
  have : Fact p.Prime := ⟨hp⟩; have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup.isNilpotent
  obtain ⟨M, hPM, hM⟩ := Subgroup.exists_le_isMaximalNilpotent (K := (P : Subgroup G))
  have : Group.IsNilpotent M := hM.1
  have hPM_norm : ((P : Subgroup G).subgroupOf M).Normal :=
    ((Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩).subgroupOf hPM).normal_of_isNilpotent
  refine (sInf_le hM).trans fun m hm ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦
    ⟨fun hxP ↦ by simpa [Subgroup.mem_subgroupOf] using hPM_norm.conj_mem ⟨x, hPM hxP⟩ hxP ⟨m, hm⟩,
     fun hmx ↦ by simpa [Subgroup.mem_subgroupOf, mul_assoc] using
       hPM_norm.conj_mem ⟨m * x * m⁻¹, hPM hmx⟩ hmx ⟨m⁻¹, M.inv_mem hm⟩⟩

private lemma iInf_normalizer_sylow_le_hypercenter :
    (⨅ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G)) ≤
      Subgroup.hypercenter G := by
  let I : Subgroup G := ⨅ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G)
  have hI_mem : ∀ {x : G}, x ∈ I ↔
      ∀ (p : ℕ), p.Prime → ∀ (P : Sylow p G), x ∈ Subgroup.normalizer (P : Set G) := by
    intro x; simp [I, Subgroup.mem_iInf]
  have hI_norm : I.Normal := ⟨fun x hx g ↦ hI_mem.mpr fun p hp P ↦ by
    rw [← Sylow.smul_eq_iff_mem_normalizer, mul_smul, mul_smul,
      Sylow.smul_eq_iff_mem_normalizer.mpr (hI_mem.mp hx p hp (g⁻¹ • P)),
      ← mul_smul, mul_inv_cancel, one_smul]⟩
  have hI_nil : Group.IsNilpotent I := Group.isNilpotent_iff_forall_isPClosed.mpr fun p hp ↦ by
    have : Fact p.Prime := ⟨hp⟩
    refine (Group.isPClosed_iff_forall_sylow_normal hp).mpr fun Q ↦ ?_
    obtain ⟨P, hPQ⟩ := Q.exists_comap_subtype_eq
    rw [show (Q : Subgroup I) = (P : Subgroup G).subgroupOf I by rw [← hPQ]; rfl]
    exact ⟨fun x hx g ↦ (Subgroup.mem_normalizer_iff.mp (hI_mem.mp g.property p hp P)
        (x : G)).mp hx⟩
  have hI_eq : I = ⨆ p ∈ (Nat.card I).primeFactors, (Subgroup.pCore p I).map I.subtype := by
    calc I = (⊤ : Subgroup I).map I.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
      _ = (Subgroup.fittingSubgroup I).map I.subtype := by
        rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hI_nil]
      _ = ⨆ p ∈ (Nat.card I).primeFactors, (Subgroup.pCore p I).map I.subtype := by
        rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
  change I ≤ Subgroup.hypercenter G; rw [hI_eq]; refine iSup₂_le fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem; have : Fact p.Prime := ⟨hp⟩
  let K : Subgroup G := (Subgroup.pCore p I).map I.subtype
  have hK_norm : K.Normal := ConjAct.normal_of_characteristic_of_normal
  have hK_p : IsPGroup p K := (Subgroup.isPGroup_pCore p I).map I.subtype
  refine Subgroup.isHypercentral_of_isPGroup_quotient_centralizer_of_prime hp hK_p
    (isPiGroup_singleton_iff_isPGroup.mp (isPiGroup_iff_prime_dvd_card.mpr fun q hq hdvd ↦ ?_))
  by_contra hqp; have : Fact q.Prime := ⟨hq⟩; obtain ⟨R⟩ : Nonempty (Sylow q G) := inferInstance
  have hR_le_C : (R : Subgroup G) ≤ Subgroup.centralizer (K : Set G) := fun r hr k hk ↦ by
    have hcomm_K : k * r * k⁻¹ * r⁻¹ ∈ K := by
      simpa [mul_assoc] using K.mul_mem hk (hK_norm.conj_mem k⁻¹ (K.inv_mem hk) r)
    have hcomm_R : k * r * k⁻¹ * r⁻¹ ∈ (R : Subgroup G) := R.mul_mem
      ((Subgroup.mem_normalizer_iff.mp (hI_mem.mp (Subgroup.map_subtype_le _ hk) q hq R) r).mp hr)
      (R.inv_mem hr)
    have h1 : k * r * k⁻¹ * r⁻¹ = 1 := Subgroup.disjoint_def.mp (IsPiGroup.disjoint_of_disjoint
      (Set.disjoint_singleton.mpr fun h ↦ hqp (Set.mem_singleton_iff.mpr h.symm))
      (isPiGroup_singleton_iff_isPGroup.mpr hK_p)
      (isPiGroup_singleton_iff_isPGroup.mpr R.isPGroup)) hcomm_K hcomm_R
    calc k * r = (k * r * k⁻¹ * r⁻¹) * (r * k) := by group
      _ = r * k := by rw [h1, one_mul]
  rw [← Subgroup.index_eq_card] at hdvd
  exact R.not_dvd_index (hdvd.trans (Subgroup.index_dvd_of_le hR_le_C))

/-- **Baer's hypercenter characterization (maximal nilpotent intersection)**: in a finite group $G$,
$\mathcal{H}(G)$ equals the intersection of all maximal nilpotent subgroups of $G$. -/
theorem Subgroup.hypercenter_eq_sInf_isMaximalNilpotent :
    Subgroup.hypercenter G = sInf {M : Subgroup G | M.IsMaximalNilpotent} :=
  le_antisymm hypercenter_le_sInf_isMaximalNilpotent
    (sInf_isMaximalNilpotent_le_iInf_normalizer_sylow.trans iInf_normalizer_sylow_le_hypercenter)

/-- **Baer's hypercenter characterization (Sylow normalizers)**: in a finite group $G$,
$\mathcal{H}(G)$ equals the intersection of all Sylow normalizers $N_G(P)$. -/
theorem Subgroup.hypercenter_eq_iInf_normalizer_sylow :
    Subgroup.hypercenter G =
      ⨅ (p : ℕ) (_ : p.Prime) (P : Sylow p G), Subgroup.normalizer (P : Set G) :=
  le_antisymm
    (hypercenter_le_sInf_isMaximalNilpotent.trans sInf_isMaximalNilpotent_le_iInf_normalizer_sylow)
    iInf_normalizer_sylow_le_hypercenter

/-- **Baer's hypercenter characterization (action kernel on $\mathcal{DS}(G)$)**: in a finite
group $G$, $\mathcal{H}(G)$ equals the kernel of the conjugation action on
`Group.DistinctSylowProduct G`. -/
theorem Subgroup.hypercenter_eq_ker_mulAction_distinctSylowProduct :
    Subgroup.hypercenter G = (MulAction.toPermHom G (Group.DistinctSylowProduct G)).ker := by
  classical
  rw [Subgroup.hypercenter_eq_iInf_normalizer_sylow]; ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Equiv.ext_iff, MulAction.toPermHom_apply,
    MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq]
  refine ⟨fun hg P ↦ funext fun p ↦ Sylow.smul_eq_iff_mem_normalizer.mpr (hg p.val p.property.1
      (P p)),
    fun hg p hp Q ↦ ?_⟩
  by_cases hQ : (Q : Subgroup G).Normal
  · exact (Subgroup.normalizer_eq_top_iff (H := (Q : Subgroup G))).mpr hQ ▸ Subgroup.mem_top g
  · let q : Group.nonNormalSylowPrimes G := ⟨p, hp, Q, hQ⟩
    obtain ⟨P₀⟩ := Group.instNonemptyDistinctSylowProduct (G := G)
    let P : Group.DistinctSylowProduct G := fun r ↦ if h : r = q then h ▸ Q else P₀ r
    have hfix := congrFun (hg P) q
    rw [Group.distinctSylowProduct_smul_apply, show P q = Q from dite_eq_left rfl] at hfix
    exact Sylow.smul_eq_iff_mem_normalizer.mp hfix

/-- **Fitting quotient identity**: in a finite group $G$,
$F(G / \mathcal{H}(G)) = F(G) / \mathcal{H}(G)$. -/
theorem Subgroup.fittingSubgroup_quotient_hypercenter :
    Subgroup.fittingSubgroup (G ⧸ Subgroup.hypercenter G) =
      (Subgroup.fittingSubgroup G).map (QuotientGroup.mk' (Subgroup.hypercenter G)) := by
  let H := Subgroup.hypercenter G; let π := QuotientGroup.mk' H
  apply le_antisymm
  · let K : Subgroup G := (Subgroup.fittingSubgroup (G ⧸ H)).comap π
    have : K.Normal := Subgroup.Normal.comap inferInstance π
    have hmap_K : K.map π = Subgroup.fittingSubgroup (G ⧸ H) :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H) _
    have : Group.IsNilpotent ↥(K.map π) := hmap_K ▸ inferInstance
    have : Group.IsNilpotent K :=
      Subgroup.isNilpotent_of_isNilpotent_map_quotient_of_isHypercentral
        (Subgroup.isHypercentral_iff.mpr le_rfl)
    rw [← hmap_K]; exact Subgroup.map_mono Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  · have : ((Subgroup.fittingSubgroup G).map π).Normal :=
      Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective H)
    let φ : Subgroup.fittingSubgroup G →* (Subgroup.fittingSubgroup G).map π :=
      (π.domRestrict _).codRestrict _ fun x ↦ ⟨x.val, x.property, rfl⟩
    have : Group.IsNilpotent ↥((Subgroup.fittingSubgroup G).map π) :=
      Group.nilpotent_of_surjective φ fun ⟨_, ⟨x, hx, hfx⟩⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hfx⟩
    exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

/-- A finite group $G$ is metanilpotent if and only if $G / F(G)$ is nilpotent. -/
theorem Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup :
    Group.IsMetanilpotent G ↔ Group.IsNilpotent (G ⧸ Subgroup.fittingSubgroup G) := by
  refine ⟨fun ⟨N, _, _, _⟩ ↦ ?_,
    fun h ↦ ⟨Subgroup.fittingSubgroup G, inferInstance, inferInstance, h⟩⟩
  let ψ : G ⧸ N →* G ⧸ Subgroup.fittingSubgroup G :=
    QuotientGroup.map N (Subgroup.fittingSubgroup G) (MonoidHom.id G)
      Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  exact Group.nilpotent_of_surjective ψ fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ q; exact ⟨QuotientGroup.mk' N g, rfl⟩

/-- If a finite metanilpotent group $G$ satisfies $F(G) = O_p(G)$ for a prime $p$, then $F(G)$ is
a Hall $\{p\}$-subgroup of $G$. -/
theorem Group.IsMetanilpotent.isHallPiSubgroup_fittingSubgroup_of_eq_pCore
    (hG : Group.IsMetanilpotent G) {p : ℕ} (hp : p.Prime)
    (hF : Subgroup.fittingSubgroup G = Subgroup.pCore p G) :
    (Subgroup.fittingSubgroup G).IsHallPiSubgroup {p} := by
  have : Fact p.Prime := ⟨hp⟩
  have hF_p : IsPGroup p (Subgroup.fittingSubgroup G) := by
    rw [hF]; exact Subgroup.isPGroup_pCore p G
  have hQ_nil : Group.IsNilpotent (G ⧸ Subgroup.fittingSubgroup G) :=
    Group.isMetanilpotent_iff_isNilpotent_quotient_fittingSubgroup.mp hG
  rw [Subgroup.isHallPiSubgroup_iff_of_finite]
  refine ⟨isPiGroup_singleton_iff_isPGroup.mpr hF_p, fun q _ hqp hdvd ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hqp, (Subgroup.fittingSubgroup G).index_eq_card] at hdvd
  have hO_hall : (Subgroup.pCore p (G ⧸ Subgroup.fittingSubgroup G)).IsHallPiSubgroup {p} :=
    (Group.isPClosed_iff_isHallPiSubgroup_pCore hp).mp
      (Group.isNilpotent_iff_forall_isPClosed.mp hQ_nil p hp)
  have hO_ne_bot : Subgroup.pCore p (G ⧸ Subgroup.fittingSubgroup G) ≠ ⊥ := fun hbot ↦
    hO_hall.not_dvd_index hp (Set.mem_singleton p) (by rwa [hbot, Subgroup.index_bot])
  let M : Subgroup G := (Subgroup.pCore p (G ⧸ Subgroup.fittingSubgroup G)).comap
    (QuotientGroup.mk' (Subgroup.fittingSubgroup G))
  have : M.Normal := Subgroup.Normal.comap inferInstance _
  have hM_p : IsPGroup p M := isPiGroup_singleton_iff_isPGroup.mp <|
    (isPiGroup_singleton_iff_isPGroup.mpr
      (Subgroup.isPGroup_pCore p (G ⧸ Subgroup.fittingSubgroup G))).comap_of_ker_isPiGroup _
      (by rw [QuotientGroup.ker_mk']; exact isPiGroup_singleton_iff_isPGroup.mpr hF_p)
  have hM_le_F : M ≤ Subgroup.fittingSubgroup G := by
    rw [hF]; exact Subgroup.le_pCore_of_normal_of_isPGroup hM_p
  apply hO_ne_bot
  rw [← Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective (Subgroup.fittingSubgroup G))
      (Subgroup.pCore p (G ⧸ Subgroup.fittingSubgroup G)),
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact hM_le_F
end BaerHypercenterAndMetanilpotent
/-! ### 3. Sylow core-intersection, good elements, and conjugate-intersection probability -/

/-- A group $G$ satisfies $(*)_p$ if there exist $P, Q \in \mathrm{Syl}_p(G)$ with
$P \cap Q = O_p(G)$. -/
def Group.HasSylowCoreIntersectionAt (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ P Q : Sylow p G, (P : Subgroup G) ⊓ (Q : Subgroup G) = Subgroup.pCore p G

theorem Group.hasSylowCoreIntersectionAt_def (p : ℕ) (G : Type*) [Group G] :
    Group.HasSylowCoreIntersectionAt p G =
      ∃ P Q : Sylow p G, (P : Subgroup G) ⊓ (Q : Subgroup G) = Subgroup.pCore p G := rfl

@[simp, grind =]
theorem Group.hasSylowCoreIntersectionAt_iff (p : ℕ) (G : Type*) [Group G] :
    Group.HasSylowCoreIntersectionAt p G ↔
      ∃ P Q : Sylow p G, (P : Subgroup G) ⊓ (Q : Subgroup G) = Subgroup.pCore p G := Iff.rfl

/-- A group $G$ satisfies $(*)$ if it satisfies $(*)_p$ for every prime $p$. -/
def Group.HasSylowCoreIntersection (G : Type*) [Group G] : Prop :=
  ∀ p : ℕ, p.Prime → Group.HasSylowCoreIntersectionAt p G

theorem Group.hasSylowCoreIntersection_def (G : Type*) [Group G] :
    Group.HasSylowCoreIntersection G = ∀ p : ℕ, p.Prime → Group.HasSylowCoreIntersectionAt p G :=
  rfl

@[simp, grind =]
theorem Group.hasSylowCoreIntersection_iff (G : Type*) [Group G] :
    Group.HasSylowCoreIntersection G ↔ ∀ p : ℕ, p.Prime → Group.HasSylowCoreIntersectionAt p G :=
  Iff.rfl

section CoreIntersectionAndProb
variable {G H : Type*} [Group G] [Group H]

private lemma hasSylowCoreIntersectionAt_of_equiv {p : ℕ} (e : G ≃* H)
    (h : Group.HasSylowCoreIntersectionAt p G) : Group.HasSylowCoreIntersectionAt p H := by
  obtain ⟨P, Q, hPQ⟩ := h; refine ⟨Sylow.mapEquiv e P, Sylow.mapEquiv e Q, ?_⟩
  rw [Sylow.coe_mapEquiv, Sylow.coe_mapEquiv,
    ← Subgroup.map_inf (P : Subgroup G) (Q : Subgroup G) (e : G →* H) e.injective, hPQ, e.map_pCore]

/-- Group isomorphisms preserve `Group.HasSylowCoreIntersectionAt`. -/
theorem MulEquiv.hasSylowCoreIntersectionAt_congr {p : ℕ} (e : G ≃* H) :
    Group.HasSylowCoreIntersectionAt p G ↔ Group.HasSylowCoreIntersectionAt p H :=
  ⟨hasSylowCoreIntersectionAt_of_equiv e, hasSylowCoreIntersectionAt_of_equiv e.symm⟩

/-- Group isomorphisms preserve `Group.HasSylowCoreIntersection`. -/
theorem MulEquiv.hasSylowCoreIntersection_congr (e : G ≃* H) :
    Group.HasSylowCoreIntersection G ↔ Group.HasSylowCoreIntersection H :=
  forall_congr' fun _ ↦ imp_congr_right fun _ ↦ e.hasSylowCoreIntersectionAt_congr

/-- The set $\Gamma_G(P)$ of *good elements* for $P \in \mathrm{Syl}_p(G)$. -/
def Sylow.goodElements {p : ℕ} (P : Sylow p G) : Set G :=
  {x : G | Minimal (· ∈ Set.range fun g : G ↦
      (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G))
    ((P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G))}

theorem Sylow.goodElements_def {p : ℕ} (P : Sylow p G) : P.goodElements =
    {x : G | Minimal (· ∈ Set.range fun g : G ↦
      (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G))
    ((P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G))} := rfl

@[simp, grind =]
theorem Sylow.mem_goodElements_iff {p : ℕ} {P : Sylow p G} {x : G} : x ∈ P.goodElements ↔
    Minimal (· ∈ Set.range fun g : G ↦ (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G))
      ((P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G)) := Iff.rfl

/-- Unpacked inclusion-minimality characterization of `Sylow.goodElements`. -/
theorem Sylow.mem_goodElements_iff_forall {p : ℕ} {P : Sylow p G} {x : G} :
    x ∈ P.goodElements ↔
      ∀ g : G, (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) ≤
          (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) →
        (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) ≤
          (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) := by
  rw [Sylow.mem_goodElements_iff, Minimal]
  exact ⟨fun ⟨_, hmin⟩ g hle ↦ hmin ⟨g, rfl⟩ hle,
    fun h ↦ ⟨⟨x, rfl⟩, by rintro _ ⟨g, rfl⟩ hle; exact h g hle⟩⟩

/-- In a finite group $G$, every Sylow $p$-subgroup has at least one good element. -/
theorem Sylow.goodElements_nonempty [Finite G] {p : ℕ} (P : Sylow p G) :
    P.goodElements.Nonempty := by
  obtain ⟨_, ⟨x, rfl⟩, hmin⟩ := Set.Finite.exists_minimal
    (Set.toFinite (Set.range fun g : G ↦ (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G)))
    ⟨_, 1, rfl⟩
  exact ⟨x, Sylow.mem_goodElements_iff.mpr ⟨⟨x, rfl⟩, fun _ hy hle ↦ hmin hy hle⟩⟩

/-- Group isomorphisms transport `Sylow.goodElements`. -/
theorem MulEquiv.mem_goodElements_mapEquiv_iff {p : ℕ} (e : G ≃* H) {P : Sylow p G} {x : G} :
    e x ∈ (Sylow.mapEquiv e P).goodElements ↔ x ∈ P.goodElements := by
  simp only [Sylow.mem_goodElements_iff_forall]
  have hmap : ∀ g : G,
      ((Sylow.mapEquiv e P : Sylow p H) : Subgroup H) ⊓
        (((e g • Sylow.mapEquiv e P : Sylow p H) : Subgroup H)) =
      ((P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G)).map (e : G →* H) := fun g ↦ by
    rw [← Sylow.mapEquiv_smul, Sylow.coe_mapEquiv, Sylow.coe_mapEquiv,
      ← Subgroup.map_inf (P : Subgroup G) ((g • P : Sylow p G) : Subgroup G) (e : G →* H)
        e.injective]
  refine ⟨fun hx g hle ↦ ?_, fun hx y hle ↦ ?_⟩
  · have h := hx (e g) (by rw [hmap g, hmap x]; exact Subgroup.map_mono hle)
    rw [hmap g, hmap x] at h; exact (Subgroup.map_le_map_iff_of_injective e.injective).mp h
  · obtain ⟨g, rfl⟩ := e.surjective y; rw [hmap g, hmap x] at hle ⊢
    exact Subgroup.map_mono (hx g ((Subgroup.map_le_map_iff_of_injective e.injective).mp hle))

/-- Conjugating $P$ by $h$ conjugates $\Gamma_G(P)$ to $\Gamma_G(h \cdot P)$. -/
theorem Sylow.conj_mem_goodElements_iff {p : ℕ} (P : Sylow p G) (h x : G) :
    h * x * h⁻¹ ∈ (h • P).goodElements ↔ x ∈ P.goodElements := by
  have heq : Sylow.mapEquiv (MulAut.conj h) P = h • P := by
    apply Sylow.ext; rw [Sylow.coe_mapEquiv, Sylow.coe_subgroup_smul]; rfl
  simpa [heq, MulAut.conj_apply] using
    (MulAut.conj h).mem_goodElements_mapEquiv_iff (P := P) (x := x)

/-- Right multiplication by an element of $N_G(P)$ preserves $\Gamma_G(P)$. -/
theorem Sylow.mul_mem_goodElements_of_mem_normalizer {p : ℕ} {P : Sylow p G} {x n : G}
    (hx : x ∈ P.goodElements) (hn : n ∈ Subgroup.normalizer (P : Set G)) :
    x * n ∈ P.goodElements := by
  rw [Sylow.mem_goodElements_iff, mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr hn]; exact hx

/-- Left multiplication by an element of $N_G(P)$ preserves $\Gamma_G(P)$. -/
theorem Sylow.mul_mem_goodElements_left_of_mem_normalizer {p : ℕ} {P : Sylow p G} {n x : G}
    (hn : n ∈ Subgroup.normalizer (P : Set G)) (hx : x ∈ P.goodElements) :
    n * x ∈ P.goodElements := by
  have hconj : n * x * n⁻¹ ∈ P.goodElements :=
    Sylow.smul_eq_iff_mem_normalizer.mpr hn ▸ (Sylow.conj_mem_goodElements_iff P n x).mpr hx
  simpa [mul_assoc] using Sylow.mul_mem_goodElements_of_mem_normalizer hconj hn

/-- In a finite group $G$ at a prime $p$, $|\Gamma_G(P)|$ is independent of the choice of
$P \in \mathrm{Syl}_p(G)$. -/
theorem Sylow.natCard_goodElements_eq [Finite G] {p : ℕ} (hp : p.Prime) (P Q : Sylow p G) :
    Nat.card P.goodElements = Nat.card Q.goodElements := by
  have : Fact p.Prime := ⟨hp⟩; obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact Nat.card_congr
    ⟨fun ⟨x, hx⟩ ↦ ⟨h * x * h⁻¹, (Sylow.conj_mem_goodElements_iff P h x).mpr hx⟩,
     fun ⟨y, hy⟩ ↦ ⟨h⁻¹ * y * h, (Sylow.conj_mem_goodElements_iff P h (h⁻¹ * y * h)).mp
       (by simpa [mul_assoc] using hy)⟩,
     fun ⟨x, _⟩ ↦ Subtype.ext (by group), fun ⟨y, _⟩ ↦ Subtype.ext (by group)⟩

/-- The *nontrivial conjugate-intersection probability* $\mu_G(H) = |\{g \in G \mid H \cap
g H g^{-1} \neq \bot\}| / |G| \in \mathbb{R}$. -/
noncomputable def Subgroup.conjInterNeBotProb (K : Subgroup G) : ℝ :=
  (Nat.card {g : G | K ⊓ MulAut.conj g • K ≠ ⊥} : ℝ) / (Nat.card G : ℝ)

theorem Subgroup.conjInterNeBotProb_def (K : Subgroup G) : K.conjInterNeBotProb =
    (Nat.card {g : G | K ⊓ MulAut.conj g • K ≠ ⊥} : ℝ) / (Nat.card G : ℝ) := rfl

/-- `Subgroup.conjInterNeBotProb K` is nonnegative. -/
theorem Subgroup.conjInterNeBotProb_nonneg (K : Subgroup G) : 0 ≤ K.conjInterNeBotProb :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- In a finite group $G$, `Subgroup.conjInterNeBotProb K` is at most $1$. -/
theorem Subgroup.conjInterNeBotProb_le_one [Finite G] (K : Subgroup G) :
    K.conjInterNeBotProb ≤ 1 := by
  rw [Subgroup.conjInterNeBotProb_def, div_le_one (Nat.cast_pos.mpr Nat.card_pos)]
  exact_mod_cast Nat.card_le_card_of_injective _ Subtype.coe_injective

/-- Group isomorphisms preserve `Subgroup.conjInterNeBotProb`. -/
theorem MulEquiv.conjInterNeBotProb_map (e : G ≃* H) (K : Subgroup G) :
    (K.map (e : G →* H)).conjInterNeBotProb = K.conjInterNeBotProb := by
  rw [Subgroup.conjInterNeBotProb_def, Subgroup.conjInterNeBotProb_def, Nat.card_congr e.toEquiv]
  congr 2
  have hiff : ∀ g : G, (K.map (e : G →* H)) ⊓ MulAut.conj (e g) • (K.map (e : G →* H)) ≠ ⊥ ↔
      K ⊓ MulAut.conj g • K ≠ ⊥ := fun g ↦ by
    have hconj : MulAut.conj (e g) • (K.map (e : G →* H)) =
        (MulAut.conj g • K).map (e : G →* H) := by
      change (K.map (e : G →* H)).map (MulAut.conj (e g)).toMonoidHom =
        (K.map (MulAut.conj g).toMonoidHom).map (e : G →* H)
      rw [Subgroup.map_map, Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply]
    rw [hconj, ← Subgroup.map_inf K (MulAut.conj g • K) (e : G →* H) e.injective]
    refine not_congr ⟨fun hbot ↦ ?_, fun hbot ↦ by rw [hbot, Subgroup.map_bot]⟩
    simpa [Subgroup.map_map] using congrArg (Subgroup.map (e.symm : H →* G)) hbot
  exact Nat.card_congr ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, (hiff (e.symm y)).mp (by simpa using hy)⟩,
    fun ⟨x, hx⟩ ↦ ⟨e x, (hiff x).mpr hx⟩, fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y),
    fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)⟩

/-- Conjugate subgroups have equal nontrivial conjugate-intersection probability. -/
theorem Subgroup.conjInterNeBotProb_conj_eq (K : Subgroup G) (h : G) :
    (MulAut.conj h • K).conjInterNeBotProb = K.conjInterNeBotProb :=
  (MulAut.conj h).conjInterNeBotProb_map K
end CoreIntersectionAndProb
/-! ### 4. Core intersections, Brodkey's theorem, semidirect centralizers, and direct powers -/

section BrodkeyAndSemidirect
variable {G : Type*} [Group G]

/-- For a finite group $G$ and prime $p$, $(*)_p$ holds iff every $P \in \mathrm{Syl}_p(G)$ has
$x \in G$ with $P \cap (x \cdot P) = O_p(G)$. -/
theorem Group.hasSylowCoreIntersectionAt_iff_forall_sylow [Finite G] {p : ℕ} (hp : p.Prime) :
    Group.HasSylowCoreIntersectionAt p G ↔
      ∀ P : Sylow p G, ∃ x : G,
        (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) = Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun ⟨P₀, Q₀, hPQ⟩ P ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P₀ P
    obtain ⟨y, rfl⟩ := MulAction.exists_smul_eq G P₀ Q₀
    refine ⟨h * y * h⁻¹, ?_⟩
    have hsmul : (h * y * h⁻¹) • (h • P₀) = h • (y • P₀) := by
      rw [← mul_smul, ← mul_smul]; simp [mul_assoc]
    rw [hsmul, Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul]
    change (P₀ : Subgroup G).map (MulAut.conj h : G →* G) ⊓
        ((y • P₀ : Sylow p G) : Subgroup G).map (MulAut.conj h : G →* G) = Subgroup.pCore p G
    rw [← Subgroup.map_inf (P₀ : Subgroup G) ((y • P₀ : Sylow p G) : Subgroup G)
        (MulAut.conj h : G →* G) (MulAut.conj h).injective, hPQ, (MulAut.conj h).map_pCore]
  · obtain ⟨P₀⟩ : Nonempty (Sylow p G) := inferInstance
    obtain ⟨x, hx⟩ := hall P₀; exact ⟨P₀, x • P₀, hx⟩

/-- When finite $G$ satisfies $(*)_p$, $\Gamma_G(P) = \{x \in G \mid P \cap (x \cdot P) =
O_p(G)\}$. -/
theorem Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt [Finite G] {p : ℕ} (hp : p.Prime)
    (h : Group.HasSylowCoreIntersectionAt p G) (P : Sylow p G) :
    P.goodElements =
      {x : G | (P : Subgroup G) ⊓ ((x • P : Sylow p G) : Subgroup G) = Subgroup.pCore p G} := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x₀, hx₀⟩ := (Group.hasSylowCoreIntersectionAt_iff_forall_sylow hp).mp h P
  have hle_all : ∀ g : G,
      Subgroup.pCore p G ≤ (P : Subgroup G) ⊓ ((g • P : Sylow p G) : Subgroup G) := fun g ↦ by
    rw [Subgroup.pCore_eq_iInf_sylow]; exact le_inf (iInf_le _ P) (iInf_le _ (g • P))
  ext x; rw [Sylow.mem_goodElements_iff_forall, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ le_antisymm (hx₀ ▸ hx x₀ (hx₀.symm ▸ hle_all x)) (hle_all x),
    fun hx g _ ↦ hx.symm ▸ hle_all g⟩

/-- **Brodkey's theorem**: if a finite group $G$ has an abelian Sylow $p$-subgroup at a prime $p$,
then $G$ satisfies $(*)_p$. -/
theorem Group.hasSylowCoreIntersectionAt_of_isMulCommutative_sylow [Finite G] {p : ℕ}
    (hp : p.Prime) (P : Sylow p G) [IsMulCommutative P] :
    Group.HasSylowCoreIntersectionAt p G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, -, hQ_min⟩ := Set.Finite.exists_minimalFor
    (fun R : Sylow p G ↦ Nat.card ↥((P : Subgroup G) ⊓ (R : Subgroup G)))
    Set.univ (Set.toFinite _) ⟨P, trivial⟩
  have hQ_le : ∀ R : Sylow p G, Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) ≤
      Nat.card ↥((P : Subgroup G) ⊓ (R : Subgroup G)) := fun R ↦
    le_of_not_gt fun hlt ↦ (not_le_of_gt hlt) (hQ_min trivial hlt.le)
  let D : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let C : Subgroup G := Subgroup.centralizer (D : Set G)
  have hD_min_all : ∀ R₁ R₂ : Sylow p G,
      Nat.card D ≤ Nat.card ↥((R₁ : Subgroup G) ⊓ (R₂ : Subgroup G)) := fun R₁ R₂ ↦ by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G R₁ P
    have hconj : ((g • R₁ : Sylow p G) : Subgroup G) ⊓ ((g • R₂ : Sylow p G) : Subgroup G) =
        ((R₁ : Subgroup G) ⊓ (R₂ : Subgroup G)).map (MulAut.conj g).toMonoidHom := by
      rw [Sylow.coe_subgroup_smul, Sylow.coe_subgroup_smul]
      exact (Subgroup.map_inf (R₁ : Subgroup G) (R₂ : Subgroup G)
        (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).symm
    have hcard := Nat.card_congr
      ((MulAut.conj g).subgroupMap ((R₁ : Subgroup G) ⊓ (R₂ : Subgroup G))).symm.toEquiv
    exact (hQ_le (g • R₂)).trans_eq (hconj ▸ hcard)
  have hPC : (P : Subgroup G) ≤ C := fun x hx y hy ↦
    congrArg Subtype.val (mul_comm' (⟨y, hy.1⟩ : P) ⟨x, hx⟩)
  have hQ_comm : IsMulCommutative Q := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
    exact ⟨⟨fun a b ↦ (P.equivSMul g).symm.injective (by
      simp [mul_comm' ((P.equivSMul g).symm a) ((P.equivSMul g).symm b)])⟩⟩
  have hQC : (Q : Subgroup G) ≤ C := fun x hx y hy ↦
    congrArg Subtype.val (mul_comm' (⟨y, hy.2⟩ : Q) ⟨x, hx⟩)
  refine ⟨P, Q, le_antisymm ?_ ?_⟩
  · rw [Subgroup.pCore_eq_iInf_sylow]; refine le_iInf fun R ↦ ?_
    have hRC_p : IsPGroup p ↥(((R : Subgroup G) ⊓ C).subgroupOf C) :=
      R.isPGroup.of_injective ⟨⟨fun x ↦ ⟨x.val.val, x.property.1⟩, rfl⟩, fun _ _ ↦ rfl⟩
        fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : R ↦ (z : G)) h))
    obtain ⟨S_C, hRC_le_SC⟩ := hRC_p.exists_le_sylow
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq C (P.subtype hPC) S_C
    let S : Sylow p G := c • P; let S' : Sylow p G := c • Q
    have hS_le_C : (S : Subgroup G) ≤ C := Sylow.smul_le hPC c
    have hS_eq : (S_C : Subgroup C).map C.subtype = (S : Subgroup G) := by
      rw [hc.symm.trans (Sylow.smul_subtype hPC c), Sylow.coe_subtype,
        Subgroup.map_subgroupOf_eq_of_le hS_le_C]
    have hRC_le_S : (R : Subgroup G) ⊓ C ≤ (S : Subgroup G) := by
      have hm := Subgroup.map_mono (f := C.subtype) hRC_le_SC
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right, hS_eq] at hm
    have hSS'_eq_D : (S : Subgroup G) ⊓ (S' : Subgroup G) = D := by
      change (P : Subgroup G).map (MulAut.conj (c : G)).toMonoidHom ⊓
          (Q : Subgroup G).map (MulAut.conj (c : G)).toMonoidHom = D
      rw [← Subgroup.map_inf (P : Subgroup G) (Q : Subgroup G)
        (MulAut.conj (c : G)).toMonoidHom (MulAut.conj (c : G)).injective]
      ext z; change (∃ d ∈ D, (c : G) * d * (c : G)⁻¹ = z) ↔ z ∈ D
      refine ⟨fun ⟨d, hd, hdz⟩ ↦ ?_, fun hz ↦ ⟨z, hz, ?_⟩⟩
      · rw [← hdz, ← Subgroup.mem_centralizer_iff.mp c.property d hd, mul_inv_cancel_right]; exact
          hd
      · rw [← Subgroup.mem_centralizer_iff.mp c.property z hz, mul_inv_cancel_right]
    have hRS'_le_D : (R : Subgroup G) ⊓ (S' : Subgroup G) ≤ D :=
      hSS'_eq_D ▸ le_inf ((inf_le_inf_left _ (Sylow.smul_le hQC c)).trans hRC_le_S) inf_le_right
    exact (Subgroup.eq_of_le_of_card_ge hRS'_le_D (hD_min_all R S')).symm.le.trans inf_le_left
  · rw [Subgroup.pCore_eq_iInf_sylow]; exact le_inf (iInf_le _ P) (iInf_le _ Q)

/-- If $N \trianglelefteq G$ and $K \le G$ satisfy $N \cap K = \bot$, then for every $v \in N$,
$K \cap (v K v^{-1}) = K \cap C_G(\{v\})$. -/
theorem Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint {N K : Subgroup G} [N.Normal]
    (hNK : N ⊓ K = ⊥) {v : G} (hv : v ∈ N) :
    K ⊓ MulAut.conj v • K = K ⊓ Subgroup.centralizer {v} := by
  ext a; refine ⟨fun ⟨haK, b, hbK, hab⟩ ↦ ?_, fun ⟨haK, haC⟩ ↦ ?_⟩
  · change MulAut.conj v b = a at hab; subst hab
    refine ⟨haK, Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw]
    have hmem_N : b⁻¹ * MulAut.conj v b ∈ N := by
      have h1 : b⁻¹ * v * b ∈ N := by simpa [mul_assoc] using ‹N.Normal›.conj_mem v hv b⁻¹
      rw [show b⁻¹ * MulAut.conj v b = (b⁻¹ * v * b) * v⁻¹ by simp [MulAut.conj_apply, mul_assoc]]
      exact N.mul_mem h1 (N.inv_mem hv)
    have hba : MulAut.conj v b = b :=
      (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hNK ▸ ⟨hmem_N, K.mul_mem (K.inv_mem hbK) haK⟩))).symm
    rw [hba]
    calc v * b = (v * b * v⁻¹) * v := by group
      _ = b * v := by rw [← MulAut.conj_apply, hba]
  · refine ⟨haK, a, haK, ?_⟩
    change MulAut.conj v a = a
    rw [MulAut.conj_apply, Subgroup.mem_centralizer_iff.mp haC v rfl, mul_inv_cancel_right]

/-- The normal core of any $\pi$-subgroup lies in $O_\pi(G)$. -/
theorem Subgroup.normalCore_le_piCore {π : Set ℕ} {H : Subgroup G} (hH : IsPiGroup π H) :
    H.normalCore ≤ Subgroup.piCore π G :=
  Subgroup.le_piCore_of_isPiGroup (hH.to_le H.normalCore_le)

/-- The normal core of any nilpotent subgroup $H \le G$ lies in $H \cap F(G)$. -/
theorem Subgroup.normalCore_le_inf_fittingSubgroup {H : Subgroup G} [Group.IsNilpotent H] :
    H.normalCore ≤ H ⊓ Subgroup.fittingSubgroup G := by
  have : Group.IsNilpotent H.normalCore :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe H.normalCore_le)).mp
      (Subgroup.isNilpotent _)
  exact le_inf H.normalCore_le Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

/-- If $H \le G$ is a $\pi$-subgroup containing $O_\pi(G)$, then $\mathrm{Core}_G(H) = O_\pi(G)$. -/
theorem Subgroup.normalCore_eq_piCore_of_le {π : Set ℕ} {H : Subgroup G} (hH : IsPiGroup π H)
    (hle : Subgroup.piCore π G ≤ H) : H.normalCore = Subgroup.piCore π G :=
  le_antisymm (Subgroup.normalCore_le_piCore hH) (Subgroup.normal_le_normalCore.mpr hle)

private lemma le_pCore_of_le_fittingSubgroup_of_isPGroup [Finite G] {p : ℕ} (hp : p.Prime)
    {K : Subgroup G} (hKF : K ≤ Subgroup.fittingSubgroup G) (hKp : IsPGroup p K) :
    K ≤ Subgroup.pCore p G := by
  have : Fact p.Prime := ⟨hp⟩; let F := Subgroup.fittingSubgroup G
  have hKsub : K.subgroupOf F ≤ Subgroup.piCore ({p} : Set ℕ) F := fun x hx ↦
    Subgroup.mem_piCore_iff_isPiGroup_zpowers_of_isNilpotent.mpr
      ((isPiGroup_singleton_iff_isPGroup.mpr
        (hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hKF).symm)).to_le (Subgroup.zpowers_le.mpr hx))
  have : ((Subgroup.piCore ({p} : Set ℕ) F).map F.subtype).Normal :=
    ConjAct.normal_of_characteristic_of_normal
  calc K = (K.subgroupOf F).map F.subtype := (Subgroup.map_subgroupOf_eq_of_le hKF).symm
    _ ≤ (Subgroup.piCore ({p} : Set ℕ) F).map F.subtype := Subgroup.map_mono hKsub
    _ ≤ Subgroup.pCore p G := Subgroup.le_pCore_of_normal_of_isPGroup
      (isPiGroup_singleton_iff_isPGroup.mp ((Subgroup.isPiGroup_piCore {p} F).map F.subtype))

/-- **Primary decomposition equivalence**: for finite nilpotent $H \le G$ and $x \in G$,
$H \cap x H x^{-1} \le F(G)$ iff $O_p(H) \cap x O_p(H) x^{-1} \le O_p(G)$ for every prime $p$. -/
theorem Subgroup.inf_conj_le_fittingSubgroup_iff_forall_prime_pCore [Finite G] {H : Subgroup G}
    [hH_nil : Group.IsNilpotent H] (x : G) :
    H ⊓ MulAut.conj x • H ≤ Subgroup.fittingSubgroup G ↔
      ∀ p : ℕ, p.Prime →
        (Subgroup.pCore p H).map H.subtype ⊓
          MulAut.conj x • (Subgroup.pCore p H).map H.subtype ≤ Subgroup.pCore p G := by
  refine ⟨fun hle p hp ↦ ?_, fun hall ↦ ?_⟩
  · have hHp_le : (Subgroup.pCore p H).map H.subtype ≤ H := Subgroup.map_subtype_le _
    exact le_pCore_of_le_fittingSubgroup_of_isPGroup hp
      ((inf_le_inf hHp_le (Subgroup.map_mono hHp_le)).trans hle)
      (((Subgroup.isPGroup_pCore p H).map H.subtype).to_le inf_le_left)
  · let K : Subgroup G := H ⊓ MulAut.conj x • H
    have hK_nil : Group.IsNilpotent K :=
      (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe inf_le_left)).mp
        (Subgroup.isNilpotent _)
    have hK_eq : K = ⨆ p ∈ (Nat.card K).primeFactors, (Subgroup.pCore p K).map K.subtype := by
      calc K = (⊤ : Subgroup K).map K.subtype := by rw [Subgroup.map_top, Subgroup.range_subtype]
        _ = (Subgroup.fittingSubgroup K).map K.subtype := by
          rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hK_nil]
        _ = ⨆ p ∈ (Nat.card K).primeFactors, (Subgroup.pCore p K).map K.subtype := by
          rw [Subgroup.fittingSubgroup_eq_iSup_pCore]; simp [Subgroup.map_iSup]
    change K ≤ Subgroup.fittingSubgroup G; rw [hK_eq]; refine iSup₂_le fun p hp_mem ↦ ?_
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem; have : Fact p.Prime := ⟨hp⟩
    let Kp : Subgroup G := (Subgroup.pCore p K).map K.subtype
    have hKp_p : IsPGroup p Kp := (Subgroup.isPGroup_pCore p K).map K.subtype
    have hKp_le_K : Kp ≤ K := Subgroup.map_subtype_le _
    have hle_Hp : ∀ {L : Subgroup G}, L ≤ H → IsPGroup p L →
        L ≤ (Subgroup.pCore p H).map H.subtype := fun {L} hLH hLp ↦ by
      rw [← Subgroup.map_subgroupOf_eq_of_le hLH]
      exact Subgroup.map_mono (le_pCore_of_le_fittingSubgroup_of_isPGroup hp
        (by rw [Subgroup.fittingSubgroup_eq_top_iff.mpr hH_nil]; exact le_top)
        (hLp.of_equiv (Subgroup.subgroupOfEquivOfLe hLH).symm))
    have hconj_le : (MulAut.conj x)⁻¹ • Kp ≤ H := by
      have h1 : (MulAut.conj x)⁻¹ • Kp ≤ (MulAut.conj x)⁻¹ • (MulAut.conj x • H) :=
        Subgroup.map_mono (hKp_le_K.trans inf_le_right)
      simpa [inv_smul_smul] using h1
    have h2 : MulAut.conj x • ((MulAut.conj x)⁻¹ • Kp) ≤
        MulAut.conj x • (Subgroup.pCore p H).map H.subtype :=
      Subgroup.map_mono (hle_Hp hconj_le (hKp_p.map _))
    rw [smul_inv_smul] at h2
    exact ((le_inf (hle_Hp (hKp_le_K.trans inf_le_left) hKp_p) h2).trans
      (hall p hp)).trans Subgroup.pCore_le_fittingSubgroup

/-- Componentwise direct-power Sylow $p$-subgroup $P^\iota \in \mathrm{Syl}_p(G^\iota)$. -/
def Sylow.pi {ι : Type*} [Finite ι] {p : ℕ} (P : Sylow p G) : Sylow p (ι → G) where
  toSubgroup := Subgroup.pi Set.univ fun _ : ι ↦ (P : Subgroup G)
  maximal_isPGroup := by
    classical
    have : Fintype ι := Fintype.ofFinite ι
    refine ⟨fun f ↦ ?_, fun Q hQ hle f hf i _ ↦ ?_⟩
    · let k : ℕ := Finset.univ.sup fun i : ι ↦ (P.isPGroup ⟨f.val i, f.property i trivial⟩).choose
      refine ⟨k, Subtype.ext (funext fun i ↦ ?_)⟩
      have hki : (P.isPGroup ⟨f.val i, f.property i trivial⟩).choose ≤ k :=
        Finset.le_sup (f := fun j : ι ↦ (P.isPGroup ⟨f.val j, f.property j trivial⟩).choose)
          (Finset.mem_univ i)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hki
      have hspec : (f.val i) ^ p ^ (P.isPGroup ⟨f.val i, f.property i trivial⟩).choose = 1 :=
        congrArg Subtype.val (P.isPGroup ⟨f.val i, f.property i trivial⟩).choose_spec
      change (f.val i) ^ p ^ k = 1; rw [hd, pow_add, pow_mul, hspec, one_pow]
    · have hP_le : (P : Subgroup G) ≤ Q.map (Pi.evalMonoidHom (fun _ : ι ↦ G) i) := fun a ha ↦
        ⟨Pi.mulSingle i a, hle fun j _ ↦ by
          by_cases hji : j = i
          · subst hji; simpa using ha
          · simp [Pi.mulSingle_eq_of_ne hji], by simp⟩
      exact P.maximal_isPGroup.right (hQ.map _) hP_le ⟨f, hf, rfl⟩

@[simp, grind =]
theorem Sylow.coe_pi {ι : Type*} [Finite ι] {p : ℕ} (P : Sylow p G) :
    ((P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) =
      Subgroup.pi Set.univ fun _ : ι ↦ (P : Subgroup G) := rfl

/-- Direct-power formula for good elements: $\Gamma_{G^\iota}(P^\iota) = \Gamma_G(P)^\iota$. -/
theorem Sylow.goodElements_pi {ι : Type*} [Finite ι] {p : ℕ} (P : Sylow p G) :
    (P.pi (ι := ι)).goodElements = Set.pi Set.univ fun _ : ι ↦ P.goodElements := by
  classical
  have hinf : ∀ g : ι → G,
      ((P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) ⊓
        ((g • P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) =
      Subgroup.pi Set.univ fun i : ι ↦
        (P : Subgroup G) ⊓ ((g i • P : Sylow p G) : Subgroup G) := fun g ↦ by
    ext f
    simp only [Subgroup.mem_inf, Sylow.coe_subgroup_smul, Sylow.coe_pi, Subgroup.mem_pi,
      Set.mem_univ, true_implies, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ← map_inv, MulAut.smul_def, MulAut.conj_apply]
    exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
  have hle_iff : ∀ g h : ι → G,
      ((P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) ⊓
          ((g • P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) ≤
        ((P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) ⊓
          ((h • P.pi (ι := ι) : Sylow p (ι → G)) : Subgroup (ι → G)) ↔
      ∀ i : ι, (P : Subgroup G) ⊓ ((g i • P : Sylow p G) : Subgroup G) ≤
        (P : Subgroup G) ⊓ ((h i • P : Sylow p G) : Subgroup G) := fun g h ↦ by
    rw [hinf g, hinf h]
    refine ⟨fun hle i a ha ↦ ?_, fun hle f hf i _ ↦ hle i (hf i trivial)⟩
    have hsingle : Pi.mulSingle i a ∈ Subgroup.pi Set.univ
        fun j : ι ↦ (P : Subgroup G) ⊓ ((g j • P : Sylow p G) : Subgroup G) := fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simp [Pi.mulSingle_eq_of_ne hji]
    simpa using hle hsingle i trivial
  ext x; simp only [Sylow.mem_goodElements_iff_forall, Set.mem_pi, Set.mem_univ, true_implies]
  refine ⟨fun hx i g hg ↦ ?_,
    fun hx y hy ↦ (hle_iff x y).mpr fun i ↦ hx i (y i) ((hle_iff y x).mp hy i)⟩
  let y : ι → G := Function.update x i g
  have hy_le : ∀ j : ι, (P : Subgroup G) ⊓ ((y j • P : Sylow p G) : Subgroup G) ≤
      (P : Subgroup G) ⊓ ((x j • P : Sylow p G) : Subgroup G) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [y] using hg
    · simp [y, hji]
  simpa [y] using (hle_iff x y).mp (hx y ((hle_iff y x).mpr hy_le)) i

/-- Cardinality direct-power formula: $|\Gamma_{G^\iota}(P^\iota)| = |\Gamma_G(P)|^{|\iota|}$. -/
theorem Sylow.natCard_goodElements_pi {ι : Type*} [Finite ι] {p : ℕ} (P : Sylow p G) :
    Nat.card (P.pi (ι := ι)).goodElements = (Nat.card P.goodElements) ^ (Nat.card ι) := by
  have e : ↥(Set.pi Set.univ fun _ : ι ↦ P.goodElements) ≃ (ι → P.goodElements) :=
    ⟨fun f i ↦ ⟨f.val i, f.property i trivial⟩, fun f ↦ ⟨fun i ↦ (f i).val, fun i _ ↦
        (f i).property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Sylow.goodElements_pi, Nat.card_congr e, Nat.card_fun]

/-- Ratio direct-power formula:
$|\Gamma_{G^\iota}(P^\iota)| / |G^\iota| = (|\Gamma_G(P)| / |G|)^{|\iota|}$. -/
theorem Sylow.goodElements_ratio_pi {ι : Type*} [Finite ι] {p : ℕ} (P : Sylow p G) :
    (Nat.card (P.pi (ι := ι)).goodElements : ℝ) / (Nat.card (ι → G) : ℝ) =
      ((Nat.card P.goodElements : ℝ) / (Nat.card G : ℝ)) ^ (Nat.card ι) := by
  rw [Sylow.natCard_goodElements_pi, Nat.card_fun, div_pow, Nat.cast_pow, Nat.cast_pow]

end BrodkeyAndSemidirect

/-! ### 5. Canonical open conjectures and under standard Lean axioms implication bridges -/

section Conjectures

universe u

/-- Per-group *Sylow synchronization* property. -/
def Group.SylowSynchronizationFor (G : Type*) [Group G] : Prop :=
  ∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i, x ∈ (P i).goodElements

theorem Group.sylowSynchronizationFor_def (G : Type*) [Group G] : Group.SylowSynchronizationFor G =
    (∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i, x ∈ (P i).goodElements) := rfl

@[simp, grind =]
theorem Group.sylowSynchronizationFor_iff (G : Type*) [Group G] : Group.SylowSynchronizationFor G ↔
    ∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
      ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i, x ∈ (P i).goodElements := Iff.rfl

private lemma sylowSynchronizationFor_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.SylowSynchronizationFor G) : Group.SylowSynchronizationFor H := by
  intro ι _ p hp_inj hp_prime P
  obtain ⟨x, hx⟩ := hG ι p hp_inj hp_prime fun i ↦ Sylow.mapEquiv e.symm (P i)
  refine ⟨e x, fun i ↦ ?_⟩
  have hmem := (e.mem_goodElements_mapEquiv_iff (P := Sylow.mapEquiv e.symm (P i))).mpr (hx i)
  have hcancel : Sylow.mapEquiv e (Sylow.mapEquiv e.symm (P i)) = P i := by
    ext y; simp [Sylow.coe_mapEquiv, Subgroup.map_map]
  rwa [hcancel] at hmem

/-- Group isomorphisms preserve `Group.SylowSynchronizationFor`. -/
theorem MulEquiv.sylowSynchronizationFor_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Group.SylowSynchronizationFor G ↔ Group.SylowSynchronizationFor H :=
  ⟨sylowSynchronizationFor_of_equiv e, sylowSynchronizationFor_of_equiv e.symm⟩

/-- **Sylow Synchronization Conjecture**: every finite group satisfies
`Group.SylowSynchronizationFor`. -/
def Group.SylowSynchronizationConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Group.SylowSynchronizationFor G

theorem Group.sylowSynchronizationConjecture_def : Group.SylowSynchronizationConjecture.{u} =
    (∀ (G : Type u) [Group G] [Finite G], Group.SylowSynchronizationFor G) := rfl

@[simp, grind =]
theorem Group.sylowSynchronizationConjecture_iff : Group.SylowSynchronizationConjecture.{u} ↔
    ∀ (G : Type u) [Group G] [Finite G], Group.SylowSynchronizationFor G := Iff.rfl

/-- Per-group *core Sylow synchronization* property. -/
def Group.CoreSylowSynchronizationFor (G : Type*) [Group G] : Prop :=
  ∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i,
      (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) = Subgroup.pCore (p i) G

theorem Group.coreSylowSynchronizationFor_def (G : Type*) [Group G] :
    Group.CoreSylowSynchronizationFor G =
      (∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i,
          (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) =
            Subgroup.pCore (p i) G) := rfl

@[simp, grind =]
theorem Group.coreSylowSynchronizationFor_iff (G : Type*) [Group G] :
    Group.CoreSylowSynchronizationFor G ↔
      ∀ (ι : Type) [Finite ι] (p : ι → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
        ∀ P : ∀ i, Sylow (p i) G, ∃ x : G, ∀ i,
          (P i : Subgroup G) ⊓ ((x • P i : Sylow (p i) G) : Subgroup G) =
            Subgroup.pCore (p i) G := Iff.rfl

private lemma coreSylowSynchronizationFor_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : Group.CoreSylowSynchronizationFor G) : Group.CoreSylowSynchronizationFor H := by
  intro ι _ p hp_inj hp_prime P
  obtain ⟨x, hx⟩ := hG ι p hp_inj hp_prime fun i ↦ Sylow.mapEquiv e.symm (P i)
  refine ⟨e x, fun i ↦ ?_⟩
  have hmap := congrArg (Subgroup.map (e : G →* H)) (hx i)
  rw [Subgroup.map_inf _ _ (e : G →* H) e.injective, e.map_pCore, ← Sylow.coe_mapEquiv,
    ← Sylow.coe_mapEquiv, Sylow.mapEquiv_smul] at hmap
  have hcancel : Sylow.mapEquiv e (Sylow.mapEquiv e.symm (P i)) = P i := by
    ext y; simp [Sylow.coe_mapEquiv, Subgroup.map_map]
  rwa [hcancel] at hmap

/-- Group isomorphisms preserve `Group.CoreSylowSynchronizationFor`. -/
theorem MulEquiv.coreSylowSynchronizationFor_congr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : Group.CoreSylowSynchronizationFor G ↔ Group.CoreSylowSynchronizationFor H :=
  ⟨coreSylowSynchronizationFor_of_equiv e, coreSylowSynchronizationFor_of_equiv e.symm⟩

/-- **Core Sylow Synchronization Conjecture**: every finite group satisfying $(*)$ satisfies
`Group.CoreSylowSynchronizationFor`. -/
def Group.CoreSylowSynchronizationConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G],
    Group.HasSylowCoreIntersection G → Group.CoreSylowSynchronizationFor G

theorem Group.coreSylowSynchronizationConjecture_def :
    Group.CoreSylowSynchronizationConjecture.{u} = (∀ (G : Type u) [Group G] [Finite G],
      Group.HasSylowCoreIntersection G → Group.CoreSylowSynchronizationFor G) := rfl

@[simp, grind =]
theorem Group.coreSylowSynchronizationConjecture_iff :
    Group.CoreSylowSynchronizationConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Finite G],
      Group.HasSylowCoreIntersection G → Group.CoreSylowSynchronizationFor G := Iff.rfl

/-- **Odd-Order Nilpotent Fitting Intersection Conjecture**: for every finite group $G$ of odd
order and nilpotent $H \le G$, there exists $x \in G$ with $H \cap x H x^{-1} \le F(G)$. -/
def Group.OddOrderNilpotentFittingConjecture : Prop :=
  ∀ (G : Type u) [Group G] [Finite G], Odd (Nat.card G) → ∀ H : Subgroup G, Group.IsNilpotent H →
    ∃ x : G, H ⊓ MulAut.conj x • H ≤ Subgroup.fittingSubgroup G

theorem Group.oddOrderNilpotentFittingConjecture_def :
    Group.OddOrderNilpotentFittingConjecture.{u} = (∀ (G : Type u) [Group G] [Finite G],
      Odd (Nat.card G) → ∀ H : Subgroup G, Group.IsNilpotent H →
        ∃ x : G, H ⊓ MulAut.conj x • H ≤ Subgroup.fittingSubgroup G) := rfl

@[simp, grind =]
theorem Group.oddOrderNilpotentFittingConjecture_iff :
    Group.OddOrderNilpotentFittingConjecture.{u} ↔ ∀ (G : Type u) [Group G] [Finite G],
      Odd (Nat.card G) → ∀ H : Subgroup G, Group.IsNilpotent H →
        ∃ x : G, H ⊓ MulAut.conj x • H ≤ Subgroup.fittingSubgroup G := Iff.rfl

/-- If a finite group $G$ acts transitively on `Group.DistinctSylowProduct G`, then $G$ satisfies
`Group.SylowSynchronizationFor G`. -/
theorem Group.sylowSynchronizationFor_of_isPretransitive_distinctSylowProduct {G : Type*}
    [Group G] [Finite G] [MulAction.IsPretransitive G (Group.DistinctSylowProduct G)] :
    Group.SylowSynchronizationFor G := by
  classical
  intro ι _ p hp_inj hp_prime P; obtain ⟨P₀⟩ := Group.instNonemptyDistinctSylowProduct (G := G)
  let A : Group.DistinctSylowProduct G := fun q ↦
    if h : ∃ i : ι, p i = q.val then h.choose_spec ▸ P h.choose else P₀ q
  let B : Group.DistinctSylowProduct G := fun q ↦ if h : ∃ i : ι, p i = q.val then
    (Sylow.goodElements_nonempty (P h.choose)).choose • (h.choose_spec ▸ P h.choose) else P₀ q
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G A B; refine ⟨x, fun i ↦ ?_⟩
  by_cases hnorm : (P i : Subgroup G).Normal
  · rw [Sylow.mem_goodElements_iff_forall]
    intro g _; rw [Sylow.smul_eq_of_normal, Sylow.smul_eq_of_normal]
  · let q : Group.nonNormalSylowPrimes G := ⟨p i, hp_prime i, P i, hnorm⟩
    have hex : ∃ j : ι, p j = q.val := ⟨i, rfl⟩; have hj : hex.choose = i := hp_inj hex.choose_spec
    have hAq : A q = P i := (dite_eq_left hex).trans ((fun {j} (h : j = i) (hp : p j = p i) ↦ by
      subst h; rfl : ∀ {j}, j = i → ∀ hp : p j = p i, (hp ▸ P j : Sylow (p i) G) = P i) hj
        hex.choose_spec)
    have hBq : B q = (Sylow.goodElements_nonempty (P i)).choose • P i :=
      (dite_eq_left hex).trans ((fun {j} (h : j = i) (hp : p j = p i) ↦ by
        subst h; rfl : ∀ {j}, j = i → ∀ hp : p j = p i,
          (Sylow.goodElements_nonempty (P j)).choose • (hp ▸ P j : Sylow (p i) G) =
            (Sylow.goodElements_nonempty (P i)).choose • P i) hj hex.choose_spec)
    have hxq : x • P i = (Sylow.goodElements_nonempty (P i)).choose • P i := by
      have h1 := congrFun hx q; rwa [Group.distinctSylowProduct_smul_apply, hAq, hBq] at h1
    rw [Sylow.mem_goodElements_iff, hxq]; exact (Sylow.goodElements_nonempty (P i)).choose_spec

/-- For finite $G$ satisfying $(*)$, `Group.SylowSynchronizationFor G` implies
`Group.CoreSylowSynchronizationFor G`. -/
theorem Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor {G : Type*} [Group G]
    [Finite G] (hcore : Group.HasSylowCoreIntersection G)
    (hsync : Group.SylowSynchronizationFor G) : Group.CoreSylowSynchronizationFor G := by
  intro ι _ p hp_inj hp_prime P; obtain ⟨x, hx⟩ := hsync ι p hp_inj hp_prime P
  refine ⟨x, fun i ↦ ?_⟩; have hmem := hx i
  rwa [Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt (hp_prime i) (hcore (p i) (hp_prime i))]
    at hmem

/-- `Group.SylowSynchronizationConjecture` implies `Group.CoreSylowSynchronizationConjecture`. -/
theorem Group.coreSylowSynchronizationConjecture_of_sylowSynchronizationConjecture
    (h : Group.SylowSynchronizationConjecture.{u}) : Group.CoreSylowSynchronizationConjecture.{u} :=
  fun G _ _ hcore ↦ Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor hcore (h G)

/-- Core Sylow synchronization for finite $G$ implies that every nilpotent $H \le G$ admits
$x \in G$ with $H \cap x H x^{-1} \le F(G)$. -/
theorem Group.exists_conj_inf_le_fittingSubgroup_of_coreSylowSynchronizationFor {G : Type*}
    [Group G] [Finite G] (hG : Group.CoreSylowSynchronizationFor G) (H : Subgroup G)
    [Group.IsNilpotent H] : ∃ x : G, H ⊓ MulAut.conj x • H ≤ Subgroup.fittingSubgroup G := by
  let ι := {p : ℕ // p ∈ (Nat.card H).primeFactors}
  have hex : ∀ i : ι, ∃ P : Sylow i.val G, (Subgroup.pCore i.val H).map H.subtype ≤ P :=
    fun i ↦ ((Subgroup.isPGroup_pCore i.val H).map H.subtype).exists_le_sylow
  obtain ⟨x, hx⟩ := hG ι Subtype.val Subtype.val_injective
    (fun i ↦ Nat.prime_of_mem_primeFactors i.property) fun i ↦ (hex i).choose
  refine ⟨x, (Subgroup.inf_conj_le_fittingSubgroup_iff_forall_prime_pCore x).mpr fun q hq ↦ ?_⟩
  by_cases hq_mem : q ∈ (Nat.card H).primeFactors
  · exact (inf_le_inf (hex ⟨q, hq_mem⟩).choose_spec
      (Subgroup.map_mono (f := (MulAut.conj x).toMonoidHom)
        (hex ⟨q, hq_mem⟩).choose_spec)).trans (hx ⟨q, hq_mem⟩).le
  · have hq_bot : Subgroup.pCore q H = ⊥ := by
      have : Fact q.Prime := ⟨hq⟩; obtain ⟨k, hk⟩ := (Subgroup.isPGroup_pCore q H).exists_card_eq
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Subgroup.card_eq_one.mp (pow_zero q ▸ hk)
      · exact absurd (Nat.mem_primeFactors.mpr ⟨hq,
          (dvd_pow_self q hk0).trans (hk ▸ Subgroup.card_subgroup_dvd_card _), Nat.card_pos.ne'⟩)
          hq_mem
    rw [hq_bot, Subgroup.map_bot, bot_inf_eq]; exact bot_le

end Conjectures

/-! ### 6. Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

private lemma natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_perm, Nat.card_fin]; rfl

private lemma factorization_six_eq {p : ℕ} (hp : p = 2 ∨ p = 3) : (6 : ℕ).factorization p = 1 := by
  rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide)]
  rcases hp with rfl | rfl <;>
    simp [Nat.Prime.factorization Nat.prime_two, Nat.Prime.factorization Nat.prime_three]

private lemma not_dvd_six_of_prime {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : ¬ p ∣ 6 := by
  intro hdvd; have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p <;> first | exact absurd hp (by decide) | exact h2 rfl | exact h3 rfl |
    exact absurd hdvd (by decide)

/-- Positive `[Nontrivial]` witness: $\mathrm{Sym}(3)$ is metanilpotent. -/
theorem Group.isMetanilpotent_perm_fin_three : Group.IsMetanilpotent (Equiv.Perm (Fin 3)) := by
  refine ⟨alternatingGroup (Fin 3), inferInstance,
    Subgroup.fittingSubgroup_perm_fin_three ▸ inferInstance, ?_⟩
  have hcard : Nat.card (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← Subgroup.index_eq_card, alternatingGroup.index_eq_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := isCyclic_of_prime_card hcard
  have : IsMulCommutative (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    IsCyclic.isMulCommutative
  exact CommGroup.isNilpotent

/-- Negative `[Nontrivial]` witness: $A_5$ is not metanilpotent. -/
theorem Group.not_isMetanilpotent_alternatingGroup_fin_five :
    ¬ Group.IsMetanilpotent (alternatingGroup (Fin 5)) :=
  fun h ↦ alternatingGroup.not_isSolvable_fin_five h.isSolvable

/-- Positive `[Nontrivial]` witness: $A_3$ is a maximal nilpotent subgroup of $\mathrm{Sym}(3)$. -/
theorem Subgroup.isMaximalNilpotent_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).IsMaximalNilpotent := by
  refine ⟨Subgroup.fittingSubgroup_perm_fin_three ▸ inferInstance, fun K hK hA3K ↦ ?_⟩
  have hdvd : K.index ∣ 2 := by
    have h := Subgroup.index_dvd_of_le hA3K; rwa [alternatingGroup.index_eq_two] at h
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exfalso
    have hnil : Group.IsNilpotent (Equiv.Perm (Fin 3)) :=
      (Group.isNilpotent_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin 3)))).mp
        (Subgroup.index_eq_one.mp h1 ▸ hK)
    have hidx := congrArg Subgroup.index (Subgroup.fittingSubgroup_perm_fin_three.symm.trans
      (Subgroup.fittingSubgroup_eq_top_iff.mpr hnil))
    rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega
  · exact Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2

/-- Negative `[Nontrivial]` witness: $\bot$ is not maximal nilpotent in $\mathrm{Sym}(3)$. -/
theorem Subgroup.not_isMaximalNilpotent_bot_perm_fin_three :
    ¬ (⊥ : Subgroup (Equiv.Perm (Fin 3))).IsMaximalNilpotent := by
  intro hbot
  have heq := hbot.2 (alternatingGroup (Fin 3))
    (Subgroup.fittingSubgroup_perm_fin_three ▸ inferInstance) bot_le
  have hne := Subgroup.bot_lt_fittingSubgroup_perm_fin_three.ne'
  rw [Subgroup.fittingSubgroup_perm_fin_three] at hne; exact hne heq

/-- Positive `[Nontrivial]` witness: $\mathrm{Sym}(3)$ satisfies $(*)$. -/
theorem Group.hasSylowCoreIntersection_perm_fin_three :
    Group.HasSylowCoreIntersection (Equiv.Perm (Fin 3)) := by
  intro p hp; have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ : Nonempty (Sylow p (Equiv.Perm (Fin 3))) := inferInstance
  have hcomm : IsMulCommutative P := by
    by_cases h2 : p = 2
    · subst h2
      have : IsCyclic P := isCyclic_of_prime_card (by
        rw [P.card_eq_multiplicity, natCard_perm_fin_three, factorization_six_eq (.inl rfl),
          pow_one])
      exact IsCyclic.isMulCommutative
    · by_cases h3 : p = 3
      · subst h3
        have : IsCyclic P := isCyclic_of_prime_card (by
          rw [P.card_eq_multiplicity, natCard_perm_fin_three, factorization_six_eq (.inr rfl),
            pow_one])
        exact IsCyclic.isMulCommutative
      · have hcardP : Nat.card P = 1 := by
          rw [P.card_eq_multiplicity, natCard_perm_fin_three,
            Nat.factorization_eq_zero_of_not_dvd (not_dvd_six_of_prime hp h2 h3), pow_zero]
        have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp hcardP).1
        exact ⟨⟨fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  exact Group.hasSylowCoreIntersectionAt_of_isMulCommutative_sylow hp P

/-- In $\mathrm{Sym}(3)$, every Sylow $2$-subgroup $P$ has exactly $4$ good elements. -/
theorem Sylow.natCard_goodElements_two_perm_fin_three (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    Nat.card P.goodElements = 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Subgroup (Equiv.Perm (Fin 3)) := P
  have hcardP : Nat.card H = 2 := by
    rw [P.card_eq_multiplicity, natCard_perm_fin_three, factorization_six_eq (.inl rfl), pow_one]
  have hpCore2 : Subgroup.pCore 2 (Equiv.Perm (Fin 3)) = ⊥ :=
    eq_bot_iff.mpr ((Subgroup.le_piCore_of_isPiGroup
      (isPiGroup_singleton_iff_isPGroup.mpr (Subgroup.isPGroup_pCore 2 _))).trans
      Subgroup.piCore_two_perm_fin_three_eq_bot.le)
  have hnorm_eq : Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3))) = H := by
    have hnotnorm : ¬ H.Normal := fun hN ↦ Group.not_isPClosed_two_perm_fin_three
      ((Group.isPClosed_iff_exists_sylow_normal Nat.prime_two).mpr ⟨P, hN⟩)
    have hind_P : H.index = 3 := by
      have hm := H.card_mul_index; rw [hcardP, natCard_perm_fin_three] at hm; omega
    have hdvd : (Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3)))).index ∣ 3 := by
      have h1 := Subgroup.index_dvd_of_le (Subgroup.le_normalizer (H := H)); rwa [hind_P] at h1
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
    · exact absurd (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1)) hnotnorm
    · refine (Subgroup.eq_of_le_of_card_ge (Subgroup.le_normalizer (H := H)) ?_).symm
      have hm := (Subgroup.normalizer (H : Set (Equiv.Perm (Fin 3)))).card_mul_index
      rw [h3, natCard_perm_fin_three] at hm; omega
  have hgood_eq : P.goodElements = (H : Set (Equiv.Perm (Fin 3)))ᶜ := by
    rw [Sylow.goodElements_eq_of_hasSylowCoreIntersectionAt Nat.prime_two
      (Group.hasSylowCoreIntersection_perm_fin_three 2 Nat.prime_two), hpCore2]
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe]
    refine ⟨fun hbot hxP ↦ ?_, fun hxP ↦ ?_⟩
    · have hxN : x ∈ Subgroup.normalizer (P : Set (Equiv.Perm (Fin 3))) := hnorm_eq.symm ▸ hxP
      rw [Sylow.smul_eq_iff_mem_normalizer.mpr hxN, inf_idem] at hbot
      have h1 : Nat.card H = 1 := by rw [show H = ⊥ from hbot]; exact Subgroup.card_bot
      omega
    · have hne : (x • P : Sylow 2 (Equiv.Perm (Fin 3))) ≠ P :=
        fun h ↦ hxP (hnorm_eq ▸ Sylow.smul_eq_iff_mem_normalizer.mp h)
      let K : Subgroup (Equiv.Perm (Fin 3)) := H ⊓ ((x • P : Sylow 2 _) : Subgroup _)
      have hdvd : Nat.card K ∣ 2 := hcardP ▸ Subgroup.card_dvd_of_le (H := K) (K := H) inf_le_left
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact Subgroup.card_eq_one.mp h1
      · exfalso
        have hle1 : K = H := Subgroup.eq_of_le_of_card_ge inf_le_left (hcardP.trans h2.symm).le
        have hle2 : H ≤ ((x • P : Sylow 2 _) : Subgroup _) := hle1 ▸ inf_le_right
        have hcard_xP : Nat.card (x • P : Sylow 2 (Equiv.Perm (Fin 3))) = 2 := by
          rw [(x • P).card_eq_multiplicity, natCard_perm_fin_three, factorization_six_eq (.inl rfl),
            pow_one]
        exact hne (Sylow.ext
          (Subgroup.eq_of_le_of_card_ge hle2 (hcard_xP.trans hcardP.symm).le).symm)
  rw [hgood_eq, Nat.card_eq_fintype_card]
  have hcompl : Fintype.card ↥((H : Set (Equiv.Perm (Fin 3)))ᶜ) =
      Fintype.card (Equiv.Perm (Fin 3)) - Fintype.card H :=
    Fintype.card_subtype_compl (· ∈ H)
  rw [hcompl, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_perm_fin_three,
    hcardP]

/-- In $\mathrm{Sym}(3)$, $|\Gamma_{\mathrm{Sym}(3)}(P)| / |\mathrm{Sym}(3)| = 2 / 3$ for any
Sylow $2$-subgroup $P$. -/
theorem Sylow.goodElements_ratio_two_perm_fin_three (P : Sylow 2 (Equiv.Perm (Fin 3))) :
    (Nat.card P.goodElements : ℝ) / (Nat.card (Equiv.Perm (Fin 3)) : ℝ) = 2 / 3 := by
  rw [Sylow.natCard_goodElements_two_perm_fin_three P, natCard_perm_fin_three]; norm_num

/-- Positive `[Nontrivial]` witness: $\mathrm{Sym}(3)$ satisfies
`Group.CoreSylowSynchronizationFor`. -/
theorem Group.coreSylowSynchronizationFor_perm_fin_three :
    Group.CoreSylowSynchronizationFor (Equiv.Perm (Fin 3)) := by
  have hrho : Group.nonNormalSylowPrimes (Equiv.Perm (Fin 3)) = {2} := by
    ext p; simp only [Group.mem_nonNormalSylowPrimes_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hp, P, hP⟩ ↦ ?_, fun hp2 ↦ ?_⟩
    · by_contra hne2; by_cases h3 : p = 3
      · subst h3; exact hP ((Group.isPClosed_iff_forall_sylow_normal Nat.prime_three).mp
          Group.isPClosed_three_perm_fin_three P)
      · have : Fact p.Prime := ⟨hp⟩
        have hcardP : Nat.card P = 1 := by
          rw [P.card_eq_multiplicity, natCard_perm_fin_three,
            Nat.factorization_eq_zero_of_not_dvd (not_dvd_six_of_prime hp hne2 h3), pow_zero]
        exact hP (Subgroup.card_eq_one.mp hcardP ▸ inferInstance)
    · subst hp2; refine ⟨Nat.prime_two, ?_⟩; by_contra hall; push Not at hall
      exact Group.not_isPClosed_two_perm_fin_three
        ((Group.isPClosed_iff_forall_sylow_normal Nat.prime_two).mpr hall)
  have : MulAction.IsPretransitive (Equiv.Perm (Fin 3))
      (Group.DistinctSylowProduct (Equiv.Perm (Fin 3))) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; refine ⟨fun P Q ↦ ?_⟩
    have h2 : (2 : ℕ) ∈ Group.nonNormalSylowPrimes (Equiv.Perm (Fin 3)) := hrho ▸ rfl
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin 3)) (P ⟨2, h2⟩) (Q ⟨2, h2⟩)
    refine ⟨g, funext fun q ↦ ?_⟩
    have hq2 : q = ⟨2, h2⟩ := Subtype.ext (Set.mem_singleton_iff.mp (hrho ▸ q.property))
    subst hq2; exact hg
  exact Group.coreSylowSynchronizationFor_of_sylowSynchronizationFor
    Group.hasSylowCoreIntersection_perm_fin_three
    Group.sylowSynchronizationFor_of_isPretransitive_distinctSylowProduct

namespace Group

/-- Signed coordinate-permutation action of `DihedralGroup 4` ($D_8$) on `Fin 2 → ZMod 3`. -/
def f3SqD8Fun : DihedralGroup 4 → (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3)
  | .r 0, v => fun i ↦ if i = 0 then v 0 else v 1
  | .r 1, v => fun i ↦ if i = 0 then -v 1 else v 0
  | .r 2, v => fun i ↦ if i = 0 then -v 0 else -v 1
  | .r 3, v => fun i ↦ if i = 0 then v 1 else -v 0
  | .sr 0, v => fun i ↦ if i = 0 then v 0 else -v 1
  | .sr 1, v => fun i ↦ if i = 0 then -v 1 else -v 0
  | .sr 2, v => fun i ↦ if i = 0 then -v 0 else v 1
  | .sr 3, v => fun i ↦ if i = 0 then v 1 else v 0

private lemma f3SqD8Fun_add (d : DihedralGroup 4) (u v : Fin 2 → ZMod 3) :
    f3SqD8Fun d (u + v) = f3SqD8Fun d u + f3SqD8Fun d v := by
  ext i; rcases d with j | j <;> fin_cases j <;> fin_cases i <;> simp [f3SqD8Fun] <;> ring

private lemma f3SqD8Fun_mul (d₁ d₂ : DihedralGroup 4) (v : Fin 2 → ZMod 3) :
    f3SqD8Fun (d₁ * d₂) v = f3SqD8Fun d₁ (f3SqD8Fun d₂ v) := by
  have hdec : ∀ (a b : DihedralGroup 4) (x y : ZMod 3) (i : Fin 2),
      f3SqD8Fun (a * b) (fun k ↦ if k = 0 then x else y) i =
        f3SqD8Fun a (f3SqD8Fun b (fun k ↦ if k = 0 then x else y)) i := by decide
  ext i; rw [show v = fun k ↦ if k = 0 then v 0 else v 1 from funext fun k ↦ by fin_cases k <;> rfl]
  exact hdec d₁ d₂ (v 0) (v 1) i

private lemma f3SqD8Fun_one (v : Fin 2 → ZMod 3) : f3SqD8Fun 1 v = v := by
  ext i; fin_cases i <;> rfl

/-- Faithful action of `DihedralGroup 4` ($D_8$) on `Multiplicative (Fin 2 → ZMod 3)` by signed
coordinate permutations. -/
def f3SqD8Action : DihedralGroup 4 →* MulAut (Multiplicative (Fin 2 → ZMod 3)) where
  toFun d :=
    { toFun := fun v ↦ Multiplicative.ofAdd (f3SqD8Fun d (Multiplicative.toAdd v))
      invFun := fun v ↦ Multiplicative.ofAdd (f3SqD8Fun d⁻¹ (Multiplicative.toAdd v))
      left_inv := fun v ↦ by
        change Multiplicative.ofAdd (f3SqD8Fun d⁻¹ (f3SqD8Fun d (Multiplicative.toAdd v))) = v
        rw [← f3SqD8Fun_mul, inv_mul_cancel, f3SqD8Fun_one]; rfl
      right_inv := fun v ↦ by
        change Multiplicative.ofAdd (f3SqD8Fun d (f3SqD8Fun d⁻¹ (Multiplicative.toAdd v))) = v
        rw [← f3SqD8Fun_mul, mul_inv_cancel, f3SqD8Fun_one]; rfl
      map_mul' := fun u v ↦ by
        exact congrArg Multiplicative.ofAdd
          (f3SqD8Fun_add d (Multiplicative.toAdd u) (Multiplicative.toAdd v)) }
  map_one' := by ext v; exact congrFun (f3SqD8Fun_one (Multiplicative.toAdd v)) _
  map_mul' d₁ d₂ := by ext v; exact congrFun (f3SqD8Fun_mul d₁ d₂ (Multiplicative.toAdd v)) _

/-- The semidirect product $\mathbb{F}_3^2 \rtimes D_8$ of order $72$. -/
abbrev F3SqSemidirectD8 :=
  SemidirectProduct (Multiplicative (Fin 2 → ZMod 3)) (DihedralGroup 4) f3SqD8Action

end Group

private def f3SqSemidirectD8EquivProd :
    Group.F3SqSemidirectD8 ≃ Multiplicative (Fin 2 → ZMod 3) × DihedralGroup 4 :=
  ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma finite_f3SqSemidirectD8 : Finite Group.F3SqSemidirectD8 :=
  Finite.of_equiv _ f3SqSemidirectD8EquivProd.symm

private lemma f3SqD8Action_injective : Function.Injective Group.f3SqD8Action := by
  rw [injective_iff_map_eq_one]; intro d hd
  have hdec : ∀ d : DihedralGroup 4, (∀ v : Fin 2 → ZMod 3, Group.f3SqD8Fun d v = v) → d = 1 := by
    decide
  exact hdec d fun v ↦ by
    simpa [Group.f3SqD8Action] using congrArg
      (fun f : MulAut (Multiplicative (Fin 2 → ZMod 3)) ↦
        Multiplicative.toAdd (f (Multiplicative.ofAdd v))) hd

private lemma exists_ne_one_fix_f3SqD8Action (v : Multiplicative (Fin 2 → ZMod 3)) :
    ∃ d : DihedralGroup 4, d ≠ 1 ∧ Group.f3SqD8Action d v = v := by
  have hdec : ∀ u : Fin 2 → ZMod 3, ∃ d : DihedralGroup 4, d ≠ 1 ∧ Group.f3SqD8Fun d u = u := by
    decide
  obtain ⟨d, hd_ne, hd_fix⟩ := hdec (Multiplicative.toAdd v)
  exact ⟨d, hd_ne, by
    change Multiplicative.ofAdd (Group.f3SqD8Fun d (Multiplicative.toAdd v)) = v
    rw [hd_fix]; rfl⟩

private def sylowTwoF3SqSemidirectD8 : Sylow 2 Group.F3SqSemidirectD8 :=
  have : Finite Group.F3SqSemidirectD8 := finite_f3SqSemidirectD8
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Sylow.ofCard (SemidirectProduct.inr : DihedralGroup 4 →* Group.F3SqSemidirectD8).range <| by
    let inr4 : DihedralGroup 4 →* Group.F3SqSemidirectD8 := SemidirectProduct.inr
    have hcard : Nat.card inr4.range = 8 := by
      rw [Nat.card_congr (MonoidHom.ofInjective SemidirectProduct.inr_injective).symm.toEquiv,
        DihedralGroup.nat_card]
    have hG : Nat.card Group.F3SqSemidirectD8 = 72 := by
      rw [Nat.card_congr f3SqSemidirectD8EquivProd, Nat.card_prod, DihedralGroup.nat_card,
        Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]; decide
    have h72 : (72 : ℕ).factorization 2 = 3 := by
      rw [show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 from by decide, Nat.factorization_mul (by decide)
        (by decide), add_apply, Nat.Prime.factorization_pow Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_three]; simp
    rw [hcard, hG, h72]; rfl

private lemma f3Sq_inl_inf_inr :
    (SemidirectProduct.inl : Multiplicative (Fin 2 → ZMod 3) →* Group.F3SqSemidirectD8).range ⊓
      (SemidirectProduct.inr : DihedralGroup 4 →* Group.F3SqSemidirectD8).range = ⊥ := by
  ext x; simp only [Subgroup.mem_inf, Subgroup.mem_bot, MonoidHom.mem_range]
  refine ⟨fun ⟨⟨v, hv⟩, ⟨d, hd⟩⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨1, map_one _⟩, ⟨1, map_one _⟩⟩⟩
  have h1 : d = 1 := by simpa using (congrArg SemidirectProduct.right (hv.trans hd.symm)).symm
  rw [← hd, h1, map_one]

/-- In $\mathbb{F}_3^2 \rtimes D_8$, $O_2(\mathbb{F}_3^2 \rtimes D_8) = \bot$. -/
theorem Subgroup.pCore_two_f3SqSemidirectD8_eq_bot :
    Subgroup.pCore 2 Group.F3SqSemidirectD8 = ⊥ := by
  let inl : Multiplicative (Fin 2 → ZMod 3) →* Group.F3SqSemidirectD8 := SemidirectProduct.inl
  let inr : DihedralGroup 4 →* Group.F3SqSemidirectD8 := SemidirectProduct.inr
  let N : Subgroup Group.F3SqSemidirectD8 := inl.range
  let K : Subgroup Group.F3SqSemidirectD8 := inr.range
  have hN_norm : N.Normal := by
    rw [show N = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hO_le_K : Subgroup.pCore 2 Group.F3SqSemidirectD8 ≤ K := by
    rw [Subgroup.pCore_eq_normalCore_sylow sylowTwoF3SqSemidirectD8]
    exact (sylowTwoF3SqSemidirectD8 : Subgroup Group.F3SqSemidirectD8).normalCore_le
  rw [eq_bot_iff]; intro x hxO; obtain ⟨d, rfl⟩ := hO_le_K hxO
  have hd1 : d = 1 := by
    apply f3SqD8Action_injective; rw [map_one]; apply MulEquiv.ext; intro v
    let c : Group.F3SqSemidirectD8 := ⁅inl v, inr d⁆
    have hcomm_N : c ∈ N := by
      have h1 := hN_norm.conj_mem _ (N.inv_mem ⟨v, rfl⟩) (inr d)
      rw [show c = inl v * (inr d * (inl v)⁻¹ * (inr d)⁻¹) by
        simp [c, commutatorElement_def, mul_assoc]]
      exact N.mul_mem ⟨v, rfl⟩ h1
    have hcomm_O : c ∈ Subgroup.pCore 2 Group.F3SqSemidirectD8 := by
      have h1 := (Subgroup.instNormalPCore (G := Group.F3SqSemidirectD8) 2).conj_mem _ hxO (inl v)
      rw [show c = (inl v * inr d * (inl v)⁻¹) * (inr d)⁻¹ by
        simp [c, commutatorElement_def, mul_assoc]]
      exact (Subgroup.pCore 2 Group.F3SqSemidirectD8).mul_mem h1
        ((Subgroup.pCore 2 Group.F3SqSemidirectD8).inv_mem hxO)
    have hcomm1 : c = 1 := Subgroup.mem_bot.mp (f3Sq_inl_inf_inr ▸ ⟨hcomm_N, hO_le_K hcomm_O⟩)
    simpa [inl, inr] using congrArg SemidirectProduct.left
      ((commutatorElement_eq_one_iff_mul_comm.mp hcomm1).symm)
  rw [hd1, map_one]; exact Subgroup.one_mem ⊥

/-- Negative `[Nontrivial]` witness: $\mathbb{F}_3^2 \rtimes D_8$ fails $(*)_2$. -/
theorem Group.not_hasSylowCoreIntersectionAt_two_f3SqSemidirectD8 :
    ¬ Group.HasSylowCoreIntersectionAt 2 Group.F3SqSemidirectD8 := by
  have : Finite Group.F3SqSemidirectD8 := finite_f3SqSemidirectD8
  intro h2
  obtain ⟨g, hg⟩ := (Group.hasSylowCoreIntersectionAt_iff_forall_sylow Nat.prime_two).mp h2
    sylowTwoF3SqSemidirectD8
  rw [Subgroup.pCore_two_f3SqSemidirectD8_eq_bot, Sylow.coe_subgroup_smul] at hg
  let inl : Multiplicative (Fin 2 → ZMod 3) →* Group.F3SqSemidirectD8 := SemidirectProduct.inl
  let inr : DihedralGroup 4 →* Group.F3SqSemidirectD8 := SemidirectProduct.inr
  let N : Subgroup Group.F3SqSemidirectD8 := inl.range
  let K : Subgroup Group.F3SqSemidirectD8 := inr.range
  have : N.Normal := by
    rw [show N = SemidirectProduct.rightHom.ker from SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  have hK_conj : MulAut.conj g • K = MulAut.conj (inl g.left) • K := by
    calc MulAut.conj g • K = MulAut.conj (inl g.left * inr g.right) • K := by
          rw [SemidirectProduct.inl_left_mul_inr_right]
      _ = MulAut.conj (inl g.left) • (MulAut.conj (inr g.right) • K) := by rw [map_mul, mul_smul]
      _ = MulAut.conj (inl g.left) • K := by
          rw [show MulAut.conj (inr g.right) • K = K from
            Subgroup.mem_normalizer_iff_map_conj_eq.mp
              (Subgroup.le_normalizer (H := K) ⟨g.right, rfl⟩)]
  have hK_inf : K ⊓ MulAut.conj (inl g.left) • K = ⊥ := by
    change K ⊓ MulAut.conj g • K = ⊥ at hg; rwa [hK_conj] at hg
  rw [Subgroup.inf_conj_eq_inf_centralizer_of_normal_disjoint f3Sq_inl_inf_inr ⟨g.left, rfl⟩]
    at hK_inf
  obtain ⟨d, hd_ne, hd_fix⟩ := exists_ne_one_fix_f3SqD8Action g.left
  have hmem : inr d ∈ K ⊓ Subgroup.centralizer {inl g.left} := by
    refine ⟨⟨d, rfl⟩, Subgroup.mem_centralizer_iff.mpr fun w hw ↦ ?_⟩
    rw [Set.mem_singleton_iff.mp hw]; apply SemidirectProduct.ext <;> simp [inl, inr, hd_fix]
  rw [hK_inf, Subgroup.mem_bot] at hmem
  exact hd_ne (SemidirectProduct.inr_injective (hmem.trans (map_one _).symm))

/-- Negative `[Nontrivial]` witness: $\mathbb{F}_3^2 \rtimes D_8$ fails $(*)$. -/
theorem Group.not_hasSylowCoreIntersection_f3SqSemidirectD8 :
    ¬ Group.HasSylowCoreIntersection Group.F3SqSemidirectD8 :=
  fun h ↦ Group.not_hasSylowCoreIntersectionAt_two_f3SqSemidirectD8 (h 2 Nat.prime_two)

/-- Negative `[Nontrivial]` witness: $\mathbb{F}_3^2 \rtimes D_8$ fails
`Group.CoreSylowSynchronizationFor`. -/
theorem Group.not_coreSylowSynchronizationFor_f3SqSemidirectD8 :
    ¬ Group.CoreSylowSynchronizationFor Group.F3SqSemidirectD8 := fun h ↦
  let ⟨x, hx⟩ := h Unit (fun _ ↦ 2) (fun _ _ _ ↦ rfl) (fun _ ↦ Nat.prime_two)
    (fun _ ↦ sylowTwoF3SqSemidirectD8)
  Group.not_hasSylowCoreIntersectionAt_two_f3SqSemidirectD8
    ⟨sylowTwoF3SqSemidirectD8, x • sylowTwoF3SqSemidirectD8, hx ()⟩

end Witnesses
