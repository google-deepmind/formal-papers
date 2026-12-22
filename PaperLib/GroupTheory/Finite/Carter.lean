module

public import PaperLib.GroupTheory.Finite.Fitting

import PaperLib.GroupTheory.Finite.Hall.Basic
import PaperLib.GroupTheory.Finite.Hall.PiGroup
import PaperLib.GroupTheory.Finite.Hall.Solvable
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import TauCeti.GroupTheory.Complement.Local

/-!
# Nilpotent Normalizer Condition, Carter Subgroups, and Wielandt's Frattini Theorem

This module develops the lower-central-series normalizer condition in nilpotent groups, Carter's
self-normalizing nilpotent subgroups (`Subgroup.IsCarterSubgroup`), Carter's existence, conjugacy,
quotient-invariance, self-normalizing overgroup, and Carter–Taunt abnormality theorems in finite
solvable groups, Wielandt's Frattini nilpotency theorem (`Group.isNilpotent_quotient_frattini_iff`),
the Gaschütz–Wielandt identity $F(G / \Phi(G)) = F(G) / \Phi(G)$
(`Subgroup.fittingSubgroup_quotient_frattini`), Fitting–Frattini covering relations, and
`[Nontrivial]` separation and non-existence witnesses on $\mathrm{Sym}(3)$, $A_5$, and
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$.

## Main declarations

- `Subgroup.lt_normalizer_of_lt_top`, `Subgroup.normalizer_eq_self_iff_eq_top`,
  `Subgroup.lt_inf_normalizer_of_isNilpotent`: normalizer growth in nilpotent groups.
- `Subgroup.IsCarterSubgroup`, `Subgroup.isCarterSubgroup_def`, `Subgroup.isCarterSubgroup_iff`,
  `Subgroup.IsCarterSubgroup.eq_of_le_isNilpotent`,
  `Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent`: Carter subgroups and nilpotent uniqueness.
- `Group.IsSolvable.exists_isCarterSubgroup`, `Subgroup.IsCarterSubgroup.exists_conj_eq`,
  `Subgroup.IsCarterSubgroup.map_quotient`, `Subgroup.IsCarterSubgroup.normalizer_eq_of_le`,
  `Subgroup.IsCarterSubgroup.mem_sup_conj_smul`: Carter's solvable-group theorems and abnormality.
- `Group.isNilpotent_quotient_frattini_iff`, `Subgroup.fittingSubgroup_quotient_frattini`,
  `Subgroup.IsCarterSubgroup.sup_fittingSubgroup_eq_top_of_isNilpotent_quotient`,
  `Subgroup.IsCarterSubgroup.sup_frattini_eq_top_iff`: Wielandt and Gaschütz–Wielandt theorems.
- `Subgroup.isCarterSubgroup_zpowers_swap_zero_one_fin_three`,
  `not_exists_isCarterSubgroup_alternatingGroup_fin_five`,
  `Subgroup.isCarterSubgroup_top_multiplicative_zmod_four`: `[Nontrivial]` witnesses.
-/

@[expose] public section

open scoped commutatorElement Pointwise

/-! ### 1. Nilpotent normalizer condition and Carter subgroups -/

section CarterDefs

variable {G : Type*} [Group G]

/-- In any nilpotent group $G$, every proper subgroup $H < \top$ is strictly contained in its
normalizer $N_G(H)$. -/
theorem Subgroup.lt_normalizer_of_lt_top [Group.IsNilpotent G] {H : Subgroup G} (hH : H < ⊤) :
    H < Subgroup.normalizer (H : Set G) :=
  Group.normalizerCondition_of_isNilpotent H hH

/-- In any nilpotent group $G$, a subgroup $H \le G$ is self-normalizing ($N_G(H) = H$) if and
only if $H = \top$. -/
theorem Subgroup.normalizer_eq_self_iff_eq_top [Group.IsNilpotent G] {H : Subgroup G} :
    Subgroup.normalizer (H : Set G) = H ↔ H = ⊤ := by
  refine ⟨fun hH ↦ ?_, fun htop ↦ htop ▸ eq_top_iff.mpr Subgroup.le_normalizer⟩
  by_contra hne
  exact (Subgroup.lt_normalizer_of_lt_top (lt_top_iff_ne_top.mpr hne)).ne hH.symm

/-- If $H$ is strictly contained in a nilpotent subgroup $K \le G$, then $H < K \sqcap N_G(H)$. -/
theorem Subgroup.lt_inf_normalizer_of_isNilpotent {H K : Subgroup G} [Group.IsNilpotent K]
    (hlt : H < K) : H < K ⊓ Subgroup.normalizer (H : Set G) := by
  have hnorm_lt := Subgroup.lt_normalizer_of_lt_top (G := K)
    (lt_top_iff_ne_top.mpr ((not_congr Subgroup.subgroupOf_eq_top).mpr hlt.not_ge))
  rw [← Subgroup.subgroupOf_normalizer_eq hlt.le] at hnorm_lt
  refine lt_of_le_of_ne (le_inf hlt.le Subgroup.le_normalizer) fun heq ↦ hnorm_lt.ne ?_
  simpa [Subgroup.inf_subgroupOf_left] using congrArg (fun L : Subgroup G ↦ L.subgroupOf K) heq

/-- A subgroup $C \le G$ is a *Carter subgroup* (`Subgroup.IsCarterSubgroup C`) if $C$ is nilpotent
and self-normalizing ($N_G(C) = C$). -/
def Subgroup.IsCarterSubgroup (C : Subgroup G) : Prop :=
  Group.IsNilpotent C ∧ Subgroup.normalizer (C : Set G) = C

/-- Definitional expansion of `Subgroup.IsCarterSubgroup`. -/
theorem Subgroup.isCarterSubgroup_def (C : Subgroup G) :
    C.IsCarterSubgroup = (Group.IsNilpotent C ∧ Subgroup.normalizer (C : Set G) = C) := rfl

/-- Characterization of `Subgroup.IsCarterSubgroup` as nilpotency plus self-normalization. -/
@[simp, grind =]
theorem Subgroup.isCarterSubgroup_iff {C : Subgroup G} :
    C.IsCarterSubgroup ↔ Group.IsNilpotent C ∧ Subgroup.normalizer (C : Set G) = C := Iff.rfl

/-- Every Carter subgroup is nilpotent. -/
theorem Subgroup.IsCarterSubgroup.isNilpotent {C : Subgroup G} (hC : C.IsCarterSubgroup) :
    Group.IsNilpotent C := hC.1

/-- Every Carter subgroup is self-normalizing in the ambient group. -/
theorem Subgroup.IsCarterSubgroup.normalizer_eq {C : Subgroup G} (hC : C.IsCarterSubgroup) :
    Subgroup.normalizer (C : Set G) = C := hC.2

end CarterDefs

/-! ### 2. Basic properties, nilpotent uniqueness, and functoriality -/

section CarterBasic

variable {G G' : Type*} [Group G] [Group G']

/-- The full subgroup $\top \le G$ is a Carter subgroup if and only if $G$ is nilpotent. -/
theorem Subgroup.isCarterSubgroup_top_iff :
    (⊤ : Subgroup G).IsCarterSubgroup ↔ Group.IsNilpotent G := by
  rw [Subgroup.isCarterSubgroup_iff, Group.isNilpotent_top, Subgroup.normalizer_eq_top,
    and_iff_left rfl]

/-- The trivial subgroup $\bot \le G$ is a Carter subgroup if and only if `Subsingleton G`. -/
theorem Subgroup.isCarterSubgroup_bot_iff :
    (⊥ : Subgroup G).IsCarterSubgroup ↔ Subsingleton G := by
  rw [Subgroup.isCarterSubgroup_iff, Subgroup.normalizer_eq_top]
  exact ⟨fun ⟨_, h⟩ ↦ subsingleton_of_forall_eq 1 fun g ↦ Subgroup.mem_bot.mp (h ▸ trivial),
    fun _ ↦ ⟨inferInstance, Subsingleton.elim _ _⟩⟩

/-- Every Carter subgroup $C \le G$ contains the center $Z(G)$. -/
theorem Subgroup.IsCarterSubgroup.center_le {C : Subgroup G} (hC : C.IsCarterSubgroup) :
    Subgroup.center G ≤ C :=
  (Subgroup.center_le_normalizer C).trans hC.normalizer_eq.le

/-- Any normal Carter subgroup of $G$ equals $\top$. -/
theorem Subgroup.IsCarterSubgroup.eq_top_of_normal {C : Subgroup G} (hC : C.IsCarterSubgroup)
    [C.Normal] : C = ⊤ :=
  hC.normalizer_eq.symm.trans (Subgroup.normalizer_eq_top C)

/-- A Carter subgroup $C \le G$ is normal in $G$ if and only if $C = \top$. -/
theorem Subgroup.IsCarterSubgroup.normal_iff_eq_top {C : Subgroup G} (hC : C.IsCarterSubgroup) :
    C.Normal ↔ C = ⊤ :=
  ⟨fun _ ↦ hC.eq_top_of_normal, fun h ↦ h ▸ Subgroup.normal_top⟩

/-- Every Carter subgroup is maximal nilpotent: if $C \le K$ with $K$ nilpotent, then $C = K$. -/
theorem Subgroup.IsCarterSubgroup.eq_of_le_isNilpotent {C K : Subgroup G}
    (hC : C.IsCarterSubgroup) [Group.IsNilpotent K] (hle : C ≤ K) : C = K := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hinf := Subgroup.lt_inf_normalizer_of_isNilpotent hlt
    rw [hC.normalizer_eq, inf_of_le_right hle] at hinf
    exact hinf.false.elim

/-- In a nilpotent group $G$, $\top$ is the unique Carter subgroup. -/
theorem Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent [Group.IsNilpotent G]
    {C : Subgroup G} : C.IsCarterSubgroup ↔ C = ⊤ :=
  ⟨fun hC ↦ Subgroup.normalizer_eq_self_iff_eq_top.mp hC.normalizer_eq,
    fun h ↦ h ▸ Subgroup.isCarterSubgroup_top_iff.mpr ‹_›⟩

/-- Group isomorphisms transport Carter subgroups. -/
theorem Subgroup.IsCarterSubgroup.map_mulEquiv {C : Subgroup G} (hC : C.IsCarterSubgroup)
    (e : G ≃* G') : (C.map e.toMonoidHom).IsCarterSubgroup := by
  refine ⟨(Group.isNilpotent_congr (e.subgroupMap C)).mp hC.isNilpotent, ?_⟩
  rw [← Subgroup.map_equiv_normalizer_eq C e, hC.normalizer_eq]

/-- Isomorphism invariance of `Subgroup.IsCarterSubgroup` under `MulEquiv`. -/
theorem Subgroup.isCarterSubgroup_map_mulEquiv_iff (e : G ≃* G') {C : Subgroup G} :
    (C.map e.toMonoidHom).IsCarterSubgroup ↔ C.IsCarterSubgroup := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_mulEquiv e⟩
  have hm := h.map_mulEquiv e.symm
  have hcomp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext e.symm_apply_apply
  rwa [Subgroup.map_map, hcomp, Subgroup.map_id] at hm

/-- Conjugation preserves Carter subgroups. -/
theorem Subgroup.IsCarterSubgroup.conj_smul {C : Subgroup G} (hC : C.IsCarterSubgroup) (g : G) :
    (MulAut.conj g • C).IsCarterSubgroup :=
  hC.map_mulEquiv (MulAut.conj g)

/-- Conjugation invariance of `Subgroup.IsCarterSubgroup`. -/
theorem Subgroup.isCarterSubgroup_conj_smul_iff (g : G) {C : Subgroup G} :
    (MulAut.conj g • C).IsCarterSubgroup ↔ C.IsCarterSubgroup :=
  Subgroup.isCarterSubgroup_map_mulEquiv_iff (MulAut.conj g)

/-- If $C$ is a Carter subgroup of $G$ contained in an intermediate subgroup $H$, then
`C.subgroupOf H` is a Carter subgroup of $H$. -/
theorem Subgroup.IsCarterSubgroup.subgroupOf {C H : Subgroup G} (hC : C.IsCarterSubgroup)
    (hle : C ≤ H) : (C.subgroupOf H).IsCarterSubgroup := by
  refine ⟨(Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle).symm).mp hC.isNilpotent, ?_⟩
  rw [← Subgroup.subgroupOf_normalizer_eq hle, hC.normalizer_eq]

end CarterBasic

/-! ### 3. Carter's existence, conjugacy, quotient invariance, and abnormality theorems -/

section CarterSolvable

universe u

private lemma map_isNilpotent {G G' : Type*} [Group G] [Group G'] (C : Subgroup G)
    [Group.IsNilpotent C] (f : G →* G') : Group.IsNilpotent ↥(C.map f) :=
  Group.nilpotent_of_surjective
    ((f.comp C.subtype).codRestrict (C.map f) fun x ↦ Subgroup.mem_map_of_mem f x.property)
    fun ⟨_, g, hg, rfl⟩ ↦ ⟨⟨g, hg⟩, rfl⟩

private lemma conj_smul_eq_of_subgroupOf_eq {G : Type*} [Group G] {K₁ K₂ M : Subgroup G}
    (h₁ : K₁ ≤ M) (h₂ : K₂ ≤ M) {m : M}
    (hm : MulAut.conj m • K₁.subgroupOf M = K₂.subgroupOf M) :
    MulAut.conj (m : G) • K₁ = K₂ := by
  have hmap :=
    congrArg (Subgroup.map M.subtype) ((Subgroup.conj_smul_subgroupOf h₁ m).symm.trans hm)
  rwa [Subgroup.map_subgroupOf_eq_of_le (Subgroup.conj_smul_le_of_le h₁ m),
    Subgroup.map_subgroupOf_eq_of_le h₂] at hmap

private lemma normalizer_eq_self_of_le_of_conj {G : Type*} [Group G] {C M : Subgroup G}
    (hC : C.IsCarterSubgroup) (hle : C ≤ M)
    (hconj_M : ∀ {C₁ C₂ : Subgroup M}, C₁.IsCarterSubgroup → C₂.IsCarterSubgroup →
      ∃ m : M, MulAut.conj m • C₁ = C₂) :
    Subgroup.normalizer (M : Set G) = M := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  have hgC_le : MulAut.conj g • C ≤ M := by
    rintro _ ⟨c, hc, rfl⟩; exact (Subgroup.mem_normalizer_iff.mp hg c).mp (hle hc)
  obtain ⟨m, hm⟩ := hconj_M ((hC.conj_smul g).subgroupOf hgC_le) (hC.subgroupOf hle)
  have heq_C : MulAut.conj ((m : G) * g) • C = C := by
    rw [map_mul, mul_smul]; exact conj_smul_eq_of_subgroupOf_eq hgC_le hle hm
  have hmg_C : (m : G) * g ∈ C :=
    hC.normalizer_eq ▸ Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq_C
  have hg_eq : g = (m : G)⁻¹ * ((m : G) * g) := by group
  rw [hg_eq]; exact M.mul_mem (M.inv_mem m.property) (hle hmg_C)

private lemma sup_eq_top_of_normalizer_eq_self_of_isNilpotent_quotient {K : Type*} [Group K]
    {C N : Subgroup K} [N.Normal] [Group.IsNilpotent (K ⧸ N)]
    (hM_norm : Subgroup.normalizer ((C ⊔ N : Subgroup K) : Set K) = C ⊔ N) : C ⊔ N = ⊤ := by
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hcomap : ((C ⊔ N).map q).comap q = C ⊔ N := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left le_sup_right]
  have hnorm_q : Subgroup.normalizer ((C ⊔ N).map q : Set (K ⧸ N)) = (C ⊔ N).map q :=
    Subgroup.comap_injective hq_surj <| by
      rw [Subgroup.comap_normalizer_eq_of_surjective ((C ⊔ N).map q) hq_surj, hcomap, hM_norm]
  rw [← hcomap, Subgroup.normalizer_eq_self_iff_eq_top.mp hnorm_q, Subgroup.comap_top]

private lemma normal_inf_of_isMulCommutative_of_sup_eq_top {G : Type*} [Group G]
    {N K : Subgroup G} [hN : N.Normal] [IsMulCommutative N] (hsup : N ⊔ K = ⊤) :
    (N ⊓ K).Normal := by
  rw [← Subgroup.normalizer_eq_top_iff, ← top_le_iff, ← hsup, sup_le_iff]
  have hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb ↦
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : N) ⟨b, hb⟩)
  refine ⟨fun x hx y ↦ ⟨fun ⟨hyN, hyK⟩ ↦ ?_, fun ⟨hyN, hyK⟩ ↦ ?_⟩,
    fun x hx y ↦ ⟨fun ⟨hyN, hyK⟩ ↦ ?_, fun ⟨hyN, hyK⟩ ↦ ?_⟩⟩
  · exact (show x * y * x⁻¹ = y by rw [hcomm x hx y hyN, mul_inv_cancel_right]).symm ▸ ⟨hyN, hyK⟩
  · have heq : x * y * x⁻¹ = y := by
      calc x * y * x⁻¹ = x⁻¹ * (x * y * x⁻¹) * x := by
            rw [hcomm x⁻¹ (N.inv_mem hx) (x * y * x⁻¹) hyN, inv_mul_cancel_right]
        _ = y := by group
    exact heq ▸ ⟨hyN, hyK⟩
  · exact ⟨hN.conj_mem y hyN x, K.mul_mem (K.mul_mem hx hyK) (K.inv_mem hx)⟩
  · have hx' := K.inv_mem hx
    simpa [mul_assoc] using And.intro (hN.conj_mem _ hyN x⁻¹)
      (K.mul_mem (K.mul_mem hx' hyK) (K.inv_mem hx'))

private lemma isCarterSubgroup_normalizer_of_isNilpotent_quotient
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N Q : Subgroup G} [hN_norm : N.Normal] {p : ℕ}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hp : p.Prime)
    (hNP : IsPGroup p N) [Group.IsNilpotent (G ⧸ N)] (hnotnil : ¬ Group.IsNilpotent G)
    (hQ : Q.IsHallPiSubgroup ({p}ᶜ : Set ℕ)) :
    (Subgroup.normalizer (Q : Set G)).IsCarterSubgroup := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hN_comm : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  let q := QuotientGroup.mk' N
  let L : Subgroup G := N ⊔ Q
  have hL_eq : L = (Q.map q).comap q := by
    change N ⊔ Q = _; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hL_norm : L.Normal := hL_eq ▸ ((hQ.map_quotient N).normal_of_isNilpotent).comap q
  have hNPi : IsPiGroup {p} N := isPiGroup_singleton_iff_isPGroup.mpr hNP
  have hdisj_NQ : Disjoint N Q :=
    IsPiGroup.disjoint_of_disjoint disjoint_compl_right hNPi hQ.isPiGroup
  let N_L : Subgroup L := N.subgroupOf L
  have hNL_norm : N_L.Normal := Subgroup.normal_subgroupOf
  have hNL_equiv : N_L ≃* N := Subgroup.subgroupOfEquivOfLe le_sup_left
  have hNL_comm : IsMulCommutative N_L :=
    ⟨⟨fun a b ↦ hNL_equiv.injective (by simp [mul_comm' (hNL_equiv a) (hNL_equiv b)])⟩⟩
  have hc_Q : N_L.IsComplement' (Q.subgroupOf L) :=
    (⟨disjoint_iff.mp hdisj_NQ, rfl⟩ : N.IsLocalComplement Q L).isComplement'_subgroupOf
  have hcop_NL : (Nat.card N_L).Coprime N_L.index := by
    rw [Nat.card_congr hNL_equiv.toEquiv, hc_Q.symm.index_eq_card,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : Q ≤ L)).toEquiv]
    obtain ⟨k, hk⟩ := hNP.exists_card_eq
    exact hk ▸ (hp.coprime_iff_not_dvd.mpr fun hdvdQ ↦
      (isPiGroup_iff_prime_dvd_card.mp hQ.isPiGroup p hp hdvdQ) rfl).pow_left k
  let NQ : Subgroup G := Subgroup.normalizer (Q : Set G)
  have hsup_norm : N ⊔ NQ = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    have hgQ_le : MulAut.conj g • Q ≤ L := by
      rintro _ ⟨y, hy, rfl⟩; exact hL_norm.conj_mem y (Subgroup.mem_sup_right hy) g
    have hsup_gQ : N ⊔ MulAut.conj g • Q = L := by
      have hc := Subgroup.Normal.conj_smul_eq_self g L
      have hN_g := Subgroup.Normal.conj_smul_eq_self g N
      have hmap_sup : MulAut.conj g • (N ⊔ Q) = (MulAut.conj g • N) ⊔ (MulAut.conj g • Q) :=
        Subgroup.map_sup N Q (MulAut.conj g).toMonoidHom
      rw [← hN_g, ← hmap_sup]; exact hc
    have hc_gQ : N_L.IsComplement' ((MulAut.conj g • Q).subgroupOf L) :=
      (⟨disjoint_iff.mp (IsPiGroup.disjoint_of_disjoint disjoint_compl_right hNPi
        (hQ.conj_smul g).isPiGroup), hsup_gQ⟩ :
        N.IsLocalComplement (MulAut.conj g • Q) L).isComplement'_subgroupOf
    obtain ⟨n, hnN, hn⟩ :=
      Subgroup.IsComplement'.exists_conj_eq_of_isMulCommutative_of_coprime hcop_NL hc_gQ hc_Q
    have heq_Q : MulAut.conj ((n : G) * g) • Q = Q := by
      rw [map_mul, mul_smul]; exact conj_smul_eq_of_subgroupOf_eq hgQ_le le_sup_right hn
    have hng_mem : (n : G) * g ∈ NQ := Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq_Q
    have hg_eq : g = (n : G)⁻¹ * ((n : G) * g) := by group
    rw [hg_eq]; exact Subgroup.mul_mem_sup (N.inv_mem hnN) hng_mem
  have hinf_bot : N ⊓ NQ = ⊥ := by
    refine (hN.eq_bot_or_eq_self (normal_inf_of_isMulCommutative_of_sup_eq_top hsup_norm)
      inf_le_left).resolve_right fun heq ↦ hnotnil ?_
    have hQN_top : NQ = ⊤ := by rw [← sup_of_le_right (inf_eq_left.mp heq), hsup_norm]
    have hQ_norm : Q.Normal := Subgroup.normalizer_eq_top_iff.mp hQN_top
    have hGQ_p : IsPGroup p (G ⧸ Q) := by
      rw [← isPiGroup_singleton_iff_isPGroup, isPiGroup_iff_prime_dvd_card]
      intro r hr hdvd; by_contra hrp; exact hQ.not_dvd_index hr hrp (Q.index_eq_card ▸ hdvd)
    have hGQ_nil : Group.IsNilpotent (G ⧸ Q) := hGQ_p.isNilpotent
    let φ : G →* (G ⧸ N) × (G ⧸ Q) := MonoidHom.prod (QuotientGroup.mk' N) (QuotientGroup.mk' Q)
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, MonoidHom.ker_prod, QuotientGroup.ker_mk',
        QuotientGroup.ker_mk']
      exact disjoint_iff.mp hdisj_NQ
    exact (Group.isNilpotent_congr (MonoidHom.ofInjective hφ_inj)).mpr
      (Subgroup.isNilpotent φ.range)
  have hQN_nil : Group.IsNilpotent NQ := by
    let ψ : NQ →* G ⧸ N := q.comp NQ.subtype
    have hψ_inj : Function.Injective ψ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      exact fun x hx ↦ Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp
        (hinf_bot ▸ ⟨(QuotientGroup.eq_one_iff x.val).mp hx, x.property⟩)))
    exact (Group.isNilpotent_congr (MonoidHom.ofInjective hψ_inj)).mpr
      (Subgroup.isNilpotent ψ.range)
  refine ⟨hQN_nil, le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer⟩
  have hg_sup : g ∈ NQ ⊔ N := by rw [sup_comm, hsup_norm]; trivial
  obtain ⟨u, hu, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg_sup
  have hn_mem : n ∈ Subgroup.normalizer (NQ : Set G) :=
    ((Subgroup.normalizer (NQ : Set G)).mul_mem_cancel_left (Subgroup.le_normalizer hu)).mp hg
  have hcomm_n : ∀ y ∈ Q, n * y * n⁻¹ = y := fun y hy ↦ by
    have h1 := (Subgroup.mem_normalizer_iff.mp hn_mem y).mp (Subgroup.le_normalizer hy)
    have hcomm_mem_N : n * y * n⁻¹ * y⁻¹ ∈ N := by
      simpa [mul_assoc] using N.mul_mem hn (hN_norm.conj_mem n⁻¹ (N.inv_mem hn) y)
    have hcomm_mem_QN := NQ.mul_mem h1 (NQ.inv_mem (Subgroup.le_normalizer hy))
    exact mul_inv_eq_one.mp (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨hcomm_mem_N, hcomm_mem_QN⟩))
  refine NQ.mul_mem hu fun y ↦ ⟨fun hy ↦ (hcomm_n y hy).symm ▸ hy, fun hy ↦ ?_⟩
  have heq4 : n * y * n⁻¹ = y := by
    simpa [mul_assoc] using congrArg (fun z ↦ n⁻¹ * z * n) (hcomm_n (n * y * n⁻¹) hy)
  exact heq4 ▸ hy

private lemma isHallPiSubgroup_compl_of_sup_minimalNormal_eq_top
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {N C : Subgroup G} [N.Normal] {p : ℕ}
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hp : p.Prime)
    (hNP : IsPGroup p N) (hnotnil : ¬ Group.IsNilpotent G)
    (hC : C.IsCarterSubgroup) (hsup : C ⊔ N = ⊤) :
    ((Subgroup.piCore ({p}ᶜ : Set ℕ) C).map C.subtype).IsHallPiSubgroup ({p}ᶜ : Set ℕ) := by
  have hp_fact : Fact p.Prime := ⟨hp⟩
  have hC_nil : Group.IsNilpotent C := hC.isNilpotent
  have hN_comm : IsMulCommutative N := hN.isMulCommutative_of_isSolvable
  have hinf_bot : N ⊓ C = ⊥ := by
    refine (hN.eq_bot_or_eq_self (normal_inf_of_isMulCommutative_of_sup_eq_top
      (sup_comm C N ▸ hsup)) inf_le_left).resolve_right fun heq ↦ hnotnil ?_
    have hC_top : C = ⊤ := by rw [← sup_of_le_left (inf_eq_left.mp heq), hsup]
    exact Subgroup.isCarterSubgroup_top_iff.mp (hC_top ▸ hC)
  let Q_C := Subgroup.piCore ({p}ᶜ : Set ℕ) C
  have hQC_hall := Subgroup.isHallPiSubgroup_piCore_of_isNilpotent ({p}ᶜ : Set ℕ) C
  have hC_idx : C.index = Nat.card N :=
    (Subgroup.isLocalComplement_top_iff.mp ⟨hinf_bot, sup_comm C N ▸ hsup⟩).index_eq_card
  refine Subgroup.isHallPiSubgroup_iff_of_finite.mpr
    ⟨hQC_hall.isPiGroup.map C.subtype, fun r hr hrp hdvd ↦ ?_⟩
  rw [Subgroup.index_map_subtype Q_C, hC_idx] at hdvd
  rcases hr.dvd_mul.mp hdvd with hdQC | hdN
  · exact hQC_hall.not_dvd_index hr hrp hdQC
  · obtain ⟨k, hk⟩ := hNP.exists_card_eq
    exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow (hk ▸ hdN)))

private lemma map_piCore_le_normalizer {G : Type*} [Group G] (π : Set ℕ) (C : Subgroup G) :
    C ≤ Subgroup.normalizer ((Subgroup.piCore π C).map C.subtype : Set G) := by
  have hnorm : (Subgroup.piCore π C).Normal := inferInstance
  intro c hc y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨c, hc⟩ * x * ⟨c, hc⟩⁻¹, hnorm.conj_mem x hx ⟨c, hc⟩, hxy ▸ rfl⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨⟨c, hc⟩⁻¹ * x * (⟨c, hc⟩⁻¹)⁻¹, hnorm.conj_mem x hx ⟨c, hc⟩⁻¹, ?_⟩⟩
  simpa [mul_assoc] using congrArg (fun z ↦ c⁻¹ * z * c) hxy

private theorem carter_inductive_step :
    ∀ (n : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsSolvable G], Nat.card G = n →
      (∃ C : Subgroup G, C.IsCarterSubgroup) ∧
      (∀ {C₁ C₂ : Subgroup G}, C₁.IsCarterSubgroup → C₂.IsCarterSubgroup →
        ∃ g : G, MulAut.conj g • C₁ = C₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard
    by_cases hnt : Nontrivial G
    · obtain ⟨M_atom, hAtom, -⟩ :=
        (eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup G)).resolve_left top_ne_bot
      let N : Subgroup G := M_atom.toSubgroup
      have hN_min : PaperLib.Subgroup.IsMinimalNormal N :=
        (PaperLib.NormalSubgroup.isAtom_iff M_atom).mp hAtom
      have hN_norm : N.Normal := hN_min.normal
      obtain ⟨-, p, hp, hNP, -⟩ := hN_min.exists_prime_isPGroup_exponent_of_isSolvable
      let q := QuotientGroup.mk' N
      have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
      have hN_map_bot : N.map q = ⊥ := (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge
      have hcard_lt : Nat.card (G ⧸ N) < n := by
        rw [← hcard, ← N.card_mul_index, N.index_eq_card]
        exact lt_mul_of_one_lt_left Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hN_min.ne_bot)
      obtain ⟨⟨Cbar, hCbar⟩, hconj_quot⟩ := ih (Nat.card (G ⧸ N)) hcard_lt (G ⧸ N) rfl
      have map_q_isCarter : ∀ {C : Subgroup G}, C.IsCarterSubgroup → (C.map q).IsCarterSubgroup :=
        fun {C} hC ↦ by
          have : Group.IsNilpotent C := hC.isNilpotent
          refine ⟨map_isNilpotent C q, le_antisymm (fun gbar hgbar ↦ ?_) Subgroup.le_normalizer⟩
          obtain ⟨g, rfl⟩ := hq_surj gbar
          let M_CN : Subgroup G := C ⊔ N
          rcases eq_or_lt_of_le (le_top : M_CN ≤ ⊤) with hM_top | hM_lt
          · have hCq_top : C.map q = ⊤ := by
              rw [← Subgroup.map_top_of_surjective q hq_surj, ← hM_top,
                show M_CN = C ⊔ N from rfl, Subgroup.map_sup, hN_map_bot, sup_bot_eq]
            exact hCq_top ▸ Subgroup.mem_top _
          · have hM_norm_eq : Subgroup.normalizer (M_CN : Set G) = M_CN :=
              normalizer_eq_self_of_le_of_conj hC le_sup_left (ih (Nat.card M_CN)
                (hcard ▸ (Subgroup.card_lt_of_lt hM_lt).trans_eq Subgroup.card_top) M_CN rfl).2
            have hcomap_eq : (C.map q).comap q = M_CN := by
              change (C.map q).comap q = C ⊔ N
              rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
            have hg_mem_comap : g ∈ (Subgroup.normalizer (C.map q : Set (G ⧸ N))).comap q := hgbar
            rwa [Subgroup.comap_normalizer_eq_of_surjective (C.map q) hq_surj, hcomap_eq,
              hM_norm_eq, ← hcomap_eq] at hg_mem_comap
      refine ⟨?_, ?_⟩
      · let H : Subgroup G := Cbar.comap q
        rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with hH_top | hH_lt
        · have hCbar_top : Cbar = ⊤ := by
            rw [← Subgroup.map_comap_eq_self_of_surjective hq_surj Cbar,
              show Cbar.comap q = H from rfl, hH_top]
            exact Subgroup.map_top_of_surjective q hq_surj
          have hGN_nil : Group.IsNilpotent (G ⧸ N) :=
            Subgroup.isCarterSubgroup_top_iff.mp (hCbar_top ▸ hCbar)
          by_cases hG_nil : Group.IsNilpotent G
          · exact ⟨⊤, Subgroup.isCarterSubgroup_top_iff.mpr hG_nil⟩
          · obtain ⟨Q, hQ⟩ := Group.IsSolvable.exists_isHallPiSubgroup (G := G) ({p}ᶜ : Set ℕ)
            exact ⟨Subgroup.normalizer (Q : Set G),
              isCarterSubgroup_normalizer_of_isNilpotent_quotient hN_min hp hNP hG_nil hQ⟩
        · have hH_card_lt : Nat.card H < n :=
            hcard ▸ (Subgroup.card_lt_of_lt hH_lt).trans_eq Subgroup.card_top
          obtain ⟨⟨C_H, hCH⟩, _⟩ := ih (Nat.card H) hH_card_lt H rfl
          let C : Subgroup G := C_H.map H.subtype
          have hC_nil : Group.IsNilpotent C :=
            (Group.isNilpotent_congr (C_H.equivMapOfInjective H.subtype H.subtype_injective)).mp
              hCH.isNilpotent
          have hNH : N ≤ H :=
            (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Cbar)
          have hNH_norm : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf
          let φH : H →* Cbar := (q.comp H.subtype).codRestrict Cbar fun x ↦ x.property
          have hφH_surj : Function.Surjective φH := fun ⟨y, hy⟩ ↦ by
            obtain ⟨x, rfl⟩ := hq_surj y; exact ⟨⟨x, hy⟩, rfl⟩
          have hφH_ker : φH.ker = N.subgroupOf H := by
            ext x; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
            exact QuotientGroup.eq_one_iff (x : G)
          have hHQ_nil : Group.IsNilpotent (H ⧸ N.subgroupOf H) :=
            (Group.isNilpotent_congr ((QuotientGroup.quotientMulEquivOfEq hφH_ker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective φH hφH_surj))).mpr hCbar.isNilpotent
          have hCHN_top : C_H ⊔ N.subgroupOf H = ⊤ :=
            sup_eq_top_of_normalizer_eq_self_of_isNilpotent_quotient
              (normalizer_eq_self_of_le_of_conj hCH le_sup_left
                (ih (Nat.card ↥(C_H ⊔ N.subgroupOf H))
                  ((Subgroup.card_le_card_group (C_H ⊔ N.subgroupOf H)).trans_lt hH_card_lt)
                  ↥(C_H ⊔ N.subgroupOf H) rfl).2)
          have hC_sup_N : C ⊔ N = H := by
            have hmap := congrArg (Subgroup.map H.subtype) hCHN_top
            rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hNH, Subgroup.map_top,
              Subgroup.range_subtype] at hmap
          have hCq_eq : C.map q = Cbar := by
            rw [← sup_bot_eq (C.map q), ← hN_map_bot, ← Subgroup.map_sup, hC_sup_N]
            exact Subgroup.map_comap_eq_self_of_surjective hq_surj Cbar
          refine ⟨C, hC_nil, le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer⟩
          have hg_H : g ∈ H := by
            change q g ∈ Cbar
            rw [← hCbar.normalizer_eq, ← hCq_eq]
            exact Subgroup.le_normalizer_map q (Subgroup.mem_map_of_mem q hg)
          have hg_CH : (⟨g, hg_H⟩ : H) ∈ Subgroup.normalizer (C_H : Set H) := by
            have hsub_C : C.subgroupOf H = C_H :=
              Subgroup.comap_map_eq_self_of_injective H.subtype_injective C_H
            rw [← hsub_C, ← Subgroup.subgroupOf_normalizer_eq (Subgroup.map_subtype_le C_H)]
            exact hg
          exact Subgroup.mem_map_of_mem H.subtype (hCH.normalizer_eq ▸ hg_CH)
      · intro C₁ C₂ hC₁ hC₂
        have hC₁q := map_q_isCarter hC₁; have hC₂q := map_q_isCarter hC₂
        obtain ⟨gbar, hgbar⟩ := hconj_quot hC₁q hC₂q
        obtain ⟨g₁, rfl⟩ := hq_surj gbar
        let C₁' := MulAut.conj g₁ • C₁
        have hC₁' : C₁'.IsCarterSubgroup := hC₁.conj_smul g₁
        have hC₁'q_eq : C₁'.map q = C₂.map q := by
          rw [← hgbar]
          change (C₁.map (MulAut.conj g₁).toMonoidHom).map q =
            (C₁.map q).map (MulAut.conj (q g₁)).toMonoidHom
          rw [Subgroup.map_map, Subgroup.map_map]
          exact congrArg (Subgroup.map · C₁) (MonoidHom.ext fun x ↦ by simp [MulAut.conj_apply])
        let H₂ : Subgroup G := C₂ ⊔ N
        have hC₁'_le_H₂ : C₁' ≤ H₂ := by
          have hc : C₁' ≤ (C₁'.map q).comap q := Subgroup.le_comap_map q C₁'
          rwa [hC₁'q_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hc
        rcases eq_or_lt_of_le (le_top : H₂ ≤ ⊤) with hH₂_top | hH₂_lt
        · have hC₂q_top : C₂.map q = ⊤ := by
            rw [← Subgroup.map_top_of_surjective q hq_surj, ← hH₂_top,
              show H₂ = C₂ ⊔ N from rfl, Subgroup.map_sup, hN_map_bot, sup_bot_eq]
          have hGN_nil : Group.IsNilpotent (G ⧸ N) :=
            Subgroup.isCarterSubgroup_top_iff.mp (hC₂q_top ▸ hC₂q)
          by_cases hG_nil : Group.IsNilpotent G
          · exact ⟨g₁, (Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent.mp hC₁').trans
              (Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent.mp hC₂).symm⟩
          · have hC₁'_sup : C₁' ⊔ N = ⊤ := by
              rw [← QuotientGroup.ker_mk' N, ← Subgroup.comap_map_eq, hC₁'q_eq,
                hC₂q_top, Subgroup.comap_top]
            let Q₁ := (Subgroup.piCore ({p}ᶜ : Set ℕ) C₁').map C₁'.subtype
            let Q₂ := (Subgroup.piCore ({p}ᶜ : Set ℕ) C₂).map C₂.subtype
            have hQ₁_hall :=
              isHallPiSubgroup_compl_of_sup_minimalNormal_eq_top hN_min hp hNP hG_nil hC₁' hC₁'_sup
            have hQ₂_hall :=
              isHallPiSubgroup_compl_of_sup_minimalNormal_eq_top hN_min hp hNP hG_nil hC₂ hH₂_top
            obtain ⟨g₂, hg₂⟩ := hQ₁_hall.exists_conj_eq hQ₂_hall
            have hNQ₂_nil : Group.IsNilpotent (Subgroup.normalizer (Q₂ : Set G)) :=
              (isCarterSubgroup_normalizer_of_isNilpotent_quotient hN_min hp hNP hG_nil
                hQ₂_hall).isNilpotent
            have hC₁''_le_NQ₂ : MulAut.conj g₂ • C₁' ≤ Subgroup.normalizer (Q₂ : Set G) :=
              ((Subgroup.map_mono (map_piCore_le_normalizer ({p}ᶜ : Set ℕ) C₁')).trans_eq
                (Subgroup.map_equiv_normalizer_eq Q₁ (MulAut.conj g₂))).trans_eq
                (congrArg (fun S : Subgroup G ↦ Subgroup.normalizer (S : Set G)) hg₂)
            refine ⟨g₂ * g₁, ?_⟩; rw [map_mul, mul_smul]
            exact ((hC₁'.conj_smul g₂).eq_of_le_isNilpotent hC₁''_le_NQ₂).trans
              (hC₂.eq_of_le_isNilpotent (map_piCore_le_normalizer ({p}ᶜ : Set ℕ) C₂)).symm
        · obtain ⟨h, hh⟩ := (ih (Nat.card H₂)
            (hcard ▸ (Subgroup.card_lt_of_lt hH₂_lt).trans_eq Subgroup.card_top) H₂ rfl).2
            (hC₁'.subgroupOf hC₁'_le_H₂) (hC₂.subgroupOf le_sup_left)
          refine ⟨(h : G) * g₁, ?_⟩
          rw [map_mul, mul_smul]; exact conj_smul_eq_of_subgroupOf_eq hC₁'_le_H₂ le_sup_left hh
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨⟨⊤, Subgroup.isCarterSubgroup_top_iff.mpr inferInstance⟩,
        fun _ _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩

section SolvableTheorems

variable {G : Type u} [Group G] [Finite G] [Group.IsSolvable G]

/-- **Carter's Existence Theorem**: every finite solvable group admits a Carter subgroup. -/
theorem Group.IsSolvable.exists_isCarterSubgroup : ∃ C : Subgroup G, C.IsCarterSubgroup :=
  (carter_inductive_step (Nat.card G) G rfl).1

/-- **Carter's Conjugacy Theorem**: any two Carter subgroups of a finite solvable group $G$ are
conjugate in $G$. -/
theorem Subgroup.IsCarterSubgroup.exists_conj_eq {C₁ C₂ : Subgroup G}
    (hC₁ : C₁.IsCarterSubgroup) (hC₂ : C₂.IsCarterSubgroup) :
    ∃ g : G, MulAut.conj g • C₁ = C₂ :=
  (carter_inductive_step (Nat.card G) G rfl).2 hC₁ hC₂

/-- Any two Carter subgroups of a finite solvable group have equal cardinality. -/
theorem Subgroup.IsCarterSubgroup.natCard_eq {C₁ C₂ : Subgroup G}
    (hC₁ : C₁.IsCarterSubgroup) (hC₂ : C₂.IsCarterSubgroup) :
    Nat.card C₁ = Nat.card C₂ := by
  obtain ⟨g, rfl⟩ := hC₁.exists_conj_eq hC₂
  exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

/-- Every intermediate subgroup $H$ containing a Carter subgroup $C$ of a finite solvable group $G$
is self-normalizing ($N_G(H) = H$). -/
theorem Subgroup.IsCarterSubgroup.normalizer_eq_of_le {C H : Subgroup G}
    (hC : C.IsCarterSubgroup) (hle : C ≤ H) : Subgroup.normalizer (H : Set G) = H :=
  normalizer_eq_self_of_le_of_conj hC hle fun h₁ h₂ ↦ h₁.exists_conj_eq h₂

/-- **Quotient invariance of Carter subgroups**: in a finite solvable group $G$, the image $C N / N$
of any Carter subgroup $C \le G$ in $G / N$ is a Carter subgroup of $G / N$. -/
theorem Subgroup.IsCarterSubgroup.map_quotient {C : Subgroup G} (hC : C.IsCarterSubgroup)
    (N : Subgroup G) [N.Normal] : (C.map (QuotientGroup.mk' N)).IsCarterSubgroup := by
  let q := QuotientGroup.mk' N
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
  have : Group.IsNilpotent C := hC.isNilpotent
  refine ⟨map_isNilpotent C q, le_antisymm (fun gbar hgbar ↦ ?_) Subgroup.le_normalizer⟩
  obtain ⟨g, rfl⟩ := hq_surj gbar
  have hcomap_eq : (C.map q).comap q = C ⊔ N := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hg_mem : g ∈ (Subgroup.normalizer (C.map q : Set (G ⧸ N))).comap q := hgbar
  rwa [Subgroup.comap_normalizer_eq_of_surjective (C.map q) hq_surj, hcomap_eq,
    hC.normalizer_eq_of_le le_sup_left, ← hcomap_eq] at hg_mem

/-- **Carter–Taunt Abnormality Theorem**: every Carter subgroup $C$ of a finite solvable group $G$
is abnormal in $G$, i.e. $g \in \langle C, g C g^{-1} \rangle$ for every $g \in G$. -/
theorem Subgroup.IsCarterSubgroup.mem_sup_conj_smul {C : Subgroup G} (hC : C.IsCarterSubgroup)
    (g : G) : g ∈ C ⊔ MulAut.conj g • C := by
  let L : Subgroup G := C ⊔ MulAut.conj g • C
  have hCL : C ≤ L := le_sup_left; have hgCL : MulAut.conj g • C ≤ L := le_sup_right
  obtain ⟨x, hx⟩ := (hC.subgroupOf hCL).exists_conj_eq ((hC.conj_smul g).subgroupOf hgCL)
  have heq_conj := conj_smul_eq_of_subgroupOf_eq hCL hgCL hx
  have hg_inv_x_norm : g⁻¹ * (x : G) ∈ Subgroup.normalizer (C : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change MulAut.conj (g⁻¹ * (x : G)) • C = C
    rw [map_mul, mul_smul, heq_conj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hg_inv_x : g⁻¹ * (x : G) ∈ C := hC.normalizer_eq ▸ hg_inv_x_norm
  have hx_inv_g : (x : G)⁻¹ * g ∈ C := by simpa [mul_inv_rev] using C.inv_mem hg_inv_x
  have hg_eq : g = (x : G) * ((x : G)⁻¹ * g) := by group
  change g ∈ L; rw [hg_eq]; exact L.mul_mem x.property (hCL hx_inv_g)

end SolvableTheorems

end CarterSolvable

/-! ### 4. Wielandt's Frattini theorem and Fitting–Frattini–Carter relations -/

section CarterFittingFrattini

variable {G : Type*} [Group G] [Finite G]

/-- **Wielandt's Frattini Theorem**: a finite group $G$ is nilpotent if and only if its Frattini
quotient $G / \Phi(G)$ is nilpotent. -/
theorem Group.isNilpotent_quotient_frattini_iff :
    Group.IsNilpotent (G ⧸ frattini G) ↔ Group.IsNilpotent G := by
  refine ⟨fun hnil ↦ ?_, fun _ ↦ inferInstance⟩
  refine ((Group.isNilpotent_of_finite_tfae (G := G)).out 4 1 rfl rfl).mp fun p hp P ↦ ?_
  have : Fact p.Prime := hp
  let q := QuotientGroup.mk' (frattini G)
  let Pbar : Sylow p (G ⧸ frattini G) := P.mapSurjective (QuotientGroup.mk'_surjective (frattini G))
  have hPmap_norm : ((P : Subgroup G).map q).Normal :=
    (inferInstance : (Pbar : Subgroup (G ⧸ frattini G)).Normal)
  let L : Subgroup G := (P : Subgroup G) ⊔ frattini G
  have hL_eq : L = ((P : Subgroup G).map q).comap q := by
    change (P : Subgroup G) ⊔ frattini G = _
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hL_norm : L.Normal := hL_eq ▸ hPmap_norm.comap q
  have hfrat := Sylow.normalizer_sup_eq_top' P (le_sup_left : (P : Subgroup G) ≤ L)
  have hsup : Subgroup.normalizer (P : Set G) ⊔ frattini G = ⊤ := top_le_iff.mp <| by
    rw [← hfrat]
    exact sup_le le_sup_left (sup_le (Subgroup.le_normalizer.trans le_sup_left) le_sup_right)
  exact Subgroup.normalizer_eq_top_iff.mp (frattini_nongenerating hsup)

/-- **Gaschütz–Wielandt Fitting–Frattini Identity**: in any finite group $G$, the Fitting subgroup
of $G / \Phi(G)$ equals $F(G) / \Phi(G)$. -/
theorem Subgroup.fittingSubgroup_quotient_frattini :
    Subgroup.fittingSubgroup (G ⧸ frattini G) =
      (Subgroup.fittingSubgroup G).map (QuotientGroup.mk' (frattini G)) := by
  let Φ := frattini G
  let q := QuotientGroup.mk' Φ
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective Φ
  apply le_antisymm
  · let K : Subgroup G := (Subgroup.fittingSubgroup (G ⧸ Φ)).comap q
    have hK_norm : K.Normal := Subgroup.normal_comap _
    have hΦ_le_K : Φ ≤ K :=
      (QuotientGroup.ker_mk' Φ).symm.le.trans (MonoidHom.ker_le_comap q _)
    have hK_nil : Group.IsNilpotent K := by
      refine ((Group.isNilpotent_of_finite_tfae (G := K)).out 4 1 rfl rfl).mp fun p hp P ↦ ?_
      have : Fact p.Prime := hp
      let P_G : Subgroup G := (P : Subgroup K).map K.subtype
      let ψ : K →* Subgroup.fittingSubgroup (G ⧸ Φ) :=
        (q.comp K.subtype).codRestrict _ fun x ↦ x.property
      have hψ_surj : Function.Surjective ψ := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, rfl⟩ := hq_surj y; exact ⟨⟨x, hy⟩, rfl⟩
      let S_F : Sylow p (Subgroup.fittingSubgroup (G ⧸ Φ)) := P.mapSurjective hψ_surj
      have hSF_char : (S_F : Subgroup (Subgroup.fittingSubgroup (G ⧸ Φ))).Characteristic :=
        S_F.characteristic_of_normal inferInstance
      have hmap_SF : (S_F : Subgroup (Subgroup.fittingSubgroup (G ⧸ Φ))).map
          (Subgroup.fittingSubgroup (G ⧸ Φ)).subtype = P_G.map q := by
        ext y; simp only [S_F, P_G, ψ, Sylow.coe_mapSurjective, Subgroup.mem_map]
        constructor
        · rintro ⟨_, ⟨x, hxP, rfl⟩, rfl⟩; exact ⟨x.val, ⟨x, hxP, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxP, rfl⟩, rfl⟩; exact ⟨ψ x, ⟨x, hxP, rfl⟩, rfl⟩
      have hPGq_norm : (P_G.map q).Normal :=
        hmap_SF ▸ ConjAct.normal_of_characteristic_of_normal
      let L : Subgroup G := P_G ⊔ Φ
      have hL_eq : L = (P_G.map q).comap q := by
        change P_G ⊔ Φ = _; rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
      have hL_norm : L.Normal := hL_eq ▸ hPGq_norm.comap q
      have hLK_le : L ≤ K := sup_le (Subgroup.map_subtype_le _) hΦ_le_K
      have hPG_sub_L : (P_G.subgroupOf L).index ∣ (P : Subgroup K).index := by
        have h1 := Subgroup.relIndex_mul_relIndex P_G L K (le_sup_left : P_G ≤ L) hLK_le
        have h2 : P_G.relIndex K = (P : Subgroup K).index :=
          congrArg Subgroup.index (Subgroup.comap_map_eq_self_of_injective K.subtype_injective _)
        exact ⟨L.relIndex K, (h1.trans h2).symm⟩
      let P_L : Sylow p L :=
        ((P.isPGroup.map K.subtype).of_equiv
          (Subgroup.subgroupOfEquivOfLe (le_sup_left : P_G ≤ L)).symm).toSylow
          fun hd ↦ P.not_dvd_index (hd.trans hPG_sub_L)
      have hfrat := Sylow.normalizer_sup_eq_top P_L
      change Subgroup.normalizer ((P_G.subgroupOf L).map L.subtype : Set G) ⊔ L = ⊤ at hfrat
      rw [Subgroup.map_subgroupOf_eq_of_le (le_sup_left : P_G ≤ L)] at hfrat
      have hsup : Subgroup.normalizer (P_G : Set G) ⊔ Φ = ⊤ := top_le_iff.mp <| by
        rw [← hfrat]
        exact sup_le le_sup_left (sup_le (Subgroup.le_normalizer.trans le_sup_left) le_sup_right)
      exact (Subgroup.normalizer_eq_top_iff.mp (frattini_nongenerating hsup)).of_map_subtype
    rw [← Subgroup.map_comap_eq_self_of_surjective hq_surj (Subgroup.fittingSubgroup (G ⧸ Φ))]
    exact Subgroup.map_mono Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
  · have hmap_norm : ((Subgroup.fittingSubgroup G).map q).Normal :=
      Subgroup.instNormalFittingSubgroup.map q hq_surj
    have hmap_nil : Group.IsNilpotent ↥((Subgroup.fittingSubgroup G).map q) :=
      map_isNilpotent (Subgroup.fittingSubgroup G) q
    exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent

/-- If $G$ is a finite solvable group with nilpotent Fitting quotient $G / F(G)$ (for instance of
Fitting length at most $2$), then every Carter subgroup $C \le G$ covers $G / F(G)$:
$C \sqcup F(G) = \top$. -/
theorem Subgroup.IsCarterSubgroup.sup_fittingSubgroup_eq_top_of_isNilpotent_quotient
    [Group.IsSolvable G] {C : Subgroup G} (hC : C.IsCarterSubgroup)
    (hnil : Group.IsNilpotent (G ⧸ Subgroup.fittingSubgroup G)) :
    C ⊔ Subgroup.fittingSubgroup G = ⊤ := by
  let F := Subgroup.fittingSubgroup G
  let q := QuotientGroup.mk' F
  have hCq_top : C.map q = ⊤ :=
    (@Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent (G ⧸ F) _ hnil _).mp (hC.map_quotient F)
  have hcomap := congrArg (Subgroup.comap q) hCq_top
  rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', Subgroup.comap_top] at hcomap
  exact sup_comm F C ▸ hcomap

/-- For a Carter subgroup $C$ of a finite group $G$, $C \sqcup \Phi(G) = \top$ if and only if
$G$ is nilpotent. -/
theorem Subgroup.IsCarterSubgroup.sup_frattini_eq_top_iff {C : Subgroup G}
    (hC : C.IsCarterSubgroup) : C ⊔ frattini G = ⊤ ↔ Group.IsNilpotent G := by
  refine ⟨fun hsup ↦ ?_, fun hnil ↦ ?_⟩
  · have htop : C = ⊤ := frattini_nongenerating hsup
    exact Subgroup.isCarterSubgroup_top_iff.mp (htop ▸ hC)
  · rw [(Subgroup.isCarterSubgroup_iff_eq_top_of_isNilpotent (G := G)).mp hC, top_sup_eq]

end CarterFittingFrattini

/-! ### 5. Domain-authentic `[Nontrivial]` separation and non-existence witnesses -/

section CarterWitnesses

private lemma isCarterSubgroup_zpowers_swap_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : c ≠ a)
    (hbc : c ≠ b) : (Subgroup.zpowers (Equiv.swap a b)).IsCarterSubgroup := by
  let S := Subgroup.zpowers (Equiv.swap a b)
  refine ⟨CommGroup.isNilpotent, le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    ((Subgroup.mem_normalizer_iff.mp hg _).mp (Subgroup.mem_zpowers _))
  have hfix : ∀ m : ℤ, (Equiv.swap a b ^ m) c = c := by
    have h0 : (Equiv.swap a b) c = c := Equiv.swap_apply_of_ne_of_ne hac hbc
    intro m; induction m with
    | zero => rfl
    | succ _ ih => rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, h0, ih]
    | pred _ ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.swap_inv, Equiv.Perm.mul_apply, h0, ih]
  have hdec : ∀ (x y z : Fin 3) (σ : Equiv.Perm (Fin 3)),
      x ≠ y → z ≠ x → z ≠ y → (σ * Equiv.swap x y * σ⁻¹) z = z → σ = 1 ∨ σ = Equiv.swap x y := by
    decide
  rcases hdec a b c g hab hac hbc (hk ▸ hfix k) with rfl | rfl
  · exact S.one_mem
  · exact Subgroup.mem_zpowers _

/-- In $\mathrm{Sym}(3)$, the transposition subgroup $\langle (0\ 1) \rangle$ is a Carter
subgroup. -/
theorem Subgroup.isCarterSubgroup_zpowers_swap_zero_one_fin_three :
    (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsCarterSubgroup :=
  isCarterSubgroup_zpowers_swap_of_ne (c := 2) (by decide) (by decide) (by decide)

/-- In $\mathrm{Sym}(3)$, the transposition subgroup $\langle (1\ 2) \rangle$ is a Carter
subgroup. -/
theorem Subgroup.isCarterSubgroup_zpowers_swap_one_two_fin_three :
    (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)).IsCarterSubgroup :=
  isCarterSubgroup_zpowers_swap_of_ne (c := 0) (by decide) (by decide) (by decide)

/-- In $\mathrm{Sym}(3)$, the alternating subgroup $A_3$ is nilpotent (cyclic of order $3$) but not
self-normalizing, hence not a Carter subgroup. -/
theorem Subgroup.not_isCarterSubgroup_alternatingGroup_fin_three :
    Group.IsNilpotent (alternatingGroup (Fin 3)) ∧
      ¬ (alternatingGroup (Fin 3)).IsCarterSubgroup := by
  have hcomm : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  refine ⟨CommGroup.isNilpotent, fun hC ↦ ?_⟩
  have hidx := congrArg Subgroup.index hC.eq_top_of_normal
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

/-- In $\mathrm{Sym}(3)$, the full subgroup $\top$ is self-normalizing but not nilpotent, hence not
a Carter subgroup. -/
theorem Subgroup.not_isCarterSubgroup_top_perm_fin_three :
    Subgroup.normalizer ((⊤ : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) = ⊤ ∧
      ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsCarterSubgroup := by
  refine ⟨Subgroup.normalizer_eq_top ⊤, fun hC ↦ ?_⟩
  have hF_top := Subgroup.fittingSubgroup_eq_top_iff.mpr (Subgroup.isCarterSubgroup_top_iff.mp hC)
  rw [Subgroup.fittingSubgroup_perm_fin_three] at hF_top
  have hidx := congrArg Subgroup.index hF_top
  rw [alternatingGroup.index_eq_two, Subgroup.index_top] at hidx; omega

private lemma ord_alternatingGroup_fin_five (g : alternatingGroup (Fin 5)) :
    g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by
  let σ : Equiv.Perm (Fin 5) := g.val
  suffices h : σ.cycleType.lcm ∣ 2 ∨ σ.cycleType.lcm ∣ 3 ∨ σ.cycleType.lcm ∣ 5 by
    rw [Equiv.Perm.lcm_cycleType] at h
    exact h.imp (fun h2 ↦ Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp h2))
      (Or.imp (fun h3 ↦ Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp h3))
        (fun h5 ↦ Subtype.ext (orderOf_dvd_iff_pow_eq_one.mp h5)))
  have hsum : σ.cycleType.sum ≤ 5 := Equiv.Perm.sum_cycleType σ ▸ σ.supportFinset.card_le_univ
  have hsign : σ.sign = 1 := Equiv.Perm.mem_alternatingGroup.mp g.property
  rcases eq_or_ne σ.cycleType 0 with h0 | hne
  · exact Or.inl (by simp [h0])
  · obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero hne
    obtain ⟨t, hct⟩ := Multiset.exists_cons_of_mem hm
    have hm2 := Equiv.Perm.two_le_of_mem_cycleType hm
    have hm5 : m ≤ 5 := by rw [hct, Multiset.sum_cons] at hsum; omega
    rcases eq_or_ne t 0 with ht0 | htne
    · rw [Equiv.Perm.sign_of_cycleType, hct, ht0] at hsign; rw [hct, ht0]
      interval_cases m
      · exact absurd hsign (by decide)
      · exact Or.inr (Or.inl (by simp))
      · exact absurd hsign (by decide)
      · exact Or.inr (Or.inr (by simp))
    · obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero htne
      obtain ⟨r, hrt⟩ := Multiset.exists_cons_of_mem hk
      have hk2 := Equiv.Perm.two_le_of_mem_cycleType (hct ▸ Multiset.mem_cons_of_mem hk)
      have hr0 : r = 0 := by
        by_contra hrne; obtain ⟨l, hl⟩ := Multiset.exists_mem_of_ne_zero hrne
        have hl2 := Equiv.Perm.two_le_of_mem_cycleType
          (hct ▸ hrt ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hl))
        obtain ⟨u, hru⟩ := Multiset.exists_cons_of_mem hl
        rw [hct, hrt, hru, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_cons] at hsum; omega
      rw [hct, hrt, hr0, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_zero] at hsum
      have hk3 : k ≤ 3 := by omega
      rw [Equiv.Perm.sign_of_cycleType, hct, hrt, hr0] at hsign
      obtain ⟨rfl, rfl⟩ : m = 2 ∧ k = 2 := by
        interval_cases m <;> interval_cases k <;>
          first | exact ⟨rfl, rfl⟩ | omega | exact absurd hsign (by decide)
      rw [hct, hrt, hr0]; exact Or.inl (by simp)

private lemma no_commuting_prime_orders_alternatingGroup_fin_five {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {C : Subgroup (alternatingGroup (Fin 5))}
    [Group.IsNilpotent C] (hpC : p ∣ Nat.card C) (hqC : q ∣ Nat.card C) : False := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) p hpC
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := C) q hqC
  have hcop : (orderOf x).Coprime (orderOf y) := hx ▸ hy ▸ (Nat.coprime_primes hp hq).mpr hpq
  have hcomm : Commute x y := Group.IsNilpotent.commute_of_orderOf_coprime hcop
  have hord_val : orderOf ((x * y : C) : alternatingGroup (Fin 5)) = p * q := by
    rw [Subgroup.orderOf_coe, hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hx, hy]
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hge6 : 6 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq with hlt | hgt
    · exact le_trans (by omega : 6 ≤ 2 * 3) (Nat.mul_le_mul hp2 (by omega : 3 ≤ q))
    · exact le_trans (by omega : 6 ≤ 3 * 2) (Nat.mul_le_mul (by omega : 3 ≤ p) hq2)
  rcases ord_alternatingGroup_fin_five (x * y : C) with h | h | h <;>
    exact absurd (Nat.le_of_dvd (by omega) (hord_val ▸ orderOf_dvd_of_pow_eq_one h)) (by omega)

private lemma not_sylow_two_self_normalizing_alternatingGroup_fin_five
    (P : Sylow 2 (alternatingGroup (Fin 5))) :
    Subgroup.normalizer (P : Set (alternatingGroup (Fin 5))) ≠
      (P : Subgroup (alternatingGroup (Fin 5))) := by
  let A5 := alternatingGroup (Fin 5)
  have hcardA5 : Nat.card A5 = 60 := by rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  let g1 : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let g2 : A5 := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let g3 : A5 := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let c3 : A5 := ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let V : Subgroup A5 :=
    { carrier := {1, g1, g2, g3}
      one_mem' := by simp
      mul_mem' := by
        rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
            Subgroup.coe_mul, Subgroup.coe_one, g1, g2, g3] <;> decide
      inv_mem' := by
        rintro _ (rfl | rfl | rfl | rfl) <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
            Subgroup.coe_inv, Subgroup.coe_one, g1, g2, g3] <;> decide }
  let f : Fin 4 → V := ![⟨1, by simp [V]⟩, ⟨g1, by simp [V]⟩, ⟨g2, by simp [V]⟩, ⟨g3, by simp [V]⟩]
  have hf_bij : Function.Bijective f :=
    ⟨fun i j hij ↦ by
      have hval := congrArg (fun z : V ↦ (z : A5).val) hij
      fin_cases i <;> fin_cases j <;> simp only [f, g1, g2, g3] at hval ⊢ <;>
        exact absurd hval (by decide),
     by rintro ⟨_, rfl | rfl | rfl | rfl⟩; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]⟩
  have hV_card : Nat.card V = 4 := by
    simpa using (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 A5 := (IsPGroup.iff_card.mpr ⟨2, hV_card⟩).toSylow (by
    have hm := V.card_mul_index; rw [hV_card, hcardA5] at hm
    rw [show V.index = 15 by omega]; decide)
  have hc3_norm : c3 ∈ Subgroup.normalizer (V : Set A5) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    refine Subgroup.eq_of_le_of_card_ge (fun _ ⟨h, hh, h_eq⟩ ↦ ?_)
      (Subgroup.card_map_of_injective (MulAut.conj c3).injective).ge
    rw [← h_eq]; change c3 * h * c3⁻¹ ∈ ({1, g1, g2, g3} : Set A5)
    rcases hh with rfl | rfl | rfl | rfl <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
        Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, g1, g2, g3, c3] <;> decide
  have hc3_not_V : c3 ∉ V := by
    change c3 ∉ ({1, g1, g2, g3} : Set A5)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one, g1, g2, g3, c3]; decide
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq A5 S P
  intro heq
  have hxcoe : (P : Subgroup A5) = V.map (MulAut.conj x).toMonoidHom := by rw [← hx]; rfl
  have heq' : Subgroup.normalizer ((P : Subgroup A5) : Set A5) = (P : Subgroup A5) := heq
  rw [hxcoe, ← Subgroup.map_equiv_normalizer_eq V (MulAut.conj x)] at heq'
  exact hc3_not_V ((Subgroup.map_injective (MulAut.conj x).injective heq') ▸ hc3_norm)

/-- Non-solvable obstruction witness: the simple alternating group $A_5$ of order $60$ admits no
Carter subgroup, showing that `[Group.IsSolvable G]` cannot be dropped in
`Group.IsSolvable.exists_isCarterSubgroup`. -/
theorem not_exists_isCarterSubgroup_alternatingGroup_fin_five :
    ¬ ∃ C : Subgroup (alternatingGroup (Fin 5)), C.IsCarterSubgroup := by
  rintro ⟨C, hC⟩
  have hC_nil : Group.IsNilpotent C := hC.isNilpotent
  have hC_norm : Subgroup.normalizer (C : Set (alternatingGroup (Fin 5))) = C := hC.normalizer_eq
  let A5 := alternatingGroup (Fin 5)
  have hcardA5 : Nat.card A5 = 60 := by rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hsimple : IsSimpleGroup A5 := alternatingGroup.isSimpleGroup (by simp)
  have hidx_gt_4 : 4 < C.index := by
    by_contra hle4
    rcases hsimple.eq_bot_or_eq_top_of_normal C.normalCore with hbot | htop
    · have hle_fac := C.index_normalCore_le_factorial_index
      rw [hbot, Subgroup.index_bot, hcardA5] at hle_fac
      have hpos := C.index_pos; have hle4' := Nat.le_of_not_gt hle4
      interval_cases C.index <;> simp [Nat.factorial] at hle_fac
    · have hnilA5 := Subgroup.isCarterSubgroup_top_iff.mp
        (top_le_iff.mp (htop ▸ C.normalCore_le) ▸ hC)
      have hcommA5 : CommGroup A5 := inferInstance
      exact PaperLib.NormalSubgroup.not_commutator_top_le_bot_alternatingGroup_fin_five
        (commutator_eq_bot (G := A5)).le
  have hcard_mul : Nat.card C * C.index = 60 := hcardA5 ▸ C.card_mul_index
  have hcard_pos : 0 < Nat.card C := Nat.card_pos
  have hcard_le_12 : Nat.card C ≤ 12 := by nlinarith
  have not_pgroup : ∀ (p : ℕ) [Fact p.Prime], (p = 2 ∨ p = 3 ∨ p = 5) → IsPGroup p C → False := by
    intro p hp hp_cases hCP
    obtain ⟨P, hCP_le⟩ := hCP.exists_le_sylow
    rcases eq_or_lt_of_le hCP_le with hP_eq | hlt
    · subst hP_eq
      rcases hp_cases with rfl | hp35
      · exact not_sylow_two_self_normalizing_alternatingGroup_fin_five P hC_norm
      · have hP_card : Nat.card P = p := by
          have h60 : (60 : ℕ) = 2 ^ 2 * (3 * 5) := by decide
          rw [P.card_eq_multiplicity, hcardA5, h60, Nat.factorization_mul (by decide) (by decide),
            Nat.factorization_mul (by decide) (by decide), Nat.factorization_pow]
          rcases hp35 with rfl | rfl <;> simp [Nat.prime_two, Nat.prime_three, Nat.prime_five]
        have hm := (P : Subgroup A5).card_mul_index; rw [hP_card, hcardA5] at hm
        have hmod := card_sylow_modEq_one p A5
        rw [P.card_eq_index_normalizer] at hmod
        have hidx_eq : (Subgroup.normalizer (P : Set A5)).index = (P : Subgroup A5).index :=
          congrArg Subgroup.index hC_norm
        rw [hidx_eq] at hmod
        rcases hp35 with rfl | rfl
        · rw [show (P : Subgroup A5).index = 20 by omega] at hmod; exact absurd hmod (by decide)
        · rw [show (P : Subgroup A5).index = 12 by omega] at hmod; exact absurd hmod (by decide)
    · have hP_nil : Group.IsNilpotent P := P.isPGroup.isNilpotent
      exact (hC.eq_of_le_isNilpotent hlt.le).not_lt hlt
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have h_not_two_odd : ¬ (2 ∣ Nat.card C ∧ (3 ∣ Nat.card C ∨ 5 ∣ Nat.card C)) := fun ⟨h2, h35⟩ ↦
    h35.elim (no_commuting_prime_orders_alternatingGroup_fin_five Nat.prime_two Nat.prime_three
      (by decide) h2) (no_commuting_prime_orders_alternatingGroup_fin_five Nat.prime_two
      Nat.prime_five (by decide) h2)
  interval_cases hcardC : Nat.card C
  · exact not_pgroup 2 (Or.inl rfl) (IsPGroup.iff_card.mpr ⟨0, hcardC⟩)
  · exact not_pgroup 2 (Or.inl rfl) (IsPGroup.iff_card.mpr ⟨1, hcardC⟩)
  · exact not_pgroup 3 (Or.inr (Or.inl rfl)) (IsPGroup.iff_card.mpr ⟨1, hcardC⟩)
  · exact not_pgroup 2 (Or.inl rfl) (IsPGroup.iff_card.mpr ⟨2, hcardC⟩)
  · exact not_pgroup 5 (Or.inr (Or.inr rfl)) (IsPGroup.iff_card.mpr ⟨1, hcardC⟩)
  · exact h_not_two_odd (by decide)
  · omega
  · omega
  · omega
  · exact h_not_two_odd (by decide)
  · omega
  · exact h_not_two_odd (by decide)

/-- In the abelian group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the full subgroup
$\top$ is the unique Carter subgroup. -/
theorem Subgroup.isCarterSubgroup_top_multiplicative_zmod_four :
    (⊤ : Subgroup (Multiplicative (ZMod 4))).IsCarterSubgroup :=
  Subgroup.isCarterSubgroup_top_iff.mpr CommGroup.isNilpotent

end CarterWitnesses
