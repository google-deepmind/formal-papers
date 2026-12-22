module

public import PaperLib.GroupTheory.Centralizer.Invariant
public import PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import PaperLib.GroupTheory.Finite.MinimalNonAbelian
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.Subgroup.TrivialIntersection
import Mathlib.GroupTheory.IndexNormal

/-!
# Centralizer Counting Formulas: Frobenius Quotients, Semidirect, Dihedral, and Quaternion

Explicit centralizer counting formulas for finite and infinite groups:
1. **Isaacs's Lemma 12.12, Frobenius central quotients, and prime-index abelian normals**:
   if $K \trianglelefteq G$ is abelian with cyclic quotient $G / K$, then
   $|K| = |G'| \cdot |K \cap Z(G)|$; Frobenius central quotients
   $G / Z(G) = (K / Z(G)) \rtimes (H / Z(G))$ with $K, H$ abelian satisfy
   $|\mathrm{Cent}(G)| = |G'| + 2$; and any group (possibly infinite) having an abelian normal
   subgroup $K \trianglelefteq G$ of prime index $p$ with $Z(G) < K$, finite $K / Z(G)$, and
   $C_G(x) \cap K = Z(G)$ for $x \in G \setminus K$ is a $([K : Z(G)] + 2)$-centralizer CA-group.
2. **Prime-square, semidirect cyclic-by-prime, dihedral, and generalized quaternion counts**:
   central quotients of order $p^2$ ($p$ prime) yield $(p + 2)$-centralizer CA-groups;
   non-abelian central quotients $C_n \rtimes_\theta C_p$ ($p$ prime) and dihedral central quotients
   $D_{2n}$ yield $(n + 2)$-centralizer CA-groups; and `QuaternionGroup (n - 2)` realizes an
   $n$-centralizer CA-group for every $n \ge 4$.

## Main declarations

* `Subgroup.natCard_eq_natCard_commutator_mul_inf_center`,
  `Group.hasCentralizerCount_commutator_add_two_of_frobenius_quotient_center`,
  `Group.isCAGroup_and_hasCentralizerCount_of_abelian_normal_prime_index`: Isaacs's Lemma 12.12,
  Frobenius central quotients, and prime-index abelian normal counting.
* `Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq`,
  `Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect_cyclic_prime`,
  `Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect`,
  `Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral`,
  `QuaternionGroup.isCAGroup_and_hasCentralizerCount`: prime-square, semidirect, dihedral, and
  generalized quaternion centralizer counts.

## References

* Sekhar Jyoti Baishya, *On groups with same number of centralizers*, arXiv:2305.17621 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement IsMulCommutative Pointwise

/-! ### 1. Isaacs's Lemma, Frobenius Central Quotients, and Prime-Index Abelian Normals -/

section FrobeniusAndIsaacs

private lemma sup_zpowers_eq_top_of_quotient_zpowers {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {g : G} (hg : Subgroup.zpowers (g : G ⧸ K) = ⊤) :
    K ⊔ Subgroup.zpowers g = ⊤ := by
  rw [eq_top_iff]; intro x _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg.symm ▸ Subgroup.mem_top (x : G ⧸ K))
  have hx_mem : (g ^ k)⁻¹ * x ∈ K := by
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk (g ^ k) : G ⧸ K)⁻¹ * QuotientGroup.mk x = 1
    rw [QuotientGroup.mk_zpow, hk, inv_mul_cancel]
  rw [show x = (g ^ k) * ((g ^ k)⁻¹ * x) from (mul_inv_cancel_left (g ^ k) x).symm]
  exact mul_mem (Subgroup.mem_sup_right (Subgroup.zpow_mem_zpowers g k))
    (Subgroup.mem_sup_left hx_mem)

private lemma mem_sup_normal_left {G : Type*} [Group G] {A B : Subgroup G} [A.Normal]
    {g : G} (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  have hset : g ∈ (A : Set G) * (B : Set G) := (Subgroup.normal_mul A B).symm ▸ hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hset
  exact ⟨a, ha, b, hb, rfl⟩

private lemma subgroup_mul_comm {G : Type*} [Group G] {K : Subgroup G} (hK : IsMulCommutative K)
    {a b : G} (ha : a ∈ K) (hb : b ∈ K) : a * b = b * a := by
  simpa only [Subgroup.coe_mul] using congrArg Subtype.val (@mul_comm' _ _ hK ⟨a, ha⟩ ⟨b, hb⟩)

/-- **Isaacs's Lemma 12.12**: if $K \trianglelefteq G$ is a normal abelian subgroup of a finite
group $G$ such that $G / K$ is cyclic, then $|K| = |G'| \cdot |K \cap Z(G)|$. -/
theorem Subgroup.natCard_eq_natCard_commutator_mul_inf_center {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK_comm : IsMulCommutative K) (hGK_cyc : IsCyclic (G ⧸ K)) :
    Nat.card K = Nat.card (_root_.commutator G) * Nat.card ↥(K ⊓ Subgroup.center G) := by
  obtain ⟨q₀, hq₀⟩ := IsCyclic.exists_generator (α := G ⧸ K)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  have htop : K ⊔ Subgroup.zpowers g = ⊤ :=
    sup_zpowers_eq_top_of_quotient_zpowers (eq_top_iff.mpr fun q _ ↦ hq₀ q)
  have hdecom : ∀ x : G, ∃ k ∈ K, ∃ m : ℤ, x = k * g ^ m := fun x ↦ by
    obtain ⟨k, hk, z, hz, rfl⟩ := mem_sup_normal_left (htop.symm ▸ Subgroup.mem_top x)
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨k, hk, m, rfl⟩
  have hcomm_mem : ∀ k : K, ⁅g, (k : G)⁆ ∈ K := fun k ↦
    K.mul_mem (‹K.Normal›.conj_mem (k : G) k.property g) (K.inv_mem k.property)
  let φ : K →* K :=
    { toFun := fun k ↦ ⟨⁅g, (k : G)⁆, hcomm_mem k⟩
      map_one' := Subtype.ext (commutatorElement_one_right g)
      map_mul' := fun a b ↦ Subtype.ext <| by
        change ⁅g, (a : G) * (b : G)⁆ = ⁅g, (a : G)⁆ * ⁅g, (b : G)⁆
        have hid : ⁅g, (a : G) * (b : G)⁆ =
            ⁅g, (a : G)⁆ * ((a : G) * ⁅g, (b : G)⁆ * (a : G)⁻¹) := by
          simp only [commutatorElement_def]; group
        have hc := subgroup_mul_comm hK_comm a.property (hcomm_mem b)
        rw [hid, hc, mul_assoc, mul_inv_cancel, mul_one] }
  let N : Subgroup G := φ.range.map K.subtype
  have hN_le_K : N ≤ K := Subgroup.map_subtype_le _
  have hN_le_comm : N ≤ _root_.commutator G := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top (k : G))
  have hN_norm : N.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← htop, sup_le_iff]
    refine ⟨fun k hk ↦ Subgroup.mem_normalizer_iff.mpr fun n ↦ ?_, ?_⟩
    · have hcomm : ∀ x ∈ N, k * x * k⁻¹ = x := fun x hx ↦ by
        rw [subgroup_mul_comm hK_comm hk (hN_le_K hx), mul_inv_cancel_right]
      refine ⟨fun hn ↦ (hcomm n hn).symm ▸ hn, fun hkn ↦ ?_⟩
      have hcomm2 := subgroup_mul_comm hK_comm (K.inv_mem hk) (hN_le_K hkn)
      have hn_eq : n = k * n * k⁻¹ := calc
        n = k⁻¹ * (k * n * k⁻¹) * k := by group
        _ = (k * n * k⁻¹) * k⁻¹ * k := by rw [hcomm2]
        _ = k * n * k⁻¹ := by group
      exact hn_eq ▸ hkn
    · have hmap_le : N.map (MulAut.conj g).toMonoidHom ≤ N := by
        rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
        refine ⟨φ ⟨g * (k : G) * g⁻¹, ‹K.Normal›.conj_mem (k : G) k.property g⟩, ⟨_, rfl⟩, ?_⟩
        change ⁅g, g * (k : G) * g⁻¹⁆ = g * ⁅g, (k : G)⁆ * g⁻¹
        simp only [commutatorElement_def]; group
      have hcard_map : Nat.card ↥(N.map (MulAut.conj g).toMonoidHom) = Nat.card N :=
        Nat.card_congr (Subgroup.equivMapOfInjective N (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).symm.toEquiv
      have hmap_eq : N.map (MulAut.conj g).toMonoidHom = N :=
        Subgroup.eq_of_le_of_card_ge hmap_le hcard_map.ge
      rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
      intro n
      refine ⟨fun hn ↦ hmap_eq ▸ ⟨n, hn, rfl⟩, fun hgn ↦ ?_⟩
      obtain ⟨m, hmN, hm_eq⟩ := hmap_eq.ge hgn
      exact (mul_left_cancel (mul_right_cancel hm_eq)) ▸ hmN
  have hcomm_quot : IsMulCommutative (G ⧸ N) := by
    let πN := QuotientGroup.mk' N
    have hgk_comm : ∀ k ∈ K, Commute (πN g) (πN k) := fun k hk ↦ by
      rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr ⟨φ ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, rfl⟩
    refine ⟨⟨fun q₁ q₂ ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
    obtain ⟨k₁, hk₁, m₁, rfl⟩ := hdecom x
    obtain ⟨k₂, hk₂, m₂, rfl⟩ := hdecom y
    have hK_c : Commute (πN k₁) (πN k₂) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, subgroup_mul_comm hK_comm hk₁ hk₂]
    have h1 : Commute (πN k₁) (πN (g ^ m₂)) := by
      rw [map_zpow]; exact (hgk_comm k₁ hk₁).symm.zpow_right m₂
    have h2 : Commute (πN (g ^ m₁)) (πN k₂) := by
      rw [map_zpow]; exact (hgk_comm k₂ hk₂).zpow_left m₁
    have h3 : Commute (πN (g ^ m₁)) (πN (g ^ m₂)) := by
      rw [map_zpow, map_zpow]; exact ((Commute.refl (πN g)).zpow_right m₂).zpow_left m₁
    change πN (k₁ * g ^ m₁) * πN (k₂ * g ^ m₂) = πN (k₂ * g ^ m₂) * πN (k₁ * g ^ m₁)
    rw [map_mul, map_mul]
    exact ((hK_c.mul_right h1).mul_left (h2.mul_right h3)).eq
  have hN_eq_comm : N = _root_.commutator G := le_antisymm hN_le_comm <| by
    have hker : (QuotientGroup.mk' N).ker = N := QuotientGroup.ker_mk' N
    exact hker ▸ Group.Abelianization.commutator_le_ker (QuotientGroup.mk' N)
  have hker_eq : φ.ker = (K ⊓ Subgroup.center G).subgroupOf K := by
    ext ⟨k, hk⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, and_iff_right hk,
      Subtype.ext_iff, Subgroup.coe_one]
    change ⁅g, k⁆ = 1 ↔ k ∈ Subgroup.center G
    rw [commutatorElement_eq_one_iff_mul_comm, Subgroup.mem_center_iff]
    refine ⟨fun hgk x ↦ ?_, fun hx ↦ hx g⟩
    obtain ⟨a, ha, m, rfl⟩ := hdecom x
    have hka : Commute a k := subgroup_mul_comm hK_comm ha hk
    exact (hka.mul_left ((show Commute g k from hgk).zpow_left m)).eq
  have hrange_card : Nat.card ↥φ.range = Nat.card (_root_.commutator G) := by
    rw [← hN_eq_comm]
    exact Nat.card_congr
      (Subgroup.equivMapOfInjective φ.range K.subtype Subtype.val_injective).toEquiv
  have hker_card : Nat.card ↥φ.ker = Nat.card ↥(K ⊓ Subgroup.center G) := by
    rw [hker_eq]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  have htot := Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker
  rwa [Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv,
    hrange_card, hker_card] at htot

private lemma mem_sup_normal_right {G : Type*} [Group G] {A B : Subgroup G} [B.Normal]
    {g : G} (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, g = a * b := by
  have hset : g ∈ (A : Set G) * (B : Set G) := (Subgroup.mul_normal A B).symm ▸ hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp hset
  exact ⟨a, ha, b, hb, rfl⟩

private lemma natCard_map_quotientCenter {G : Type*} [Group G] (C : Subgroup G) :
    Nat.card ↥(C.map (QuotientGroup.mk' (Subgroup.center G))) =
      Nat.card (C ⧸ (Subgroup.center G).subgroupOf C) := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hsub := Nat.card_congr (QuotientGroup.quotientKerEquivRange (π.comp C.subtype)).toEquiv
  have hker : (π.comp C.subtype).ker = (Subgroup.center G).subgroupOf C := by
    ext ⟨c, _⟩; dsimp only [π]
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hrange : (π.comp C.subtype).range = C.map π := by ext q; simp [π, Subgroup.mem_map]
  rw [hker, hrange] at hsub; exact hsub.symm

private lemma finite_centSet_of_finite_quotient_center {G : Type*} [Group G]
    [Finite (G ⧸ Subgroup.center G)] : (Group.centSet G).Finite := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  let _ := Fintype.ofFinite (G ⧸ Subgroup.center G)
  let s : Finset (Subgroup G) :=
    Finset.univ.image (fun H : Subgroup (G ⧸ Subgroup.center G) ↦ H.comap π)
  refine (Finset.finite_toSet s).subset ?_
  rintro C ⟨x, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(Subgroup.centralizer {x}).map π,
    Finset.mem_univ _, Subgroup.comap_map_eq_self
      (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)⟩)

private lemma card_filter_mem_subgroup {Q : Type*} [Group Q] [Fintype Q]
    (H : Subgroup Q) [DecidablePred (· ∈ H)] {p : ℕ} (hcard : Nat.card H = p) :
    (Finset.univ.filter fun q : Q ↦ q ∈ H).card = p := by
  rw [← hcard, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp [Finset.mem_filter])

private lemma card_filter_mem_subgroup_ne_one {Q : Type*} [Group Q] [Fintype Q]
    (H : Subgroup Q) [DecidablePred fun q : Q ↦ q ∈ H ∧ q ≠ 1] {p : ℕ} (hcard : Nat.card H = p) :
    (Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1).card = p - 1 := by
  classical
  have h1 := card_filter_mem_subgroup H hcard
  have hpart := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun q : Q ↦ q ∈ H) (p := fun q ↦ q ≠ 1)
  have heq : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ q ≠ 1) =
      Finset.univ.filter fun q : Q ↦ q ∈ H ∧ q ≠ 1 := by
    ext q; simp [Finset.mem_filter]
  have hones : ((Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ ¬ q ≠ 1)).card = 1 := by
    have hsingleton : (Finset.univ.filter fun q : Q ↦ q ∈ H).filter (fun q ↦ ¬ q ≠ 1) = {1} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
      exact ⟨fun ⟨_, hq⟩ ↦ hq, fun h ↦ ⟨h ▸ one_mem _, h⟩⟩
    rw [hsingleton, Finset.card_singleton]
  rw [heq, hones, h1] at hpart
  omega

private lemma lift_mem_of_center_le {G : Type*} [Group G] {C : Subgroup G}
    (hZC : Subgroup.center G ≤ C) {g : G}
    (hg : (g : G ⧸ Subgroup.center G) ∈ C.map (QuotientGroup.mk' (Subgroup.center G))) :
    g ∈ C := by
  obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.mp hg
  have hzc : c⁻¹ * g ∈ Subgroup.center G := QuotientGroup.eq.mp hce
  rw [show g = c * (c⁻¹ * g) from (mul_inv_cancel_left c g).symm]
  exact C.mul_mem hc (hZC hzc)

private lemma isMulCommutative_of_isCyclic_quotient_subgroupOf_center {G : Type*} [Group G]
    (C : Subgroup G) (hcyc : IsCyclic (C ⧸ (Subgroup.center G).subgroupOf C)) :
    IsMulCommutative C := by
  have hleZ : (Subgroup.center G).subgroupOf C ≤ Subgroup.center C := fun ⟨c, _⟩ hc ↦
    Subgroup.mem_center_iff.mpr fun ⟨y, _⟩ ↦ Subtype.ext (Subgroup.mem_center_iff.mp hc y)
  let q := QuotientGroup.mk' ((Subgroup.center G).subgroupOf C)
  exact q.isMulCommutative_of_isCyclic_of_ker_le_center ((QuotientGroup.ker_mk' _).le.trans hleZ)

/-- If $K \trianglelefteq G$ is a normal abelian subgroup of prime index $p$ with $Z(G) < K$,
$G / Z(G)$ finite, and $C_G(x) \cap K = Z(G)$ for every $x \in G \setminus K$, then $G$ (possibly
infinite) is a $([K : Z(G)] + 2)$-centralizer CA-group. -/
theorem Group.isCAGroup_and_hasCentralizerCount_of_abelian_normal_prime_index
    {G : Type*} [Group G] (K : Subgroup G) [K.Normal] (hK_comm : IsMulCommutative K)
    {p : ℕ} (hp : p.Prime) (hidx : K.index = p) (hZK : Subgroup.center G < K)
    (hfinQ : Finite (G ⧸ Subgroup.center G))
    (hdisj : ∀ x : G, x ∉ K → Subgroup.centralizer ({x} : Set G) ⊓ K = Subgroup.center G) :
    Group.IsCAGroup G ∧
      Group.HasCentralizerCount G (Nat.card (K ⧸ (Subgroup.center G).subgroupOf K) + 2) := by
  classical
  have hK_coatom : IsCoatom K := Subgroup.isCoatom_of_index_prime (hidx ▸ hp)
  have hCK : ∀ x ∈ K, x ∉ Subgroup.center G → Subgroup.centralizer ({x} : Set G) = K := by
    intro x hxK hxZ
    have hle : K ≤ Subgroup.centralizer ({x} : Set G) := fun y hyK ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (subgroup_mul_comm hK_comm hyK hxK)
    have hne : Subgroup.centralizer ({x} : Set G) ≠ ⊤ := fun htop ↦
      hxZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x))
    exact (hK_coatom.le_iff.mp hle).resolve_left hne
  have hC_card_outside : ∀ x : G, x ∉ K →
      Nat.card (Subgroup.centralizer ({x} : Set G) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer ({x} : Set G))) = p := by
    intro x hxK
    let C := Subgroup.centralizer ({x} : Set G)
    have hsup : C ⊔ K = ⊤ := (hK_coatom.le_iff.mp le_sup_right).resolve_right fun heq ↦
      hxK (heq ▸ Subgroup.mem_sup_left (Subgroup.mem_centralizer_singleton_iff.mpr rfl))
    let φ : C →* G ⧸ K := (QuotientGroup.mk' K).comp C.subtype
    have hφ_surj : Function.Surjective φ := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨c, hc, k, hk, rfl⟩ := mem_sup_normal_right (hsup.symm ▸ Subgroup.mem_top g)
      exact ⟨⟨c, hc⟩, by
        change QuotientGroup.mk c = QuotientGroup.mk (c * k)
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).mpr hk, mul_one]⟩
    have hφ_ker : φ.ker = (Subgroup.center G).subgroupOf C := by
      ext ⟨c, hc⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact ⟨fun hcK ↦ (hdisj x hxK) ▸ ⟨hc, hcK⟩, fun hcZ ↦ hZK.le hcZ⟩
    let eC : C ⧸ (Subgroup.center G).subgroupOf C ≃* G ⧸ K :=
      (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
    rw [Nat.card_congr eC.toEquiv, ← Subgroup.index_eq_card, hidx]
  have hCx_outside : ∀ x : G, x ∉ K →
      IsMulCommutative (Subgroup.centralizer ({x} : Set G)) ∧
      Nat.card (Subgroup.centralizer ({x} : Set G) ⧸
        (Subgroup.center G).subgroupOf (Subgroup.centralizer ({x} : Set G))) = p ∧
      ∀ y ∈ Subgroup.centralizer ({x} : Set G), y ∉ Subgroup.center G →
        Subgroup.centralizer ({y} : Set G) = Subgroup.centralizer ({x} : Set G) := by
    intro x hxK
    let C := Subgroup.centralizer ({x} : Set G)
    have hcard_q := hC_card_outside x hxK
    have hcyc_q : IsCyclic (C ⧸ (Subgroup.center G).subgroupOf C) :=
      isCyclic_of_prime_card (hp := ⟨hp⟩) hcard_q
    have hC_comm := isMulCommutative_of_isCyclic_quotient_subgroupOf_center C hcyc_q
    refine ⟨hC_comm, hcard_q, fun y hyC hyZ ↦ ?_⟩
    have hyK : y ∉ K := fun hy_mem ↦ hyZ ((hdisj x hxK) ▸ ⟨hyC, hy_mem⟩)
    let Cy := Subgroup.centralizer ({y} : Set G)
    have hleCy : C ≤ Cy := fun z hzC ↦ Subgroup.mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (@mul_comm' _ _ hC_comm ⟨z, hzC⟩ ⟨y, hyC⟩))
    let π := QuotientGroup.mk' (Subgroup.center G)
    have hCbar_card : Nat.card (C.map π) = p := (natCard_map_quotientCenter C).trans hcard_q
    have hCybar_card : Nat.card (Cy.map π) = p :=
      (natCard_map_quotientCenter Cy).trans (hC_card_outside y hyK)
    have hbar_eq : Cy.map π = C.map π :=
      (Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono hleCy)
        (hCybar_card.trans hCbar_card.symm).le).symm
    have hcomap := congrArg (Subgroup.comap π) hbar_eq
    rwa [Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _),
      Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)] at hcomap
  have hCA : Group.IsCAGroup G := fun x hxZ ↦ by
    by_cases hxK : x ∈ K
    · rwa [hCK x hxK hxZ]
    · exact (hCx_outside x hxK).1
  refine ⟨hCA, ?_⟩
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Q := G ⧸ Subgroup.center G
  let _ := Fintype.ofFinite Q
  let Kbar : Subgroup Q := K.map π
  have hKbar_card : Nat.card Kbar = Nat.card (K ⧸ (Subgroup.center G).subgroupOf K) :=
    natCard_map_quotientCenter K
  have hKbar_idx : Kbar.index = p := by
    rw [← hidx]
    exact Subgroup.index_map_eq K (QuotientGroup.mk'_surjective (Subgroup.center G))
      (by rw [QuotientGroup.ker_mk']; exact hZK.le)
  let extCent : Set (Subgroup G) :=
    {C | ∃ x : G, x ∉ K ∧ Subgroup.centralizer ({x} : Set G) = C}
  have hcent_split : Group.centSet G = insert (⊤ : Subgroup G) (insert K extCent) := by
    ext C; simp only [Group.mem_centSet_iff, Set.mem_insert_iff, extCent, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
    · subst hx
      by_cases hxZ : x ∈ Subgroup.center G
      · exact Or.inl (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hxZ))
      · by_cases hxK : x ∈ K
        · exact Or.inr (Or.inl (hCK x hxK hxZ))
        · exact Or.inr (Or.inr ⟨x, hxK, rfl⟩)
    · rintro (rfl | rfl | ⟨x, _, rfl⟩)
      · exact Group.top_mem_centSet
      · obtain ⟨x₀, hx₀K, hx₀Z⟩ := exists_mem_notMem_of_lt hZK
        exact ⟨x₀, hCK x₀ hx₀K hx₀Z⟩
      · exact ⟨x, rfl⟩
  have htop_ne_K : (⊤ : Subgroup G) ≠ K := hK_coatom.ne_top.symm
  have htop_not_ext : (⊤ : Subgroup G) ∉ extCent := fun ⟨x, hxK, htop⟩ ↦
    hxK (hZK.le ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton x)))
  have hK_not_ext : K ∉ extCent := fun ⟨x, hxK, hKeq⟩ ↦
    hxK (hKeq ▸ Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  have hcent_fin : (Group.centSet G).Finite := finite_centSet_of_finite_quotient_center
  have hext_fin : extCent.Finite := hcent_fin.subset fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩
  let _ : Fintype extCent := hext_fin.fintype
  let diffK : Finset Q := Finset.univ.filter fun q : Q ↦ q ∉ Kbar
  have hdiffK_card : diffK.card = (p - 1) * Nat.card Kbar := by
    have htot := Kbar.card_mul_index
    rw [hKbar_idx] at htot
    have hK_card := card_filter_mem_subgroup Kbar rfl
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q))
      (p := fun q ↦ q ∈ Kbar)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← htot] at hpart
    have hsub : Nat.card Kbar + diffK.card = Nat.card Kbar * p := by
      have h1 := hpart; rw [hK_card] at h1; exact h1
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc diffK.card = Nat.card Kbar * p - Nat.card Kbar := by omega
      _ = Nat.card Kbar * (p - 1) := by rw [Nat.mul_sub, mul_one]
      _ = (p - 1) * Nat.card Kbar := Nat.mul_comm _ _
  let fib (C : extCent) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ C.val.map π ∧ q ≠ 1
  have hfib_sub : ∀ C : extCent, fib C ⊆ diffK := fun C q hq ↦ by
    obtain ⟨hqC, hq1⟩ := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hqK ↦ hq1 ?_⟩
    obtain ⟨x, hxK, hxC⟩ := C.property
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgC : g ∈ Subgroup.centralizer ({x} : Set G) :=
      hxC.symm ▸ lift_mem_of_center_le (hxC ▸ Subgroup.center_le_centralizer _) hqC
    have hgK : g ∈ K := lift_mem_of_center_le hZK.le hqK
    exact (QuotientGroup.eq_one_iff g).mpr ((hdisj x hxK) ▸ ⟨hgC, hgK⟩)
  have hfib_card : ∀ C : extCent, (fib C).card = p - 1 := fun C ↦ by
    obtain ⟨x, hxK, hxC⟩ := C.property
    exact card_filter_mem_subgroup_ne_one (C.val.map π)
      ((natCard_map_quotientCenter _).trans (hxC ▸ (hCx_outside x hxK).2.1))
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset extCent) fib := fun C₁ _ C₂ _ hne ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqC₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨hqC₂, _⟩ := (Finset.mem_filter.mp hq₂).2
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
      obtain ⟨x₁, hx₁K, hx₁C⟩ := C₁.property
      obtain ⟨x₂, hx₂K, hx₂C⟩ := C₂.property
      have hgC₁ : g ∈ Subgroup.centralizer ({x₁} : Set G) :=
        hx₁C.symm ▸ lift_mem_of_center_le (hx₁C ▸ Subgroup.center_le_centralizer _) hqC₁
      have hgC₂ : g ∈ Subgroup.centralizer ({x₂} : Set G) :=
        hx₂C.symm ▸ lift_mem_of_center_le (hx₂C ▸ Subgroup.center_le_centralizer _) hqC₂
      have heq₁ := (hCx_outside x₁ hx₁K).2.2 g hgC₁ hgZ
      have heq₂ := (hCx_outside x₂ hx₂K).2.2 g hgC₂ hgZ
      exact hne (Subtype.ext (hx₁C.symm.trans (heq₁.symm.trans (heq₂.trans hx₂C))))
  have hbiU : (Finset.univ : Finset extCent).biUnion fib = diffK := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fib, diffK]
    refine ⟨fun ⟨C, hqC, hq1⟩ ↦ ?_, fun hqK ↦ ?_⟩
    · exact (Finset.mem_filter.mp
        (hfib_sub C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqC, hq1⟩))).2
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgK : g ∉ K := fun hg ↦ hqK (Subgroup.mem_map_of_mem π hg)
      have hgZ : g ∉ Subgroup.center G := fun hz ↦ hgK (hZK.le hz)
      exact ⟨⟨Subgroup.centralizer {g}, g, hgK, rfl⟩, Subgroup.mem_map_of_mem π
        (Subgroup.mem_centralizer_singleton_iff.mpr rfl),
        fun h1 ↦ hgZ ((QuotientGroup.eq_one_iff g).mp h1)⟩
  have hext_card : Fintype.card extCent = Nat.card Kbar := by
    have hsum := congrArg Finset.card hbiU
    rw [Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne ↦ hfib_disj h₁ h₂ hne), hdiffK_card] at hsum
    have hsum2 : ∑ C : extCent, (fib C).card = Fintype.card extCent * (p - 1) := by
      simp only [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hsum2, mul_comm] at hsum
    exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt) hsum
  refine ⟨hcent_fin, ?_⟩
  rw [hcent_split, Set.ncard_insert_of_notMem (by simp [htop_ne_K, htop_not_ext]),
    Set.ncard_insert_of_notMem hK_not_ext, ← hKbar_card, ← hext_card,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- If $G$ is a finite group whose central quotient decomposes as a Frobenius group
$G / Z(G) = (K / Z(G)) \rtimes (H / Z(G))$ with $K, H$ abelian (where $Z(G) \le K, H$ and
$K \trianglelefteq G$), then $|\mathrm{Cent}(G)| = |G'| + 2$. -/
theorem Group.hasCentralizerCount_commutator_add_two_of_frobenius_quotient_center
    {G : Type*} [Group G] [Finite G] {K H : Subgroup G} [K.Normal]
    (hZK : Subgroup.center G ≤ K) (hZH : Subgroup.center G ≤ H)
    (hK_comm : IsMulCommutative K) (hH_comm : IsMulCommutative H)
    (hcomp : (K.map (QuotientGroup.mk' (Subgroup.center G))).IsComplement'
      (H.map (QuotientGroup.mk' (Subgroup.center G))))
    (hFrob : TauCeti.IsFrobeniusComplement (H.map (QuotientGroup.mk' (Subgroup.center G)))) :
    Group.HasCentralizerCount G (Nat.card (_root_.commutator G) + 2) := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Kbar := K.map π
  let Hbar := H.map π
  have : IsMulCommutative Hbar := Subgroup.map_isMulCommutative H π
  have hHbar_cyc : IsCyclic Hbar := hFrob.isCyclic_of_isMulCommutative
  have hKbar_norm : Kbar.Normal := Subgroup.Normal.map ‹K.Normal› π (QuotientGroup.mk'_surjective _)
  have hGK_cyc : IsCyclic (G ⧸ K) := by
    let ψ : G ⧸ K →* (G ⧸ Subgroup.center G) ⧸ Kbar :=
      QuotientGroup.lift K ((QuotientGroup.mk' Kbar).comp π) fun x hx ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff]
        exact Subgroup.mem_map_of_mem π hx
    have hψ_inj : Function.Injective ψ := (injective_iff_map_eq_one ψ).mpr fun q hq ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      change QuotientGroup.mk (π x) = (1 : (G ⧸ Subgroup.center G) ⧸ Kbar) at hq
      exact (QuotientGroup.eq_one_iff x).mpr
        (lift_mem_of_center_le hZK ((QuotientGroup.eq_one_iff _).mp hq))
    have heq_quot := (hcomp.symm).QuotientMulEquiv
    exact isCyclic_of_injective (heq_quot.toMonoidHom.comp ψ)
      (heq_quot.injective.comp hψ_inj)
  have hisaacs := K.natCard_eq_natCard_commutator_mul_inf_center hK_comm hGK_cyc
  rw [inf_of_le_right hZK] at hisaacs
  have hKbar_card : Nat.card Kbar = Nat.card (_root_.commutator G) := by
    have hsub := natCard_map_quotientCenter K
    have hcardZ :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup ((Subgroup.center G).subgroupOf K)
    have hsubZ : Nat.card ↥((Subgroup.center G).subgroupOf K) = Nat.card ↥(Subgroup.center G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZK).toEquiv
    rw [← hsub, hsubZ, hisaacs] at hcardZ
    exact Nat.mul_right_cancel Nat.card_pos hcardZ.symm
  have hKbar_eq_frob : (Kbar : Set (G ⧸ Subgroup.center G)) = TauCeti.frobeniusKernel Hbar :=
    hFrob.isTISubgroup.coe_eq_frobeniusKernel_of_isComplement' hcomp
  have hZK_lt : Subgroup.center G < K := lt_of_le_of_ne hZK fun heq ↦ by
    apply hFrob.ne_top
    have hKbot : Kbar = ⊥ := eq_bot_iff.mpr fun q ⟨x, hx, hxq⟩ ↦ hxq ▸
      Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr (heq ▸ hx))
    have hcomp2 : Kbar.IsComplement' Hbar := hcomp
    rwa [hKbot, Subgroup.isComplement'_bot_left] at hcomp2
  have hCK : ∀ x ∈ K, x ∉ Subgroup.center G → Subgroup.centralizer ({x} : Set G) = K := by
    intro x hxK hxZ
    refine le_antisymm ?_ (fun y hyK ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (subgroup_mul_comm hK_comm hyK hxK))
    intro g hg
    have hx_ker : π x ∈ TauCeti.frobeniusKernel Hbar :=
      hKbar_eq_frob ▸ Subgroup.mem_map_of_mem π hxK
    have hx1 : π x ≠ 1 := fun h1 ↦ hxZ ((QuotientGroup.eq_one_iff x).mp h1)
    have hcomm_q : π g ∈ Subgroup.centralizer ({π x} : Set (G ⧸ Subgroup.center G)) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        ((Subgroup.mem_centralizer_singleton_iff.mp hg).map π)
    have hg_ker :=
      hFrob.isTISubgroup.centralizer_singleton_subset_frobeniusKernel hx_ker hx1 hcomm_q
    rw [← hKbar_eq_frob, SetLike.mem_coe] at hg_ker
    exact lift_mem_of_center_le hZK hg_ker
  have hC_out : ∀ x : G, x ∉ K →
      ∃ g : G, MulAut.conj g • H = Subgroup.centralizer ({x} : Set G) := by
    intro x hxK
    have hx_nker : π x ∉ TauCeti.frobeniusKernel Hbar := fun hmem ↦ hxK
      (lift_mem_of_center_le hZK (hKbar_eq_frob.symm ▸ hmem : π x ∈ (Kbar : Set _)))
    obtain ⟨_, q₀, hq₀⟩ := TauCeti.notMem_frobeniusKernel_iff.mp hx_nker
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
    have hq₀' : π (g⁻¹ * x * g) ∈ Hbar := by simpa [π, map_mul, map_inv] using hq₀
    have hgx_in : g⁻¹ * x * g ∈ H := lift_mem_of_center_le hZH hq₀'
    refine ⟨g, le_antisymm ?_ ?_⟩
    · intro y hy
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        MulAut.conj_inv_apply] at hy
      have hcomm := subgroup_mul_comm hH_comm hy hgx_in
      exact Subgroup.mem_centralizer_singleton_iff.mpr <| by
        calc y * x = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
          _ = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by rw [hcomm]
          _ = x * y := by group
    · intro y hy
      have hcomm_q : π (g⁻¹ * y * g) ∈ Subgroup.centralizer ({π (g⁻¹ * x * g)} : Set _) := by
        rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, ← map_mul]
        have hyx := (Subgroup.mem_centralizer_singleton_iff.mp hy).eq
        congr 1; calc (g⁻¹ * y * g) * (g⁻¹ * x * g) = g⁻¹ * (y * x) * g := by group
          _ = g⁻¹ * (x * y) * g := by rw [hyx]
          _ = (g⁻¹ * x * g) * (g⁻¹ * y * g) := by group
      have hne1 : π (g⁻¹ * x * g) ≠ 1 := fun h1 ↦ hxK <| hZK <| by
        have hxZ : g⁻¹ * x * g ∈ Subgroup.center G := (QuotientGroup.eq_one_iff _).mp h1
        have hx_eq : x = g⁻¹ * x * g := calc
          x = g * (g⁻¹ * x * g) * g⁻¹ := by group
          _ = (g⁻¹ * x * g) * g * g⁻¹ := by rw [(Subgroup.mem_center_iff.mp hxZ g).symm]
          _ = g⁻¹ * x * g := by group
        exact hx_eq ▸ hxZ
      have hsub := hFrob.isTISubgroup.centralizer_singleton_le hq₀' hne1 hcomm_q
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
      exact lift_mem_of_center_le hZH hsub
  let conjSet : Set (Subgroup G) := {C | ∃ g : G, MulAut.conj g • H = C}
  have hcent_eq : Group.centSet G = insert (⊤ : Subgroup G) (insert K conjSet) := by
    ext C; simp only [Group.mem_centSet_iff, Set.mem_insert_iff, conjSet, Set.mem_ofPred_eq]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ?_, ?_⟩
    · by_cases hxZ : x ∈ Subgroup.center G
      · exact Or.inl (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hxZ))
      · by_cases hxK : x ∈ K
        · exact Or.inr (Or.inl (hCK x hxK hxZ))
        · exact Or.inr (Or.inr (hC_out x hxK))
    · rintro (rfl | rfl | ⟨g, rfl⟩)
      · exact Group.top_mem_centSet
      · obtain ⟨x₀, hx₀K, hx₀Z⟩ := exists_mem_notMem_of_lt hZK_lt
        exact ⟨x₀, hCK x₀ hx₀K hx₀Z⟩
      · obtain ⟨⟨h₀, hh₀H⟩, hh₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hFrob.ne_bot
        obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp hh₀H
        have hhK : h ∉ K := fun hk ↦ hh₀1 <| Subtype.ext <| by
          have hmem : h₀ ∈ Kbar ⊓ Hbar := ⟨hh_eq ▸ Subgroup.mem_map_of_mem π hk, hh₀H⟩
          rwa [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hmem
        have hghK : g * h * g⁻¹ ∉ K := fun hgk ↦ hhK <| by
          simpa [mul_assoc] using ‹K.Normal›.conj_mem _ hgk g⁻¹
        obtain ⟨g', hg'⟩ := hC_out (g * h * g⁻¹) hghK
        have hin : MulAut.conj g • H ≤ MulAut.conj g' • H := fun z hz ↦ by
          rw [hg', Subgroup.mem_centralizer_singleton_iff]
          rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
            MulAut.conj_inv_apply] at hz
          have hcomm := subgroup_mul_comm hH_comm hz hhH
          calc z * (g * h * g⁻¹) = g * ((g⁻¹ * z * g) * h) * g⁻¹ := by group
            _ = g * (h * (g⁻¹ * z * g)) * g⁻¹ := by rw [hcomm]
            _ = (g * h * g⁻¹) * z := by group
        have hsmul : ∀ a : G, MulAut.conj a • H = H.map (MulAut.conj a).toMonoidHom := fun a ↦ by
          ext w; simp only [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
            MulAut.smul_def, MulAut.conj_inv_apply]
          exact ⟨fun hw ↦ ⟨a⁻¹ * w * a, hw, by change a * (a⁻¹ * w * a) * a⁻¹ = w; group⟩,
            fun ⟨u, hu, hwu⟩ ↦ hwu ▸ by simpa [mul_assoc] using hu⟩
        have hcard_eq : Nat.card ↥(MulAut.conj g • H) = Nat.card ↥(MulAut.conj g' • H) := by
          rw [hsmul g, hsmul g']
          exact (Nat.card_congr (Subgroup.equivMapOfInjective H _
            (MulAut.conj g).injective).toEquiv).symm.trans
            (Nat.card_congr (Subgroup.equivMapOfInjective H _ (MulAut.conj g').injective).toEquiv)
        exact ⟨g * h * g⁻¹, ((Subgroup.eq_of_le_of_card_ge hin hcard_eq.ge).trans hg').symm⟩
  have hH_norm_eq : Subgroup.normalizer (H : Set G) = H := by
    refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
    have hq_norm : π g ∈ Subgroup.normalizer (Hbar : Set (G ⧸ Subgroup.center G)) := by
      rw [Subgroup.mem_normalizer_iff]; intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      refine ⟨fun hx ↦ Subgroup.mem_map_of_mem π ((Subgroup.mem_normalizer_iff.mp hg x).mp
          (lift_mem_of_center_le hZH hx)), fun hx ↦ ?_⟩
      change π g * π x * (π g)⁻¹ ∈ Hbar at hx
      rw [← map_inv, ← map_mul, ← map_mul] at hx
      exact Subgroup.mem_map_of_mem π
        ((Subgroup.mem_normalizer_iff.mp hg x).mpr (lift_mem_of_center_le hZH hx))
    rw [hFrob.normalizer_eq_self] at hq_norm
    exact lift_mem_of_center_le hZH hq_norm
  have hconj_card : conjSet.ncard = Nat.card (_root_.commutator G) := by
    have hmem : ∀ a x : G, x ∈ MulAut.conj a • H ↔ a⁻¹ * x * a ∈ H := fun a x ↦ by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply]
    have hact : ∀ g₁ g₂ : G, MulAut.conj g₁ • H = MulAut.conj g₂ • H ↔
        (g₁ : G ⧸ H) = (g₂ : G ⧸ H) := fun g₁ g₂ ↦ by
      rw [QuotientGroup.eq]; constructor
      · intro h
        have h12 : g₂⁻¹ * g₁ ∈ Subgroup.normalizer (H : Set G) := by
          rw [Subgroup.mem_normalizer_iff]; intro x; constructor <;> intro hx
          · have h' : g₁ * x * g₁⁻¹ ∈ MulAut.conj g₁ • H := by
              rw [hmem g₁]; simpa [mul_assoc] using hx
            rw [h, hmem g₂] at h'; simpa [mul_assoc] using h'
          · have h' : g₁ * x * g₁⁻¹ ∈ MulAut.conj g₂ • H := by
              rw [hmem g₂]; simpa [mul_assoc] using hx
            rw [← h, hmem g₁] at h'; simpa [mul_assoc] using h'
        rw [hH_norm_eq] at h12
        exact inv_mem_iff.mp (by simpa [mul_inv_rev] using h12)
      · intro h12
        have hnorm : g₂⁻¹ * g₁ ∈ Subgroup.normalizer (H : Set G) :=
          Subgroup.le_normalizer (inv_mem_iff.mp (by simpa [mul_inv_rev] using h12))
        ext y; simp only [hmem]
        have heq : g₂⁻¹ * y * g₂ = (g₂⁻¹ * g₁) * (g₁⁻¹ * y * g₁) * (g₂⁻¹ * g₁)⁻¹ := by group
        rw [heq]; exact Subgroup.mem_normalizer_iff.mp hnorm (g₁⁻¹ * y * g₁)
    let f : G ⧸ H → conjSet := fun q ↦ ⟨MulAut.conj q.out • H, ⟨q.out, rfl⟩⟩
    have hfbij : Function.Bijective f :=
      ⟨fun q₁ q₂ h ↦ by simpa [Quotient.out_eq] using (hact _ _).mp (congrArg Subtype.val h),
        fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext (((hact _ g).mpr (Quotient.out_eq _)).trans hg)⟩⟩
    have hidxH : H.index = Nat.card (_root_.commutator G) := by
      rw [← Subgroup.index_map_eq H (QuotientGroup.mk'_surjective (Subgroup.center G))
        (by rw [QuotientGroup.ker_mk']; exact hZH)]
      change Hbar.index = Nat.card (_root_.commutator G)
      rw [hcomp.index_eq_card, hKbar_card]
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hfbij),
      ← Subgroup.index_eq_card, hidxH]
  have htop_ne_K : (⊤ : Subgroup G) ≠ K := fun h ↦ by
    have hKtop : Kbar = ⊤ := by
      change K.map π = ⊤
      rw [← h, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
    have hbot : Hbar = ⊥ := eq_bot_iff.mpr fun q hq ↦ by
      have hmem : q ∈ Kbar ⊓ Hbar := ⟨hKtop ▸ Subgroup.mem_top q, hq⟩
      rwa [disjoint_iff.mp hcomp.disjoint] at hmem
    exact hFrob.ne_bot hbot
  have htop_not_conj : (⊤ : Subgroup G) ∉ conjSet := fun ⟨g, hg⟩ ↦ hFrob.ne_top <| by
    have hHtop : H = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : g * x * g⁻¹ ∈ MulAut.conj g • H := hg.symm ▸ Subgroup.mem_top _
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        MulAut.conj_inv_apply] at hx
      simpa [mul_assoc] using hx
    change H.map π = ⊤
    rw [hHtop, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]
  have hK_not_conj : K ∉ conjSet := fun ⟨g, hg⟩ ↦ by
    obtain ⟨⟨h₀, hh₀H⟩, hh₀1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hFrob.ne_bot
    obtain ⟨h, hhH, hh_eq⟩ := Subgroup.mem_map.mp hh₀H
    have hmem : g * h * g⁻¹ ∈ K := by
      rw [← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
        MulAut.conj_inv_apply]
      simpa [mul_assoc] using hhH
    have hhK : h ∈ K := by simpa [mul_assoc] using ‹K.Normal›.conj_mem _ hmem g⁻¹
    have hinf : h₀ ∈ Kbar ⊓ Hbar := ⟨hh_eq ▸ Subgroup.mem_map_of_mem π hhK, hh₀H⟩
    rw [disjoint_iff.mp hcomp.disjoint, Subgroup.mem_bot] at hinf
    exact hh₀1 (Subtype.ext hinf)
  refine ⟨Set.toFinite _, ?_⟩
  rw [hcent_eq, Set.ncard_insert_of_notMem (by simp [htop_ne_K, htop_not_conj]),
    Set.ncard_insert_of_notMem hK_not_conj, hconj_card]

end FrobeniusAndIsaacs

/-! ### 2. Semidirect Cyclic-by-Prime, Dihedral, and Generalized Quaternion Counts -/

section SemidirectAndDihedral

/-- If $G / Z(G)$ is non-abelian and isomorphic to a semidirect product $N \rtimes_\theta K$
with $N$ cyclic of order $n \ge 1$ and $|K| = p$ prime, then $G$ is an $(n + 2)$-centralizer
CA-group. -/
theorem Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect_cyclic_prime
    {G N K : Type*} [Group G] [Group N] [Group K] (θ : K →* MulAut N)
    {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) [IsCyclic N] (hN : Nat.card N = n) (hK : Nat.card K = p)
    (hnon : ¬ IsMulCommutative (G ⧸ Subgroup.center G))
    (eQ : G ⧸ Subgroup.center G ≃* N ⋊[θ] K) :
    Group.IsCAGroup G ∧ Group.HasCentralizerCount G (n + 2) := by
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have : Finite K := Nat.finite_of_card_ne_zero (hK ▸ hp.ne_zero)
  have : Finite (N ⋊[θ] K) := Finite.of_equiv (N × K)
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ (x.left, x.right),
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hfinQ : Finite (G ⧸ Subgroup.center G) := Finite.of_equiv _ eQ.toEquiv.symm
  let π := QuotientGroup.mk' (Subgroup.center G)
  let N_sub : Subgroup (N ⋊[θ] K) := (SemidirectProduct.rightHom : N ⋊[θ] K →* K).ker
  let M : Subgroup G := (N_sub.map eQ.symm.toMonoidHom).comap π
  have hM_norm : M.Normal :=
    Subgroup.Normal.comap (Subgroup.Normal.map inferInstance _ eQ.symm.surjective) π
  have hmem_N_sub : ∀ {m : G}, m ∈ M → (eQ (π m)).right = 1 := fun {m} hm ↦ by
    rw [Subgroup.mem_comap, Subgroup.mem_map_equiv] at hm; exact hm
  have hZ_le_M : Subgroup.center G ≤ M := fun z hz ↦ by
    rw [Subgroup.mem_comap, Subgroup.mem_map_equiv]
    change eQ (π z) ∈ N_sub
    rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).mpr hz, map_one]
    exact one_mem _
  have heMN : M ⧸ (Subgroup.center G).subgroupOf M ≃* N := by
    let φ : M →* N :=
      { toFun := fun m ↦ (eQ (π m)).left
        map_one' := by simp
        map_mul' := fun m₁ m₂ ↦ by
          rw [Subgroup.coe_mul, map_mul, map_mul, SemidirectProduct.mul_left,
            hmem_N_sub m₁.property, map_one, MulAut.one_apply] }
    have hφ_surj : Function.Surjective φ := fun u ↦ by
      obtain ⟨m, hm⟩ := QuotientGroup.mk'_surjective (Subgroup.center G)
        (eQ.symm (SemidirectProduct.inl u))
      have hmM : m ∈ M := by
        rw [Subgroup.mem_comap, Subgroup.mem_map_equiv]
        change (eQ (π m)).right = 1
        rw [hm, eQ.apply_symm_apply, SemidirectProduct.right_inl]
      refine ⟨⟨m, hmM⟩, ?_⟩
      change (eQ (π m)).left = u
      rw [hm, eQ.apply_symm_apply, SemidirectProduct.left_inl]
    have hφ_ker : φ.ker = (Subgroup.center G).subgroupOf M := by
      ext ⟨m, hm⟩
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      refine ⟨fun h1 ↦ ?_, fun hz ↦ ?_⟩
      · have he1 : eQ (π m) = 1 := SemidirectProduct.ext h1 (hmem_N_sub hm)
        exact (QuotientGroup.eq_one_iff m).mp (eQ.injective (he1.trans (map_one eQ).symm))
      · change (eQ (π m)).left = 1
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff m).mpr hz, map_one,
          SemidirectProduct.one_left]
    exact (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
  have hM_comm : IsMulCommutative M :=
    isMulCommutative_of_isCyclic_quotient_subgroupOf_center M
      (isCyclic_of_surjective _ heMN.symm.surjective)
  have hM_idx : M.index = p := by
    have h1 : M.index = (N_sub.map eQ.symm.toMonoidHom).index :=
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
    have h2 : (N_sub.map eQ.symm.toMonoidHom).index = N_sub.index :=
      Subgroup.index_map_equiv N_sub eQ.symm
    have h3 : N_sub.index = p := by
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr SemidirectProduct.rightHom_surjective,
        Subgroup.card_top, hK]
    exact h1.trans (h2.trans h3)
  have hZM_lt : Subgroup.center G < M := lt_of_le_of_ne hZ_le_M fun heq ↦ by
    have hidxZ : (Subgroup.center G).index = p := heq.symm ▸ hM_idx
    have hcycQ : IsCyclic (G ⧸ Subgroup.center G) :=
      isCyclic_of_prime_card (hp := ⟨hp⟩) ((Subgroup.index_eq_card _).symm.trans hidxZ)
    exact hnon inferInstance
  have hdisj : ∀ x : G, x ∉ M → Subgroup.centralizer ({x} : Set G) ⊓ M = Subgroup.center G := by
    intro x hxM
    refine le_antisymm (fun m ⟨hmC, hmM⟩ ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_)
      (le_inf (Subgroup.center_le_centralizer _) hZ_le_M)
    have hsup : M ⊔ Subgroup.zpowers x = ⊤ :=
      ((Subgroup.isCoatom_of_index_prime (hM_idx ▸ hp)).2 _
        (lt_of_le_of_ne le_sup_left
          fun heq ↦ hxM (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x))))
    obtain ⟨a, ha, z, hz, rfl⟩ := mem_sup_normal_left (hsup.symm ▸ Subgroup.mem_top g)
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    have h1 : a * m = m * a := subgroup_mul_comm hM_comm ha hmM
    have h2 : x ^ k * m = m * x ^ k :=
      (Commute.zpow_left
        (show Commute x m from (Subgroup.mem_centralizer_singleton_iff.mp hmC).symm) k).eq
    rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
  have hmain := Group.isCAGroup_and_hasCentralizerCount_of_abelian_normal_prime_index
    M hM_comm hp hM_idx hZM_lt hfinQ hdisj
  have hcard_MN : Nat.card (M ⧸ (Subgroup.center G).subgroupOf M) = n :=
    (Nat.card_congr heMN.toEquiv).trans hN
  rwa [hcard_MN] at hmain

/-- Specialization of
`Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect_cyclic_prime` to
`Multiplicative (ZMod n) ⋊[θ] Multiplicative (ZMod p)`. -/
theorem Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect
    {G : Type*} [Group G] {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (θ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod n)))
    (hnon : ¬ IsMulCommutative (G ⧸ Subgroup.center G))
    (eQ : G ⧸ Subgroup.center G ≃* Multiplicative (ZMod n) ⋊[θ] Multiplicative (ZMod p)) :
    Group.IsCAGroup G ∧ Group.HasCentralizerCount G (n + 2) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  exact Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect_cyclic_prime
    θ hn hp (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hnon eQ

private lemma natCard_map_centralizer_eq_prime_of_natCard_eq_sq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 2)
    {x : G} (hxZ : x ∉ Subgroup.center G) :
    Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map (QuotientGroup.mk' (Subgroup.center G))) =
      p := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  let C := Subgroup.centralizer ({x} : Set G)
  let Cbar := C.map π
  have : Finite (G ⧸ Subgroup.center G) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  have hCbar_ne_bot : Cbar ≠ ⊥ := fun hbot ↦ hxZ <| by
    have hmem : π x ∈ (⊥ : Subgroup (G ⧸ Subgroup.center G)) :=
      hbot ▸ Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
    exact (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp hmem)
  have hCbar_ne_top : Cbar ≠ ⊤ := fun htop ↦ hxZ <| by
    have hcomap := congrArg (Subgroup.comap π) htop
    rw [Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _),
      Subgroup.comap_top] at hcomap
    exact (Subgroup.centralizer_eq_top_iff_subset.mp hcomap) (Set.mem_singleton x)
  have h1lt : 1 < Nat.card Cbar := Finite.one_lt_card_iff_nontrivial.mpr
    ((Subgroup.nontrivial_iff_ne_bot Cbar).mpr hCbar_ne_bot)
  have hdvd : Nat.card Cbar ∣ p ^ 2 := by
    have h := Subgroup.card_dvd_of_le (le_top : Cbar ≤ ⊤)
    rwa [Subgroup.card_top, hcard] at h
  obtain ⟨k, _, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk0 : k ≠ 0 := fun h0 ↦ by rw [h0, pow_zero] at hk_eq; exact h1lt.ne' hk_eq
  have hk2 : k ≠ 2 := fun h2 ↦ by
    rw [h2, ← hcard] at hk_eq
    exact hCbar_ne_top (Subgroup.eq_top_of_card_eq Cbar hk_eq)
  have hk1 : k = 1 := by omega
  change Nat.card ↥Cbar = p
  rw [hk_eq, hk1, pow_one]

/-- If `G ⧸ Subgroup.center G` has prime-square order $p^2$, then $G$ (possibly infinite) is a
$(p + 2)$-centralizer CA-group. -/
theorem Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq
    {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card (G ⧸ Subgroup.center G) = p ^ 2) :
    Group.IsCAGroup G ∧ Group.HasCentralizerCount G (p + 2) := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  let Q := G ⧸ Subgroup.center G
  have hfinQ : Finite Q :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite Q
  have hcent_prop : ∀ x : G, x ∉ Subgroup.center G →
      IsMulCommutative (Subgroup.centralizer ({x} : Set G)) ∧
      Nat.card ↥((Subgroup.centralizer ({x} : Set G)).map π) = p ∧
      ∀ y ∈ Subgroup.centralizer ({x} : Set G), y ∉ Subgroup.center G →
        Subgroup.centralizer ({y} : Set G) = Subgroup.centralizer ({x} : Set G) := by
    intro x hxZ
    let C := Subgroup.centralizer ({x} : Set G)
    have hCbar_card : Nat.card (C.map π) = p :=
      natCard_map_centralizer_eq_prime_of_natCard_eq_sq hp hcard hxZ
    have hC_quot_card : Nat.card (C ⧸ (Subgroup.center G).subgroupOf C) = p :=
      (natCard_map_quotientCenter C).symm.trans hCbar_card
    have hC_comm : IsMulCommutative C :=
      isMulCommutative_of_isCyclic_quotient_subgroupOf_center C
        (isCyclic_of_prime_card (hp := ⟨hp⟩) hC_quot_card)
    refine ⟨hC_comm, hCbar_card, fun y hyC hyZ ↦ ?_⟩
    let Cy := Subgroup.centralizer ({y} : Set G)
    have hCybar_card : Nat.card ↥(Cy.map π) = p :=
      natCard_map_centralizer_eq_prime_of_natCard_eq_sq hp hcard hyZ
    have hleCy : C ≤ Cy := fun z hzC ↦
      Subgroup.mem_centralizer_singleton_iff.mpr (subgroup_mul_comm hC_comm hzC hyC)
    have hbar_eq : C.map π = Cy.map π :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.map_mono hleCy) (hCybar_card.trans hCbar_card.symm).le
    have hcomap := congrArg (Subgroup.comap π) hbar_eq
    rw [Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _),
      Subgroup.comap_map_eq_self
        (by rw [QuotientGroup.ker_mk']; exact Subgroup.center_le_centralizer _)] at hcomap
    exact hcomap.symm
  refine ⟨fun x hxZ ↦ (hcent_prop x hxZ).1, ?_⟩
  have hcent_fin : (Group.centSet G).Finite := finite_centSet_of_finite_quotient_center
  let propCent : Set (Subgroup G) := Group.centSet G \ {⊤}
  have hprop_fin : propCent.Finite := hcent_fin.sdiff
  let _ : Fintype propCent := hprop_fin.fintype
  have hprop_witness : ∀ C : propCent,
      ∃ x : G, x ∉ Subgroup.center G ∧ Subgroup.centralizer {x} = C.val := by
    rintro ⟨C, ⟨x, hx⟩, hne⟩
    refine ⟨x, fun hz ↦ hne ?_, hx⟩
    exact hx ▸ Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hz)
  let fib (C : propCent) : Finset Q := Finset.univ.filter fun q : Q ↦ q ∈ C.val.map π ∧ q ≠ 1
  have hfib_card : ∀ C : propCent, (fib C).card = p - 1 := fun C ↦ by
    obtain ⟨x, hxZ, hxC⟩ := hprop_witness C
    exact card_filter_mem_subgroup_ne_one _ (hxC ▸ (hcent_prop x hxZ).2.1)
  have hfib_disj : Set.PairwiseDisjoint (Finset.univ : Finset propCent) fib := fun C₁ _ C₂ _ hne ↦
    Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ by
      obtain ⟨hqC₁, hq1⟩ := (Finset.mem_filter.mp hq₁).2
      obtain ⟨hqC₂, _⟩ := (Finset.mem_filter.mp hq₂).2
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
      obtain ⟨x₁, hx₁Z, hx₁C⟩ := hprop_witness C₁
      obtain ⟨x₂, hx₂Z, hx₂C⟩ := hprop_witness C₂
      have hgC₁ : g ∈ Subgroup.centralizer ({x₁} : Set G) :=
        hx₁C.symm ▸ lift_mem_of_center_le (hx₁C ▸ Subgroup.center_le_centralizer _) hqC₁
      have hgC₂ : g ∈ Subgroup.centralizer ({x₂} : Set G) :=
        hx₂C.symm ▸ lift_mem_of_center_le (hx₂C ▸ Subgroup.center_le_centralizer _) hqC₂
      have heq₁ := (hcent_prop x₁ hx₁Z).2.2 g hgC₁ hgZ
      have heq₂ := (hcent_prop x₂ hx₂Z).2.2 g hgC₂ hgZ
      exact hne (Subtype.ext (hx₁C.symm.trans (heq₁.symm.trans (heq₂.trans hx₂C))))
  have hbiU : (Finset.univ : Finset propCent).biUnion fib =
      Finset.univ.filter fun q : Q ↦ q ≠ 1 := by
    ext q; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, fib]
    refine ⟨fun ⟨_, _, hq1⟩ ↦ hq1, fun hq1 ↦ ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgZ : g ∉ Subgroup.center G := fun hz ↦ hq1 ((QuotientGroup.eq_one_iff g).mpr hz)
    have hne_top : Subgroup.centralizer ({g} : Set G) ≠ ⊤ := fun htop ↦
      hgZ ((Subgroup.centralizer_eq_top_iff_subset.mp htop) (Set.mem_singleton g))
    exact ⟨⟨Subgroup.centralizer {g}, ⟨g, rfl⟩, hne_top⟩,
      Subgroup.mem_map_of_mem π (Subgroup.mem_centralizer_singleton_iff.mpr rfl), hq1⟩
  have hne1_card : (Finset.univ.filter fun q : Q ↦ q ≠ 1).card = p ^ 2 - 1 := by
    have hfull := card_filter_mem_subgroup_ne_one (⊤ : Subgroup Q)
      (by simpa [Subgroup.card_top] using hcard)
    simpa [Subgroup.mem_top, true_and] using hfull
  have hsum := congrArg Finset.card hbiU
  rw [Finset.card_biUnion (fun C₁ h₁ C₂ h₂ hne ↦ hfib_disj h₁ h₂ hne), hne1_card] at hsum
  have hsum2 : ∑ C : propCent, (fib C).card = Fintype.card propCent * (p - 1) := by
    simp only [hfib_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum2] at hsum
  have hmul_id : (p + 1) * (p - 1) = p ^ 2 - 1 := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    calc (p + 1) * (p - 1) = (p + 1) * p - (p + 1) * 1 := Nat.mul_sub_left_distrib _ _ _
      _ = p ^ 2 - 1 := by rw [Nat.add_mul, one_mul, mul_one, sq]; omega
  have hprop_card : Fintype.card propCent = p + 1 :=
    Nat.mul_right_cancel (Nat.sub_pos_of_lt hp.one_lt) (hsum.trans hmul_id.symm)
  have hsplit : Group.centSet G = insert (⊤ : Subgroup G) propCent := by
    ext C; simp only [propCent, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ or_iff_not_imp_left.mpr fun hne ↦ ⟨h, hne⟩,
      fun h ↦ h.elim (· ▸ Group.top_mem_centSet) And.left⟩
  refine ⟨hcent_fin, ?_⟩
  rw [hsplit, Set.ncard_insert_of_notMem (by simp [propCent]), ← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card, hprop_card]

/-- If `G ⧸ Subgroup.center G ≃* DihedralGroup n` for $n \ge 2$, then $G$ is an
$(n + 2)$-centralizer CA-group. -/
theorem Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral
    {G : Type*} [Group G] {n : ℕ} (hn : 2 ≤ n)
    (eQ : G ⧸ Subgroup.center G ≃* DihedralGroup n) :
    Group.IsCAGroup G ∧ Group.HasCentralizerCount G (n + 2) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hn2 : n = 2
  · subst hn2
    have hcard : Nat.card (G ⧸ Subgroup.center G) = 2 ^ 2 := by
      rw [Nat.card_congr eQ.toEquiv, DihedralGroup.nat_card]; norm_num
    exact Group.isCAGroup_and_hasCentralizerCount_of_natCard_quotient_center_eq_prime_sq
      Nat.prime_two hcard
  · have hD_non : ¬ IsMulCommutative (DihedralGroup n) := fun _ ↦ by
      have h1 : (DihedralGroup.r 1 : DihedralGroup n) * DihedralGroup.sr 0 =
          DihedralGroup.sr 0 * DihedralGroup.r 1 := mul_comm' _ _
      rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r] at h1
      have hneg : (-1 : ZMod n) = 1 := by simpa using DihedralGroup.sr.inj h1
      have h2 : (2 : ZMod n) = 0 := by
        rw [← one_add_one_eq_two]
        nth_rw 2 [← hneg]
        exact add_neg_cancel 1
      have hdvd := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2)
      omega
    have hQ_non : ¬ IsMulCommutative (G ⧸ Subgroup.center G) := fun _ ↦
      hD_non ⟨⟨fun a b ↦ eQ.symm.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩
    exact Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_semidirect
      (by omega) Nat.prime_two (DihedralGroup.semidirectAction n) hQ_non
      (eQ.trans (DihedralGroup.semidirectMulEquiv n))

/-- For every $n \ge 4$, `QuaternionGroup (n - 2)` is an $n$-centralizer CA-group. -/
theorem QuaternionGroup.isCAGroup_and_hasCentralizerCount {n : ℕ} (hn : 4 ≤ n) :
    Group.IsCAGroup (QuaternionGroup (n - 2)) ∧
      Group.HasCentralizerCount (QuaternionGroup (n - 2)) n := by
  have hm := Group.isCAGroup_and_hasCentralizerCount_of_quotient_center_dihedral
    (by omega : 2 ≤ n - 2) (QuaternionGroup.quotientCenterMulEquiv (by omega : 2 ≤ n - 2))
  simpa [Nat.sub_add_cancel (by omega : 2 ≤ n)] using hm

end SemidirectAndDihedral
