module

public import PaperLib.GroupTheory.Finite.Hall.PiGroup
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Complement.Local
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.GroupTheory.Solvable.Basic
import TauCeti.GroupTheory.Solvable.Composition.Length
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.GroupTheory.Solvable.DerivedLength
import TauCeti.GroupTheory.Solvable.Radical

/-!
# Solvable-Quotient Coprime Complements and Quotient Normalizer Transport

This module establishes quotient preservation of maximal subgroups (`IsCoatom`), coprime normalizer
and centralizer transport across quotients by normal $p'$-subgroups, and **solvable-quotient
conjugacy of coprime complements** (complementing Mathlib's Schur–Zassenhaus existence theorem
`Subgroup.exists_right_complement'_of_coprime`) under standard Lean axioms, together with a
concrete `[Nontrivial]` non-abelian witness on $\mathrm{Sym}(3)$.

## Main declarations

- `Subgroup.isCoatom_map_quotient`, `Subgroup.isCoatom_map_quotient_iff`: for $K \trianglelefteq G$
  with $K \le M$, $M / K$ is maximal in $G / K$ if and only if $M$ is maximal in $G$.
- `Subgroup.normalizer_map_quotient_of_isPiGroup_compl`,
  `Subgroup.centralizer_map_quotient_of_isPiGroup_compl`: for a normal $p'$-subgroup
  $K \trianglelefteq G$ and a $p$-subgroup $H \le G$ ($p$ prime, $G$ finite),
  $N_{G / K}(H K / K) = N_G(H) K / K$ and $C_{G / K}(H K / K) = C_G(H) K / K$.
- `Subgroup.IsComplement'.exists_mem_map_conj_eq_of_isSolvable_quotient`,
  `Subgroup.IsComplement'.exists_mem_conjAct_smul_eq_of_isSolvable_quotient`,
  `Subgroup.exists_right_complement'_and_forall_exists_mem_conjAct_smul_eq_of_isSolvable_quotient`:
  existence and $N$-conjugacy of complements to a normal Hall subgroup $N \trianglelefteq G$ with
  solvable quotient $G / N$.
- `Subgroup.coprime_complement_conj_witness_perm_fin_three`: concrete `[Nontrivial]` non-abelian
  witness exhibiting distinct $A_3$-conjugate complements to $A_3$ in $\mathrm{Sym}(3)$.

## References

* Jiangtao Shi, Fanjie Xu, Na Li, *On an extension of Shlyk's theorem*, arXiv:2506.02885 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement Pointwise

namespace Subgroup

/-! ### 1. Quotient maximal subgroups and coprime normalizer/centralizer transport -/

section QuotientTransport

private lemma map_conj_mul {G : Type*} [Group G] (a b : G) (K : Subgroup G) :
    K.map (MulAut.conj (a * b) : G →* G) =
      (K.map (MulAut.conj b : G →* G)).map (MulAut.conj a : G →* G) := by
  rw [Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc]

private lemma map_conj_subgroupOf_imp {G : Type*} [Group G] {H A B : Subgroup G}
    (hAH : A ≤ H) (hBH : B ≤ H) {h : H}
    (heq : (A.subgroupOf H).map (MulAut.conj h) = B.subgroupOf H) :
    A.map (MulAut.conj (h : G)) = B := by
  calc A.map (MulAut.conj (h : G))
      = ((A.subgroupOf H).map H.subtype).map (MulAut.conj (h : G)) := by
        rw [Subgroup.map_subgroupOf_eq_of_le hAH]
    _ = ((A.subgroupOf H).map (MulAut.conj h)).map H.subtype := by
        rw [Subgroup.map_map, Subgroup.map_map]; rfl
    _ = B := by rw [heq, Subgroup.map_subgroupOf_eq_of_le hBH]

/-- If $K \trianglelefteq G$ satisfies $K \le M$ and $M$ is maximal (`IsCoatom M`), then the
quotient image $M / K$ is maximal in $G / K$. -/
theorem isCoatom_map_quotient {G : Type*} [Group G] {K M : Subgroup G} [K.Normal]
    (hKM : K ≤ M) (hM : IsCoatom M) : IsCoatom (M.map (QuotientGroup.mk' K)) := by
  let π := QuotientGroup.mk' K
  refine ⟨fun htop ↦ hM.1 ?_, fun Q hlt ↦ ?_⟩
  · have hc := congrArg (Subgroup.comap π) htop
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hKM, Subgroup.comap_top] at hc
  · have hcomap_M : M ≤ Q.comap π := fun m hm ↦ by
      change π m ∈ Q; exact hlt.le (Subgroup.mem_map_of_mem π hm)
    have hlt' : M < Q.comap π := lt_of_le_of_ne hcomap_M fun heq ↦ hlt.ne <| by
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) Q, ← heq]
    rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) Q, hM.2 _ hlt',
      Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]

/-- Lattice correspondence for maximal subgroups above a normal subgroup $K \trianglelefteq G$: for
$K \le M$, $M / K$ is maximal in $G / K$ if and only if $M$ is maximal in $G$. -/
theorem isCoatom_map_quotient_iff {G : Type*} [Group G] {K M : Subgroup G} [K.Normal]
    (hKM : K ≤ M) : IsCoatom (M.map (QuotientGroup.mk' K)) ↔ IsCoatom M := by
  refine ⟨fun hMbar ↦ ⟨fun htop ↦ hMbar.1 ?_, fun Q hMQ ↦ ?_⟩, isCoatom_map_quotient hKM⟩
  · rw [htop, Subgroup.map_top, MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective K)]
  · let π := QuotientGroup.mk' K
    have hKQ : K ≤ Q := hKM.trans hMQ.le
    have hlt_map : M.map π < Q.map π := lt_of_le_of_ne (Subgroup.map_mono hMQ.le) fun heq ↦
      hMQ.ne <| by
        have hc := congrArg (Subgroup.comap π) heq
        rwa [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_of_le_left hKM, sup_of_le_left hKQ] at hc
    have htop := congrArg (Subgroup.comap π) (hMbar.2 (Q.map π) hlt_map)
    rwa [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hKQ,
      Subgroup.comap_top] at htop

/-- **Coprime Quotient Normalizer Transport**: if $K \trianglelefteq G$ is a normal $p'$-subgroup
and $H \le G$ is a $p$-subgroup of a finite group $G$ ($p$ prime), then
$N_{G / K}(H K / K) = N_G(H) K / K$. -/
theorem normalizer_map_quotient_of_isPiGroup_compl {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {K H : Subgroup G} [K.Normal]
    (hK : IsPiGroup ({p}ᶜ : Set ℕ) K) (hH : IsPGroup p H) :
    Subgroup.normalizer (H.map (QuotientGroup.mk' K) : Set (G ⧸ K)) =
      (Subgroup.normalizer (H : Set G)).map (QuotientGroup.mk' K) := by
  let π := QuotientGroup.mk' K
  apply le_antisymm
  · intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    have hq_map : (H.map π).map (MulAut.conj (π g) : G ⧸ K →* G ⧸ K) = H.map π :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hq
    have hcomp : (MulAut.conj (π g) : G ⧸ K →* G ⧸ K).comp π =
        π.comp (MulAut.conj g : G →* G) := by ext x; rfl
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map] at hq_map
    let H' : Subgroup G := H.map (MulAut.conj g : G →* G)
    have hcomap := congrArg (Subgroup.comap π) hq_map
    rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at hcomap
    let M : Subgroup G := K ⊔ H
    have hHM : H ≤ M := le_sup_right
    have hH'M : H' ≤ M := le_sup_left.trans (hcomap.symm ▸ (sup_comm H K).le)
    have hdisj : Disjoint K H := IsPiGroup.disjoint_of_disjoint disjoint_compl_left
      hK (isPiGroup_singleton_iff_isPGroup.mpr hH)
    have hloc : K.IsLocalComplement H M := ⟨disjoint_iff.mp hdisj, rfl⟩
    have hcard_H' : Nat.card ↥H' = Nat.card ↥H :=
      Subgroup.card_map_of_injective (MulAut.conj g).injective
    have hndvd_K : ¬ p ∣ Nat.card K := fun hdvd ↦ by
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := K) p hdvd
      exact ((hK x).2 p hp.out (hx ▸ dvd_rfl)) rfl
    have hidx_HM : (H.subgroupOf M).index = Nat.card K := by
      have hm := (H.subgroupOf M).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHM).toEquiv, ← hloc.card_mul_card,
        mul_comm (Nat.card ↥K)] at hm
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm
    have hidx_H'M : (H'.subgroupOf M).index = Nat.card K := by
      have hm := (H'.subgroupOf M).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH'M).toEquiv, hcard_H',
        ← hloc.card_mul_card, mul_comm (Nat.card ↥K)] at hm
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm
    let SH : Sylow p M :=
      (hH.of_equiv (Subgroup.subgroupOfEquivOfLe hHM).symm).toSylow (hidx_HM ▸ hndvd_K)
    let SH' : Sylow p M :=
      ((hH.map (MulAut.conj g : G →* G)).of_equiv
        (Subgroup.subgroupOfEquivOfLe hH'M).symm).toSylow (hidx_H'M ▸ hndvd_K)
    obtain ⟨m, hm⟩ := MulAction.exists_smul_eq M SH' SH
    have hm_G : H'.map (MulAut.conj (m : G) : G →* G) = H :=
      map_conj_subgroupOf_imp hH'M hHM (congrArg Sylow.toSubgroup hm)
    have hmg_norm : (m : G) * g ∈ Subgroup.normalizer (H : Set G) := by
      rw [Subgroup.mem_normalizer_iff_map_conj_eq, map_conj_mul]; exact hm_G
    obtain ⟨k, hkK, h, hhH, hkh⟩ := Subgroup.mem_sup_of_normal_left.mp (M.inv_mem m.property)
    have hg_eq : g = k * (h * ((m : G) * g)) := by
      calc g = (m : G)⁻¹ * ((m : G) * g) := by group
        _ = (k * h) * ((m : G) * g) := by rw [hkh]
        _ = k * (h * ((m : G) * g)) := by group
    have hnorm_mem : h * ((m : G) * g) ∈ Subgroup.normalizer (H : Set G) :=
      (Subgroup.normalizer (H : Set G)).mul_mem (Subgroup.le_normalizer hhH) hmg_norm
    refine ⟨h * ((m : G) * g), hnorm_mem, ?_⟩
    change π (h * ((m : G) * g)) = π g
    have hπk : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hkK
    calc π (h * ((m : G) * g)) = 1 * π (h * ((m : G) * g)) := (one_mul _).symm
      _ = π k * π (h * ((m : G) * g)) := by rw [hπk]
      _ = π (k * (h * ((m : G) * g))) := (map_mul π _ _).symm
      _ = π g := by rw [← hg_eq]
  · rintro _ ⟨g, hg, rfl⟩
    change π g ∈ Subgroup.normalizer (H.map π : Subgroup (G ⧸ K))
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    have hcomp : (MulAut.conj (π g) : G ⧸ K →* G ⧸ K).comp π =
        π.comp (MulAut.conj g : G →* G) := by ext x; rfl
    rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]

/-- **Coprime Quotient Centralizer Transport**: if $K \trianglelefteq G$ is a normal $p'$-subgroup
and $Z \le G$ is a $p$-subgroup of a finite group $G$ ($p$ prime), then
$C_{G / K}(Z K / K) = C_G(Z) K / K$. -/
theorem centralizer_map_quotient_of_isPiGroup_compl {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {K Z : Subgroup G} [K.Normal]
    (hK : IsPiGroup ({p}ᶜ : Set ℕ) K) (hZ : IsPGroup p Z) :
    Subgroup.centralizer (Z.map (QuotientGroup.mk' K) : Set (G ⧸ K)) =
      (Subgroup.centralizer (Z : Set G)).map (QuotientGroup.mk' K) := by
  let π := QuotientGroup.mk' K
  apply le_antisymm
  · intro q hq
    have hqN : q ∈ Subgroup.normalizer ((Z.map π : Subgroup (G ⧸ K)) : Set (G ⧸ K)) :=
      Subgroup.centralizer_le_normalizer _ hq
    rw [normalizer_map_quotient_of_isPiGroup_compl hK hZ] at hqN
    obtain ⟨x, hxN, rfl⟩ := Subgroup.mem_map.mp hqN
    have hdisj : Disjoint Z K := IsPiGroup.disjoint_of_disjoint disjoint_compl_right
      (isPiGroup_singleton_iff_isPGroup.mpr hZ) hK
    refine ⟨x, Subgroup.mem_centralizer_iff.mpr fun z hz ↦ ?_, rfl⟩
    have hcZ : ⁅z, x⁆ ∈ Z := by
      have hz' : x * z⁻¹ * x⁻¹ ∈ Z :=
        (Subgroup.mem_normalizer_iff.mp hxN z⁻¹).mp (Z.inv_mem hz)
      have heq : ⁅z, x⁆ = z * (x * z⁻¹ * x⁻¹) := by
        rw [commutatorElement_def]; group
      rw [heq]; exact Z.mul_mem hz hz'
    have hcK : ⁅z, x⁆ ∈ K := by
      rw [← QuotientGroup.eq_one_iff]
      have hmapc : π ⁅z, x⁆ = ⁅π z, π x⁆ := map_commutatorElement π z x
      change π ⁅z, x⁆ = 1; rw [hmapc]
      exact (commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_centralizer_iff.mp hq (π z) (Subgroup.mem_map_of_mem π hz))).symm ▸ rfl
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.disjoint_def.mp hdisj hcZ hcK)
  · rintro _ ⟨x, hx, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun _ ⟨z, hz, hzq⟩ ↦ ?_
    rw [← hzq, ← map_mul, Subgroup.mem_centralizer_iff.mp hx z hz, map_mul]

end QuotientTransport

/-! ### 2. Solvable-quotient coprime complement conjugacy -/

section SolvableQuotientConjugacy

universe u

private lemma natCard_lt_of_ne_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H ≠ ⊤) : Nat.card H < Nat.card G :=
  (Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr hH)).trans_eq Subgroup.card_top

private lemma natCard_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    (M : Subgroup G) (hM : M ≠ ⊥) : Nat.card (G ⧸ M) < Nat.card G := by
  rw [← M.index_eq_card, ← M.index_mul_card]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
    (M.one_lt_card_iff_ne_bot.mpr hM)

private lemma isSolvable_quotient_subgroupOf {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)] (H : Subgroup G) :
    Group.IsSolvable (H ⧸ N.subgroupOf H) := by
  let f : H →* G ⧸ N := (QuotientGroup.mk' N).comp H.subtype
  have hker : f.ker = N.subgroupOf H := by ext x; exact QuotientGroup.eq_one_iff (x : G)
  exact ((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivRange f)).isSolvable_congr.mpr inferInstance

private lemma isComplement'_map_conj {G : Type*} [Group G] {N K : Subgroup G} [N.Normal]
    (h : N.IsComplement' K) (g : G) : N.IsComplement' (K.map (MulAut.conj g : G →* G)) := by
  rw [← Subgroup.isLocalComplement_top_iff] at h ⊢
  have hm := h.map (f := (MulAut.conj g : G →* G)) (MulAut.conj g).injective
  have hN : N.map (MulAut.conj g : G →* G) = N :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (Subgroup.le_normalizer_of_normal (Subgroup.mem_top g))
  have htop : (⊤ : Subgroup G).map (MulAut.conj g : G →* G) = ⊤ := by
    rw [Subgroup.map_top, MonoidHom.range_eq_top]; exact (MulAut.conj g).surjective
  rwa [hN, htop] at hm

private lemma le_normalizer_inf_of_normal_right {G : Type*} [Group G] (K L : Subgroup G)
    [L.Normal] : K ≤ Subgroup.normalizer ((K ⊓ L : Subgroup G) : Set G) := fun k hk ↦ by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,
    Subgroup.map_inf _ _ _ (MulAut.conj k).injective,
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hk),
    Subgroup.mem_normalizer_iff_map_conj_eq.mp
      (Subgroup.le_normalizer_of_normal (Subgroup.mem_top k))]

private lemma isComplement'_subgroupOf_of_le {G : Type*} [Group G] {N K H : Subgroup G}
    [N.Normal] (h : N.IsComplement' K) (hKH : K ≤ H) :
    (N.subgroupOf H).IsComplement' (K.subgroupOf H) := by
  have hloc : (N ⊓ H).IsLocalComplement K H := by
    refine ⟨disjoint_iff.mp (h.disjoint.mono_left inf_le_left),
      le_antisymm (sup_le inf_le_right hKH) fun x hx ↦ ?_⟩
    obtain ⟨⟨n, k⟩, hnk, -⟩ := h.existsUnique x
    have hnH : (n : G) ∈ H := by
      have heq : (n : G) = x * (k : G)⁻¹ := eq_mul_inv_of_mul_eq hnk
      exact heq ▸ H.mul_mem hx (H.inv_mem (hKH k.property))
    exact hnk ▸ Subgroup.mul_mem_sup ⟨n.property, hnH⟩ k.property
  have hsub_eq : (N ⊓ H).subgroupOf H = N.subgroupOf H := by
    ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, x.property⟩⟩
  have : ((N ⊓ H).subgroupOf H).Normal := hsub_eq ▸ Subgroup.normal_subgroupOf
  exact hsub_eq ▸ hloc.isComplement'_subgroupOf

private lemma isComplement'_map_quotient_of_le {G : Type*} [Group G] {N K M : Subgroup G}
    [N.Normal] [M.Normal] (h : N.IsComplement' K) (hMK : M ≤ K) :
    (N.map (QuotientGroup.mk' M)).IsComplement' (K.map (QuotientGroup.mk' M)) := by
  let π := QuotientGroup.mk' M
  have : (N.map π).Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective M)
  rw [← Subgroup.isLocalComplement_top_iff]
  refine ⟨eq_bot_iff.mpr fun q ⟨hqN, hqK⟩ ↦ ?_, ?_⟩
  · obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hqN
    obtain ⟨k, hk, hnk⟩ := Subgroup.mem_map.mp hqK
    have hm : k⁻¹ * n ∈ M := QuotientGroup.eq.mp hnk
    have hnK : n ∈ K := by
      have hk' : k * (k⁻¹ * n) ∈ K := K.mul_mem hk (hMK hm)
      simpa [mul_assoc] using hk'
    have hn1 : n = 1 := Subgroup.disjoint_def.mp h.disjoint hn hnK
    simp [hn1]
  · rw [← Subgroup.map_sup, h.sup_eq_top, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective M)]

private theorem exists_mem_map_conj_eq_aux :
    ∀ (m : ℕ) (G : Type u) [Group G] [Finite G], Nat.card G = m →
      ∀ {N K₁ K₂ : Subgroup G} [N.Normal] [Group.IsSolvable (G ⧸ N)],
        Nat.Coprime (Nat.card N) N.index → N.IsComplement' K₁ → N.IsComplement' K₂ →
        ∃ n ∈ N, K₁.map (MulAut.conj n) = K₂ := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G _ _ hcard N K₁ K₂ _ _ hcop h₁ h₂
    by_cases hN_top : N = ⊤
    · subst hN_top
      rw [Subgroup.isComplement'_top_left.mp h₁, Subgroup.isComplement'_top_left.mp h₂]
      exact ⟨1, Subgroup.one_mem _, Subgroup.map_bot _⟩
    obtain ⟨L, hL_norm, hNL, hr⟩ := Subgroup.exists_normal_le_index_prime N hN_top
    have : Fact L.index.Prime := ⟨hr⟩
    let M₁ : Subgroup G := K₁ ⊓ L
    let M₂ : Subgroup G := K₂ ⊓ L
    have hloc₁ : N.IsLocalComplement M₁ L := h₁.isLocalComplement_inf hNL
    have hloc₂ : N.IsLocalComplement M₂ L := h₂.isLocalComplement_inf hNL
    have hcard_K₁ : Nat.card ↥K₁ = N.index := h₁.card_right
    have hcard_K₂ : Nat.card ↥K₂ = N.index := h₂.card_right
    have hcard_NK₁ : Nat.card ↥N * Nat.card ↥K₁ = Nat.card G := h₁.card_mul_card
    have hcard_NK₂ : Nat.card ↥N * Nat.card ↥K₂ = Nat.card G := h₂.card_mul_card
    have hcard_M₁_r : Nat.card ↥M₁ * L.index = Nat.card ↥K₁ := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥N)) ?_
      rw [← mul_assoc, hloc₁.card_mul_card, L.card_mul_index, hcard_NK₁]
    by_cases hM₁_bot : M₁ = ⊥
    · have hM₁_card : Nat.card ↥M₁ = 1 := by rw [hM₁_bot, Subgroup.card_bot]
      have hN_idx_r : N.index = L.index := by
        rw [← hcard_K₁, ← hcard_M₁_r, hM₁_card, one_mul]
      have hK₁_p : IsPGroup L.index K₁ :=
        IsPGroup.of_card (n := 1) (by rw [pow_one, hcard_K₁, hN_idx_r])
      have hK₂_p : IsPGroup L.index K₂ :=
        IsPGroup.of_card (n := 1) (by rw [pow_one, hcard_K₂, hN_idx_r])
      have hndvd_N : ¬ L.index ∣ Nat.card N := fun hdvd ↦
        hr.not_dvd_one ((hN_idx_r ▸ hcop) ▸ Nat.dvd_gcd hdvd dvd_rfl)
      have hK₁_idx : K₁.index = Nat.card N := by
        have hm := K₁.card_mul_index
        rw [← hcard_NK₁, mul_comm (Nat.card ↥N)] at hm
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm
      have hK₂_idx : K₂.index = Nat.card N := by
        have hm := K₂.card_mul_index
        rw [← hcard_NK₂, mul_comm (Nat.card ↥N)] at hm
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hm
      let S₁ : Sylow L.index G := hK₁_p.toSylow (hK₁_idx ▸ hndvd_N)
      let S₂ : Sylow L.index G := hK₂_p.toSylow (hK₂_idx ▸ hndvd_N)
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S₁ S₂
      have hg_map : K₁.map (MulAut.conj g) = K₂ := congrArg Sylow.toSubgroup hg
      obtain ⟨⟨k₂, n⟩, hkn, -⟩ := h₂.symm.existsUnique g
      refine ⟨n, n.property, ?_⟩
      have hn_eq : (n : G) = (k₂ : G)⁻¹ * g := eq_inv_mul_of_mul_eq hkn
      have hk₂_inv : K₂.map (MulAut.conj (k₂ : G)⁻¹) = K₂ :=
        Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer (K₂.inv_mem k₂.property))
      rw [hn_eq, map_conj_mul, hg_map, hk₂_inv]
    · have hL_ne_top : L ≠ ⊤ := fun htop ↦ hr.ne_one (htop ▸ Subgroup.index_top)
      have hL_lt : Nat.card L < m := hcard ▸ natCard_lt_of_ne_top hL_ne_top
      let N₀ : Subgroup L := N.subgroupOf L
      have : Group.IsSolvable (L ⧸ N₀) := isSolvable_quotient_subgroupOf N L
      have hc₁_L : N₀.IsComplement' (M₁.subgroupOf L) := hloc₁.isComplement'_subgroupOf
      have hc₂_L : N₀.IsComplement' (M₂.subgroupOf L) := hloc₂.isComplement'_subgroupOf
      have hidx_N₀ : N₀.index = Nat.card ↥(M₁.subgroupOf L) := hc₁_L.card_right.symm
      have hcop_L : Nat.Coprime (Nat.card N₀) N₀.index := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNL).toEquiv, hidx_N₀,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : M₁ ≤ L)).toEquiv]
        exact hcop.coprime_dvd_right ⟨L.index, by rw [← hcard_K₁, ← hcard_M₁_r]⟩
      obtain ⟨n₁', hn₁', hM_conj⟩ := ih (Nat.card L) hL_lt L rfl hcop_L hc₁_L hc₂_L
      let n₁ : G := (n₁' : G)
      have hn₁N : n₁ ∈ N := hn₁'
      have hM₁_M₂ : M₁.map (MulAut.conj n₁) = M₂ :=
        map_conj_subgroupOf_imp inf_le_right inf_le_right hM_conj
      set K₁' : Subgroup G := K₁.map (MulAut.conj n₁)
      have h₁' : N.IsComplement' K₁' := isComplement'_map_conj h₁ n₁
      have hK₁'L : K₁' ⊓ L = M₂ := by
        have hL_conj : L.map (MulAut.conj n₁) = L :=
          Subgroup.mem_normalizer_iff_map_conj_eq.mp
            (Subgroup.le_normalizer_of_normal (Subgroup.mem_top n₁))
        calc K₁' ⊓ L = K₁.map (MulAut.conj n₁) ⊓ L.map (MulAut.conj n₁) := by rw [hL_conj]
          _ = M₁.map (MulAut.conj n₁) :=
            (Subgroup.map_inf K₁ L _ (MulAut.conj n₁).injective).symm
          _ = M₂ := hM₁_M₂
      have hM₂_ne : M₂ ≠ ⊥ := fun hbot ↦
        hM₁_bot ((Subgroup.map_eq_bot_iff_of_injective M₁ (MulAut.conj n₁).injective).mp
          (hM₁_M₂.trans hbot))
      let H : Subgroup G := Subgroup.normalizer (M₂ : Set G)
      have hK₁'_le_H : K₁' ≤ H := by
        have hle := le_normalizer_inf_of_normal_right K₁' L
        rwa [hK₁'L] at hle
      have hK₂_le_H : K₂ ≤ H := le_normalizer_inf_of_normal_right K₂ L
      by_cases hH_top : H = ⊤
      · have : M₂.Normal := Subgroup.normalizer_eq_top_iff.mp hH_top
        let π := QuotientGroup.mk' M₂
        let Gbar := G ⧸ M₂
        let Nbar : Subgroup Gbar := N.map π
        let K₁bar : Subgroup Gbar := K₁'.map π
        let K₂bar : Subgroup Gbar := K₂.map π
        have : Nbar.Normal :=
          Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective M₂)
        have hMK₁' : M₂ ≤ K₁' := hK₁'L ▸ inf_le_left
        have hMK₂ : M₂ ≤ K₂ := inf_le_left
        have hc₁_bar : Nbar.IsComplement' K₁bar := isComplement'_map_quotient_of_le h₁' hMK₁'
        have hc₂_bar : Nbar.IsComplement' K₂bar := isComplement'_map_quotient_of_le h₂ hMK₂
        have hsolv_bar : Group.IsSolvable (Gbar ⧸ Nbar) := by
          let φ : G →* Gbar ⧸ Nbar := (QuotientGroup.mk' Nbar).comp π
          have hker_N : N ≤ φ.ker := fun x hx ↦
            (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_map_of_mem π hx)
          refine Group.isSolvable_of_surjective (f := QuotientGroup.lift N φ hker_N) fun q ↦ ?_
          obtain ⟨gbar, rfl⟩ := QuotientGroup.mk'_surjective Nbar q
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M₂ gbar
          exact ⟨QuotientGroup.mk' N g, rfl⟩
        have hcop_bar : Nat.Coprime (Nat.card Nbar) Nbar.index := by
          have hdvd_N : Nat.card Nbar ∣ Nat.card N := by
            let fN : N →* Nbar := (π.comp N.subtype).codRestrict Nbar fun x ↦
              Subgroup.mem_map_of_mem π x.property
            have hfN_surj : Function.Surjective fN := by
              rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fN hfN_surj).toEquiv ▸
              fN.ker.card_quotient_dvd_card
          have hdvd_idx : Nbar.index ∣ N.index := by
            have hidx_bar : Nbar.index = Nat.card ↥K₂bar := hc₂_bar.card_right.symm
            rw [hidx_bar, ← hcard_K₂]
            let fK : K₂ →* K₂bar := (π.comp K₂.subtype).codRestrict K₂bar fun x ↦
              Subgroup.mem_map_of_mem π x.property
            have hfK_surj : Function.Surjective fK := by
              rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
            exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fK hfK_surj).toEquiv ▸
              fK.ker.card_quotient_dvd_card
          exact (hcop.coprime_dvd_left hdvd_N).coprime_dvd_right hdvd_idx
        have hGbar_lt : Nat.card Gbar < m := hcard ▸ natCard_quotient_lt_of_ne_bot M₂ hM₂_ne
        obtain ⟨nbar, hnbar, hbar_conj⟩ :=
          ih (Nat.card Gbar) hGbar_lt Gbar rfl hcop_bar hc₁_bar hc₂_bar
        obtain ⟨n₂, hn₂N, rfl⟩ := Subgroup.mem_map.mp hnbar
        refine ⟨n₂ * n₁, N.mul_mem hn₂N hn₁N, ?_⟩
        have hMK₁'' : M₂ ≤ K₁'.map (MulAut.conj n₂) := by
          have hM₂_conj : M₂.map (MulAut.conj n₂) = M₂ :=
            Subgroup.mem_normalizer_iff_map_conj_eq.mp
              (Subgroup.le_normalizer_of_normal (Subgroup.mem_top n₂))
          exact hM₂_conj ▸ Subgroup.map_mono hMK₁'
        have hcomp_π : π.comp (MulAut.conj n₂ : G →* G) =
            (MulAut.conj (π n₂) : Gbar →* Gbar).comp π := by ext x; rfl
        have hmap_π : (K₁'.map (MulAut.conj n₂)).map π = K₂bar := by
          rw [Subgroup.map_map, hcomp_π, ← Subgroup.map_map, hbar_conj]
        have hcomap := congrArg (Subgroup.comap π) hmap_π
        rw [Subgroup.comap_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
          sup_of_le_left hMK₁'', sup_of_le_left hMK₂] at hcomap
        rw [map_conj_mul, hcomap]
      · have hH_lt : Nat.card H < m := hcard ▸ natCard_lt_of_ne_top hH_top
        let NH : Subgroup H := N.subgroupOf H
        have : Group.IsSolvable (H ⧸ NH) := isSolvable_quotient_subgroupOf N H
        have hc₁_H : NH.IsComplement' (K₁'.subgroupOf H) :=
          isComplement'_subgroupOf_of_le h₁' hK₁'_le_H
        have hc₂_H : NH.IsComplement' (K₂.subgroupOf H) :=
          isComplement'_subgroupOf_of_le h₂ hK₂_le_H
        have hcop_H : Nat.Coprime (Nat.card NH) NH.index := by
          have hdvd_NH : Nat.card NH ∣ Nat.card N :=
            Subgroup.card_comap_dvd_of_injective N H.subtype H.subtype_injective
          have hidx_NH : NH.index = Nat.card ↥(K₂.subgroupOf H) := hc₂_H.card_right.symm
          rw [hidx_NH, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₂_le_H).toEquiv,
            hcard_K₂]
          exact hcop.coprime_dvd_left hdvd_NH
        obtain ⟨n₂', hn₂', hH_conj⟩ := ih (Nat.card H) hH_lt H rfl hcop_H hc₁_H hc₂_H
        let n₂ : G := (n₂' : G)
        have hn₂N : n₂ ∈ N := hn₂'
        have hK₁'_K₂ : K₁'.map (MulAut.conj n₂) = K₂ :=
          map_conj_subgroupOf_imp hK₁'_le_H hK₂_le_H hH_conj
        exact ⟨n₂ * n₁, N.mul_mem hn₂N hn₁N, by rw [map_conj_mul, hK₁'_K₂]⟩

namespace IsComplement'

/-- **Solvable-Quotient Coprime Complement Conjugacy** (`MulAut.conj` map form): in a finite group
$G$, if $N \trianglelefteq G$ has cardinality coprime to its index and $G / N$ is solvable, then any
two complements $K_1, K_2$ to $N$ in $G$ satisfy $K_1.\mathrm{map}(\mathrm{conj}(n)) = K_2$ for some
$n \in N$. -/
theorem exists_mem_map_conj_eq_of_isSolvable_quotient
    {G : Type*} [Group G] [Finite G] {N K₁ K₂ : Subgroup G} [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (hcop : Nat.Coprime (Nat.card N) N.index) (h₁ : N.IsComplement' K₁)
    (h₂ : N.IsComplement' K₂) :
    ∃ n ∈ N, K₁.map (MulAut.conj n) = K₂ :=
  exists_mem_map_conj_eq_aux (Nat.card G) G rfl hcop h₁ h₂

/-- **Solvable-Quotient Coprime Complement Conjugacy** (`ConjAct` action form): in a finite group
$G$, if $N \trianglelefteq G$ has cardinality coprime to its index and $G / N$ is solvable, then any
two complements $K_1, K_2$ to $N$ in $G$ satisfy $\mathrm{toConjAct}(n) \bullet K_1 = K_2$ for some
$n \in N$. -/
theorem exists_mem_conjAct_smul_eq_of_isSolvable_quotient
    {G : Type*} [Group G] [Finite G] {N K₁ K₂ : Subgroup G} [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (hcop : Nat.Coprime (Nat.card N) N.index) (h₁ : N.IsComplement' K₁)
    (h₂ : N.IsComplement' K₂) :
    ∃ n ∈ N, ConjAct.toConjAct n • K₁ = K₂ :=
  h₁.exists_mem_map_conj_eq_of_isSolvable_quotient hcop h₂

end IsComplement'

/-- Combined **Schur–Zassenhaus Existence and Solvable-Quotient Conjugacy**: for a normal Hall
subgroup $N \trianglelefteq G$ of a finite group $G$ with solvable quotient $G / N$, $N$ admits a
right complement in $G$ and any two right complements are conjugate by an element of $N$. -/
theorem exists_right_complement'_and_forall_exists_mem_conjAct_smul_eq_of_isSolvable_quotient
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (hcop : Nat.Coprime (Nat.card N) N.index) :
    (∃ K : Subgroup G, N.IsComplement' K) ∧
      ∀ K₁ K₂ : Subgroup G, N.IsComplement' K₁ → N.IsComplement' K₂ →
        ∃ n ∈ N, ConjAct.toConjAct n • K₁ = K₂ :=
  ⟨exists_right_complement'_of_coprime hcop,
    fun _ _ h₁ h₂ ↦ h₁.exists_mem_conjAct_smul_eq_of_isSolvable_quotient hcop h₂⟩

end SolvableQuotientConjugacy

/-! ### 3. Concrete `[Nontrivial]` non-abelian witness on $\mathrm{Sym}(3)$ -/

section ConcreteWitness

private lemma isComplement'_alternating_zpowers_swap_fin_three
    {s : Equiv.Perm (Fin 3)} (hsign : Equiv.Perm.sign s = -1) (hsq : s ^ 2 = 1) :
    (alternatingGroup (Fin 3)).IsComplement' (Subgroup.zpowers s) := by
  let A := alternatingGroup (Fin 3)
  let K := Subgroup.zpowers s
  have hs_ne1 : s ≠ 1 := fun h1 ↦ by simp [h1] at hsign
  have hord : orderOf s = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) |>.resolve_left
      (orderOf_eq_one_iff.not.mpr hs_ne1)
  have hcardK : Nat.card K = 2 := by rw [Nat.card_zpowers, hord]
  have hdisj : Disjoint A K := by
    rw [Subgroup.disjoint_def]
    intro x hxA hxK
    have hdvdA : orderOf (⟨x, hxA⟩ : A) ∣ 3 :=
      (_root_.orderOf_dvd_natCard (⟨x, hxA⟩ : A)).trans TauCeti.card_alternatingGroup_fin_three.dvd
    have hdvdK : orderOf (⟨x, hxK⟩ : K) ∣ 2 :=
      (_root_.orderOf_dvd_natCard (⟨x, hxK⟩ : K)).trans hcardK.dvd
    rw [Subgroup.orderOf_mk] at hdvdA hdvdK
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hdvdA hdvdK))
  have hloc : A.IsLocalComplement K (A ⊔ K) := ⟨disjoint_iff.mp hdisj, rfl⟩
  have hcard_sup : Nat.card ↥(A ⊔ K) = Nat.card (Equiv.Perm (Fin 3)) := by
    rw [← hloc.card_mul_card, TauCeti.card_alternatingGroup_fin_three, hcardK,
      Nat.card_perm, Nat.card_fin]
    rfl
  have hsup_top : A ⊔ K = ⊤ :=
    Subgroup.eq_of_le_of_card_ge le_top (Subgroup.card_top.trans_le hcard_sup.symm.le)
  exact (Subgroup.isLocalComplement_top_iff.mp ⟨disjoint_iff.mp hdisj, hsup_top⟩)

/-- **Concrete `[Nontrivial]` Coprime Complement Witness on $\mathrm{Sym}(3)$**: in the non-abelian
group $\mathrm{Sym}(3)$, $A_3 \trianglelefteq \mathrm{Sym}(3)$ has coprime order $3$ and index $2$
with solvable quotient $\mathrm{Sym}(3) / A_3$, and the two distinct complements
$\langle (0\ 1) \rangle \ne \langle (1\ 2) \rangle$ to $A_3$ are conjugate by an element of $A_3$.
-/
theorem coprime_complement_conj_witness_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧ ¬ IsMulCommutative (Equiv.Perm (Fin 3)) ∧
      Nat.Coprime (Nat.card (alternatingGroup (Fin 3))) (alternatingGroup (Fin 3)).index ∧
      Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) ∧
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≠
        Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) ∧
      (alternatingGroup (Fin 3)).IsComplement'
        (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      (alternatingGroup (Fin 3)).IsComplement'
        (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)) ∧
      ∃ n ∈ alternatingGroup (Fin 3),
        ConjAct.toConjAct n • Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) =
          Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
  have hnt : Nontrivial (Equiv.Perm (Fin 3)) := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  have hnot_comm : ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun _ ↦ by
    have heq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 := mul_comm' _ _
    exact absurd heq (by decide)
  have hcop : Nat.Coprime (Nat.card (alternatingGroup (Fin 3)))
      (alternatingGroup (Fin 3)).index := by
    rw [TauCeti.card_alternatingGroup_fin_three, alternatingGroup.index_eq_two]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcyc : IsCyclic (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (by
      rw [← (alternatingGroup (Fin 3)).index_eq_card, alternatingGroup.index_eq_two])
  let _instComm : CommGroup (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := hcyc.commGroup
  have hsolv : Group.IsSolvable (Equiv.Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) := inferInstance
  have hne : Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) ≠
      Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := fun heq ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) :=
      heq ▸ Subgroup.mem_zpowers _
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hfix : (Equiv.swap (1 : Fin 3) 2 ^ k) 0 = 0 :=
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (by decide) k
    have h01 : (Equiv.swap (0 : Fin 3) 1) 0 = 0 := hk ▸ hfix
    exact absurd h01 (by decide)
  have hc₁ : (alternatingGroup (Fin 3)).IsComplement'
      (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) :=
    isComplement'_alternating_zpowers_swap_fin_three (by decide) (by decide)
  have hc₂ : (alternatingGroup (Fin 3)).IsComplement'
      (Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)) :=
    isComplement'_alternating_zpowers_swap_fin_three (by decide) (by decide)
  exact ⟨hnt, hnot_comm, hcop, hsolv, hne, hc₁, hc₂,
    hc₁.exists_mem_conjAct_smul_eq_of_isSolvable_quotient hcop hc₂⟩

end ConcreteWitness

end Subgroup

end
