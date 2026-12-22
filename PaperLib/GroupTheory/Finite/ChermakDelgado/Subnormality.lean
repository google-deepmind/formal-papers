module

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import Mathlib.GroupTheory.IsSubnormal
public import Mathlib.GroupTheory.SpecificGroups.Alternating

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Szép–Foguel and Chermak–Delgado Subnormality and Separation Witnesses

Subnormality theorems and domain-authentic `[Nontrivial]` separation witnesses for Chermak–Delgado
subgroups of finite groups:

- **Szép–Foguel and Chermak–Delgado subnormality**: every subgroup of a finite group permuting
  setwise with all its conjugates is subnormal (`Subgroup.isSubnormal_of_forall_conj_mul_eq_sup`),
  whence every Chermak–Delgado subgroup is subnormal (`Subgroup.IsChermakDelgado.isSubnormal`).
- **Separation witnesses**: $\mathrm{Sym}(\mathrm{Fin}\, 3)$ has $m^* = 9$ and
  $\mathcal{CD} = \{A_3\}$; $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ has $m^* = 16$ with
  $\top \in \mathcal{CD}$.

## Main declarations

- `Subgroup.isSubnormal_of_forall_conj_mul_eq_sup`, `Subgroup.IsChermakDelgado.isSubnormal`.
- `Group.maxChermakDelgadoMeasure_perm_fin_three`,
  `Subgroup.isChermakDelgado_alternatingGroup_fin_three`,
  `Subgroup.not_isChermakDelgado_top_perm_fin_three`,
  `Subgroup.not_isChermakDelgado_bot_perm_fin_three`,
  `Subgroup.not_isChermakDelgado_zpowers_swap_fin_three`,
  `Subgroup.isChermakDelgado_perm_fin_three_iff`, `Group.chermakDelgadoMax_perm_fin_three`,
  `Group.chermakDelgadoMin_perm_fin_three`,
  `Group.maxChermakDelgadoMeasure_multiplicative_zmod_four`,
  `Subgroup.isChermakDelgado_top_multiplicative_zmod_four`.
-/

@[expose] public section

open scoped Pointwise

private lemma natCard_lt_of_lt_top {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < ⊤) : Nat.card H < Nat.card G := by
  have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : H.index ≠ 1 := fun h1 ↦ hH.ne (Subgroup.index_eq_one.mp h1)
  calc Nat.card H = Nat.card H * 1 := (mul_one _).symm
    _ < Nat.card H * H.index := Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card G := H.card_mul_index

private lemma coe_sup_eq_mul_of_mul_comm_set {G : Type*} [Group G] {A B : Subgroup G}
    (hcomm : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G)) :
    ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := by
  rw [Subgroup.sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun z hz ↦ ?_) Subgroup.subset_closure
  induction hz using Subgroup.closure_induction'' with
  | mem _ hz => exact hz
  | inv_mem y hy =>
    have hinv : y⁻¹ ∈ ((A : Set G) * (B : Set G))⁻¹ := Set.inv_mem_inv.mpr hy
    rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← hcomm] at hinv
  | one => exact ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
  | mul _ _ _ _ ihu ihv =>
    have hmul := Set.mul_mem_mul ihu ihv
    rwa [mul_assoc, ← mul_assoc (B : Set G), ← hcomm, mul_assoc (A : Set G), coe_mul_coe,
      ← mul_assoc, coe_mul_coe] at hmul

/-! ### 1. Szép–Foguel Conjugate-Permutable Subnormality and Chermak–Delgado Subnormality -/

namespace Subgroup

section Subnormality

private def conjListJoin {G : Type*} [Group G] (H : Subgroup G) : List G → Subgroup G
  | [] => ⊥
  | g :: L => (MulAut.conj g • H : Subgroup G) ⊔ conjListJoin H L

private lemma mem_conjListJoin_of_mem {G : Type*} [Group G] (H : Subgroup G) {g : G} :
    ∀ {L : List G}, g ∈ L → (MulAut.conj g • H : Subgroup G) ≤ conjListJoin H L
  | [], hg => nomatch hg
  | _ :: _, hg =>
    (List.mem_cons.mp hg).elim (fun h ↦ h ▸ le_sup_left)
      (fun hrest ↦ (mem_conjListJoin_of_mem H hrest).trans le_sup_right)

private lemma map_conj_conjListJoin_le {G : Type*} [Group G] (H : Subgroup G) (x : G)
    {Target : Subgroup G} (hmem : ∀ g : G, (MulAut.conj g • H : Subgroup G) ≤ Target) :
    ∀ M : List G, (conjListJoin H M).map (MulAut.conj x : G →* G) ≤ Target
  | [] => by simp [conjListJoin]
  | a :: rest => by
    simp only [conjListJoin, map_sup]
    refine sup_le ?_ (map_conj_conjListJoin_le H x hmem rest)
    change (MulAut.conj x • (MulAut.conj a • H) : Subgroup G) ≤ Target
    rw [← mul_smul, ← map_mul]; exact hmem (x * a)

private lemma conjListJoin_mul_conj {G : Type*} [Group G] {H : Subgroup G}
    (hperm : ∀ g : G, (H : Set G) * ((MulAut.conj g • H : Subgroup G) : Set G) =
      ((H ⊔ MulAut.conj g • H : Subgroup G) : Set G)) :
    ∀ (L : List G) (x : G),
      ((conjListJoin H L : Subgroup G) : Set G) * ((MulAut.conj x • H : Subgroup G) : Set G) =
        ((conjListJoin H L ⊔ MulAut.conj x • H : Subgroup G) : Set G) := by
  have hconj_symm : ∀ a b : G,
      ((MulAut.conj a • H : Subgroup G) : Set G) * ((MulAut.conj b • H : Subgroup G) : Set G) =
        ((MulAut.conj a • H ⊔ MulAut.conj b • H : Subgroup G) : Set G) := fun a b ↦ by
    have himg := congrArg (Set.image (MulAut.conj a : G →* G)) (hperm (a⁻¹ * b))
    rw [Set.image_mul (MulAut.conj a : G →* G), ← coe_map, ← coe_map, ← coe_map, map_sup] at himg
    change ((MulAut.conj a • H : Subgroup G) : Set G) *
        ((MulAut.conj a • (MulAut.conj (a⁻¹ * b) • H) : Subgroup G) : Set G) =
      ((MulAut.conj a • H ⊔ MulAut.conj a • (MulAut.conj (a⁻¹ * b) • H) : Subgroup G) : Set G)
      at himg
    rwa [← mul_smul, ← map_mul, mul_inv_cancel_left] at himg
  have hcomm : ∀ a b : G,
      ((MulAut.conj a • H : Subgroup G) : Set G) * ((MulAut.conj b • H : Subgroup G) : Set G) =
        ((MulAut.conj b • H : Subgroup G) : Set G) *
          ((MulAut.conj a • H : Subgroup G) : Set G) := fun a b ↦ by
    rw [hconj_symm a b, sup_comm, ← hconj_symm b a]
  have hcommL : ∀ (L : List G) (x : G),
      ((conjListJoin H L : Subgroup G) : Set G) * ((MulAut.conj x • H : Subgroup G) : Set G) =
        ((MulAut.conj x • H : Subgroup G) : Set G) * ((conjListJoin H L : Subgroup G) : Set G) := by
    intro L
    induction L with
    | nil => intro x; simp [conjListJoin]
    | cons a rest ih =>
      intro x; simp only [conjListJoin]
      rw [coe_sup_eq_mul_of_mul_comm_set (ih a).symm, mul_assoc, ih x, ← mul_assoc, hcomm a x,
        mul_assoc]
  exact fun L x ↦ (coe_sup_eq_mul_of_mul_comm_set (hcommL L x)).symm

private lemma normalClosure_lt_top_of_conj_mul_eq_sup {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH_lt : H < ⊤)
    (hperm : ∀ g : G, (H : Set G) * ((MulAut.conj g • H : Subgroup G) : Set G) =
      ((H ⊔ MulAut.conj g • H : Subgroup G) : Set G)) :
    normalClosure (H : Set G) < ⊤ := by
  classical
  by_contra hN_not_lt
  have hN_top : normalClosure (H : Set G) = ⊤ := eq_top_iff.mpr (by
    by_contra hnot; exact hN_not_lt (lt_of_le_of_ne le_top fun heq ↦ hnot (heq ▸ le_rfl)))
  let instG : Fintype G := Fintype.ofFinite G
  have hex : ∃ m : ℕ, ∃ L : List G, L.length = m ∧ conjListJoin H L = ⊤ := by
    let L₀ : List G := (@Finset.univ G instG).toList
    have hmem : ∀ g : G, (MulAut.conj g • H : Subgroup G) ≤ conjListJoin H L₀ := fun g ↦
      mem_conjListJoin_of_mem H (Finset.mem_toList.mpr (Finset.mem_univ g))
    have hnorm : (conjListJoin H L₀).Normal :=
      ⟨fun y hy x ↦ map_conj_conjListJoin_le H x hmem L₀ ⟨y, hy, rfl⟩⟩
    have h1 : H ≤ conjListJoin H L₀ := by simpa only [map_one, one_smul] using hmem 1
    exact ⟨L₀.length, L₀, rfl, top_unique (hN_top ▸
      @normalClosure_le_normal _ _ (H : Set G) (conjListJoin H L₀) hnorm h1)⟩
  obtain ⟨L, hLm, hLtop⟩ := Nat.find_spec hex
  have hmin : ∀ L' : List G, L'.length < Nat.find hex → conjListJoin H L' ≠ ⊤ :=
    fun L' hlt htop' ↦ Nat.find_min hex hlt ⟨L', rfl, htop'⟩
  rcases L with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
  · simp only [conjListJoin] at hLtop; exact hH_lt.ne (top_unique (hLtop ▸ bot_le))
  · simp only [conjListJoin, sup_bot_eq] at hLtop
    refine hH_lt.ne (eq_top_iff.mpr fun g _ ↦ ?_)
    have hmem : x₁ * g * x₁⁻¹ ∈ (MulAut.conj x₁ • H : Subgroup G) := hLtop.symm ▸ mem_top _
    rw [mem_pointwise_smul_iff_inv_smul_mem] at hmem
    change x₁⁻¹ * (x₁ * g * x₁⁻¹) * x₁ ∈ H at hmem; simpa [mul_assoc] using hmem
  · let K : Subgroup G := conjListJoin H (x₂ :: rest)
    have hK_ne : K ≠ ⊤ := hmin (x₂ :: rest) (hLm ▸ Nat.lt_succ_self _)
    have hjoin : K ⊔ (MulAut.conj x₁ • H : Subgroup G) = ⊤ := by
      change conjListJoin H (x₂ :: rest) ⊔ (MulAut.conj x₁ • H : Subgroup G) = ⊤
      rw [sup_comm]; exact hLtop
    have hmem_univ : x₂ * x₁⁻¹ ∈ (K : Set G) * ((MulAut.conj x₁ • H : Subgroup G) : Set G) := by
      rw [conjListJoin_mul_conj hperm (x₂ :: rest) x₁, hjoin, coe_top]; trivial
    rcases Set.mem_mul.mp hmem_univ with ⟨k, hk, _, ⟨h, hh, rfl⟩, hku⟩
    change k * (x₁ * h * x₁⁻¹) = x₂ * x₁⁻¹ at hku
    have hx₂ : x₂ = k * x₁ * h := by
      calc x₂ = (x₂ * x₁⁻¹) * x₁ := by simp
        _ = (k * (x₁ * h * x₁⁻¹)) * x₁ := by rw [← hku]
        _ = k * x₁ * h := by simp [mul_assoc]
    have hH_smul : (MulAut.conj h • H : Subgroup G) = H := by
      ext z; rw [mem_pointwise_smul_iff_inv_smul_mem]; change h⁻¹ * z * h ∈ H ↔ z ∈ H
      exact ⟨fun hz ↦ by simpa [mul_assoc] using H.mul_mem hh (H.mul_mem hz (H.inv_mem hh)),
        fun hz ↦ by simpa [mul_assoc] using H.mul_mem (H.inv_mem hh) (H.mul_mem hz hh)⟩
    have hx₁_le_K : (MulAut.conj x₁ • H : Subgroup G) ≤ K := by
      have hx₂_le_K : (MulAut.conj x₂ • H : Subgroup G) ≤ K := le_sup_left
      rw [hx₂, map_mul, map_mul, mul_smul, mul_smul, hH_smul] at hx₂_le_K
      exact fun z hz ↦ by
        simpa [mul_assoc] using K.mul_mem (K.inv_mem hk) (K.mul_mem (hx₂_le_K ⟨z, hz, rfl⟩) hk)
    exact hK_ne (by rwa [sup_eq_left.mpr hx₁_le_K] at hjoin)

/-- **Szép–Foguel Theorem**: if a subgroup $H$ of a finite group $G$ permutes setwise with all of
its $G$-conjugates ($H (g H g^{-1}) = H \sqcup g H g^{-1}$ for every $g \in G$), then $H$ is
subnormal in $G$. -/
theorem isSubnormal_of_forall_conj_mul_eq_sup.{u} {G : Type u} [Group G] [Finite G]
    {H : Subgroup G}
    (hperm : ∀ g : G, (H : Set G) * ((MulAut.conj g • H : Subgroup G) : Set G) =
      ((H ⊔ MulAut.conj g • H : Subgroup G) : Set G)) :
    H.IsSubnormal := by
  have key : ∀ (n : ℕ) {K : Type u} [Group K] [Finite K] (J : Subgroup K),
      Nat.card K = n →
      (∀ g : K, (J : Set K) * ((MulAut.conj g • J : Subgroup K) : Set K) =
        ((J ⊔ MulAut.conj g • J : Subgroup K) : Set K)) →
      J.IsSubnormal := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro K _ _ J hcard hJ
      rcases eq_or_lt_of_le (le_top : J ≤ ⊤) with rfl | hJlt
      · exact IsSubnormal.top
      · let N := normalClosure (J : Set K)
        have hcard_lt : Nat.card N < n :=
          hcard ▸ natCard_lt_of_lt_top (normalClosure_lt_top_of_conj_mul_eq_sup hJlt hJ)
        have hJN_perm : ∀ g : N,
            ((J.subgroupOf N : Subgroup N) : Set N) *
              ((MulAut.conj g • J.subgroupOf N : Subgroup N) : Set N) =
              ((J.subgroupOf N ⊔ MulAut.conj g • J.subgroupOf N : Subgroup N) : Set N) := by
          intro g
          have hmap_sub : (J.subgroupOf N).map N.subtype = J :=
            map_subgroupOf_eq_of_le le_normalClosure
          have hmap_conj : (MulAut.conj g • J.subgroupOf N : Subgroup N).map N.subtype =
              (MulAut.conj (g : K) • J : Subgroup K) := by
            ext x; constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨(z : K), hz, rfl⟩
            · rintro ⟨z, hz, rfl⟩
              have hzN : z ∈ N := le_normalClosure hz
              exact ⟨⟨(g : K) * z * (g : K)⁻¹, N.mul_mem (N.mul_mem g.property hzN)
                  (N.inv_mem g.property)⟩,
                ⟨⟨z, hzN⟩, hz, rfl⟩, rfl⟩
          ext x
          refine ⟨fun ⟨_, hu, _, hv, hmul⟩ ↦ hmul ▸ mul_mem_sup hu hv, fun hx ↦ ?_⟩
          have hxK : (x : K) ∈ J ⊔ (MulAut.conj (g : K) • J : Subgroup K) := by
            have hmem : (x : K) ∈
                (J.subgroupOf N ⊔ (MulAut.conj g • J.subgroupOf N : Subgroup N)).map N.subtype :=
              ⟨x, hx, rfl⟩
            rwa [map_sup, hmap_sub, hmap_conj] at hmem
          rw [← SetLike.mem_coe, ← hJ (g : K)] at hxK
          rcases Set.mem_mul.mp hxK with ⟨u, hu, _, ⟨z, hz, rfl⟩, huv⟩
          exact ⟨⟨u, le_normalClosure hu⟩, hu,
            ⟨(g : K) * z * (g : K)⁻¹,
              N.mul_mem (N.mul_mem g.property (le_normalClosure hz)) (N.inv_mem g.property)⟩,
            ⟨⟨z, le_normalClosure hz⟩, hz, rfl⟩, Subtype.ext huv⟩
        exact IsSubnormal.trans le_normalClosure
          (ih (Nat.card N) hcard_lt (J.subgroupOf N) rfl hJN_perm) normalClosure_normal.isSubnormal
  exact key (Nat.card G) H rfl hperm

/-- **Chermak–Delgado Subnormality Theorem**: every Chermak–Delgado subgroup $H$ of a finite group
$G$ is subnormal in $G$. -/
theorem IsChermakDelgado.isSubnormal {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H.IsChermakDelgado) : H.IsSubnormal :=
  isSubnormal_of_forall_conj_mul_eq_sup fun g ↦ hH.coe_mul_eq_sup (hH.conj g)

end Subnormality

end Subgroup

/-! ### 2. Domain-Authentic Nontrivial Separation Witnesses -/

section Witnesses

private lemma centralizer_alt_fin_three :
    Subgroup.centralizer (alternatingGroup (Fin 3) : Set (Equiv.Perm (Fin 3))) =
      alternatingGroup (Fin 3) := by
  have : IsMulCommutative ↥(alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  refine le_antisymm (fun σ hσ ↦ ?_) (Subgroup.le_centralizer _)
  rw [Equiv.Perm.mem_alternatingGroup]
  have hc : finRotate 3 ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup, sign_finRotate]; rfl
  have hdec : ∀ τ : Equiv.Perm (Fin 3),
      finRotate 3 * τ = τ * finRotate 3 → Equiv.Perm.sign τ = 1 := by decide
  exact hdec σ (Subgroup.mem_centralizer_iff.mp hσ (finRotate 3) hc)

private lemma chermakDelgadoMeasure_alt_fin_three :
    (alternatingGroup (Fin 3)).chermakDelgadoMeasure = 9 := by
  rw [Subgroup.chermakDelgadoMeasure_def, centralizer_alt_fin_three,
    TauCeti.card_alternatingGroup_fin_three]

private lemma eq_alternatingGroup_of_card_three {H : Subgroup (Equiv.Perm (Fin 3))}
    (hH : Nat.card H = 3) : H = alternatingGroup (Fin 3) := by
  refine Subgroup.eq_of_le_of_card_ge (fun σ hσ ↦ ?_)
    (by rw [TauCeti.card_alternatingGroup_fin_three, hH])
  rw [Equiv.Perm.mem_alternatingGroup]
  obtain ⟨k, hk⟩ : orderOf σ ∣ 3 := by
    simpa only [Subgroup.orderOf_mk, hH] using orderOf_dvd_natCard (⟨σ, hσ⟩ : H)
  have hpow : σ ^ 3 = 1 :=
    (congrArg (σ ^ ·) hk).trans (by rw [pow_mul, pow_orderOf_eq_one, one_pow])
  have hsign : (Equiv.Perm.sign σ) ^ 3 = 1 := by rw [← map_pow, hpow, map_one]
  exact (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_right fun hs ↦
    absurd (hs ▸ hsign) (by decide)

private lemma le_three_of_dvd_six_of_lt_six {d : ℕ} (hd : d ∣ 6) (hlt : d < 6) : d ≤ 3 := by
  rcases d with _ | _ | _ | _ | _ | _ | d
  · omega
  · omega
  · omega
  · omega
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · omega

private lemma chermakDelgadoMeasure_perm_fin_three_le_nine
    (H : Subgroup (Equiv.Perm (Fin 3))) : H.chermakDelgadoMeasure ≤ 9 := by
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hdvdH : Nat.card H ∣ 6 := hcardS3 ▸ Subgroup.card_subgroup_dvd_card H
  have hdvdC : Nat.card ↥(Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3)))) ∣ 6 :=
    hcardS3 ▸ Subgroup.card_subgroup_dvd_card _
  rcases eq_or_lt_of_le (le_top : H ≤ ⊤) with rfl | hH_lt
  · rw [Subgroup.chermakDelgadoMeasure_top, Equiv.Perm.center_fin_three_eq_bot, Subgroup.card_bot,
      hcardS3]; decide
  rcases eq_or_lt_of_le (bot_le : ⊥ ≤ H) with hH_bot | hH_gt
  · subst hH_bot; rw [Subgroup.chermakDelgadoMeasure_bot, hcardS3]; decide
  · have hC_lt : Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3))) < ⊤ :=
      lt_of_le_of_ne le_top fun hC_top ↦ hH_gt.ne' (le_bot_iff.mp (SetLike.coe_subset_coe.mp
        (Equiv.Perm.center_fin_three_eq_bot ▸ Subgroup.centralizer_eq_top_iff_subset.mp hC_top)))
    rw [Subgroup.chermakDelgadoMeasure_def]
    exact Nat.mul_le_mul
      (le_three_of_dvd_six_of_lt_six hdvdH (hcardS3 ▸ natCard_lt_of_lt_top hH_lt))
      (le_three_of_dvd_six_of_lt_six hdvdC (hcardS3 ▸ natCard_lt_of_lt_top hC_lt))

/-- On the nontrivial non-abelian symmetric group $\mathrm{Sym}(\mathrm{Fin}\, 3)$ of order $6$,
the maximum Chermak–Delgado measure is $9$. -/
theorem Group.maxChermakDelgadoMeasure_perm_fin_three :
    Group.maxChermakDelgadoMeasure (Equiv.Perm (Fin 3)) = 9 := by
  refine le_antisymm ?_
    (chermakDelgadoMeasure_alt_fin_three ▸
      Group.chermakDelgadoMeasure_le_max (alternatingGroup (Fin 3)))
  obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (Equiv.Perm (Fin 3))
  exact hH ▸ chermakDelgadoMeasure_perm_fin_three_le_nine H

/-- The alternating subgroup $A_3 \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is a Chermak–Delgado
subgroup. -/
theorem Subgroup.isChermakDelgado_alternatingGroup_fin_three :
    (alternatingGroup (Fin 3)).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff, chermakDelgadoMeasure_alt_fin_three,
    Group.maxChermakDelgadoMeasure_perm_fin_three]

/-- The whole group $\top \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is not a Chermak–Delgado subgroup
($m = 6 < 9$). -/
theorem Subgroup.not_isChermakDelgado_top_perm_fin_three :
    ¬ (⊤ : Subgroup (Equiv.Perm (Fin 3))).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_top,
    Equiv.Perm.center_fin_three_eq_bot, Subgroup.card_bot, Nat.card_perm, Nat.card_fin,
    Group.maxChermakDelgadoMeasure_perm_fin_three]
  decide

/-- The trivial subgroup $\bot \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is not a Chermak–Delgado
subgroup ($m = 6 < 9$). -/
theorem Subgroup.not_isChermakDelgado_bot_perm_fin_three :
    ¬ (⊥ : Subgroup (Equiv.Perm (Fin 3))).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff, Subgroup.chermakDelgadoMeasure_bot, Nat.card_perm,
    Nat.card_fin, Group.maxChermakDelgadoMeasure_perm_fin_three]
  decide

/-- Exact classification of $\mathcal{CD}(\mathrm{Sym}(\mathrm{Fin}\, 3))$: a subgroup $H$ of
$\mathrm{Sym}(\mathrm{Fin}\, 3)$ is a Chermak–Delgado subgroup if and only if $H = A_3$. -/
theorem Subgroup.isChermakDelgado_perm_fin_three_iff {H : Subgroup (Equiv.Perm (Fin 3))} :
    H.IsChermakDelgado ↔ H = alternatingGroup (Fin 3) := by
  refine ⟨fun hH ↦ ?_, fun h ↦ h ▸ isChermakDelgado_alternatingGroup_fin_three⟩
  have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hH_ne_top : H ≠ ⊤ := fun htop ↦ not_isChermakDelgado_top_perm_fin_three (htop ▸ hH)
  have hC_ne_top : Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3))) ≠ ⊤ := fun hC_top ↦
    not_isChermakDelgado_bot_perm_fin_three
      (le_bot_iff.mp (SetLike.coe_subset_coe.mp
        (Equiv.Perm.center_fin_three_eq_bot ▸
          Subgroup.centralizer_eq_top_iff_subset.mp hC_top)) ▸ hH)
  have hH_le3 : Nat.card H ≤ 3 := le_three_of_dvd_six_of_lt_six
    (hcardS3 ▸ Subgroup.card_subgroup_dvd_card H)
    (hcardS3 ▸ natCard_lt_of_lt_top (lt_of_le_of_ne le_top hH_ne_top))
  have hC_le3 : Nat.card ↥(Subgroup.centralizer (H : Set (Equiv.Perm (Fin 3)))) ≤ 3 :=
    le_three_of_dvd_six_of_lt_six (hcardS3 ▸ Subgroup.card_subgroup_dvd_card _)
      (hcardS3 ▸ natCard_lt_of_lt_top (lt_of_le_of_ne le_top hC_ne_top))
  rw [Subgroup.isChermakDelgado_iff, Group.maxChermakDelgadoMeasure_perm_fin_three,
    Subgroup.chermakDelgadoMeasure_def] at hH
  refine eq_alternatingGroup_of_card_three (by
    by_contra hne3
    have hprod := Nat.mul_le_mul (by omega : Nat.card H ≤ 2) hC_le3
    omega)

/-- The transposition subgroup $\langle (0\;1) \rangle \le \mathrm{Sym}(\mathrm{Fin}\, 3)$ is not a
Chermak–Delgado subgroup ($m = 4 < 9$). -/
theorem Subgroup.not_isChermakDelgado_zpowers_swap_fin_three :
    ¬ (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_perm_fin_three_iff]
  intro heq
  have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) :=
    heq ▸ Subgroup.mem_zpowers (Equiv.swap (0 : Fin 3) 1)
  rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hmem
  exact absurd hmem (by decide)

/-- In $\mathrm{Sym}(\mathrm{Fin}\, 3)$, the greatest Chermak–Delgado subgroup $M(G)$ equals
$A_3$. -/
theorem Group.chermakDelgadoMax_perm_fin_three :
    Group.chermakDelgadoMax (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) :=
  Subgroup.isChermakDelgado_perm_fin_three_iff.mp
    (Group.isChermakDelgado_chermakDelgadoMax (Equiv.Perm (Fin 3)))

/-- In $\mathrm{Sym}(\mathrm{Fin}\, 3)$, the least Chermak–Delgado subgroup $L(G)$ equals $A_3$. -/
theorem Group.chermakDelgadoMin_perm_fin_three :
    Group.chermakDelgadoMin (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) :=
  Subgroup.isChermakDelgado_perm_fin_three_iff.mp
    (Group.isChermakDelgado_chermakDelgadoMin (Equiv.Perm (Fin 3)))

namespace Multiplicative

/-- `Multiplicative (ZMod 4)` is a nontrivial finite group. -/
scoped instance instNontrivialMultiplicativeZModFour : Nontrivial (Multiplicative (ZMod 4)) :=
  have : Nontrivial (ZMod 4) := ZMod.nontrivial_iff.mpr (by decide); inferInstance

end Multiplicative

/-- On the nontrivial abelian cyclic group $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ of
order $4$, the maximum Chermak–Delgado measure is $16 = 4^2$. -/
theorem Group.maxChermakDelgadoMeasure_multiplicative_zmod_four :
    Group.maxChermakDelgadoMeasure (Multiplicative (ZMod 4)) = 16 := by
  rw [(Group.maxChermakDelgadoMeasure_eq_sq_iff (Multiplicative (ZMod 4))).mpr inferInstance,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card 4]
  rfl

/-- On $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$, the whole group $\top$ is a
Chermak–Delgado subgroup. -/
theorem Subgroup.isChermakDelgado_top_multiplicative_zmod_four :
    (⊤ : Subgroup (Multiplicative (ZMod 4))).IsChermakDelgado := by
  rw [Subgroup.isChermakDelgado_iff,
    (Group.maxChermakDelgadoMeasure_eq_sq_iff (Multiplicative (ZMod 4))).mpr inferInstance]
  exact Subgroup.chermakDelgadoMeasure_eq_sq_iff.mpr ⟨rfl, inferInstance⟩

end Witnesses
