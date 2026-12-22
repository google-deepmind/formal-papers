module

public import PaperLib.GroupTheory.Finite.Fitting
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.GroupTheory.OrderOfElement.PPart

/-!
# The Baer–Suzuki Theorem and Zenkov's Abelian Subgroup Intersection Theorem

This module proves the commutator descent lemma for conjugacy-invariant generating sets in finite
nilpotent groups, the Baer–Suzuki theorem for $O_p(G)$ and the Fitting subgroup $F(G)$, Zenkov's
abelian subgroup intersection theorem ($A \cap (x B x^{-1}) \le F(G)$), the wreath-product core
sharpness construction $H_0 \wr C_n$ (even for odd order), and `[Nontrivial]` separation witnesses
on $\mathrm{Sym}(3)$ and $(\mathbb{Z}/3\mathbb{Z}) \wr C_3$.

## Main declarations

- `Subgroup.exists_mem_normalizer_not_mem_of_isNilpotent`: commutator descent for a
  conjugacy-invariant generating set in a finite nilpotent group.
- `Subgroup.pCore_quotient_pCore_eq_bot`, `Subgroup.mem_pCore_iff_forall_conj_isPGroup`,
  `Subgroup.mem_fittingSubgroup_iff_forall_conj_isNilpotent`: $O_p(G / O_p(G)) = \bot$ and the
  **Baer–Suzuki theorem** for $O_p(G)$ and $F(G)$.
- `Subgroup.inf_le_fittingSubgroup_of_minimal_natCard_conj`,
  `Subgroup.exists_conj_inf_le_fittingSubgroup_of_isMulCommutative`,
  `Subgroup.exists_conj_self_inf_le_fittingSubgroup_of_isMulCommutative`: **Zenkov's abelian
  subgroup intersection theorem**.
- `Subgroup.wreathVanishingZero`, `Subgroup.wreathVanishingZero_def`,
  `Subgroup.mem_wreathVanishingZero`, `Subgroup.instIsMulCommutativeWreathVanishingZero`,
  `Subgroup.mem_conj_wreathVanishingZero`, `Subgroup.normalCore_wreathVanishingZero`,
  `Subgroup.wreathVanishingZero_ne_bot`, `Subgroup.natCard_iInf_conj_wreathVanishingZero_ge`,
  `Subgroup.ne_normalCore_inf_conj_wreathVanishingZero`: coordinate-zero vanishing subgroup of
  $H_0 \wr C_n$, trivial normal core, and the $|H_0|^{n - b}$ lower bound for $b$ conjugates.
- `Subgroup.baerSuzuki_positive_witness_perm_fin_three`,
  `Subgroup.baerSuzuki_negative_witness_perm_fin_three`, `Subgroup.zenkov_witness_perm_fin_three`,
  `Subgroup.wreathVanishingZero_odd_order_sharpness_witness`: `[Nontrivial]` witnesses.

## References

* Francesca Lisi, Luca Sabatini, *Sylow subgroups for distinct primes and intersection of
  nilpotent subgroups*, arXiv:2505.21222 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped commutatorElement Pointwise

/-! ### Commutator descent for conjugacy-invariant generating sets in finite nilpotent groups -/

section NilpotentNormalizerGen

variable {Q : Type*} [Group Q]

private lemma exists_conj_not_mem_of_not_mem_normalizer [Finite Q] {E : Set Q} {z : Q}
    (hz : z ∉ Subgroup.normalizer (Subgroup.closure E : Set Q)) :
    ∃ e ∈ E, z⁻¹ * e * z ∉ Subgroup.closure E := by
  classical
  by_contra h; push Not at h
  let I := Subgroup.closure E
  have hle : I.map (MulAut.conj z⁻¹).toMonoidHom ≤ I := by
    rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    intro e he; simpa [Subgroup.mem_comap, MulAut.conj_apply] using h e he
  have heq : I.map (MulAut.conj z⁻¹).toMonoidHom = I := Subgroup.eq_of_le_of_card_ge hle
    (Nat.card_congr ((MulAut.conj z⁻¹).subgroupMap I).toEquiv.symm).ge
  refine hz (Subgroup.mem_normalizer_iff.mpr fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩)
  · change y ∈ I at hy
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp (heq.symm ▸ hy)
    rwa [show z * y * z⁻¹ = x by rw [← hxy]; change z * (z⁻¹ * x * (z⁻¹)⁻¹) * z⁻¹ = x; group]
  · have hmem : y ∈ I.map (MulAut.conj z⁻¹).toMonoidHom :=
      Subgroup.mem_map.mpr ⟨z * y * z⁻¹, hy, by change z⁻¹ * (z * y * z⁻¹) * (z⁻¹)⁻¹ = y; group⟩
    rwa [heq] at hmem

/-- **Commutator descent in finite nilpotent groups**: if $Q$ is a finite nilpotent group,
$D \subseteq Q$ is a conjugacy-invariant generating set ($\langle D \rangle = \top$), and
$E \subseteq D$ generates a proper subgroup $\langle E \rangle < \top$, then there exists an
element $z \in D \setminus \langle E \rangle$ normalizing $\langle E \rangle$. -/
theorem Subgroup.exists_mem_normalizer_not_mem_of_isNilpotent [Finite Q] [Group.IsNilpotent Q]
    {D E : Set Q} (hDgen : Subgroup.closure D = ⊤)
    (hDconj : ∀ q : Q, ∀ d ∈ D, q * d * q⁻¹ ∈ D) (hED : E ⊆ D) (hIlt : Subgroup.closure E < ⊤) :
    ∃ z ∈ D, z ∈ Subgroup.normalizer (Subgroup.closure E : Set Q) ∧ z ∉ Subgroup.closure E := by
  classical
  by_contra hnone; push Not at hnone
  let I := Subgroup.closure E
  have hstep : ∀ k : ℕ, ∃ z ∈ D, z ∉ I ∧
      ∃ u ∈ I, ∃ g ∈ (⊤ : Subgroup Q).lowerCentralSeries k, z = u * g := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨z₀, hz₀D, hz₀I⟩ := Set.not_subset.mp fun hsub ↦
        hIlt.ne (top_unique (hDgen ▸ (Subgroup.closure_le I).mpr hsub))
      exact ⟨z₀, hz₀D, hz₀I, 1, I.one_mem, z₀, by simp, (one_mul z₀).symm⟩
    | succ k ih =>
      obtain ⟨z, hzD, hzI, u, huI, g, hgk, rfl⟩ := ih
      obtain ⟨e, heE, henot⟩ :=
        exists_conj_not_mem_of_not_mem_normalizer fun hn ↦ hzI (hnone (u * g) hzD hn)
      let a := u⁻¹ * e * u
      have hcomm : ⁅g⁻¹, a⁻¹⁆⁻¹ ∈ (⊤ : Subgroup Q).lowerCentralSeries (k + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator (Subgroup.inv_mem _ hgk)
          (Subgroup.mem_top _))
      exact ⟨(u * g)⁻¹ * e * (u * g), by simpa using hDconj (u * g)⁻¹ e (hED heE), henot, a,
        I.mul_mem (I.mul_mem (I.inv_mem huI) (Subgroup.subset_closure heE)) huI, ⁅g⁻¹, a⁻¹⁆⁻¹,
        hcomm, by simp only [a, commutatorElement_def]; group⟩
  obtain ⟨z, -, hzI, u, huI, g, hgbot, rfl⟩ := hstep (Group.nilpotencyClass Q)
  rw [Subgroup.lowerCentralSeries_nilpotencyClass, Subgroup.mem_bot] at hgbot
  exact hzI (by simpa [hgbot] using huI)

end NilpotentNormalizerGen

/-! ### The Baer–Suzuki theorem for $O_p(G)$ and $F(G)$ -/

section BaerSuzuki

/-- Quotienting any group $G$ by its $p$-core $O_p(G)$ kills all normal $p$-subgroups:
$O_p(G / O_p(G)) = \bot$. -/
@[simp]
theorem Subgroup.pCore_quotient_pCore_eq_bot (p : ℕ) (G : Type*) [Group G] :
    Subgroup.pCore p (G ⧸ Subgroup.pCore p G) = ⊥ := by
  let O := Subgroup.pCore p G
  let Q := Subgroup.pCore p (G ⧸ O)
  let K := Q.comap (QuotientGroup.mk' O)
  have : K.Normal := (Subgroup.instNormalPCore (G := G ⧸ O) p).comap _
  have hKp : IsPGroup p K := (Subgroup.isPGroup_pCore p (G ⧸ O)).comap_of_ker_isPGroup
    (QuotientGroup.mk' O) (by rw [QuotientGroup.ker_mk']; exact Subgroup.isPGroup_pCore p G)
  change Q = ⊥
  rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective O) Q,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  exact Subgroup.le_pCore_of_normal_of_isPGroup hKp

private lemma natCard_quotient_lt_of_ne_bot {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N ≠ ⊥) : Nat.card (G ⧸ N) < Nat.card G :=
  (Subgroup.card_eq_card_quotient_mul_card_subgroup N).symm ▸
    lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hN)

private lemma natCard_subgroup_lt_of_lt_top {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hH : H < ⊤) : Nat.card H < Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
    by_contra h; push Not at h; exact hH.ne (top_unique fun x _ ↦ h x)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective H.subtype H.subtype_injective fun hsurj ↦ by
    obtain ⟨⟨x, hx⟩, rfl⟩ := hsurj g; exact hg hx

private lemma map_closure_pair {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    (Subgroup.closure {a, b}).map f = Subgroup.closure {f a, f b} :=
  (MonoidHom.map_closure f {a, b}).trans (congrArg Subgroup.closure (Set.image_pair f a b))

private lemma isPGroup_of_map_subtype {G : Type*} [Group G] {H : Subgroup G} {S : Subgroup H}
    {p : ℕ} (h : IsPGroup p ↥(S.map H.subtype)) : IsPGroup p S := fun y ↦
  let ⟨k, hk⟩ := h ⟨(y : H), Subgroup.mem_map_of_mem H.subtype y.property⟩
  ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩

private lemma isNilpotent_of_le {G : Type*} [Group G] {A B : Subgroup G}
    [Group.IsNilpotent B] (h : A ≤ B) : Group.IsNilpotent A :=
  (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe h)).mp (Subgroup.isNilpotent _)

private lemma exists_mem_normalizer_not_mem_of_maximal {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {D E : Finset G}
    (hDconj : ∀ q ∈ Subgroup.closure (D : Set G), ∀ d ∈ D, q * d * q⁻¹ ∈ D)
    (hDp : IsPGroup p (Subgroup.closure (D : Set G)))
    (hED : E ⊆ D) (hIlt : Subgroup.closure (E : Set G) < Subgroup.closure (D : Set G)) :
    ∃ z ∈ D, z ∈ Subgroup.normalizer (Subgroup.closure (E : Set G) : Set G) ∧
      z ∉ Subgroup.closure (E : Set G) := by
  let Q := Subgroup.closure (D : Set G)
  have : Group.IsNilpotent Q := hDp.isNilpotent
  have hmap : ∀ F : Finset G, F ⊆ D →
      (Subgroup.closure {q : Q | (q : G) ∈ F}).map Q.subtype = Subgroup.closure (F : Set G) := by
    intro F hFD; rw [MonoidHom.map_closure]; congr 1; ext x
    simp only [Set.mem_image, Subgroup.coe_subtype, Set.mem_ofPred_eq, Finset.mem_coe]
    exact ⟨fun ⟨q, hq, hqx⟩ ↦ hqx ▸ hq,
      fun hx ↦ ⟨⟨x, Subgroup.subset_closure (hFD hx)⟩, hx, rfl⟩⟩
  have hD'gen : Subgroup.closure {q : Q | (q : G) ∈ D} = ⊤ := Subgroup.map_subtype_inj.mp
    ((hmap D le_rfl).trans (by rw [Subgroup.map_top, Subgroup.range_subtype]))
  have hE'eq : Subgroup.closure {q : Q | (q : G) ∈ E} =
      (Subgroup.closure (E : Set G)).subgroupOf Q := Subgroup.map_subtype_inj.mp
    ((hmap E hED).trans (Subgroup.map_subgroupOf_eq_of_le hIlt.le).symm)
  have hE'lt : Subgroup.closure {q : Q | (q : G) ∈ E} < ⊤ := lt_of_le_of_ne le_top fun htop ↦
    hIlt.ne (by rw [← hmap E hED, htop, Subgroup.map_top, Subgroup.range_subtype])
  obtain ⟨z', hz'D', hz'norm, hz'notI'⟩ :=
    Subgroup.exists_mem_normalizer_not_mem_of_isNilpotent hD'gen
      (fun q d hd ↦ hDconj q.val q.property d.val hd) (fun _ h ↦ hED h) hE'lt
  rw [hE'eq] at hz'norm hz'notI'
  refine ⟨z'.val, hz'D', Subgroup.mem_normalizer_iff.mpr fun h ↦ ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩,
      hz'notI'⟩
  · exact (Subgroup.mem_normalizer_iff.mp hz'norm ⟨h, hIlt.le hh⟩).mp hh
  · have hQ : h ∈ Q := (by group : z'.val⁻¹ * (z'.val * h * z'.val⁻¹) * z'.val = h) ▸
      Q.mul_mem (Q.mul_mem (Q.inv_mem z'.property) (hIlt.le hh)) z'.property
    exact (Subgroup.mem_normalizer_iff.mp hz'norm ⟨h, hQ⟩).mpr hh

private lemma baerSuzuki_contra_of_pCore_eq_bot {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {x : G} {C : Set G}
    (hO : Subgroup.pCore p G = ⊥) (hxC : x ∈ C) (hone_not_C : (1 : G) ∉ C)
    (hCconj : ∀ q : G, ∀ y ∈ C, q * y * q⁻¹ ∈ C)
    (hCpair : ∀ y ∈ C, ∀ z ∈ C, IsPGroup p (Subgroup.closure {y, z}))
    (hproper : ∀ H : Subgroup G, H < ⊤ → IsPGroup p (Subgroup.closure (C ∩ (H : Set G))))
    (hCtop : Subgroup.closure C = ⊤) : False := by
  classical
  have : Fintype G := Fintype.ofFinite G
  let P : Finset G → Prop := fun D ↦ (D : Set G) ⊆ C ∧ IsPGroup p (Subgroup.closure (D : Set G))
  let M : Finset (Finset G) :=
    Finset.univ.filter fun D ↦ P D ∧ ∀ D', P D' → D ⊆ D' → D' = D
  have hext : ∀ S : Finset G, P S → ∃ D ∈ M, S ⊆ D := fun S hS ↦ by
    let F := Finset.univ.filter fun D : Finset G ↦ P D ∧ S ⊆ D
    obtain ⟨D, hDF, hDmax⟩ := Finset.exists_max_image F Finset.card
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, le_rfl⟩⟩
    obtain ⟨-, hPD, hSD⟩ := Finset.mem_filter.mp hDF
    exact ⟨D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPD, fun D' hPD' hDD' ↦
      (Finset.eq_of_subset_of_card_le hDD' (hDmax D'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPD', hSD.trans hDD'⟩))).symm⟩, hSD⟩
  have hM_inter : ∀ D ∈ M, ∀ y ∈ C, y ∈ Subgroup.closure (D : Set G) → y ∈ D := by
    intro D hDM y hyC hyQ
    obtain ⟨-, ⟨hDC, hDp⟩, hDmax⟩ := Finset.mem_filter.mp hDM
    have hcl : Subgroup.closure ((insert y D : Finset G) : Set G) = Subgroup.closure (D : Set G) :=
      le_antisymm ((Subgroup.closure_le _).mpr (by
        rw [Finset.coe_insert]; exact Set.insert_subset hyQ Subgroup.subset_closure))
        (Subgroup.closure_mono (Finset.subset_insert y D))
    exact (hDmax (insert y D) ⟨by simpa using Set.insert_subset hyC hDC, hcl ▸ hDp⟩
      (Finset.subset_insert y D)) ▸ Finset.mem_insert_self y D
  have hP_sing : ∀ y ∈ C, P {y} := fun y hyC ↦ ⟨by simpa using hyC, by
    rw [Finset.coe_singleton, ← Set.pair_eq_singleton]; exact hCpair y hyC y hyC⟩
  obtain ⟨D₀, hD₀M, -⟩ := hext {x} (hP_sing x hxC)
  have hM_two : ∃ D₁ ∈ M, ∃ D₂ ∈ M, D₁ ≠ D₂ := by
    by_contra huniq; push Not at huniq
    have hCsub : C ⊆ (D₀ : Set G) := fun y hyC ↦ by
      obtain ⟨D, hDM, hyD⟩ := hext {y} (hP_sing y hyC)
      exact (huniq D hDM D₀ hD₀M) ▸ hyD (Finset.mem_singleton_self y)
    have hGp : IsPGroup p (⊤ : Subgroup G) :=
      (top_unique (hCtop ▸ Subgroup.closure_mono hCsub)) ▸ (Finset.mem_filter.mp hD₀M).2.1.2
    exact hone_not_C ((Subgroup.mem_bot.mp
      ((hO ▸ Subgroup.le_pCore_of_normal_of_isPGroup hGp) (Subgroup.mem_top x))) ▸ hxC)
  let pairs : Finset (Finset G × Finset G) := (M ×ˢ M).filter fun ab ↦ ab.1 ≠ ab.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨D₁, hD₁, D₂, hD₂, hne⟩ := hM_two
    exact ⟨(D₁, D₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD₁, hD₂⟩, hne⟩⟩
  obtain ⟨⟨D₁, D₂⟩, hpair_mem, hpair_max⟩ :=
    Finset.exists_max_image pairs (fun ab ↦ (ab.1 ∩ ab.2).card) hpairs_ne
  obtain ⟨hprod, hne12⟩ := Finset.mem_filter.mp hpair_mem
  obtain ⟨hD₁M, hD₂M⟩ := Finset.mem_product.mp hprod
  let E := D₁ ∩ D₂; let I := Subgroup.closure (E : Set G); let H := Subgroup.normalizer (I : Set G)
  have hM_ne : ∀ D ∈ M, D.Nonempty := fun D hDM ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact (Finset.singleton_nonempty x).ne_empty (((Finset.mem_filter.mp hDM).2.2 {x}
      (hP_sing x hxC) (hemp ▸ Finset.empty_subset _)).trans hemp)
  have hE_ne : E.Nonempty := by
    obtain ⟨y, hy₁⟩ := hM_ne D₁ hD₁M; obtain ⟨z, hz₂⟩ := hM_ne D₂ hD₂M
    have hyC : y ∈ C := (Finset.mem_filter.mp hD₁M).2.1.1 hy₁
    have hzC : z ∈ C := (Finset.mem_filter.mp hD₂M).2.1.1 hz₂
    obtain ⟨D₃, hD₃M, hyzD₃⟩ := hext {y, z}
      ⟨by simpa using Set.insert_subset hyC (Set.singleton_subset_iff.mpr hzC),
        by rw [Finset.coe_insert, Finset.coe_singleton]; exact hCpair y hyC z hzC⟩
    by_cases h31 : D₃ = D₁
    · exact ⟨z, Finset.mem_inter.mpr ⟨h31 ▸ hyzD₃ (by simp), hz₂⟩⟩
    · exact Finset.card_pos.mp (lt_of_lt_of_le
        (Finset.card_pos.mpr ⟨y, Finset.mem_inter.mpr ⟨hy₁, hyzD₃ (by simp)⟩⟩)
        (hpair_max (D₁, D₃)
          (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hD₁M, hD₃M⟩, Ne.symm h31⟩)))
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    obtain ⟨e, heE⟩ := hE_ne
    have : I.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    have hIp : IsPGroup p I :=
      (Finset.mem_filter.mp hD₁M).2.1.2.to_le (Subgroup.closure_mono Finset.inter_subset_left)
    have he1 : e = 1 := Subgroup.mem_bot.mp
      ((hO ▸ Subgroup.le_pCore_of_normal_of_isPGroup hIp) (Subgroup.subset_closure heE))
    exact hone_not_C (he1 ▸ (Finset.mem_filter.mp hD₁M).2.1.1 (Finset.mem_inter.mp heE).1)
  have hI_lt_Q : ∀ D ∈ M, ∀ D' ∈ M, D ≠ D' →
      Subgroup.closure ((D ∩ D' : Finset G) : Set G) < Subgroup.closure (D : Set G) := by
    intro D hDM D' hD'M hneDD'
    refine lt_of_le_of_ne (Subgroup.closure_mono Finset.inter_subset_left) fun heq ↦ hneDD' ?_
    have hsub : D ⊆ D' := fun d hd ↦ hM_inter D' hD'M d ((Finset.mem_filter.mp hDM).2.1.1 hd)
      ((Subgroup.closure_mono Finset.inter_subset_right) (heq.symm ▸ Subgroup.subset_closure hd))
    exact ((Finset.mem_filter.mp hDM).2.2 D' (Finset.mem_filter.mp hD'M).2.1 hsub).symm
  have hD_conj : ∀ D ∈ M, ∀ q ∈ Subgroup.closure (D : Set G), ∀ d ∈ D, q * d * q⁻¹ ∈ D :=
    fun D hDM q hq d hd ↦ hM_inter D hDM _ (hCconj q d ((Finset.mem_filter.mp hDM).2.1.1 hd))
      ((Subgroup.closure (D : Set G)).mul_mem
        ((Subgroup.closure (D : Set G)).mul_mem hq (Subgroup.subset_closure hd))
        ((Subgroup.closure (D : Set G)).inv_mem hq))
  obtain ⟨z₁, hz₁D₁, hz₁H, hz₁I⟩ := exists_mem_normalizer_not_mem_of_maximal
    (hD_conj D₁ hD₁M) (Finset.mem_filter.mp hD₁M).2.1.2 Finset.inter_subset_left
    (hI_lt_Q D₁ hD₁M D₂ hD₂M hne12)
  obtain ⟨z₂, hz₂D₂, hz₂H, hz₂I⟩ := exists_mem_normalizer_not_mem_of_maximal
    (hD_conj D₂ hD₂M) (Finset.mem_filter.mp hD₂M).2.1.2 Finset.inter_subset_right
    ((Finset.inter_comm D₂ D₁) ▸ hI_lt_Q D₂ hD₂M D₁ hD₁M hne12.symm)
  let S : Finset G := Finset.univ.filter fun g ↦ g ∈ C ∧ g ∈ H
  have hSset : (S : Set G) = C ∩ (H : Set G) := by ext g; simp [S]
  obtain ⟨D₃, hD₃M, hSD₃⟩ := hext S ⟨hSset ▸ Set.inter_subset_left, hSset ▸ hproper H hH_lt⟩
  have hES : E ⊆ S := fun e he ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hD₁M).2.1.1 (Finset.mem_inter.mp he).1,
      Subgroup.le_normalizer (Subgroup.subset_closure he)⟩
  have heq_D₃ : ∀ D ∈ M, E ⊆ D → (∃ z ∈ D, z ∈ H ∧ z ∉ I) → D = D₃ := by
    rintro D hDM hED ⟨z, hzD, hzH, hzI⟩; by_contra hne
    have hsub : insert z E ⊆ D ∩ D₃ := Finset.insert_subset (Finset.mem_inter.mpr ⟨hzD,
      hSD₃ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hDM).2.1.1 hzD, hzH⟩)⟩)
      (Finset.subset_inter hED (hES.trans hSD₃))
    exact (hpair_max (D, D₃) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hDM, hD₃M⟩, hne⟩)).not_gt
      (show E.card < (D ∩ D₃).card from lt_of_lt_of_le
        (by rw [Finset.card_insert_of_notMem fun h ↦ hzI (Subgroup.subset_closure h)]; omega)
        (Finset.card_le_card hsub))
  exact hne12 ((heq_D₃ D₁ hD₁M Finset.inter_subset_left ⟨z₁, hz₁D₁, hz₁H, hz₁I⟩).trans
    (heq_D₃ D₂ hD₂M Finset.inter_subset_right ⟨z₂, hz₂D₂, hz₂H, hz₂I⟩).symm)

private lemma mem_pCore_of_forall_conj_isPGroup_aux {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
      ∀ x : G, (∀ g : G, IsPGroup p (Subgroup.closure {x, g * x * g⁻¹})) →
        x ∈ Subgroup.pCore p G := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn x hx
    let O := Subgroup.pCore p G
    by_cases hO : O ≠ ⊥
    · let π := QuotientGroup.mk' O
      have hq : ∀ q : G ⧸ O, IsPGroup p (Subgroup.closure {π x, q * π x * q⁻¹}) := fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective O q
        have hmap : (Subgroup.closure {x, g * x * g⁻¹}).map π =
            Subgroup.closure {π x, π g * π x * (π g)⁻¹} := by
          rw [map_closure_pair, map_mul, map_mul, map_inv]
        exact hmap ▸ (hx g).map π
      have hmem := ih _ (hn ▸ natCard_quotient_lt_of_ne_bot hO) (G ⧸ O) rfl (π x) hq
      rw [Subgroup.pCore_quotient_pCore_eq_bot, Subgroup.mem_bot] at hmem
      exact (QuotientGroup.eq_one_iff x).mp hmem
    · push Not at hO; by_contra hxO
      have hx1 : x ≠ 1 := fun h1 ↦ hxO (h1 ▸ O.one_mem)
      let C : Set G := {y : G | ∃ h : G, h * x * h⁻¹ = y}
      have hxC : x ∈ C := ⟨1, by simp⟩
      have hone_not_C : (1 : G) ∉ C := by
        rintro ⟨h, hh⟩; exact hx1 (by calc x = h⁻¹ * (h * x * h⁻¹) * h := by group
          _ = 1 := by rw [hh]; group)
      have hCconj : ∀ q : G, ∀ y ∈ C, q * y * q⁻¹ ∈ C := by
        rintro q _ ⟨h, rfl⟩; exact ⟨q * h, by group⟩
      have hCpair : ∀ y ∈ C, ∀ z ∈ C, IsPGroup p (Subgroup.closure {y, z}) := by
        rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
        have hmap : (Subgroup.closure {x, (h₁⁻¹ * h₂) * x * (h₁⁻¹ * h₂)⁻¹}).map
            (MulAut.conj h₁).toMonoidHom = Subgroup.closure {h₁ * x * h₁⁻¹, h₂ * x * h₂⁻¹} := by
          rw [map_closure_pair]; congr 1
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          rw [show h₁ * (h₁⁻¹ * h₂ * x * (h₁⁻¹ * h₂)⁻¹) * h₁⁻¹ = h₂ * x * h₂⁻¹ by group]
        exact hmap ▸ (hx (h₁⁻¹ * h₂)).map _
      have hproper :
          ∀ H : Subgroup G, H < ⊤ → IsPGroup p (Subgroup.closure (C ∩ (H : Set G))) := by
        intro H hH
        refine ((Subgroup.isPGroup_pCore p H).map H.subtype).to_le ?_; rw [Subgroup.closure_le]
        rintro w ⟨hwC, hwH⟩
        exact Subgroup.mem_map_of_mem H.subtype
          (ih _ (hn ▸ natCard_subgroup_lt_of_lt_top hH) H rfl ⟨w, hwH⟩ fun h ↦
            isPGroup_of_map_subtype <| by
              rw [map_closure_pair]; exact hCpair w hwC _ (hCconj h.val w hwC))
      have hCtop : Subgroup.closure C = ⊤ := by
        by_contra hne
        have : (Subgroup.closure C).Normal := ⟨fun y hy g ↦ by
          induction hy using Subgroup.closure_induction with
          | mem a ha => exact Subgroup.subset_closure (hCconj g a ha)
          | one => simp
          | mul a b _ _ ha hb =>
            rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
            exact (Subgroup.closure C).mul_mem ha hb
          | inv a _ ha =>
            rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
            exact (Subgroup.closure C).inv_mem ha⟩
        have hinter : C ∩ (Subgroup.closure C : Set G) = C :=
          Set.inter_eq_left.mpr Subgroup.subset_closure
        have hCp : IsPGroup p (Subgroup.closure C) :=
          hinter ▸ hproper (Subgroup.closure C) (lt_top_iff_ne_top.mpr hne)
        exact hxO ((Subgroup.le_pCore_of_normal_of_isPGroup hCp) (Subgroup.subset_closure hxC))
      exact baerSuzuki_contra_of_pCore_eq_bot hO hxC hone_not_C hCconj hCpair hproper hCtop

/-- **Baer–Suzuki theorem ($p$-core form)**: in a finite group $G$ and for a prime $p$, an element
$x \in G$ lies in $O_p(G)$ if and only if $\langle x, g x g^{-1} \rangle$ is a $p$-group for every
$g \in G$. -/
theorem Subgroup.mem_pCore_iff_forall_conj_isPGroup {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {x : G} :
    x ∈ Subgroup.pCore p G ↔ ∀ g : G, IsPGroup p (Subgroup.closure {x, g * x * g⁻¹}) := by
  refine ⟨fun hx g ↦ (Subgroup.isPGroup_pCore p G).to_le ?_,
    fun hx ↦ mem_pCore_of_forall_conj_isPGroup_aux (Nat.card G) G rfl x hx⟩
  rw [Subgroup.closure_le]; rintro y (rfl | rfl)
  · exact hx
  · exact (Subgroup.instNormalPCore p).conj_mem x hx g

private lemma isPGroup_closure_pair_of_isNilpotent {K : Type*} [Group K] [Finite K]
    [Group.IsNilpotent K] {p : ℕ} [Fact p.Prime] {a b : K}
    (ha : IsPGroup p (Subgroup.zpowers a)) (hb : IsPGroup p (Subgroup.zpowers b)) :
    IsPGroup p (Subgroup.closure {a, b}) := by
  obtain ⟨P⟩ : Nonempty (Sylow p K) := inferInstance
  have hmemP : ∀ c : K, IsPGroup p (Subgroup.zpowers c) → c ∈ (P : Subgroup K) := fun c hc ↦ by
    obtain ⟨Q, hQ⟩ := hc.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq K P Q
    have h1 := hQ (Subgroup.mem_zpowers c)
    rwa [Sylow.coe_subgroup_smul, Subgroup.Normal.conj_smul_eq_self] at h1
  refine P.isPGroup.to_le ?_; rw [Subgroup.closure_le]
  rintro y (hy | hy)
  · exact hy ▸ hmemP a ha
  · exact hy ▸ hmemP b hb

private lemma mem_fittingSubgroup_of_forall_conj_isNilpotent_aux {G : Type*} [Group G] [Finite G] :
    ∀ n : ℕ, ∀ x : G, orderOf x = n →
      (∀ g : G, Group.IsNilpotent (Subgroup.closure {x, g * x * g⁻¹})) →
        x ∈ Subgroup.fittingSubgroup G := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hord hx
    by_cases hx1 : x = 1
    · exact hx1 ▸ (Subgroup.fittingSubgroup G).one_mem
    have hord_ne : orderOf x ≠ 0 := (isOfFinOrder_of_finite x).orderOf_pos.ne'
    have hord_gt : 1 < orderOf x := lt_of_le_of_ne (isOfFinOrder_of_finite x).orderOf_pos
      (Ne.symm (mt orderOf_eq_one_iff.mp hx1))
    let p := (orderOf x).minFac
    have hp : p.Prime := Nat.minFac_prime hord_gt.ne'
    have : Fact p.Prime := ⟨hp⟩
    let s := TauCeti.pFreePart p x; let u := TauCeti.pPart p x
    have hproj_gt : 1 < ordProj[p] (orderOf x) := lt_of_lt_of_le hp.one_lt
      (Nat.le_of_dvd (Nat.ordProj_pos _ _) (Nat.dvd_ordProj_of_dvd hord_ne hp (Nat.minFac_dvd _)))
    have hs_ord_lt : orderOf s < n := by
      rw [← hord, TauCeti.orderOf_pFreePart p x]
      exact (lt_mul_of_one_lt_left (Nat.ordCompl_pos p hord_ne) hproj_gt).trans_eq
        (Nat.ordProj_mul_ordCompl_eq_self _ _)
    have hs_nil : ∀ g : G, Group.IsNilpotent (Subgroup.closure {s, g * s * g⁻¹}) := fun g ↦ by
      have : Group.IsNilpotent (Subgroup.closure {x, g * x * g⁻¹}) := hx g
      refine isNilpotent_of_le (B := Subgroup.closure {x, g * x * g⁻¹}) ?_
      rw [Subgroup.closure_le]; rintro y (rfl | rfl)
      · exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
          (TauCeti.pFreePart_mem_zpowers p x)
      · rw [← TauCeti.pFreePart_conj]
        exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
          (TauCeti.pFreePart_mem_zpowers p (g * x * g⁻¹))
    have hu_p : ∀ g : G, IsPGroup p (Subgroup.closure {u, g * u * g⁻¹}) := fun g ↦ by
      let K := Subgroup.closure {x, g * x * g⁻¹}; have : Group.IsNilpotent K := hx g
      let a : K := ⟨u, (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
        (TauCeti.pPart_mem_zpowers p x)⟩
      let b : K := ⟨g * u * g⁻¹, by
        rw [← TauCeti.pPart_conj]
        exact (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp)))
          (TauCeti.pPart_mem_zpowers p (g * x * g⁻¹))⟩
      have ha_p : IsPGroup p (Subgroup.zpowers a) := isPGroup_of_map_subtype <| by
        rw [MonoidHom.map_zpowers]; exact TauCeti.isPGroup_zpowers_pPart p x
      have hb_p : IsPGroup p (Subgroup.zpowers b) := isPGroup_of_map_subtype <| by
        rw [MonoidHom.map_zpowers]
        have hzb := TauCeti.isPGroup_zpowers_pPart p (g * x * g⁻¹)
        rwa [TauCeti.pPart_conj] at hzb
      have hmap := map_closure_pair K.subtype a b
      change (Subgroup.closure {a, b}).map K.subtype = Subgroup.closure {u, g * u * g⁻¹} at hmap
      exact hmap ▸ (isPGroup_closure_pair_of_isNilpotent ha_p hb_p).map K.subtype
    rw [← TauCeti.pFreePart_mul_pPart p x]
    exact (Subgroup.fittingSubgroup G).mul_mem (ih _ hs_ord_lt s rfl hs_nil)
      (Subgroup.pCore_le_fittingSubgroup (Subgroup.mem_pCore_iff_forall_conj_isPGroup.mpr hu_p))

/-- **Baer–Suzuki theorem (Fitting subgroup form)**: in a finite group $G$, an element $x \in G$
lies in the Fitting subgroup $F(G)$ if and only if $\langle x, g x g^{-1} \rangle$ is nilpotent
for every $g \in G$. -/
theorem Subgroup.mem_fittingSubgroup_iff_forall_conj_isNilpotent {G : Type*} [Group G] [Finite G]
    {x : G} :
    x ∈ Subgroup.fittingSubgroup G ↔
      ∀ g : G, Group.IsNilpotent (Subgroup.closure {x, g * x * g⁻¹}) := by
  refine ⟨fun hx g ↦ isNilpotent_of_le (B := Subgroup.fittingSubgroup G) ?_,
    fun hx ↦ mem_fittingSubgroup_of_forall_conj_isNilpotent_aux (orderOf x) x rfl hx⟩
  rw [Subgroup.closure_le]; rintro y (rfl | rfl)
  · exact hx
  · exact (Subgroup.instNormalFittingSubgroup (G := G)).conj_mem x hx g

end BaerSuzuki

/-! ### Zenkov's abelian subgroup intersection theorem -/

section ZenkovAbelian

private lemma conj_smul_subgroupOf_eq {G : Type*} [Group G] (K P : Subgroup G) (k : K) :
    MulAut.conj k • P.subgroupOf K = (MulAut.conj (k : G) • P).subgroupOf K := by
  ext x; simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_subgroupOf,
    ← map_inv, MulAut.smul_def, MulAut.conj_apply, Subgroup.coe_mul, InvMemClass.coe_inv]

private lemma natCard_subgroupOf_eq_of_le {G : Type*} [Group G] {K H : Subgroup G} (h : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv

private lemma isMulCommutative_conj_smul {G : Type*} [Group G] (g : G) (A : Subgroup G)
    [IsMulCommutative A] : IsMulCommutative ↥(MulAut.conj g • A) := ⟨⟨fun a b ↦ by
  let e := Subgroup.equivSMul (MulAut.conj g) A
  simpa [map_mul] using congrArg e (mul_comm' (e.symm a) (e.symm b))⟩⟩

private lemma isMulCommutative_subgroupOf {G : Type*} [Group G] (K A : Subgroup G)
    [IsMulCommutative A] : IsMulCommutative ↥(A.subgroupOf K) :=
  ⟨⟨fun a b ↦ Subtype.ext (Subtype.ext
    (by simpa using congrArg Subtype.val (mul_comm'
        (⟨a.val.val, a.property⟩ : A) ⟨b.val.val, b.property⟩)))⟩⟩

private lemma le_centralizer_inf_of_isMulCommutative {G : Type*} [Group G]
    {A B : Subgroup G} [IsMulCommutative A] :
    A ≤ Subgroup.centralizer ((A ⊓ B : Subgroup G) : Set G) := fun a ha d hd ↦
  congrArg Subtype.val (mul_comm' (⟨d, hd.1⟩ : A) ⟨a, ha⟩)

private lemma isNilpotent_map_subtype {G : Type*} [Group G] (K : Subgroup G) (H : Subgroup K)
    [Group.IsNilpotent H] : Group.IsNilpotent ↥(H.map K.subtype) :=
  (Group.isNilpotent_congr ((MonoidHom.ofInjective (f := K.subtype.comp H.subtype)
    (K.subtype_injective.comp H.subtype_injective)).trans
    (MulEquiv.subgroupCongr (by rw [MonoidHom.range_comp, Subgroup.range_subtype])))).mp
    inferInstance

private lemma inf_le_fittingSubgroup_of_minimal_aux :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G], Nat.card G = n →
      ∀ (A B : Subgroup G) [IsMulCommutative A] [IsMulCommutative B],
        (∀ g : G, Nat.card ↥(A ⊓ B) ≤ Nat.card ↥(A ⊓ MulAut.conj g • B)) →
        A ⊓ B ≤ Subgroup.fittingSubgroup G := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ hn A B _ _ hmin; let M := A ⊓ B; intro x hxM
    rw [Subgroup.mem_fittingSubgroup_iff_forall_conj_isNilpotent]; intro g
    let Ag := MulAut.conj g • A; let Bg := MulAut.conj g • B
    have : IsMulCommutative Ag := isMulCommutative_conj_smul g A
    have : IsMulCommutative Bg := isMulCommutative_conj_smul g B
    let D := Ag ⊓ B; let K := Subgroup.centralizer (D : Set G)
    have hcardD : Nat.card M ≤ Nat.card D := by
      have hconj : MulAut.conj g⁻¹ • D = A ⊓ MulAut.conj g⁻¹ • B := by
        simp only [D, Ag, Subgroup.smul_inf, ← mul_smul, ← map_mul, inv_mul_cancel, map_one,
          one_smul]
      rw [← Nat.card_congr (Subgroup.equivSMul (MulAut.conj g⁻¹) D).toEquiv.symm, hconj]
      exact hmin g⁻¹
    by_cases hK : K = ⊤
    · have hDZ : D ≤ Subgroup.center G := fun d hd ↦ Subgroup.mem_center_iff.mpr fun y ↦
        (Subgroup.mem_centralizer_iff.mp (show y ∈ K from hK ▸ Subgroup.mem_top y) d hd).symm
      have hDM : D ≤ M := fun d hd ↦ by
        have hdA : g⁻¹ * d * g ∈ A := by
          have h1 : d ∈ MulAut.conj g • A := hd.1
          rwa [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
            MulAut.conj_apply, inv_inv] at h1
        exact ⟨(by rw [← (Subgroup.mem_center_iff.mp (hDZ hd) g⁻¹).symm]; group :
          g⁻¹ * d * g = d) ▸ hdA, hd.2⟩
      have hZ_le_F : Subgroup.center G ≤ Subgroup.fittingSubgroup G := by
        have : Group.IsNilpotent (Subgroup.center G) := CommGroup.isNilpotent
        exact Subgroup.le_fittingSubgroup_of_normal_of_isNilpotent
      exact (Subgroup.mem_fittingSubgroup_iff_forall_conj_isNilpotent.mp
        (((Subgroup.eq_of_le_of_card_ge hDM hcardD) ▸ hDZ.trans hZ_le_F) hxM)) g
    · have hKcard : Nat.card K < n := hn ▸ natCard_subgroup_lt_of_lt_top (lt_top_iff_ne_top.mpr hK)
      have hAgK : Ag ≤ K := le_centralizer_inf_of_isMulCommutative
      have hBK : B ≤ K := by
        change B ≤ Subgroup.centralizer ((Ag ⊓ B : Subgroup G) : Set G)
        rw [inf_comm]; exact le_centralizer_inf_of_isMulCommutative
      have hMK : M ≤ K := inf_le_right.trans hBK
      have hMgK : MulAut.conj g • M ≤ K :=
        (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr inf_le_left).trans hAgK
      have : IsMulCommutative ↥(A.subgroupOf K) := isMulCommutative_subgroupOf K A
      have : IsMulCommutative ↥(B.subgroupOf K) := isMulCommutative_subgroupOf K B
      have hMFK : M.subgroupOf K ≤ Subgroup.fittingSubgroup K :=
        ih _ hKcard K rfl (A.subgroupOf K) (B.subgroupOf K) fun k ↦ by
          change Nat.card ↥(M.subgroupOf K) ≤ _
          rw [show A.subgroupOf K ⊓ MulAut.conj k • B.subgroupOf K =
            (A ⊓ MulAut.conj (k : G) • B).subgroupOf K by rw [conj_smul_subgroupOf_eq K B k]; rfl,
            natCard_subgroupOf_eq_of_le hMK,
            natCard_subgroupOf_eq_of_le (inf_le_right.trans (Subgroup.conj_smul_le_of_le hBK k))]
          exact hmin (k : G)
      have : IsMulCommutative ↥(Ag.subgroupOf K) := isMulCommutative_subgroupOf K Ag
      have : IsMulCommutative ↥(Bg.subgroupOf K) := isMulCommutative_subgroupOf K Bg
      have hMgFK : (MulAut.conj g • M).subgroupOf K ≤ Subgroup.fittingSubgroup K := by
        have hXY : Ag.subgroupOf K ⊓ Bg.subgroupOf K = (MulAut.conj g • M).subgroupOf K := by
          simp only [Ag, Bg, M, Subgroup.smul_inf]; rfl
        rw [← hXY]; refine ih _ hKcard K rfl (Ag.subgroupOf K) (Bg.subgroupOf K) fun k ↦ ?_
        rw [hXY, show Ag.subgroupOf K ⊓ MulAut.conj k • Bg.subgroupOf K =
          (Ag ⊓ MulAut.conj (k : G) • Bg).subgroupOf K by rw [conj_smul_subgroupOf_eq K Bg k]; rfl,
          natCard_subgroupOf_eq_of_le hMgK, natCard_subgroupOf_eq_of_le (inf_le_left.trans hAgK),
          Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) M).toEquiv.symm,
          ← Nat.card_congr
            (Subgroup.equivSMul (MulAut.conj g⁻¹) (Ag ⊓ MulAut.conj (k : G) • Bg)).toEquiv.symm,
          show MulAut.conj g⁻¹ • (Ag ⊓ MulAut.conj (k : G) • Bg) =
            A ⊓ MulAut.conj (g⁻¹ * (k : G) * g) • B by
              simp only [Ag, Bg, Subgroup.smul_inf, ← mul_smul, ← map_mul, inv_mul_cancel,
                map_one, one_smul, mul_assoc]]
        exact hmin (g⁻¹ * (k : G) * g)
      have hgx_mem : g * x * g⁻¹ ∈ MulAut.conj g • M := by
        rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
          MulAut.conj_apply, show g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x by group]
        exact hxM
      have : Group.IsNilpotent ↥((Subgroup.fittingSubgroup K).map K.subtype) :=
        isNilpotent_map_subtype K (Subgroup.fittingSubgroup K)
      refine isNilpotent_of_le (B := (Subgroup.fittingSubgroup K).map K.subtype) ?_
      rw [Subgroup.closure_le]; rintro y (hy | hy)
      · exact hy ▸ Subgroup.mem_map_of_mem K.subtype
          (hMFK (show (⟨x, hMK hxM⟩ : K) ∈ M.subgroupOf K from hxM))
      · exact hy ▸ Subgroup.mem_map_of_mem K.subtype
          (hMgFK (show (⟨g * x * g⁻¹, hMgK hgx_mem⟩ : K) ∈
            (MulAut.conj g • M).subgroupOf K from hgx_mem))

/-- **Zenkov's abelian subgroup intersection theorem (minimality form)**: if $A$ and $B$ are
abelian subgroups of a finite group $G$ whose intersection $A \cap B$ minimizes
$|A \cap (g B g^{-1})|$ over all $g \in G$, then $A \cap B \le F(G)$. -/
theorem Subgroup.inf_le_fittingSubgroup_of_minimal_natCard_conj {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} [IsMulCommutative A] [IsMulCommutative B]
    (hmin : ∀ g : G, Nat.card ↥(A ⊓ B) ≤ Nat.card ↥(A ⊓ MulAut.conj g • B)) :
    A ⊓ B ≤ Subgroup.fittingSubgroup G :=
  inf_le_fittingSubgroup_of_minimal_aux (Nat.card G) G rfl A B hmin

/-- **Zenkov's abelian subgroup intersection theorem (pair form)**: for any two abelian subgroups
$A, B$ of a finite group $G$, there exists $x \in G$ such that $A \cap (x B x^{-1}) \le F(G)$. -/
theorem Subgroup.exists_conj_inf_le_fittingSubgroup_of_isMulCommutative {G : Type*} [Group G]
    [Finite G] (A B : Subgroup G) [IsMulCommutative A] [IsMulCommutative B] :
    ∃ x : G, A ⊓ MulAut.conj x • B ≤ Subgroup.fittingSubgroup G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨x, -, hxmin⟩ := Finset.exists_min_image Finset.univ
    (fun g : G ↦ Nat.card ↥(A ⊓ MulAut.conj g • B)) Finset.univ_nonempty
  have : IsMulCommutative ↥(MulAut.conj x • B) := isMulCommutative_conj_smul x B
  refine ⟨x, Subgroup.inf_le_fittingSubgroup_of_minimal_natCard_conj fun g ↦ ?_⟩
  rw [← mul_smul, ← map_mul]; exact hxmin (g * x) (Finset.mem_univ _)

/-- **Zenkov's abelian subgroup intersection theorem (self-conjugate form)**: for every abelian
subgroup $A$ of a finite group $G$, there exists $x \in G$ such that
$A \cap (x A x^{-1}) \le F(G)$. -/
theorem Subgroup.exists_conj_self_inf_le_fittingSubgroup_of_isMulCommutative {G : Type*} [Group G]
    [Finite G] (A : Subgroup G) [IsMulCommutative A] :
    ∃ x : G, A ⊓ MulAut.conj x • A ≤ Subgroup.fittingSubgroup G :=
  Subgroup.exists_conj_inf_le_fittingSubgroup_of_isMulCommutative A A

end ZenkovAbelian

/-! ### Wreath-product core sharpness ($H_0 \wr C_n$) -/

section WreathCoreSharpness

/-- The coordinate-zero vanishing subgroup $\{x \in H_0 \wr C_n \mid x.\mathrm{right} = 1 \wedge
x.\mathrm{left}(0) = 1\}$ inside the permutation wreath product
$H_0 \wr \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z})$. -/
def Subgroup.wreathVanishingZero (H₀ : Type*) [Group H₀] (n : ℕ) :
    Subgroup (TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)) where
  carrier := {x | x.right = 1 ∧ x.left 0 = 1}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by
    rw [TauCeti.PermutationWreathProduct.mul_left, ha.1, inv_one, one_smul, ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := ⟨by simp [ha.1], by
    rw [TauCeti.PermutationWreathProduct.inv_left, ha.1, one_smul, ha.2, inv_one]⟩

/-- Definitional carrier expansion of `Subgroup.wreathVanishingZero`. -/
theorem Subgroup.wreathVanishingZero_def (H₀ : Type*) [Group H₀] (n : ℕ) :
    (Subgroup.wreathVanishingZero H₀ n :
      Set (TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n))) =
      {x | x.right = 1 ∧ x.left 0 = 1} := rfl

/-- Membership characterization for `Subgroup.wreathVanishingZero`. -/
@[simp, grind =]
theorem Subgroup.mem_wreathVanishingZero {H₀ : Type*} [Group H₀] {n : ℕ}
    {x : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)} :
    x ∈ Subgroup.wreathVanishingZero H₀ n ↔ x.right = 1 ∧ x.left 0 = 1 := Iff.rfl

/-- When $H_0$ is commutative, `Subgroup.wreathVanishingZero H₀ n` is commutative. -/
instance Subgroup.instIsMulCommutativeWreathVanishingZero {H₀ : Type*} [Group H₀]
    [IsMulCommutative H₀] (n : ℕ) :
    IsMulCommutative (Subgroup.wreathVanishingZero H₀ n) := ⟨⟨fun a b ↦
  Subtype.ext (SemidirectProduct.ext (funext fun i ↦ by
    change (a.val * b.val).left i = (b.val * a.val).left i
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
      a.property.1, b.property.1, inv_one, one_smul]
    exact mul_comm' _ _) (by change (a.val * b.val).right =
        (b.val * a.val).right; simp [a.property.1, b.property.1]))⟩⟩

/-- Conjugating `Subgroup.wreathVanishingZero H₀ n` by $g \in H_0 \wr C_n$ shifts the vanishing
coordinate from $0$ to $g.\mathrm{right} \cdot 0$. -/
@[simp, grind =]
theorem Subgroup.mem_conj_wreathVanishingZero {H₀ : Type*} [Group H₀] {n : ℕ}
    (g x : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)) :
    x ∈ MulAut.conj g • Subgroup.wreathVanishingZero H₀ n ↔
      x.right = 1 ∧ x.left (g.right • (0 : ZMod n)) = 1 := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply,
    inv_inv, Subgroup.mem_wreathVanishingZero]
  have hright : (g⁻¹ * x * g).right = 1 ↔ x.right = 1 := by
    simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right]
    exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun z ↦ g.right * z * g.right⁻¹) h,
      fun h ↦ by simp [h]⟩
  refine ⟨fun ⟨hr, hl⟩ ↦ ?_, fun ⟨hxr, hxl⟩ ↦ ⟨hright.mpr hxr, by
    rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
      TauCeti.PermutationWreathProduct.inv_left]
    simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxr, hxl]⟩⟩
  have hxr : x.right = 1 := hright.mp hr
  rw [TauCeti.PermutationWreathProduct.mul_left, TauCeti.PermutationWreathProduct.mul_left,
    TauCeti.PermutationWreathProduct.inv_left] at hl
  simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, hxr, mul_one, inv_inv] at hl
  exact ⟨hxr, by simpa [mul_assoc] using congrArg (fun z ↦ g.left (g.right • (0 : ZMod n)) * z *
    (g.left (g.right • (0 : ZMod n)))⁻¹) hl⟩

/-- For every group $H_0$ and every $n \in \mathbb{N}$, the normal core of
`Subgroup.wreathVanishingZero H₀ n` in $H_0 \wr C_n$ is trivial ($\bot$). -/
@[simp, grind =]
theorem Subgroup.normalCore_wreathVanishingZero (H₀ : Type*) [Group H₀] (n : ℕ) :
    (Subgroup.wreathVanishingZero H₀ n).normalCore = ⊥ := by
  rw [← le_bot_iff]; intro x hx; rw [Subgroup.normalCore_eq_iInf_map_conj] at hx
  have h0 : x ∈ MulAut.conj (1 : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n))
      (ZMod n)) • Subgroup.wreathVanishingZero H₀ n := Subgroup.mem_iInf.mp hx 1
  have hxl : ∀ i : ZMod n, x.left i = 1 := fun i ↦ by
    let g : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n) :=
      SemidirectProduct.inr (Multiplicative.ofAdd i)
    simpa [g] using ((Subgroup.mem_conj_wreathVanishingZero g x).mp (Subgroup.mem_iInf.mp hx g)).2
  exact Subgroup.mem_bot.mpr
    (SemidirectProduct.ext (funext hxl) ((Subgroup.mem_conj_wreathVanishingZero 1 x).mp h0).1)

/-- When $H_0$ is nontrivial and $2 \le n$, `Subgroup.wreathVanishingZero H₀ n` is nontrivial. -/
theorem Subgroup.wreathVanishingZero_ne_bot {H₀ : Type*} [Group H₀] [Nontrivial H₀]
    {n : ℕ} (hn : 2 ≤ n) : Subgroup.wreathVanishingZero H₀ n ≠ ⊥ := by
  classical
  have : NeZero n := ⟨by omega⟩; obtain ⟨h, hh1⟩ := exists_ne (1 : H₀)
  let x : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n) :=
    SemidirectProduct.inl fun i ↦ if i = (1 : ZMod n) then h else 1
  have h10 : (1 : ZMod n) ≠ 0 := fun h0 ↦
    (Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h0))).not_gt
      (by omega)
  intro hbot
  have hx1 : x = 1 := Subgroup.mem_bot.mp (hbot ▸ (⟨rfl, by simp [x, h10.symm]⟩ :
    x ∈ Subgroup.wreathVanishingZero H₀ n))
  exact hh1 (by simpa [x] using congrArg (fun w ↦ w.left (1 : ZMod n)) hx1)

/-- **Wreath-product core sharpness bound**: in $G = H_0 \wr C_n$ with $H_0$ finite and $b \le n$,
the intersection of any $b$ conjugates of `Subgroup.wreathVanishingZero H₀ n` has cardinality at
least $|H_0|^{n - b}$. -/
theorem Subgroup.natCard_iInf_conj_wreathVanishingZero_ge {H₀ : Type*} [Group H₀] [Finite H₀]
    {n : ℕ} [NeZero n] {b : ℕ} (hb : b ≤ n)
    (g : Fin b → TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)) :
    Nat.card H₀ ^ (n - b) ≤
      Nat.card ↥(⨅ j : Fin b, MulAut.conj (g j) • Subgroup.wreathVanishingZero H₀ n) := by
  classical
  let G := TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)
  let K : Subgroup G := ⨅ j : Fin b, MulAut.conj (g j) • Subgroup.wreathVanishingZero H₀ n
  let S : Finset (ZMod n) := Finset.univ.image fun j : Fin b ↦ (g j).right • (0 : ZMod n)
  have hScard : S.card ≤ b := (Finset.card_image_le).trans (by simp)
  let ι : ({i : ZMod n // i ∉ S} → H₀) → K := fun f ↦
    ⟨SemidirectProduct.inl (fun i ↦ if hi : i ∈ S then 1 else f ⟨i, hi⟩),
      Subgroup.mem_iInf.mpr fun j ↦ (Subgroup.mem_conj_wreathVanishingZero (g j) _).mpr ⟨rfl, by
        have hmem : (g j).right • (0 : ZMod n) ∈ S :=
          Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
        simp [hmem]⟩⟩
  have hι_inj : Function.Injective ι := fun f₁ f₂ hf ↦ funext fun ⟨i, hi⟩ ↦ by
    simpa [ι, hi] using congrArg (fun w : K ↦ w.val.left i) hf
  have hcard_compl : Nat.card {i : ZMod n // i ∉ S} = n - S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card n, Fintype.card_coe]
  have : Finite G := Nat.finite_of_card_ne_zero <| by
    rw [TauCeti.PermutationWreathProduct.card]
    exact mul_ne_zero (pow_ne_zero _ Nat.card_pos.ne') Nat.card_pos.ne'
  exact (Nat.pow_le_pow_right Nat.card_pos (by have := Nat.sub_add_cancel hb; omega)).trans
    ((by rw [Nat.card_fun, hcard_compl] :
      Nat.card H₀ ^ (n - S.card) = Nat.card ({i : ZMod n // i ∉ S} → H₀)).le.trans
      (Nat.card_le_card_of_injective ι hι_inj))

private lemma iInf_pair_conj_eq {G : Type*} [Group G] (A : Subgroup G) (x : G) :
    (⨅ j : Fin 2, MulAut.conj ((![1, x] : Fin 2 → G) j) • A) = A ⊓ MulAut.conj x • A := by
  ext y
  simp only [Subgroup.mem_iInf, Fin.forall_fin_two, Subgroup.mem_inf, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_one, one_smul]

/-- For every nontrivial finite group $H_0$ and every $n \ge 3$, no single conjugate of
`Subgroup.wreathVanishingZero H₀ n` in $H_0 \wr C_n$ meets it in its trivial normal core $\bot$. -/
theorem Subgroup.ne_normalCore_inf_conj_wreathVanishingZero {H₀ : Type*} [Group H₀] [Finite H₀]
    [Nontrivial H₀] {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (x : TauCeti.PermutationWreathProduct H₀ (Multiplicative (ZMod n)) (ZMod n)) :
    Subgroup.wreathVanishingZero H₀ n ⊓ MulAut.conj x • Subgroup.wreathVanishingZero H₀ n ≠
      (Subgroup.wreathVanishingZero H₀ n).normalCore := by
  have hgt1 : 1 < Nat.card ↥(Subgroup.wreathVanishingZero H₀ n ⊓
      MulAut.conj x • Subgroup.wreathVanishingZero H₀ n) :=
    lt_of_lt_of_le (one_lt_pow₀ (Finite.one_lt_card (α := H₀)) (by omega))
      (iInf_pair_conj_eq _ x ▸ Subgroup.natCard_iInf_conj_wreathVanishingZero_ge (by omega : 2 ≤ n)
        ![1, x])
  rw [Subgroup.normalCore_wreathVanishingZero]; intro hbot
  rw [hbot, Subgroup.card_bot] at hgt1; exact lt_irrefl 1 hgt1

end WreathCoreSharpness

/-! ### Domain-authentic `[Nontrivial]` separation and sharpness witnesses -/

section ConcreteWitnesses

/-- Positive Baer–Suzuki witness on $\mathrm{Sym}(3)$: the $3$-cycle $c = (0\;1)(1\;2)$ lies in
$O_3(\mathrm{Sym}(3)) \le F(\mathrm{Sym}(3))$, so $\langle c, g c g^{-1} \rangle$ is both a
$3$-group and nilpotent for every $g \in \mathrm{Sym}(3)$. -/
theorem Subgroup.baerSuzuki_positive_witness_perm_fin_three :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    Nontrivial (Equiv.Perm (Fin 3)) ∧ c ≠ 1 ∧ c ∈ Subgroup.pCore 3 (Equiv.Perm (Fin 3)) ∧
      c ∈ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) ∧
      (∀ g : Equiv.Perm (Fin 3), IsPGroup 3 (Subgroup.closure {c, g * c * g⁻¹})) ∧
      (∀ g : Equiv.Perm (Fin 3), Group.IsNilpotent (Subgroup.closure {c, g * c * g⁻¹})) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hcA3 : c ∈ alternatingGroup (Fin 3) := by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp [c, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2)]
  have hA3_card : Nat.card ↥(alternatingGroup (Fin 3)) = 3 := by
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin 3)
    rw [Nat.card_perm, Nat.card_fin] at h2
    change 2 * Nat.card ↥(alternatingGroup (Fin 3)) = 6 at h2; omega
  have hc_O3 : c ∈ Subgroup.pCore 3 (Equiv.Perm (Fin 3)) := (Subgroup.le_pCore_of_normal_of_isPGroup
    (IsPGroup.iff_card.mpr ⟨1, by simpa using hA3_card⟩)) hcA3
  have hc_F : c ∈ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) :=
    Subgroup.pCore_le_fittingSubgroup hc_O3
  exact ⟨⟨1, c, by decide⟩, by decide, hc_O3, hc_F,
    Subgroup.mem_pCore_iff_forall_conj_isPGroup.mp hc_O3,
    Subgroup.mem_fittingSubgroup_iff_forall_conj_isNilpotent.mp hc_F⟩

/-- Negative Baer–Suzuki separation witness on $\mathrm{Sym}(3)$: the transposition $\tau = (0\;1)$
lies outside $O_2(\mathrm{Sym}(3))$ and $F(\mathrm{Sym}(3))$, and with $g = (1\;2)$ the subgroup
$\langle \tau, g \tau g^{-1} \rangle = \top$ is neither a $2$-group nor nilpotent. -/
theorem Subgroup.baerSuzuki_negative_witness_perm_fin_three :
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    Nontrivial (Equiv.Perm (Fin 3)) ∧ τ ∉ Subgroup.pCore 2 (Equiv.Perm (Fin 3)) ∧
      τ ∉ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) ∧
      ¬ IsPGroup 2 (Subgroup.closure {τ, g * τ * g⁻¹}) ∧
      ¬ Group.IsNilpotent (Subgroup.closure {τ, g * τ * g⁻¹}) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let g : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hτ_not_F : τ ∉ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) := by
    rw [Subgroup.fittingSubgroup_perm_fin_three, Equiv.Perm.mem_alternatingGroup]
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)]
  have htop : Subgroup.closure {τ, g * τ * g⁻¹} = ⊤ := by
    let K := Subgroup.closure {τ, g * τ * g⁻¹}
    have h01 : Equiv.swap (0 : Fin 3) 1 ∈ K := Subgroup.subset_closure (by simp [τ])
    have h02 : Equiv.swap (0 : Fin 3) 2 ∈ K :=
      (by decide : g * τ * g⁻¹ = Equiv.swap (0 : Fin 3) 2) ▸ Subgroup.subset_closure (by simp)
    have h12 : Equiv.swap (1 : Fin 3) 2 ∈ K :=
      (by decide : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * Equiv.swap 0 1 =
        Equiv.swap (1 : Fin 3) 2) ▸ K.mul_mem (K.mul_mem h01 h02) h01
    refine top_unique fun σ _ ↦ ?_
    induction σ using Equiv.Perm.swap_induction_on with
    | one => exact K.one_mem
    | swap_mul f i j hij hf =>
      refine K.mul_mem ?_ (hf (Subgroup.mem_top f))
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact h01 | exact h02 | exact h12 | rwa [Equiv.swap_comm]
  have hnot_nil : ¬ Group.IsNilpotent (Subgroup.closure {τ, g * τ * g⁻¹}) := fun hnil ↦
    Equiv.Perm.not_isNilpotent_fin_three (Group.isNilpotent_top.mp (htop ▸ hnil))
  exact ⟨⟨1, τ, by decide⟩, fun h ↦ hτ_not_F (Subgroup.pCore_le_fittingSubgroup h), hτ_not_F,
    fun hp ↦ hnot_nil hp.isNilpotent, hnot_nil⟩

/-- Zenkov witness on $\mathrm{Sym}(3)$: $A = \langle (0\;1) \rangle$ is abelian with
$A \not\le F(\mathrm{Sym}(3))$, whereas $A \cap (x A x^{-1}) = \bot \le F(\mathrm{Sym}(3))$ for
$x = (1\;2)$. -/
theorem Subgroup.zenkov_witness_perm_fin_three :
    let A : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
    let x : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    Nontrivial (Equiv.Perm (Fin 3)) ∧ IsMulCommutative A ∧
      ¬ (A ≤ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3))) ∧
      A ⊓ MulAut.conj x • A = ⊥ ∧
      A ⊓ MulAut.conj x • A ≤ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3)) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let x : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hnotF : ¬ (Subgroup.zpowers τ ≤ Subgroup.fittingSubgroup (Equiv.Perm (Fin 3))) := by
    intro hle; have hτF := hle (Subgroup.mem_zpowers τ)
    rw [Subgroup.fittingSubgroup_perm_fin_three, Equiv.Perm.mem_alternatingGroup] at hτF
    simp [τ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1)] at hτF
  have hinf : Subgroup.zpowers τ ⊓ MulAut.conj x • Subgroup.zpowers τ = ⊥ := by
    have hpow : ∀ r : ℤ, τ ^ r = 1 ∨ τ ^ r = τ := fun r ↦ by
      rw [← Int.mul_ediv_add_emod r 2, zpow_add, zpow_mul,
        show (τ ^ (2 : ℤ)) = 1 by decide, one_zpow, one_mul]
      rcases Int.emod_two_eq_zero_or_one r with h | h <;> simp [h]
    rw [← le_bot_iff]; intro σ ⟨hσA, hσxA⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (show σ ∈ Subgroup.zpowers τ from hσA)
    change τ ^ k ∈ MulAut.conj x • Subgroup.zpowers τ at hσxA
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
      MulAut.conj_apply] at hσxA
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (show x⁻¹ * τ ^ k * x ∈ Subgroup.zpowers τ from
      hσxA)
    rcases hpow k with hk | hk
    · exact Subgroup.mem_bot.mpr hk
    · rw [hk] at hm; rcases hpow m with hm1 | hm1
      · exact ((by decide : x⁻¹ * τ * x ≠ 1) (hm.symm.trans hm1)).elim
      · exact ((by decide : x⁻¹ * τ * x ≠ τ) (hm.symm.trans hm1)).elim
  exact ⟨⟨1, τ, by decide⟩, inferInstance, hnotF, hinf, hinf ▸ bot_le⟩

/-- Odd-order wreath-product core sharpness witness on $G = (\mathbb{Z}/3\mathbb{Z}) \wr C_3$:
$|G| = 81$ is odd, `Subgroup.wreathVanishingZero (Multiplicative (ZMod 3)) 3` is abelian with
trivial normal core $\bot$, yet every conjugate intersection $A \cap (x A x^{-1})$ has cardinality
at least $3$ and is strictly larger than $\mathrm{Core}_G(A) = \bot$. -/
theorem Subgroup.wreathVanishingZero_odd_order_sharpness_witness :
    let H₀ := Multiplicative (ZMod 3)
    let G := TauCeti.PermutationWreathProduct H₀ H₀ (ZMod 3)
    let A := Subgroup.wreathVanishingZero H₀ 3
    Nontrivial G ∧ Nat.card G = 81 ∧ Odd (Nat.card G) ∧ IsMulCommutative A ∧ A.normalCore = ⊥ ∧
      ∀ x : G, 3 ≤ Nat.card ↥(A ⊓ MulAut.conj x • A) ∧ A ⊓ MulAut.conj x • A ≠ A.normalCore := by
  let H₀ := Multiplicative (ZMod 3)
  let G := TauCeti.PermutationWreathProduct H₀ H₀ (ZMod 3)
  have hcardH₀ : Nat.card H₀ = 3 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 3
  have hcardG : Nat.card G = 81 := by
    rw [TauCeti.PermutationWreathProduct.card, hcardH₀, Nat.card_eq_fintype_card, ZMod.card 3]; rfl
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcardG]; omega)
  have : Nontrivial H₀ := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardH₀]; omega)
  refine ⟨Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardG]; omega), hcardG,
    by rw [hcardG]; exact ⟨40, rfl⟩, inferInstance, Subgroup.normalCore_wreathVanishingZero H₀ 3,
    fun x ↦ ⟨?_, Subgroup.ne_normalCore_inf_conj_wreathVanishingZero (H₀ := H₀) (n := 3) le_rfl x⟩⟩
  have h := Subgroup.natCard_iInf_conj_wreathVanishingZero_ge (H₀ := H₀) (n := 3)
    (by omega : 2 ≤ 3) ![1, x]
  rwa [iInf_pair_conj_eq, hcardH₀] at h

end ConcreteWitnesses
