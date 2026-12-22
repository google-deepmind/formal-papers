module

public import PaperLib.Combinatorics.CoxeterPoset.HigherBruhat.Realizable

import Mathlib.Data.Finset.Prod

/-!
# Ziegler's Isomorphism and the Manin--Schechtman Theorem

This module completes the correspondence between Manin--Schechtman higher Bruhat orders
`HigherBruhatOrder V k` and Ziegler's single-step inclusion posets `RealizableSet V (k + 1)`:

1. **Prefix characterization & commutation**:
   `HigherBruhat.isAdmissible_iff_forall_prefix_isRealizable`,
   `HigherBruhat.exists_elemEquiv_prefix`, `HigherBruhat.exists_elemEquiv_two_prefixes`, and
   `HigherBruhat.singleStepLE_of_prefixes`.
2. **Ziegler's surjectivity & poset isomorphism**: `HigherBruhat.invSet_surj`,
   `HigherBruhat.singleStep_flip`, and `HigherBruhat.zieglerOrderIso`.
3. **Manin--Schechtman structure theorem**: `HigherBruhat.rMin_le`, `HigherBruhat.le_rMax`,
   `HigherBruhat.covBy_iff_upwardFlip`, `HigherBruhat.MaxChain`, and
   `HigherBruhat.maninSchechtmanMaxChainEquiv`.

## References

* Daniel Hothem, *Extending higher Bruhat orders to non-longest words in $S_n$*,
  arXiv:2105.15181 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace HigherBruhat

section ZieglerCore

variable {α : Type*} [LinearOrder α]

/-! ### Prefix Characterization and Commuting to Prefixes -/

/-- Every initial segment (prefix) of an admissible order is realizable. -/
theorem isRealizable_of_isPrefixOf {V : Finset α} {m : ℕ} (ρ : AdmOrder V m)
    {J : Finset (Finset α)} (hpref : ρ.toFinsetOrder.IsPrefixOf J) : IsRealizable V m J := by
  intro X hX
  rcases ρ.admissible X hX with hlex | hanti
  · left; intro u v hu hv huv hvJ
    by_contra huJ
    exact ρ.lt_asymm (hlex hu hv huv) (hpref hvJ (packet_subset_powersetCard hX hu) huJ)
  · right; intro u v hu hv huv huJ
    by_contra hvJ
    exact ρ.lt_asymm (hanti hu hv huv) (hpref huJ (packet_subset_powersetCard hX hv) hvJ)

private lemma exists_min_in_packet {V : Finset α} {m : ℕ} (ρ : FinsetOrder (V.powersetCard m))
    {P : Finset (Finset α)} (hP : P ⊆ V.powersetCard m) (hPne : P.Nonempty) :
    ∃ u₀ ∈ P, ∀ v ∈ P, u₀ = v ∨ ρ.lt u₀ v := by
  classical
  have hl : (ρ.toList.filter (· ∈ P)) ≠ [] := by
    obtain ⟨x, hx⟩ := hPne
    intro heq
    have hm : x ∈ ρ.toList.filter (· ∈ P) := List.mem_filter.mpr
      ⟨(ρ.mem_toList_iff x).mpr (hP hx), decide_eq_true hx⟩
    rw [heq] at hm; simp at hm
  obtain ⟨u₀, t, hcons⟩ := List.exists_cons_of_ne_nil hl
  have hu0P : u₀ ∈ P := by
    have : u₀ ∈ ρ.toList.filter (· ∈ P) := hcons ▸ List.mem_cons_self
    exact of_decide_eq_true (List.mem_filter.mp this).2
  refine ⟨u₀, hu0P, fun v hvP ↦ ?_⟩
  by_cases heq : u₀ = v
  · exact Or.inl heq
  · right
    have hv : v ∈ ρ.toList.filter (· ∈ P) := List.mem_filter.mpr
      ⟨(ρ.mem_toList_iff v).mpr (hP hvP), decide_eq_true hvP⟩
    rw [hcons] at hv
    rcases List.mem_cons.mp hv with rfl | hvt
    · exact absurd rfl heq
    · rcases ρ.lt_trichotomous (hP hu0P) (hP hvP) with h | rfl | h
      · exact h
      · exact absurd rfl heq
      · have hpw : (ρ.toList.filter (· ∈ P)).Pairwise (fun a b ↦ ¬ ρ.lt b a) :=
          (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
            ρ.lt_asymm ⟨i, j, hi, hj, hij, rfl, rfl⟩).filter _
        rw [hcons] at hpw
        exact absurd h (List.rel_of_pairwise_cons hpw hvt)

/-- For `1 ≤ m`, a linear order on `V.powersetCard m` is admissible iff every initial segment
(prefix) is realizable. -/
theorem isAdmissible_iff_forall_prefix_isRealizable {V : Finset α} {m : ℕ} (_hm : 1 ≤ m)
    (ρ : FinsetOrder (V.powersetCard m)) :
    IsAdmissible V m ρ ↔
      ∀ J : Finset (Finset α), J ⊆ V.powersetCard m → ρ.IsPrefixOf J → IsRealizable V m J := by
  refine ⟨fun hadm J _ hpref ↦ isRealizable_of_isPrefixOf ⟨ρ, hadm⟩ hpref, fun hreal X hX ↦ ?_⟩
  classical
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hPne : (packet X m).Nonempty := Finset.card_pos.mp (by rw [card_packet hXc]; omega)
  obtain ⟨u₀, hu0P, hu0min⟩ := exists_min_in_packet ρ (packet_subset_powersetCard hX) hPne
  let initSeg : Finset α → Finset (Finset α) := fun z ↦
    (V.powersetCard m).filter fun w ↦ ρ.lt w z ∨ w = z
  have hinit_pref : ∀ z, ρ.IsPrefixOf (initSeg z) := fun z a b ha hbS hbnot ↦ by
    simp only [initSeg, Finset.mem_filter] at ha hbnot
    rcases ρ.lt_trichotomous ha.1 hbS with hlt | rfl | hgt
    · exact hlt
    · exact absurd ⟨hbS, ha.2⟩ hbnot
    · exact absurd ⟨hbS, ha.2.elim (fun haz ↦ Or.inl (ρ.lt_trans hgt haz))
        (fun heq ↦ Or.inl (heq ▸ hgt))⟩ hbnot
  have hinit_sub : ∀ z, initSeg z ⊆ V.powersetCard m := fun _ ↦ Finset.filter_subset _ _
  have hu0_seg : packet X m ∩ initSeg u₀ = {u₀} := by
    ext w; simp only [Finset.mem_inter, initSeg, Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hwP, _, h⟩ ↦ h.elim (fun hlt ↦ ?_) id, ?_⟩
    · rcases hu0min w hwP with rfl | hgt
      · exact absurd hlt (ρ.lt_irrefl _)
      · exact absurd hlt (ρ.lt_asymm hgt)
    · rintro rfl; exact ⟨hu0P, packet_subset_powersetCard hX hu0P, Or.inr rfl⟩
  rcases hreal (initSeg u₀) (hinit_sub u₀) (hinit_pref u₀) X hX with hlex0 | hanti0
  · left; intro a b ha hb hab
    have hu0_lex : ∀ w ∈ packet X m, w ≠ u₀ → lexLt u₀ w := fun w hw hne ↦ by
      rcases lexLt_trichotomous u₀ w with h | rfl | h
      · exact h
      · exact absurd rfl hne
      · exact absurd (hlex0 hw hu0P h
          (Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hu0P, Or.inr rfl⟩))
          fun hin ↦ hne (by
            have hm := Finset.mem_inter.mpr ⟨hw, hin⟩
            rw [hu0_seg] at hm; exact Finset.mem_singleton.mp hm)
    by_contra hba
    have hba' : ρ.lt b a := by
      rcases ρ.lt_trichotomous (packet_subset_powersetCard hX hb)
          (packet_subset_powersetCard hX ha) with h | heq | h
      · exact h
      · exact absurd (heq ▸ hab) (isStrictTotalOrder_lexLt.irrefl a)
      · exact absurd h hba
    have ha_ne_u0 : a ≠ u₀ := fun heq ↦ by
      subst heq
      rcases hu0min b hb with rfl | hlt
      · exact ρ.lt_irrefl _ hba'
      · exact ρ.lt_asymm hlt hba'
    have hconv := (isRealizable_iff_convex.mp
      (hreal (initSeg b) (hinit_sub b) (hinit_pref b)) X hX hu0P ha hb
      (hu0_lex a ha ha_ne_u0) hab).1
    have hu0_in : u₀ ∈ initSeg b := Finset.mem_filter.mpr
      ⟨packet_subset_powersetCard hX hu0P, (hu0min b hb).elim Or.inr Or.inl⟩
    have hb_in : b ∈ initSeg b :=
      Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hb, Or.inr rfl⟩
    have ha_in := Finset.mem_filter.mp (hconv ⟨hu0_in, hb_in⟩)
    exact ha_in.2.elim (ρ.lt_asymm hba') fun heq ↦
      isStrictTotalOrder_lexLt.irrefl a (heq ▸ hab)
  · right; intro a b ha hb hab
    have hu0_anti : ∀ w ∈ packet X m, w ≠ u₀ → lexLt w u₀ := fun w hw hne ↦ by
      rcases lexLt_trichotomous w u₀ with h | rfl | h
      · exact h
      · exact absurd rfl hne
      · exact absurd (hanti0 hu0P hw h
          (Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hu0P, Or.inr rfl⟩))
          fun hin ↦ hne (by
            have hm := Finset.mem_inter.mpr ⟨hw, hin⟩
            rw [hu0_seg] at hm; exact Finset.mem_singleton.mp hm)
    by_contra hab'
    have hab_r : ρ.lt a b := by
      rcases ρ.lt_trichotomous (packet_subset_powersetCard hX ha)
          (packet_subset_powersetCard hX hb) with h | heq | h
      · exact h
      · exact absurd (heq ▸ hab) (isStrictTotalOrder_lexLt.irrefl b)
      · exact absurd h hab'
    have hb_ne_u0 : b ≠ u₀ := fun heq ↦ by
      subst heq
      rcases hu0min a ha with rfl | hlt
      · exact ρ.lt_irrefl _ hab_r
      · exact ρ.lt_asymm hlt hab_r
    have hconv := (isRealizable_iff_convex.mp
      (hreal (initSeg a) (hinit_sub a) (hinit_pref a)) X hX ha hb hu0P
      hab (hu0_anti b hb hb_ne_u0)).1
    have ha_in : a ∈ initSeg a :=
      Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX ha, Or.inr rfl⟩
    have hu0_in : u₀ ∈ initSeg a := Finset.mem_filter.mpr
      ⟨packet_subset_powersetCard hX hu0P, (hu0min a ha).elim Or.inr Or.inl⟩
    have hb_in := Finset.mem_filter.mp (hconv ⟨ha_in, hu0_in⟩)
    exact hb_in.2.elim (ρ.lt_asymm hab_r) fun heq ↦
      isStrictTotalOrder_lexLt.irrefl a (heq.symm ▸ hab)

private noncomputable def prefDiscordCount {V : Finset α} {m : ℕ} (σ : AdmOrder V m)
    (J : Finset (Finset α)) : ℕ := by
  classical
  exact ((J ×ˢ (V.powersetCard m \ J)).filter fun p ↦ σ.lt p.2 p.1).card

private lemma mem_powersetCard_of_packet_ne {V : Finset α} {m : ℕ} {X a b : Finset α}
    (hXc : X.card = m + 1) (haS : a ∈ V.powersetCard m) (hbS : b ∈ V.powersetCard m)
    (hne : a ≠ b) (haX : a ∈ packet X m) (hbX : b ∈ packet X m) :
    X ∈ V.powersetCard (m + 1) := by
  have hlt : (a ∩ b).card < a.card := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq ↦ hne
      (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right)
        (by rw [(mem_packet.mp haX).2, (mem_packet.mp hbX).2]))⟩)
  have := Finset.card_union_add_card_inter a b
  have := Finset.card_le_card (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
  have heq : a ∪ b = X := Finset.eq_of_subset_of_card_le
    (Finset.union_subset (mem_packet.mp haX).1 (mem_packet.mp hbX).1)
    (by have ha' := (mem_packet.mp haX).2; have hb' := (mem_packet.mp hbX).2; omega)
  exact heq ▸ Finset.mem_powersetCard.mpr ⟨Finset.union_subset
    (Finset.mem_powersetCard.mp haS).1 (Finset.mem_powersetCard.mp hbS).1, heq ▸ hXc⟩

private lemma not_sharePacket_of_adj_prefix {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J : Finset (Finset α)} (hJ : IsRealizable V m J) (σ : AdmOrder V m)
    (hs : suffixPackets V m J ⊆ invSet σ) (hp : Disjoint (prefixPackets V m J) (invSet σ))
    {a b : Finset α} (haS : a ∈ V.powersetCard m) (hbS : b ∈ V.powersetCard m)
    (haJ : a ∉ J) (hbJ : b ∈ J) (hab : σ.lt a b) : ¬ SharePacket a b m := by
  rintro ⟨X, hXc, haX, hbX⟩
  have hXv := mem_powersetCard_of_packet_ne hXc haS hbS (fun e ↦ haJ (e ▸ hbJ)) haX hbX
  rcases packet_mem_cases hJ hXv with hXp | hXs | hXF | hX0
  · have hlt_lex : lexLt b a := by
      rcases lexLt_trichotomous b a with h | rfl | h
      · exact h
      · exact absurd hbJ haJ
      · exact absurd ((mem_prefixPackets.mp hXp).2.2.2 haX hbX h hbJ) haJ
    exact σ.lt_asymm hab ((not_mem_invSet_iff_forall hXv).mp
      (Finset.disjoint_left.mp hp hXp) hbX haX hlt_lex)
  · have hlt_lex : lexLt a b := by
      rcases lexLt_trichotomous a b with h | rfl | h
      · exact h
      · exact absurd hbJ haJ
      · exact absurd ((mem_suffixPackets.mp hXs).2.2.2 hbX haX h hbJ) haJ
    exact σ.lt_asymm hab ((mem_invSet_iff_forall hm hXv).mp (hs hXs) haX hbX hlt_lex)
  · exact haJ ((mem_fullPackets.mp hXF).2 haX)
  · exact Finset.disjoint_left.mp (mem_emptyPackets.mp hX0).2 hbX hbJ

private lemma exists_elemEquiv_prefix_preserving {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J J' : Finset (Finset α)} (hJJ' : J ⊆ J') (hJsub : J ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) (σ : AdmOrder V m) (hpref' : σ.toFinsetOrder.IsPrefixOf J')
    (hs : suffixPackets V m J ⊆ invSet σ) (hp : Disjoint (prefixPackets V m J) (invSet σ)) :
    ∃ σ' : AdmOrder V m, ElemEquiv σ σ' ∧
      σ'.toFinsetOrder.IsPrefixOf J ∧ σ'.toFinsetOrder.IsPrefixOf J' := by
  suffices h : ∀ n : ℕ, ∀ τ : AdmOrder V m, prefDiscordCount τ J = n →
      τ.toFinsetOrder.IsPrefixOf J' → suffixPackets V m J ⊆ invSet τ →
      Disjoint (prefixPackets V m J) (invSet τ) →
      ∃ σ' : AdmOrder V m, ElemEquiv τ σ' ∧
        σ'.toFinsetOrder.IsPrefixOf J ∧ σ'.toFinsetOrder.IsPrefixOf J' from
    h (prefDiscordCount σ J) σ rfl hpref' hs hp
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro τ hn hτ' hτs hτp
    by_cases hpref : τ.toFinsetOrder.IsPrefixOf J
    · exact ⟨τ, elemEquiv_refl τ, hpref, hτ'⟩
    · have hex : ∃ a ∈ V.powersetCard m, ∃ b ∈ V.powersetCard m, a ∉ J ∧ b ∈ J ∧ τ.lt a b := by
        by_contra hno; push Not at hno
        apply hpref; intro b a hb haS hanot
        rcases τ.lt_trichotomous (hJsub hb) haS with hlt | rfl | hgt
        · exact hlt
        · exact absurd hb hanot
        · exact absurd hgt (hno a haS b (hJsub hb) hanot hb)
      obtain ⟨pre, suf, a, b, hsplit, haJ, hbJ⟩ :=
        τ.toFinsetOrder.exists_adj_pred_discord (· ∈ J) hex
      have haS := (τ.toFinsetOrder.mem_toList_iff a).mp (by rw [hsplit]; simp)
      have hbS := (τ.toFinsetOrder.mem_toList_iff b).mp (by rw [hsplit]; simp)
      have hab : τ.lt a b := ⟨pre.length, pre.length + 1, by simp [hsplit], by simp [hsplit],
        by omega, by simp [hsplit], by simp [hsplit]⟩
      have hns := not_sharePacket_of_adj_prefix hm hJ τ hτs hτp haS hbS haJ hbJ hab
      let τ' := τ.swapAdj hsplit hns
      have he1 : ElemEquivOne τ τ' := ⟨pre, suf, a, b, hsplit, rfl, hns⟩
      have hτ'_pref : τ'.toFinsetOrder.IsPrefixOf J' := by
        intro u v hu hvS hvnot
        change (τ.toFinsetOrder.swapAdj hsplit).lt u v
        rw [τ.toFinsetOrder.lt_swapAdj_iff hsplit]
        refine Or.inl ⟨hτ' hu hvS hvnot, ?_⟩
        rintro ⟨rfl, rfl⟩
        exact hvnot (hJJ' hbJ)
      have hinv_eq := invSet_eq_of_elemEquivOne he1
      have hlt_card : prefDiscordCount τ' J < n := by
        classical
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun ⟨u, v⟩ hp' ↦ ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hp' ⊢
          rcases (τ.toFinsetOrder.lt_swapAdj_iff hsplit (x := v) (y := u)).mp hp'.2 with
            ⟨hvu, _⟩ | ⟨rfl, rfl⟩
          · exact ⟨hp'.1, hvu⟩
          · exact absurd hbJ hp'.1.2.2
        · intro heq_s
          have hmem : (b, a) ∈ (J ×ˢ (V.powersetCard m \ J)).filter fun p ↦ τ.lt p.2 p.1 := by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
            exact ⟨⟨hbJ, haS, haJ⟩, hab⟩
          rw [← heq_s, Finset.mem_filter] at hmem
          rcases (τ.toFinsetOrder.lt_swapAdj_iff hsplit (x := a) (y := b)).mp hmem.2 with
            ⟨_, hnot⟩ | ⟨rfl, _⟩
          · exact hnot ⟨rfl, rfl⟩
          · exact τ.lt_irrefl a hab
      obtain ⟨σ', heq', hp1, hp2⟩ :=
        ih _ hlt_card τ' rfl hτ'_pref (hinv_eq ▸ hτs) (hinv_eq ▸ hτp)
      exact ⟨σ', elemEquiv_trans (Relation.ReflTransGen.single he1) heq', hp1, hp2⟩

/-- Any admissible `m`-order satisfying `J_s ⊆ Inv(σ)` and `Disjoint J_p (Inv σ)` is elementary
equivalent to one having `J` as a prefix. -/
theorem exists_elemEquiv_prefix {V : Finset α} {m : ℕ} (hm : 1 ≤ m) {J : Finset (Finset α)}
    (hJsub : J ⊆ V.powersetCard m) (hJ : IsRealizable V m J) (σ : AdmOrder V m)
    (hs : suffixPackets V m J ⊆ invSet σ) (hp : Disjoint (prefixPackets V m J) (invSet σ)) :
    ∃ σ' : AdmOrder V m, ElemEquiv σ σ' ∧ σ'.toFinsetOrder.IsPrefixOf J := by
  obtain ⟨σ', heq, hp1, _⟩ := exists_elemEquiv_prefix_preserving hm hJsub hJsub hJ σ
    (fun _ _ _ hb hbn ↦ absurd hb hbn) hs hp
  exact ⟨σ', heq, hp1⟩

/-- If `J ⊆ J'` are realizable `m`-sets and `σ` satisfies the prefix inversion bounds for both,
then `σ` is elementary equivalent to an admissible `m`-order having both `J` and `J'` as
prefixes. -/
theorem exists_elemEquiv_two_prefixes {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J J' : Finset (Finset α)} (hJJ' : J ⊆ J') (hJ'sub : J' ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) (hJ' : IsRealizable V m J') (σ : AdmOrder V m)
    (hs : suffixPackets V m J ⊆ invSet σ) (hs' : suffixPackets V m J' ⊆ invSet σ)
    (hp : Disjoint (prefixPackets V m J) (invSet σ))
    (hp' : Disjoint (prefixPackets V m J') (invSet σ)) :
    ∃ σ' : AdmOrder V m, ElemEquiv σ σ' ∧
      σ'.toFinsetOrder.IsPrefixOf J ∧ σ'.toFinsetOrder.IsPrefixOf J' := by
  obtain ⟨σ₁, heq1, hpref'⟩ := exists_elemEquiv_prefix hm hJ'sub hJ' σ hs' hp'
  have hinv := invSet_eq_of_elemEquiv heq1
  obtain ⟨σ₂, heq2, hp1, hp2⟩ := exists_elemEquiv_prefix_preserving hm hJJ' (hJJ'.trans hJ'sub)
    hJ σ₁ hpref' (hinv ▸ hs) (hinv ▸ hp)
  exact ⟨σ₂, elemEquiv_trans heq1 heq2, hp1, hp2⟩

/-- If `J ⊆ J'` are both prefixes of the same admissible `m`-order, then `J ≤ J'` in the
single-step inclusion order on `RealizableSet V m`. -/
theorem singleStepLE_of_prefixes {V : Finset α} {m : ℕ} {J J' : Finset (Finset α)}
    (hJJ' : J ⊆ J') (hJ'sub : J' ⊆ V.powersetCard m) (σ : AdmOrder V m)
    (h1 : σ.toFinsetOrder.IsPrefixOf J) (h2 : σ.toFinsetOrder.IsPrefixOf J') :
    SingleStepLE ⟨J, hJJ'.trans hJ'sub, isRealizable_of_isPrefixOf σ h1⟩
      ⟨J', hJ'sub, isRealizable_of_isPrefixOf σ h2⟩ := by
  classical
  suffices h : ∀ n : ℕ, ∀ A : Finset (Finset α), (hAJ : A ⊆ J') → (J' \ A).card = n →
      (hApref : σ.toFinsetOrder.IsPrefixOf A) →
      SingleStepLE ⟨A, hAJ.trans hJ'sub, isRealizable_of_isPrefixOf σ hApref⟩
        ⟨J', hJ'sub, isRealizable_of_isPrefixOf σ h2⟩ from
    h (J' \ J).card J hJJ' rfl h1
  intro n; induction n with
  | zero =>
    intro A hAJ h0 hApref
    have heq : A = J' := Finset.Subset.antisymm hAJ
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0))
    subst heq; exact singleStepLE_refl _
  | succ n ih =>
    intro A hAJ hcard hApref
    have hne : (J' \ A).Nonempty := Finset.card_pos.mp (by omega)
    have hlne : (σ.toFinsetOrder.toList.filter (· ∈ J' \ A)) ≠ [] := by
      obtain ⟨x, hx⟩ := hne
      intro heq
      have hm : x ∈ σ.toFinsetOrder.toList.filter (· ∈ J' \ A) := List.mem_filter.mpr
        ⟨(σ.toFinsetOrder.mem_toList_iff x).mpr (hJ'sub (Finset.mem_sdiff.mp hx).1),
          decide_eq_true hx⟩
      rw [heq] at hm; simp at hm
    obtain ⟨x, t, hxcons⟩ := List.exists_cons_of_ne_nil hlne
    have hxsdiff : x ∈ J' \ A := by
      have : x ∈ σ.toFinsetOrder.toList.filter (· ∈ J' \ A) := hxcons ▸ List.mem_cons_self
      exact of_decide_eq_true (List.mem_filter.mp this).2
    have hxJ' := (Finset.mem_sdiff.mp hxsdiff).1
    have hxnotA := (Finset.mem_sdiff.mp hxsdiff).2
    have hpref1 : σ.toFinsetOrder.IsPrefixOf (insert x A) := fun u v hu hvS hvnot ↦ by
      rw [Finset.mem_insert] at hu hvnot
      rcases hu with rfl | huA
      · by_cases hvJ' : v ∈ J'
        · have hvsdiff : v ∈ J' \ A := Finset.mem_sdiff.mpr ⟨hvJ', fun h ↦ hvnot (Or.inr h)⟩
          have hv : v ∈ σ.toFinsetOrder.toList.filter (· ∈ J' \ A) := List.mem_filter.mpr
            ⟨(σ.toFinsetOrder.mem_toList_iff v).mpr hvS, decide_eq_true hvsdiff⟩
          rw [hxcons] at hv
          rcases List.mem_cons.mp hv with rfl | hvt
          · exact absurd rfl (fun h ↦ hvnot (Or.inl h))
          · rcases σ.lt_trichotomous (hJ'sub hxJ') hvS with hlt | rfl | hgt
            · exact hlt
            · exact absurd rfl (fun h ↦ hvnot (Or.inl h))
            · have hpw : (σ.toFinsetOrder.toList.filter (· ∈ J' \ A)).Pairwise
                  (fun a b ↦ ¬ σ.lt b a) :=
                (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦
                  σ.lt_asymm ⟨i, j, hi, hj, hij, rfl, rfl⟩).filter _
              rw [hxcons] at hpw
              exact absurd hgt (List.rel_of_pairwise_cons hpw hvt)
        · exact h2 hxJ' hvS hvJ'
      · exact hApref huA hvS fun h ↦ hvnot (Or.inr h)
    have hstep : SingleStepCov ⟨A, hAJ.trans hJ'sub, isRealizable_of_isPrefixOf σ hApref⟩
        ⟨insert x A, (Finset.insert_subset hxJ' hAJ).trans hJ'sub,
          isRealizable_of_isPrefixOf σ hpref1⟩ :=
      ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hxnotA⟩
    have hcard1 : (J' \ insert x A).card = n := by
      have heq : J' \ A = insert x (J' \ insert x A) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases hy : y = x <;> simp_all
      have hxnot : x ∉ J' \ insert x A := fun h ↦
        (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
      have hcard' := congrArg Finset.card heq
      rw [hcard, Finset.card_insert_of_notMem hxnot] at hcard'
      omega
    exact Relation.ReflTransGen.head hstep
      (ih (insert x A) (Finset.insert_subset hxJ' hAJ) hcard1 hpref1)

/-! ### Ziegler's Surjectivity and Poset Isomorphism -/

private lemma packet_insert_max_eq {V : Finset α} {k : ℕ} (hVne : V.Nonempty)
    {X : Finset α} (hX : X ∈ (V.erase (V.max' hVne)).powersetCard (k + 1)) :
    let vmax := V.max' hVne
    let Y := insert vmax X
    (Y ∈ V.powersetCard (k + 2) ∧ Y.erase vmax = X ∧ vmax ∉ X) ∧
    (∀ K ∈ packet X k, insert vmax K ∈ packet Y (k + 1) ∧ vmax ∉ K ∧ lexLt X (insert vmax K)) ∧
    (∀ Z ∈ packet Y (k + 1), Z = X ∨ ∃ K ∈ packet X k, Z = insert vmax K) := by
  intro vmax Y
  have hXV' := (Finset.mem_powersetCard.mp hX).1
  have hXc := (Finset.mem_powersetCard.mp hX).2
  have hvmax_nX : vmax ∉ X := fun h ↦ (Finset.mem_erase.mp (hXV' h)).1 rfl
  have hYv : Y ∈ V.powersetCard (k + 2) := Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset (Finset.max'_mem V hVne) (hXV'.trans (Finset.erase_subset _ _)),
      by rw [Finset.card_insert_of_notMem hvmax_nX, hXc]⟩
  have hYerase : Y.erase vmax = X := Finset.erase_insert hvmax_nX
  refine ⟨⟨hYv, hYerase, hvmax_nX⟩, ?_, ?_⟩
  · intro K hKP
    obtain ⟨x, hx, rfl⟩ := eq_erase_of_mem_packet hXc hKP
    have hx_ne : x ≠ vmax := fun e ↦ hvmax_nX (e ▸ hx)
    have hx_lt : x < vmax := lt_of_le_of_ne (Finset.le_max' V x
      (Finset.erase_subset _ _ (hXV' hx))) hx_ne
    have hins : insert vmax (X.erase x) = Y.erase x := by
      ext z; simp only [Finset.mem_insert, Finset.mem_erase, Y]; aesop
    refine ⟨hins ▸ mem_packet_erase
        (Finset.mem_powersetCard.mp hYv).2 (Finset.mem_insert_of_mem hx),
      fun h ↦ hvmax_nX (Finset.erase_subset _ _ h), ?_⟩
    rw [hins, ← hYerase]
    exact (erase_lexLt_erase_iff (Finset.mem_insert_self vmax X)
      (Finset.mem_insert_of_mem hx)).mpr hx_lt
  · intro Z hZP
    obtain ⟨z, hz, rfl⟩ := eq_erase_of_mem_packet (Finset.mem_powersetCard.mp hYv).2 hZP
    rcases Finset.mem_insert.mp hz with rfl | hzX
    · exact Or.inl hYerase
    · refine Or.inr ⟨X.erase z, mem_packet_erase hXc hzX, ?_⟩
      have hz_ne : z ≠ vmax := fun e ↦ hvmax_nX (e ▸ hzX)
      ext w; simp only [Finset.mem_erase, Finset.mem_insert, Y]; aesop

/-- Surjectivity of `invSet` onto realizable `(k + 1)`-sets (for `1 ≤ k`). -/
theorem invSet_surj {V : Finset α} {k : ℕ} (hk : 1 ≤ k) {U : Finset (Finset α)}
    (hUsub : U ⊆ V.powersetCard (k + 1)) (hU : IsRealizable V (k + 1) U) :
    ∃ ρ : AdmOrder V k, invSet ρ = U := by
  classical
  suffices h : ∀ n : ℕ, ∀ (V : Finset α) (k : ℕ), V.card = n → 1 ≤ k →
      ∀ U ⊆ V.powersetCard (k + 1), IsRealizable V (k + 1) U →
      ∃ ρ : AdmOrder V k, invSet ρ = U from
    h V.card V k rfl hk U hUsub hU
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V k hn hk U hUsub hU
    by_cases hle : V.card ≤ k
    · have hemp : V.powersetCard (k + 1) = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
      have hU0 : U = ∅ := Finset.subset_empty.mp (hemp ▸ hUsub)
      exact ⟨AdmOrder.lex V k, (invSet_lex V k).trans hU0.symm⟩
    · by_cases heq1 : V.card = k + 1
      · have hself : V.powersetCard (k + 1) = {V} := by
          rw [← heq1]; exact Finset.powersetCard_self V
        by_cases hVin : V ∈ U
        · have heqU : U = V.powersetCard (k + 1) :=
            Finset.Subset.antisymm hUsub (hself ▸ Finset.singleton_subset_iff.mpr hVin)
          exact ⟨AdmOrder.anti V k, (invSet_anti V hk).trans heqU.symm⟩
        · have heqU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Z hZ ↦
            hVin ((Finset.mem_singleton.mp (hself ▸ hUsub hZ)) ▸ hZ)
          exact ⟨AdmOrder.lex V k, (invSet_lex V k).trans heqU.symm⟩
      · have hk2 : k + 2 ≤ V.card := by omega
        have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
        let vmax := V.max' hVne
        let V' := V.erase vmax
        have hV'lt : V'.card < n := hn ▸ Finset.card_erase_lt_of_mem (Finset.max'_mem V hVne)
        let 𝒜 := V'.powersetCard k
        let ℬ := (V.powersetCard k).filter (vmax ∈ ·)
        let U₁ := U.filter (vmax ∉ ·)
        let U₂ := 𝒜.filter fun K ↦ insert vmax K ∈ U
        have hU1sub : U₁ ⊆ V'.powersetCard (k + 1) := fun X hX ↦ by
          rw [Finset.mem_filter] at hX
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_erase.mpr
            ⟨(Finset.mem_powersetCard.mp (hUsub hX.1)).1, hX.2⟩,
            (Finset.mem_powersetCard.mp (hUsub hX.1)).2⟩
        have hU1real : IsRealizable V' (k + 1) U₁ := fun Y hY ↦ by
          have hYv : Y ∈ V.powersetCard (k + 2) := Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp hY).1.trans (Finset.erase_subset _ _),
              (Finset.mem_powersetCard.mp hY).2⟩
          have hvmax_nY : vmax ∉ Y := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hY).1 h)).1 rfl
          have hiff : ∀ {Z}, Z ∈ packet Y (k + 1) → (Z ∈ U₁ ↔ Z ∈ U) := fun {Z} hZ ↦ by
            simp only [U₁, Finset.mem_filter, and_iff_left_iff_imp]
            exact fun _ hmem ↦ hvmax_nY ((mem_packet.mp hZ).1 hmem)
          exact (hU Y hYv).elim
            (fun hp ↦ Or.inl fun u v hu hv huv hv1 ↦ (hiff hu).mpr
              (hp hu hv huv ((hiff hv).mp hv1)))
            (fun hs ↦ Or.inr fun u v hu hv huv hu1 ↦ (hiff hv).mpr
              (hs hu hv huv ((hiff hu).mp hu1)))
        have hU2sub : U₂ ⊆ 𝒜 := Finset.filter_subset _ _
        have hU2props : IsRealizable V' k U₂ ∧ suffixPackets V' k (𝒜 \ U₂) ⊆ U₁ ∧
            Disjoint (prefixPackets V' k (𝒜 \ U₂)) U₁ := by
          have hreal2 : IsRealizable V' k U₂ := fun X hX ↦ by
            obtain ⟨⟨hYv, _, _⟩, hK, _⟩ := packet_insert_max_eq hVne hX
            rcases hU (insert vmax X) hYv with hpY | hsY
            · left; intro K₁ K₂ hK1 hK2 hlt hK2U
              obtain ⟨hP1, hnv1, _⟩ := hK K₁ hK1
              obtain ⟨hP2, hnv2, _⟩ := hK K₂ hK2
              exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hK1,
                hpY hP1 hP2 ((insert_lexLt_insert_iff hnv1 hnv2).mpr hlt)
                  (Finset.mem_filter.mp hK2U).2⟩
            · right; intro K₁ K₂ hK1 hK2 hlt hK1U
              obtain ⟨hP1, hnv1, _⟩ := hK K₁ hK1
              obtain ⟨hP2, hnv2, _⟩ := hK K₂ hK2
              exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hK2,
                hsY hP1 hP2 ((insert_lexLt_insert_iff hnv1 hnv2).mpr hlt)
                  (Finset.mem_filter.mp hK1U).2⟩
          refine ⟨hreal2, ?_, ?_⟩
          · intro X hXs; rw [suffixPackets_sdiff, mem_prefixPackets] at hXs
            obtain ⟨hXv, ⟨K, hKu⟩, ⟨K', hK'⟩, hpref2⟩ := hXs
            rw [Finset.mem_inter] at hKu
            obtain ⟨⟨hYv, hYerase, hvmax_nX⟩, hK, _⟩ := packet_insert_max_eq hVne hXv
            have hXP : X ∈ packet (insert vmax X) (k + 1) := by
              have h0 := mem_packet_erase
                (Finset.mem_powersetCard.mp hYv).2 (Finset.mem_insert_self _ _)
              rwa [show (insert (V.max' hVne) X).erase (V.max' hVne) = X from hYerase] at h0
            obtain ⟨hKP, _, hXlt⟩ := hK K hKu.1
            rcases hU (insert vmax X) hYv with hpY | hsY
            · exact Finset.mem_filter.mpr
                ⟨hpY hXP hKP hXlt (Finset.mem_filter.mp hKu.2).2, hvmax_nX⟩
            · exfalso
              refine not_isLexPrefix_and_isLexSuffix ⟨K, Finset.mem_inter.mpr hKu⟩ ⟨K', hK'⟩
                ⟨hpref2, fun K₁ K₂ h1 h2 hlt h1U ↦ ?_⟩
              obtain ⟨hP1, hnv1, _⟩ := hK K₁ h1
              obtain ⟨hP2, hnv2, _⟩ := hK K₂ h2
              exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hXv h2,
                hsY hP1 hP2 ((insert_lexLt_insert_iff hnv1 hnv2).mpr hlt)
                  (Finset.mem_filter.mp h1U).2⟩
          · rw [Finset.disjoint_left]; intro X hXp hXU1
            rw [prefixPackets_sdiff, mem_suffixPackets] at hXp
            obtain ⟨hXv, ⟨K, hKu⟩, ⟨K', hK'⟩, hsuf2⟩ := hXp
            rw [Finset.mem_sdiff] at hK'
            obtain ⟨⟨hYv, hYerase, _⟩, hK, _⟩ := packet_insert_max_eq hVne hXv
            have hXP : X ∈ packet (insert vmax X) (k + 1) := by
              have h0 := mem_packet_erase
                (Finset.mem_powersetCard.mp hYv).2 (Finset.mem_insert_self _ _)
              rwa [show (insert (V.max' hVne) X).erase (V.max' hVne) = X from hYerase] at h0
            obtain ⟨hK'P, _, hXlt⟩ := hK K' hK'.1
            rcases hU (insert vmax X) hYv with hpY | hsY
            · refine not_isLexPrefix_and_isLexSuffix ⟨K, hKu⟩ ⟨K', Finset.mem_sdiff.mpr hK'⟩
                ⟨fun K₁ K₂ h1 h2 hlt h2U ↦ ?_, hsuf2⟩
              obtain ⟨hP1, hnv1, _⟩ := hK K₁ h1
              obtain ⟨hP2, hnv2, _⟩ := hK K₂ h2
              exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hXv h1,
                hpY hP1 hP2 ((insert_lexLt_insert_iff hnv1 hnv2).mpr hlt)
                  (Finset.mem_filter.mp h2U).2⟩
            · exact hK'.2 (Finset.mem_filter.mpr ⟨packet_subset_powersetCard hXv hK'.1,
                hsY hXP hK'P hXlt (Finset.mem_filter.mp hXU1).1⟩)
        obtain ⟨ρ₁, hρ₁⟩ := ih V'.card hV'lt V' k rfl hk U₁ hU1sub hU1real
        obtain ⟨ρ₁', heq1, hpref1⟩ := exists_elemEquiv_prefix hk Finset.sdiff_subset
          (isRealizable_sdiff_iff.mpr hU2props.1) ρ₁ (hρ₁ ▸ hU2props.2.1) (hρ₁ ▸ hU2props.2.2)
        have hinv1' : invSet ρ₁' = U₁ := (invSet_eq_of_elemEquiv heq1).symm.trans hρ₁
        have hB_props : ∃ rℬ : Finset α → Finset α → Prop,
            (∀ A ∈ ℬ, ¬ rℬ A A) ∧
            (∀ A ∈ ℬ, ∀ B ∈ ℬ, ∀ C ∈ ℬ, rℬ A B → rℬ B C → rℬ A C) ∧
            (∀ A ∈ ℬ, ∀ B ∈ ℬ, A ≠ B → rℬ A B ∨ rℬ B A) ∧
            (∀ T ∈ 𝒜,
              ((T ∉ U₂ → ∀ A B, A ∈ packet T (k - 1) → B ∈ packet T (k - 1) →
                  lexLt A B → rℬ (insert vmax A) (insert vmax B)) ∧
               (T ∈ U₂ → ∀ A B, A ∈ packet T (k - 1) → B ∈ packet T (k - 1) →
                  lexLt A B → rℬ (insert vmax B) (insert vmax A)))) := by
          rcases Nat.eq_or_lt_of_le hk with rfl | hkgt
          · refine ⟨fun _ _ ↦ False, fun _ _ h ↦ h, fun _ _ _ _ _ _ h _ ↦ h, fun A hA B hB hne ↦ ?_,
              fun T _ ↦ ⟨fun _ A B hA hB hlt ↦ ?_, fun _ A B hA hB hlt ↦ ?_⟩⟩
            · exfalso; apply hne
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hA hB
              have hA1 := Finset.card_eq_one.mp hA.1.2
              have hB1 := Finset.card_eq_one.mp hB.1.2
              obtain ⟨x, rfl⟩ := hA1; obtain ⟨y, rfl⟩ := hB1
              simp only [Finset.mem_singleton] at hA hB; rw [← hA.2, ← hB.2]
            · rw [mem_packet, Nat.sub_self] at hA hB
              rw [Finset.card_eq_zero.mp hA.2, Finset.card_eq_zero.mp hB.2] at hlt
              exact absurd hlt (isStrictTotalOrder_lexLt.irrefl _)
            · rw [mem_packet, Nat.sub_self] at hA hB
              rw [Finset.card_eq_zero.mp hA.2, Finset.card_eq_zero.mp hB.2] at hlt
              exact absurd hlt (isStrictTotalOrder_lexLt.irrefl _)
          · have hk1 : 1 ≤ k - 1 := by omega
            have hU2_pow : U₂ ⊆ V'.powersetCard ((k - 1) + 1) := by
              rwa [Nat.sub_add_cancel hk]
            have hU2_real : IsRealizable V' ((k - 1) + 1) U₂ := by
              rw [Nat.sub_add_cancel hk]; exact hU2props.1
            obtain ⟨ρ₂, hρ₂⟩ := ih V'.card hV'lt V' (k - 1) rfl hk1 U₂ hU2_pow hU2_real
            refine ⟨fun A B ↦ ρ₂.lt (A.erase vmax) (B.erase vmax),
              fun A _ h ↦ ρ₂.lt_irrefl _ h,
              fun A _ B _ C _ h1 h2 ↦ ρ₂.lt_trans h1 h2,
              fun A hA B hB hne ↦ ?_, fun T hT ↦ ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powersetCard] at hA hB
              have hA' : A.erase vmax ∈ V'.powersetCard (k - 1) := Finset.mem_powersetCard.mpr
                ⟨Finset.erase_subset_erase _ hA.1.1, by rw [Finset.card_erase_of_mem hA.2, hA.1.2]⟩
              have hB' : B.erase vmax ∈ V'.powersetCard (k - 1) := Finset.mem_powersetCard.mpr
                ⟨Finset.erase_subset_erase _ hB.1.1, by rw [Finset.card_erase_of_mem hB.2, hB.1.2]⟩
              rcases ρ₂.lt_trichotomous hA' hB' with h | heq | h
              · exact Or.inl h
              · exact absurd
                  (by rw [← Finset.insert_erase hA.2, ← Finset.insert_erase hB.2, heq]) hne
              · exact Or.inr h
            · have hTv : T ∈ V'.powersetCard ((k - 1) + 1) := by rwa [Nat.sub_add_cancel hk]
              have hvmax_nT : vmax ∉ T := fun h ↦
                (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
              constructor
              · intro hnot A B hA hB hlt
                have hnA : vmax ∉ A := fun h ↦ hvmax_nT ((mem_packet.mp hA).1 h)
                have hnB : vmax ∉ B := fun h ↦ hvmax_nT ((mem_packet.mp hB).1 h)
                rw [Finset.erase_insert hnA, Finset.erase_insert hnB]
                exact (not_mem_invSet_iff_forall hTv).mp (hρ₂ ▸ hnot) hA hB hlt
              · intro hmem A B hA hB hlt
                have hnA : vmax ∉ A := fun h ↦ hvmax_nT ((mem_packet.mp hA).1 h)
                have hnB : vmax ∉ B := fun h ↦ hvmax_nT ((mem_packet.mp hB).1 h)
                rw [Finset.erase_insert hnB, Finset.erase_insert hnA]
                exact (mem_invSet_iff_forall hk1 hTv).mp (hρ₂ ▸ hmem) hA hB hlt
        obtain ⟨rℬ, hrB_ir, hrB_tr, hrB_tot, hrB_pkt⟩ := hB_props
        let tier : Finset α → ℕ := fun S ↦
          if S ∈ 𝒜 \ U₂ then 0 else if S ∈ ℬ then 1 else 2
        let r : Finset α → Finset α → Prop := fun A B ↦
          tier A < tier B ∨ (tier A = tier B ∧ ((A ∈ 𝒜 ∧ ρ₁'.lt A B) ∨ (A ∈ ℬ ∧ rℬ A B)))
        have hAB_disj : Disjoint 𝒜 ℬ := Finset.disjoint_left.mpr fun S hSA hSB ↦
          (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hSA).1
            (Finset.mem_filter.mp hSB).2)).1 rfl
        have htierA : ∀ {S}, S ∈ 𝒜 → tier S = if S ∈ U₂ then 2 else 0 := fun {S} hS ↦ by
          have hSnB : S ∉ ℬ := Finset.disjoint_left.mp hAB_disj hS
          dsimp only [tier]
          by_cases hSU : S ∈ U₂
          · have hns : S ∉ 𝒜 \ U₂ := fun h ↦ (Finset.mem_sdiff.mp h).2 hSU
            simp only [hns, hSnB, hSU, ↓reduceIte]
          · have hs : S ∈ 𝒜 \ U₂ := Finset.mem_sdiff.mpr ⟨hS, hSU⟩
            simp only [hs, hSU, ↓reduceIte]
        have htierB : ∀ {S}, S ∈ ℬ → tier S = 1 := fun {S} hS ↦ by
          have hns : S ∉ 𝒜 \ U₂ := fun h ↦
            Finset.disjoint_left.mp hAB_disj (Finset.mem_sdiff.mp h).1 hS
          dsimp only [tier]; simp only [hns, hS, ↓reduceIte]
        have hpart : ∀ S ∈ V.powersetCard k, S ∈ 𝒜 ∨ S ∈ ℬ := fun S hS ↦ by
          by_cases hm : vmax ∈ S
          · exact Or.inr (Finset.mem_filter.mpr ⟨hS, hm⟩)
          · exact Or.inl (Finset.mem_powersetCard.mpr
              ⟨Finset.subset_erase.mpr ⟨(Finset.mem_powersetCard.mp hS).1, hm⟩,
                (Finset.mem_powersetCard.mp hS).2⟩)
        let fo : FinsetOrder (V.powersetCard k) := FinsetOrder.ofStrictTotalOn (V.powersetCard k) r
          (fun a _ h ↦ h.elim (fun hl ↦ lt_irrefl _ hl)
            (fun ⟨_, h'⟩ ↦ h'.elim (fun ⟨_, hl⟩ ↦ ρ₁'.lt_irrefl _ hl)
              (fun ⟨haB, hl⟩ ↦ hrB_ir a haB hl)))
          (fun a ha b hb c hc hab hbc ↦ by
            rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
            · exact Or.inl (lt_trans h1 h2)
            · exact Or.inl (he2 ▸ h1)
            · exact Or.inl (he1 ▸ h2)
            · refine Or.inr ⟨he1.trans he2, ?_⟩
              rcases h1 with ⟨haA, h1'⟩ | ⟨haB, h1'⟩ <;>
                rcases h2 with ⟨hbA, h2'⟩ | ⟨hbB, h2'⟩
              · exact Or.inl ⟨haA, ρ₁'.lt_trans h1' h2'⟩
              · exfalso
                rw [htierA haA, htierB hbB] at he1
                split_ifs at he1; omega
              · exfalso
                rw [htierB haB, htierA hbA] at he1
                split_ifs at he1; omega
              · have hcB : c ∈ ℬ := by
                  rcases hpart c hc with hcA | hcB
                  · exfalso; rw [htierB hbB, htierA hcA] at he2; split_ifs at he2; omega
                  · exact hcB
                exact Or.inr ⟨haB, hrB_tr a haB b hbB c hcB h1' h2'⟩)
          (fun a ha b hb hne ↦ by
            rcases lt_trichotomy (tier a) (tier b) with h | he | h
            · exact Or.inl (Or.inl h)
            · rcases hpart a ha with haA | haB <;> rcases hpart b hb with hbA | hbB
              · rcases ρ₁'.lt_trichotomous haA hbA with hl | rfl | hl
                · exact Or.inl (Or.inr ⟨he, Or.inl ⟨haA, hl⟩⟩)
                · exact absurd rfl hne
                · exact Or.inr (Or.inr ⟨he.symm, Or.inl ⟨hbA, hl⟩⟩)
              · exfalso; rw [htierA haA, htierB hbB] at he; split_ifs at he; omega
              · exfalso; rw [htierB haB, htierA hbA] at he; split_ifs at he; omega
              · rcases hrB_tot a haB b hbB hne with hl | hl
                · exact Or.inl (Or.inr ⟨he, Or.inr ⟨haB, hl⟩⟩)
                · exact Or.inr (Or.inr ⟨he.symm, Or.inr ⟨hbB, hl⟩⟩)
            · exact Or.inr (Or.inl h))
        have hfo_iff : ∀ {A B}, A ∈ V.powersetCard k → B ∈ V.powersetCard k → (fo.lt A B ↔ r A B) :=
          fun ha hb ↦ by
            dsimp only [fo]; rw [FinsetOrder.lt_ofStrictTotalOn_iff]
            exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩
        have hfo_A : ∀ {A B}, A ∈ 𝒜 → B ∈ 𝒜 → (fo.lt A B ↔ ρ₁'.lt A B) := fun {A B} hA hB ↦ by
          have hAv : A ∈ V.powersetCard k := Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp hA).1.trans (Finset.erase_subset _ _),
              (Finset.mem_powersetCard.mp hA).2⟩
          have hBv : B ∈ V.powersetCard k := Finset.mem_powersetCard.mpr
            ⟨(Finset.mem_powersetCard.mp hB).1.trans (Finset.erase_subset _ _),
              (Finset.mem_powersetCard.mp hB).2⟩
          rw [hfo_iff hAv hBv]
          have ha_nB : A ∉ ℬ := Finset.disjoint_left.mp hAB_disj hA
          constructor
          · rintro (ht | ⟨_, ⟨_, hl⟩ | ⟨haB, _⟩⟩)
            · rw [htierA hA, htierA hB] at ht
              by_cases haU : A ∈ U₂ <;> by_cases hbU : B ∈ U₂
              · simp only [haU, hbU, ↓reduceIte] at ht; omega
              · simp only [haU, hbU, ↓reduceIte] at ht; omega
              · exact hpref1 (Finset.mem_sdiff.mpr ⟨hA, haU⟩) hB
                  (fun h ↦ (Finset.mem_sdiff.mp h).2 hbU)
              · simp only [haU, hbU, ↓reduceIte] at ht; omega
            · exact hl
            · exact absurd haB ha_nB
          · intro hl
            by_cases haU : A ∈ U₂ <;> by_cases hbU : B ∈ U₂
            · exact Or.inr ⟨by rw [htierA hA, htierA hB]; simp only [haU, hbU, ↓reduceIte],
                Or.inl ⟨hA, hl⟩⟩
            · exfalso
              exact ρ₁'.lt_asymm hl (hpref1 (Finset.mem_sdiff.mpr ⟨hB, hbU⟩) hA
                (fun h ↦ (Finset.mem_sdiff.mp h).2 haU))
            · exact Or.inl (by rw [htierA hA, htierA hB]; simp only [haU, hbU, ↓reduceIte]; omega)
            · exact Or.inr ⟨by rw [htierA hA, htierA hB]; simp only [haU, hbU, ↓reduceIte],
                Or.inl ⟨hA, hl⟩⟩
        have hadm : IsAdmissible V k fo := fun X hX ↦ by
          by_cases hvmax : vmax ∈ X
          · have hXc := (Finset.mem_powersetCard.mp hX).2
            let T := X.erase vmax
            have hTA : T ∈ 𝒜 := Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase _ (Finset.mem_powersetCard.mp hX).1,
                by rw [Finset.card_erase_of_mem hvmax, hXc, Nat.add_sub_cancel]⟩
            have hTv : T ∈ V.powersetCard k := Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_powersetCard.mp hTA).1.trans (Finset.erase_subset _ _),
                (Finset.mem_powersetCard.mp hTA).2⟩
            have hP_sub : ∀ Z ∈ packet X k, Z ≠ T →
                ∃ K ∈ packet T (k - 1), Z = insert vmax K ∧ Z ∈ ℬ := fun Z hZP hZne ↦ by
              obtain ⟨z, hz, rfl⟩ := eq_erase_of_mem_packet hXc hZP
              have hzne : z ≠ vmax := fun e ↦ hZne (e ▸ rfl)
              have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hzne, hz⟩
              refine ⟨T.erase z, mem_packet_erase
                (by rw [(Finset.mem_powersetCard.mp hTA).2, Nat.sub_add_cancel hk]) hzT, ?_, ?_⟩
              · ext w; simp only [T, Finset.mem_insert, Finset.mem_erase]
                by_cases h1 : w = vmax <;> by_cases h2 : w = z <;> simp_all
              · exact Finset.mem_filter.mpr ⟨packet_subset_powersetCard hX hZP,
                  Finset.mem_erase.mpr ⟨Ne.symm hzne, hvmax⟩⟩
            have hT_lex : ∀ Z ∈ packet X k, Z ≠ T → lexLt T Z := fun Z hZP hZne ↦ by
              obtain ⟨z, hz, rfl⟩ := eq_erase_of_mem_packet hXc hZP
              have hzne : z ≠ vmax := fun e ↦ hZne (e ▸ rfl)
              have hz_lt : z < vmax := lt_of_le_of_ne
                (Finset.le_max' V z ((Finset.mem_powersetCard.mp hX).1 hz)) hzne
              exact (erase_lexLt_erase_iff hvmax hz).mpr hz_lt
            have hX_insert : insert vmax T = X := Finset.insert_erase hvmax
            by_cases hXU : X ∈ U
            · right; intro A B hA hB hlt
              have hTU2 : T ∈ U₂ := Finset.mem_filter.mpr ⟨hTA, hX_insert ▸ hXU⟩
              by_cases hAT : A = T
              · subst hAT
                have hBT : B ≠ T := fun e ↦ isStrictTotalOrder_lexLt.irrefl _ (e ▸ hlt)
                obtain ⟨_, _, _, hBB⟩ := hP_sub B hB hBT
                rw [hfo_iff (packet_subset_powersetCard hX hB) hTv]
                exact Or.inl (by rw [htierB hBB, htierA hTA]; simp only [hTU2, ↓reduceIte]; omega)
              · by_cases hBT : B = T
                · subst hBT
                  exact absurd hlt (fun h ↦ isStrictTotalOrder_lexLt.irrefl _
                    (isStrictTotalOrder_lexLt.trans _ _ _ h (hT_lex A hA hAT)))
                · obtain ⟨KA, hKA, rfl, hAB'⟩ := hP_sub A hA hAT
                  obtain ⟨KB, hKB, rfl, hBB'⟩ := hP_sub B hB hBT
                  have hnA : vmax ∉ KA := fun h ↦ (Finset.mem_erase.mp
                    ((Finset.mem_powersetCard.mp hTA).1 ((mem_packet.mp hKA).1 h))).1 rfl
                  have hnB : vmax ∉ KB := fun h ↦ (Finset.mem_erase.mp
                    ((Finset.mem_powersetCard.mp hTA).1 ((mem_packet.mp hKB).1 h))).1 rfl
                  have hltK := (insert_lexLt_insert_iff hnA hnB).mp hlt
                  rw [hfo_iff (packet_subset_powersetCard hX hB) (packet_subset_powersetCard hX hA)]
                  exact Or.inr ⟨(htierB hBB').trans (htierB hAB').symm,
                    Or.inr ⟨hBB', (hrB_pkt T hTA).2 hTU2 KA KB hKA hKB hltK⟩⟩
            · left; intro A B hA hB hlt
              have hTnU2 : T ∉ U₂ := fun h ↦ hXU (hX_insert ▸ (Finset.mem_filter.mp h).2)
              by_cases hAT : A = T
              · subst hAT
                have hBT : B ≠ T := fun e ↦ isStrictTotalOrder_lexLt.irrefl _ (e ▸ hlt)
                obtain ⟨_, _, _, hBB⟩ := hP_sub B hB hBT
                rw [hfo_iff hTv (packet_subset_powersetCard hX hB)]
                exact Or.inl (by rw [htierA hTA, htierB hBB]; simp only [hTnU2, ↓reduceIte]; omega)
              · by_cases hBT : B = T
                · subst hBT
                  exact absurd hlt (fun h ↦ isStrictTotalOrder_lexLt.irrefl _
                    (isStrictTotalOrder_lexLt.trans _ _ _ h (hT_lex A hA hAT)))
                · obtain ⟨KA, hKA, rfl, hAB'⟩ := hP_sub A hA hAT
                  obtain ⟨KB, hKB, rfl, hBB'⟩ := hP_sub B hB hBT
                  have hnA : vmax ∉ KA := fun h ↦ (Finset.mem_erase.mp
                    ((Finset.mem_powersetCard.mp hTA).1 ((mem_packet.mp hKA).1 h))).1 rfl
                  have hnB : vmax ∉ KB := fun h ↦ (Finset.mem_erase.mp
                    ((Finset.mem_powersetCard.mp hTA).1 ((mem_packet.mp hKB).1 h))).1 rfl
                  have hltK := (insert_lexLt_insert_iff hnA hnB).mp hlt
                  rw [hfo_iff (packet_subset_powersetCard hX hA) (packet_subset_powersetCard hX hB)]
                  exact Or.inr ⟨(htierB hAB').trans (htierB hBB').symm,
                    Or.inr ⟨hAB', (hrB_pkt T hTA).1 hTnU2 KA KB hKA hKB hltK⟩⟩
          · have hXV' : X ∈ V'.powersetCard (k + 1) := Finset.mem_powersetCard.mpr
              ⟨Finset.subset_erase.mpr ⟨(Finset.mem_powersetCard.mp hX).1, hvmax⟩,
                (Finset.mem_powersetCard.mp hX).2⟩
            have hP_A : ∀ Z ∈ packet X k, Z ∈ 𝒜 := fun Z hZ ↦
              packet_subset_powersetCard hXV' hZ
            exact (ρ₁'.admissible X hXV').elim
              (fun h ↦ Or.inl fun a b ha hb hab ↦ (hfo_A (hP_A a ha) (hP_A b hb)).mpr (h ha hb hab))
              (fun h ↦ Or.inr fun a b ha hb hab ↦ (hfo_A (hP_A b hb) (hP_A a ha)).mpr (h ha hb hab))
        refine ⟨⟨fo, hadm⟩, ?_⟩
        ext X
        by_cases hXv : X ∈ V.powersetCard (k + 1)
        · by_cases hvmax : vmax ∈ X
          · have hXc := (Finset.mem_powersetCard.mp hXv).2
            let T := X.erase vmax
            have hTA : T ∈ 𝒜 := Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase _ (Finset.mem_powersetCard.mp hXv).1,
                by rw [Finset.card_erase_of_mem hvmax, hXc]; simp⟩
            have hTv : T ∈ V.powersetCard k := packet_subset_powersetCard hXv
              (mem_packet_erase hXc hvmax)
            obtain ⟨z, hzT⟩ : T.Nonempty := Finset.card_pos.mp
              (by rw [(Finset.mem_powersetCard.mp hTA).2]; omega)
            have hzX : z ∈ X := Finset.erase_subset _ _ hzT
            have hzne : z ≠ vmax := (Finset.mem_erase.mp hzT).1
            have hz_lt : z < vmax := lt_of_le_of_ne
              (Finset.le_max' V z ((Finset.mem_powersetCard.mp hXv).1 hzX)) hzne
            have hTP : T ∈ packet X k := mem_packet_erase hXc hvmax
            have hZP : X.erase z ∈ packet X k := mem_packet_erase hXc hzX
            have hZB : X.erase z ∈ ℬ := Finset.mem_filter.mpr
              ⟨packet_subset_powersetCard hXv hZP, Finset.mem_erase.mpr ⟨Ne.symm hzne, hvmax⟩⟩
            have hlex : lexLt T (X.erase z) := (erase_lexLt_erase_iff hvmax hzX).mpr hz_lt
            constructor
            · intro hmem
              by_contra hXU
              have hTnU2 : T ∉ U₂ := fun h ↦
                hXU (Finset.insert_erase hvmax ▸ (Finset.mem_filter.mp h).2)
              have hlt1 := (mem_invSet_iff_forall hk hXv).mp hmem hTP hZP hlex
              change fo.lt (X.erase z) T at hlt1
              rw [hfo_iff (packet_subset_powersetCard hXv hZP) hTv] at hlt1
              rcases hlt1 with hlt' | ⟨he, _⟩
              · rw [htierB hZB, htierA hTA] at hlt'; simp only [hTnU2, ↓reduceIte] at hlt'; omega
              · rw [htierB hZB, htierA hTA] at he; simp only [hTnU2, ↓reduceIte] at he; omega
            · intro hXU
              have hTU2 : T ∈ U₂ := Finset.mem_filter.mpr ⟨hTA, Finset.insert_erase hvmax ▸ hXU⟩
              refine mem_invSet_iff.mpr ⟨hXv, T, hTP, X.erase z, hZP, hlex, ?_⟩
              change fo.lt (X.erase z) T
              rw [hfo_iff (packet_subset_powersetCard hXv hZP) hTv]
              exact Or.inl (by rw [htierB hZB, htierA hTA]; simp only [hTU2, ↓reduceIte]; omega)
          · have hXV' : X ∈ V'.powersetCard (k + 1) := Finset.mem_powersetCard.mpr
              ⟨Finset.subset_erase.mpr ⟨(Finset.mem_powersetCard.mp hXv).1, hvmax⟩,
                (Finset.mem_powersetCard.mp hXv).2⟩
            have hP_A : ∀ Z ∈ packet X k, Z ∈ 𝒜 := fun Z hZ ↦
              packet_subset_powersetCard hXV' hZ
            have heqv : X ∈ invSet ⟨fo, hadm⟩ ↔ X ∈ invSet ρ₁' := by
              rw [mem_invSet_iff_forall hk hXv, mem_invSet_iff_forall hk hXV']
              exact ⟨fun h a b ha hb hab ↦ (hfo_A (hP_A b hb) (hP_A a ha)).mp (h ha hb hab),
                fun h a b ha hb hab ↦ (hfo_A (hP_A b hb) (hP_A a ha)).mpr (h ha hb hab)⟩
            rw [heqv, hinv1']; simp [U₁, hvmax]
        · exact ⟨fun h ↦ absurd (invSet_subset _ h) hXv, fun h ↦ absurd (hUsub h) hXv⟩

private inductive BeforeP {V : Finset α} {k : ℕ} (ρ : AdmOrder V k)
    (P : Finset (Finset α)) : Finset α → Prop
  | step {a b : Finset α} : a ∈ V.powersetCard k → a ∉ P → b ∈ P →
      SharePacket a b k → ρ.lt a b → BeforeP ρ P a
  | trans {a b : Finset α} : a ∈ V.powersetCard k → a ∉ P → b ∉ P →
      SharePacket a b k → ρ.lt a b → BeforeP ρ P b → BeforeP ρ P a

private lemma beforeP_mem {V : Finset α} {k : ℕ} {ρ : AdmOrder V k}
    {P : Finset (Finset α)} {a : Finset α} (h : BeforeP ρ P a) :
    a ∈ V.powersetCard k ∧ a ∉ P := by
  cases h with
  | step haS haP _ _ _ => exact ⟨haS, haP⟩
  | trans haS haP _ _ _ _ => exact ⟨haS, haP⟩

private lemma lt_of_sharePacket_ne {V : Finset α} {k : ℕ} (hk : 1 ≤ k) {ρ ρ' : AdmOrder V k}
    {X a b : Finset α}
    (hagree : ∀ W ∈ V.powersetCard (k + 1), W ≠ X → (W ∈ invSet ρ' ↔ W ∈ invSet ρ))
    (hnot : a ∉ packet X k ∨ b ∉ packet X k)
    (haS : a ∈ V.powersetCard k) (hbS : b ∈ V.powersetCard k)
    (hsh : SharePacket a b k) (hab : ρ.lt a b) : ρ'.lt a b := by
  obtain ⟨W, hWc, haW, hbW⟩ := hsh
  have hne : a ≠ b := fun e ↦ ρ.lt_irrefl a (e ▸ hab)
  have hWv := mem_powersetCard_of_packet_ne hWc haS hbS hne haW hbW
  have hWX : W ≠ X := by
    rintro rfl; exact hnot.elim (fun h ↦ h haW) (fun h ↦ h hbW)
  rcases lexLt_trichotomous a b with hlex | rfl | hlex
  · have hnotW : W ∉ invSet ρ := fun hm ↦
      ρ.lt_asymm hab ((mem_invSet_iff_forall hk hWv).mp hm haW hbW hlex)
    exact (not_mem_invSet_iff_forall hWv).mp
      (fun hm ↦ hnotW ((hagree W hWv hWX).mp hm)) haW hbW hlex
  · exact absurd rfl hne
  · have hmW : W ∈ invSet ρ := mem_invSet_iff.mpr ⟨hWv, b, hbW, a, haW, hlex, hab⟩
    exact (mem_invSet_iff_forall hk hWv).mp ((hagree W hWv hWX).mpr hmW) hbW haW hlex

private lemma beforeP_reaches {V : Finset α} {k : ℕ} (hk : 1 ≤ k) {ρ ρ' : AdmOrder V k}
    {X a : Finset α} (hX : X ∈ V.powersetCard (k + 1))
    (hagree : ∀ W ∈ V.powersetCard (k + 1), W ≠ X → (W ∈ invSet ρ' ↔ W ∈ invSet ρ))
    (h : BeforeP ρ (packet X k) a) :
    ∃ b ∈ packet X k, ρ.lt a b ∧ ρ'.lt a b := by
  induction h with
  | step haS haP hbP hsh hab =>
    exact ⟨_, hbP, hab, lt_of_sharePacket_ne hk hagree (Or.inl haP) haS
      (packet_subset_powersetCard hX hbP) hsh hab⟩
  | trans haS haP hbP hsh hab hbef ih =>
    obtain ⟨c, hcP, hbc, hbc'⟩ := ih
    have hab' := lt_of_sharePacket_ne hk hagree (Or.inl haP) haS (beforeP_mem hbef).1 hsh hab
    exact ⟨c, hcP, ρ.lt_trans hab hbc, ρ'.lt_trans hab' hbc'⟩

/-- If `U₁ = invSetQ r` and `insert X U₁` is realizable with `X ∉ U₁`, then `X` can be flipped
upward from `r`. -/
theorem singleStep_flip {V : Finset α} {k : ℕ} (hk : 1 ≤ k) (r : HigherBruhatOrder V k)
    {X : Finset α} (hX : X ∈ V.powersetCard (k + 1)) (hXnot : X ∉ invSetQ r)
    (hU2 : IsRealizable V (k + 1) (insert X (invSetQ r))) :
    ∃ r' : HigherBruhatOrder V k, UpwardFlip r X r' := by
  induction r using Quotient.inductionOn with
  | h ρ =>
    rw [invSetQ_mk] at hXnot hU2
    have hU2sub : insert X (invSet ρ) ⊆ V.powersetCard (k + 1) :=
      Finset.insert_subset hX (invSet_subset ρ)
    obtain ⟨ρ', hρ'⟩ := invSet_surj hk hU2sub hU2
    have hXin' : X ∈ invSet ρ' := hρ'.symm ▸ Finset.mem_insert_self X _
    have hagree : ∀ W ∈ V.powersetCard (k + 1), W ≠ X → (W ∈ invSet ρ' ↔ W ∈ invSet ρ) :=
      fun W _ hWX ↦ by rw [hρ', Finset.mem_insert, or_iff_right hWX]
    classical
    let P := packet X k
    have hno_P_bef : ∀ {a b}, a ∈ P → BeforeP ρ P b → SharePacket a b k → ρ.lt a b → False := by
      intro a b haP hbef hsh hab
      have hb_mem := beforeP_mem hbef
      have hab' := lt_of_sharePacket_ne hk hagree (Or.inr hb_mem.2)
        (packet_subset_powersetCard hX haP) hb_mem.1 hsh hab
      obtain ⟨c, hcP, hbc, hbc'⟩ := beforeP_reaches hk hX hagree hbef
      have hac := ρ.lt_trans hab hbc
      have hac' := ρ'.lt_trans hab' hbc'
      rcases lexLt_trichotomous a c with hl | rfl | hl
      · exact ρ'.lt_asymm hac' ((mem_invSet_iff_forall hk hX).mp hXin' haP hcP hl)
      · exact ρ.lt_irrefl a hac
      · exact ρ.lt_asymm hac ((not_mem_invSet_iff_forall hX).mp hXnot hcP haP hl)
    let tier : Finset α → ℕ := fun u ↦
      if BeforeP ρ P u then 0 else if u ∈ P then 1 else 2
    let rOrd : Finset α → Finset α → Prop := fun u v ↦
      tier u < tier v ∨ (tier u = tier v ∧ ρ.lt u v)
    let fo : FinsetOrder (V.powersetCard k) := FinsetOrder.ofStrictTotalOn (V.powersetCard k) rOrd
      (fun a _ h ↦ h.elim (lt_irrefl _) (fun ⟨_, hl⟩ ↦ ρ.lt_irrefl a hl))
      (fun a _ b _ c _ hab hbc ↦ by
        rcases hab with h1 | ⟨he1, h1⟩ <;> rcases hbc with h2 | ⟨he2, h2⟩
        · exact Or.inl (lt_trans h1 h2)
        · exact Or.inl (he2 ▸ h1)
        · exact Or.inl (he1 ▸ h2)
        · exact Or.inr ⟨he1.trans he2, ρ.lt_trans h1 h2⟩)
      (fun a ha b hb hne ↦ by
        rcases lt_trichotomy (tier a) (tier b) with h | he | h
        · exact Or.inl (Or.inl h)
        · rcases ρ.lt_trichotomous ha hb with hl | rfl | hl
          · exact Or.inl (Or.inr ⟨he, hl⟩)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr ⟨he.symm, hl⟩)
        · exact Or.inr (Or.inl h))
    have hfo_iff : ∀ {u v}, u ∈ V.powersetCard k → v ∈ V.powersetCard k →
        (fo.lt u v ↔ rOrd u v) := fun hu hv ↦ by
      dsimp only [fo]; rw [FinsetOrder.lt_ofStrictTotalOn_iff]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hu, hv, h⟩⟩
    have hsh_iff : ∀ {u v}, u ∈ V.powersetCard k → v ∈ V.powersetCard k →
        SharePacket u v k → (fo.lt u v ↔ ρ.lt u v) := fun {u v} hu hv hsh ↦ by
      rw [hfo_iff hu hv]
      have htier : ∀ {x y}, x ∈ V.powersetCard k → y ∈ V.powersetCard k →
          SharePacket x y k → ρ.lt x y → tier x ≤ tier y := fun {x y} hx hy hxy hl ↦ by
        by_contra hlt; rw [not_le] at hlt
        dsimp only [tier] at hlt
        by_cases hxb : BeforeP ρ P x <;> by_cases hyb : BeforeP ρ P y <;>
          simp only [hxb, hyb, ↓reduceIte] at hlt
        · exact absurd hlt (lt_irrefl _)
        · by_cases hyp : y ∈ P <;> simp only [hyp, ↓reduceIte] at hlt <;> omega
        · by_cases hxp : x ∈ P <;> simp only [hxp, ↓reduceIte] at hlt
          · exact hno_P_bef hxp hyb hxy hl
          · exact hxb (BeforeP.trans hx hxp (beforeP_mem hyb).2 hxy hl hyb)
        · by_cases hxp : x ∈ P <;> by_cases hyp : y ∈ P <;>
            simp only [hxp, hyp, ↓reduceIte] at hlt <;> try omega
          exact hxb (BeforeP.step hx hxp hyp hxy hl)
      constructor
      · rintro (hlt | ⟨_, hl⟩)
        · rcases ρ.lt_trichotomous hu hv with hl | rfl | hl
          · exact hl
          · exact absurd hlt (lt_irrefl _)
          · exact absurd (htier hv hu (sharePacket_symm hsh) hl) (not_le_of_gt hlt)
        · exact hl
      · intro hl
        rcases lt_or_eq_of_le (htier hu hv hsh hl) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hl⟩
    have hadm : IsAdmissible V k fo := fun Y hY ↦ by
      have hsh : ∀ {u v}, u ∈ packet Y k → v ∈ packet Y k → SharePacket u v k :=
        fun hu hv ↦ ⟨Y, (Finset.mem_powersetCard.mp hY).2, hu, hv⟩
      exact (ρ.admissible Y hY).elim
        (fun h ↦ Or.inl fun _ _ ha hb hab ↦ (hsh_iff (packet_subset_powersetCard hY ha)
          (packet_subset_powersetCard hY hb) (hsh ha hb)).mpr (h ha hb hab))
        (fun h ↦ Or.inr fun _ _ ha hb hab ↦ (hsh_iff (packet_subset_powersetCard hY hb)
          (packet_subset_powersetCard hY ha) (hsh hb ha)).mpr (h ha hb hab))
    let σ : AdmOrder V k := ⟨fo, hadm⟩
    have hinv : invSet σ = invSet ρ := by
      ext Y; simp only [mem_invSet_iff]; apply and_congr_right; intro hY
      have hsh : ∀ {u v}, u ∈ packet Y k → v ∈ packet Y k → SharePacket u v k :=
        fun hu hv ↦ ⟨Y, (Finset.mem_powersetCard.mp hY).2, hu, hv⟩
      constructor <;> rintro ⟨a, ha, b, hb, hab, hba⟩
      · exact ⟨a, ha, b, hb, hab, (hsh_iff (packet_subset_powersetCard hY hb)
          (packet_subset_powersetCard hY ha) (hsh hb ha)).mp hba⟩
      · exact ⟨a, ha, b, hb, hab, (hsh_iff (packet_subset_powersetCard hY hb)
          (packet_subset_powersetCard hY ha) (hsh hb ha)).mpr hba⟩
    have hint : fo.IsInterval P := by
      intro a b c haP hcP hab hbc
      have hbS := hab.mem_right
      rw [hfo_iff (packet_subset_powersetCard hX haP) hbS] at hab
      rw [hfo_iff hbS (packet_subset_powersetCard hX hcP)] at hbc
      have hta : tier a = 1 := by
        have hna : ¬ BeforeP ρ P a := fun h ↦ (beforeP_mem h).2 haP
        simp [tier, hna, haP]
      have htc : tier c = 1 := by
        have hnc : ¬ BeforeP ρ P c := fun h ↦ (beforeP_mem h).2 hcP
        simp [tier, hnc, hcP]
      have htb1 : 1 ≤ tier b := hta ▸ hab.elim le_of_lt (fun h ↦ h.1.le)
      have htb2 : tier b ≤ 1 := htc ▸ hbc.elim le_of_lt (fun h ↦ h.1.le)
      have htb : tier b = 1 := le_antisymm htb2 htb1
      dsimp only [tier] at htb
      by_cases hb1 : BeforeP ρ P b <;> by_cases hb2 : b ∈ P <;>
        simp only [hb1, hb2, ↓reduceIte] at htb <;> first | exact hb2 | omega
    have hfl : X ∈ flippablePackets σ := mem_flippablePackets.mpr ⟨hX, hint⟩
    have heq_q : Quotient.mk (higherBruhatOrderSetoid V k) σ =
        Quotient.mk (higherBruhatOrderSetoid V k) ρ :=
      Quotient.sound ((elemEquiv_iff_invSet_eq hk).mpr hinv)
    have hnot_σ : X ∉ invSet σ := hinv ▸ hXnot
    have hr' : Quotient.mk (higherBruhatOrderSetoid V k) (packetFlip σ hfl) =
        Quotient.mk (higherBruhatOrderSetoid V k) ρ' := by
      apply invSetQ_injective hk
      rw [invSetQ_mk, invSetQ_mk, invSet_packetFlip hk σ hfl, hinv, hρ']
      ext Y; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
      by_cases hYX : Y = X <;> simp_all
    exact ⟨Quotient.mk _ ρ', σ, hfl, heq_q, hnot_σ, hr'.symm⟩

/-- Ziegler's poset isomorphism `HigherBruhatOrder V k ≃o RealizableSet V (k + 1)` (`1 ≤ k`). -/
@[expose] noncomputable def zieglerOrderIso {V : Finset α} {k : ℕ} [NeZero k] :
    HigherBruhatOrder V k ≃o RealizableSet V (k + 1) :=
  let hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  let toFun : HigherBruhatOrder V k → RealizableSet V (k + 1) :=
    fun r ↦ ⟨invSetQ r, invSetQ_subset r, invSetQ_isRealizable hk r⟩
  let invFun : RealizableSet V (k + 1) → HigherBruhatOrder V k :=
    fun U ↦ Quotient.mk _ (invSet_surj hk U.property.1 U.property.2).choose
  have hleft : Function.LeftInverse invFun toFun := fun r ↦ invSetQ_injective hk (by
    dsimp only [toFun, invFun]; rw [invSetQ_mk]
    exact (invSet_surj hk (invSetQ_subset r) (invSetQ_isRealizable hk r)).choose_spec)
  have hright : Function.RightInverse invFun toFun := fun U ↦ Subtype.ext (by
    dsimp only [toFun, invFun]; rw [invSetQ_mk]; exact
        (invSet_surj hk U.property.1 U.property.2).choose_spec)
  { toFun := toFun
    invFun := invFun
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := by
      intro r₁ r₂
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · change SingleStepLE (toFun r₁) (toFun r₂) at h
        suffices h' : ∀ U₁ U₂ : RealizableSet V (k + 1), SingleStepLE U₁ U₂ →
            ∀ r₁ : HigherBruhatOrder V k, U₁ = toFun r₁ →
            ∃ r₂ : HigherBruhatOrder V k, U₂ = toFun r₂ ∧ r₁ ≤ r₂ by
          obtain ⟨r₂', hU, hr⟩ := h' (toFun r₁) (toFun r₂) h r₁ rfl
          have heq : r₂ = r₂' := hleft r₂ ▸ hleft r₂' ▸ congrArg invFun hU
          exact heq ▸ hr
        intro U₁ U₂ hss
        induction hss with
        | refl => intro a ha; exact ⟨a, ha, le_rfl⟩
        | @tail B C _ hcov ih =>
          intro a ha
          obtain ⟨b, hb, hab⟩ := ih a ha
          obtain ⟨X, hX, hXnot, hC⟩ := singleStepCov_iff.mp hcov
          have hXnot' : X ∉ invSetQ b := by
            have := congrArg Subtype.val hb
            dsimp only [toFun] at this; rwa [← this]
          have hC' : IsRealizable V (k + 1) (insert X (invSetQ b)) := by
            have hvb : B.val = invSetQ b := by simpa [toFun] using congrArg Subtype.val hb
            rw [← hvb, ← hC]; exact C.property.2
          obtain ⟨c, hflip⟩ := singleStep_flip hk b hX hXnot' hC'
          refine ⟨c, Subtype.ext ?_, hab.trans (Relation.ReflTransGen.single ⟨X, hflip⟩)⟩
          dsimp only [toFun]
          rw [(upwardFlip_invSetQ hk hflip).2.2, hC]
          congr 1
          simpa [toFun] using congrArg Subtype.val hb
      · change ManinSchechtmanLE r₁ r₂ at h
        change SingleStepLE (toFun r₁) (toFun r₂)
        induction h with
        | refl => exact singleStepLE_refl _
        | @tail b c _ hstep ih =>
          obtain ⟨X, hflip⟩ := hstep
          obtain ⟨hX, hnot, heq⟩ := upwardFlip_invSetQ hk hflip
          refine ih.trans (Relation.ReflTransGen.single (singleStepCov_iff.mpr ⟨X, hX, hnot, ?_⟩))
          exact heq }

@[simp]
theorem zieglerOrderIso_apply {V : Finset α} {k : ℕ} [NeZero k] (r : HigherBruhatOrder V k) :
    (zieglerOrderIso r).val = invSetQ r := rfl

/-- Every realizable `m`-set (`1 ≤ m`) admits an admissible `m`-order having it as a prefix. -/
theorem isRealizable_iff_exists_admOrder_prefix {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard m) :
    IsRealizable V m J ↔ ∃ ρ : AdmOrder V m, ρ.toFinsetOrder.IsPrefixOf J := by
  refine ⟨fun hJ ↦ ?_, fun ⟨ρ, hpref⟩ ↦ isRealizable_of_isPrefixOf ρ hpref⟩
  obtain ⟨σ, hσ⟩ := invSet_surj hm suffixPackets_subset (suffixPackets_isRealizable hJ)
  obtain ⟨ρ, _, hpref⟩ := exists_elemEquiv_prefix hm hJsub hJ σ
    (hσ ▸ Finset.Subset.rfl) (hσ ▸ disjoint_prefix_suffix V m J)
  exact ⟨ρ, hpref⟩

private lemma bot_singleStepLE {V : Finset α} {m : ℕ} (hm : 1 ≤ m) (U : RealizableSet V m) :
    SingleStepLE ⟨∅, Finset.empty_subset _, empty_isRealizable V m⟩ U := by
  obtain ⟨ρ, hpref⟩ := (isRealizable_iff_exists_admOrder_prefix hm U.property.1).mp U.property.2
  exact singleStepLE_of_prefixes (Finset.empty_subset _) U.property.1 ρ
    (fun _ _ h ↦ by simp at h) hpref

private lemma singleStepLE_top {V : Finset α} {m : ℕ} (hm : 1 ≤ m) (U : RealizableSet V m) :
    SingleStepLE U ⟨V.powersetCard m, Finset.Subset.rfl, powersetCard_isRealizable V m⟩ := by
  obtain ⟨ρ, hpref⟩ := (isRealizable_iff_exists_admOrder_prefix hm U.property.1).mp U.property.2
  exact singleStepLE_of_prefixes U.property.1 Finset.Subset.rfl ρ hpref
    (fun _ _ _ h hn ↦ absurd h hn)

private lemma take_card_eq_of_isPrefixOf {S : Finset (Finset α)} (fo : FinsetOrder S)
    {J : Finset (Finset α)} (hJsub : J ⊆ S) (hpref : fo.IsPrefixOf J) :
    J = (fo.toList.take J.card).toFinset ∧ J.card ≤ fo.toList.length := by
  have hk_le : J.card ≤ fo.toList.length := by
    rw [fo.length_toList]; exact Finset.card_le_card hJsub
  refine ⟨(Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm, hk_le⟩
  · by_contra hxJ
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    rw [List.length_take] at hi
    have hiL : i < fo.toList.length := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hiJ : i < J.card := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    rw [List.getElem_take] at hxJ
    have hJ_sub : J ⊆ (fo.toList.take i).toFinset := fun y hy ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff y).mpr (hJsub hy))
      have hlt : fo.lt fo.toList[j] fo.toList[i] :=
        hpref hy ((fo.mem_toList_iff _).mp (List.getElem_mem hiL)) hxJ
      obtain ⟨a, b, _, _, hab, heqa, heqb⟩ := hlt
      have ha' := fo.nodup.getElem_inj_iff.mp heqa
      have hb' := fo.nodup.getElem_inj_iff.mp heqb
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨j, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩
    have := Finset.card_le_card hJ_sub
    have := (List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist i _))).le
    have := List.length_take (l := fo.toList) (i := i)
    omega
  · rw [List.toFinset_card_of_nodup (fo.nodup.sublist (List.take_sublist J.card _)),
      List.length_take, min_eq_left hk_le]

private lemma isPrefixOf_append_left {S : Finset (Finset α)} {fo : FinsetOrder S}
    {l₁ l₂ : List (Finset α)} (hl : fo.toList = l₁ ++ l₂) : fo.IsPrefixOf l₁.toFinset := by
  classical
  intro a b ha hbS hbnot
  obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp ha)
  obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp ((fo.mem_toList_iff b).mpr hbS)
  have hlt : ia < ib := by
    by_contra hle; rw [not_lt] at hle
    have hib1 : ib < l₁.length := lt_of_le_of_lt hle hia
    have h1 : fo.toList[ib] = l₁[ib] := by simp [hl, List.getElem_append_left hib1]
    exact hbnot (List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨ib, hib1, h1.symm.trans hbeq⟩))
  exact ⟨ia, ib, by rw [hl, List.length_append]; omega, hib, hlt,
    by simpa [hl, List.getElem_append_left hia] using haeq, hbeq⟩

private lemma exists_list_singleStep_of_le {V : Finset α} {m : ℕ} {A B : RealizableSet V m}
    (h : SingleStepLE A B) :
    ∃ L : List (Finset α), L.Nodup ∧ (∀ x ∈ L, x ∉ A.val) ∧ (∀ x ∈ L, x ∈ B.val) ∧
      B.val = A.val ∪ L.toFinset ∧
          ∀ t ≤ L.length, IsRealizable V m (A.val ∪ (L.take t).toFinset) := by
  classical
  induction h with
  | refl => exact ⟨[], List.nodup_nil, by simp, by simp, by simp, fun _ _ ↦ by simpa using
      A.property.2⟩
  | @tail C D _ hCD ih =>
    obtain ⟨L, hnd, hnotA, hinC, heqC, hreal⟩ := ih
    obtain ⟨x, _, hxC, heqD⟩ := singleStepCov_iff.mp hCD
    have hnotL : x ∉ L := fun hm ↦ hxC (heqC ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hm))
    refine ⟨L ++ [x], List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun _ ha _ hb e ↦
      hnotL ((List.mem_singleton.mp hb) ▸ e ▸ ha)⟩,
      fun y hy ↦ (List.mem_append.mp hy).elim (hnotA y) fun h ↦ by
        rw [List.mem_singleton.mp h]; exact fun hm ↦ hxC (heqC ▸ Finset.mem_union_left _ hm),
      fun y hy ↦ (List.mem_append.mp hy).elim (fun h ↦ heqD ▸ Finset.mem_insert_of_mem (hinC y h))
        fun h ↦ by rw [List.mem_singleton.mp h, heqD]; exact Finset.mem_insert_self _ _,
      by rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        ← Finset.union_assoc, ← heqC, heqD, Finset.union_comm _ {x}, Finset.singleton_union],
      fun t ht ↦ ?_⟩
    rw [List.length_append, List.length_singleton] at ht
    rcases Nat.le_or_eq_of_le_succ ht with htL | rfl
    · rw [List.take_append_of_le_length htL]; exact hreal t htL
    · rw [List.take_of_length_le (by simp), List.toFinset_append, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, ← Finset.union_assoc, ← heqC, Finset.union_comm _ {x},
        Finset.singleton_union, ← heqD]; exact D.property.2

/-- For `1 ≤ m` and realizable `m`-sets `J ⊆ J'`, `J ≤ J'` in `RealizableSet V m` iff
`J` and `J'` are both prefixes of a common admissible `m`-order. -/
theorem singleStepLE_iff_exists_admOrder_prefixes {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J J' : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard m) (hJ'sub : J' ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) (hJ' : IsRealizable V m J') (hJJ' : J ⊆ J') :
    SingleStepLE ⟨J, hJsub, hJ⟩ ⟨J', hJ'sub, hJ'⟩ ↔
      ∃ ρ : AdmOrder V m, ρ.toFinsetOrder.IsPrefixOf J ∧ ρ.toFinsetOrder.IsPrefixOf J' := by
  classical
  refine ⟨fun hle ↦ ?_, fun ⟨ρ, h1, h2⟩ ↦ singleStepLE_of_prefixes hJJ' hJ'sub ρ h1 h2⟩
  obtain ⟨L₁, hnd1, _, _, heq1, hr1⟩ :=
    exists_list_singleStep_of_le (bot_singleStepLE hm ⟨J, hJsub, hJ⟩)
  obtain ⟨L₂, hnd2, hnot2, hin2, heq2, hr2⟩ := exists_list_singleStep_of_le hle
  obtain ⟨L₃, hnd3, hnot3, _, heq3, hr3⟩ :=
    exists_list_singleStep_of_le (singleStepLE_top hm ⟨J', hJ'sub, hJ'⟩)
  dsimp only at heq1 heq2 heq3 hr1 hr2 hr3
  have heq1' : L₁.toFinset = J := by simpa using heq1.symm
  have h12 : ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := fun a ha b hb e ↦
    hnot2 b hb (e ▸ heq1' ▸ List.mem_toFinset.mpr ha)
  have h12_3 : ∀ a ∈ L₁ ++ L₂, ∀ b ∈ L₃, a ≠ b := fun a ha b hb e ↦
    hnot3 b hb (e ▸ (List.mem_append.mp ha).elim
      (fun h ↦ hJJ' (heq1' ▸ List.mem_toFinset.mpr h)) (hin2 a))
  have hnd : (L₁ ++ L₂ ++ L₃).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd1, hnd2, h12⟩, hnd3, h12_3⟩
  have hmem : ∀ x, x ∈ L₁ ++ L₂ ++ L₃ ↔ x ∈ V.powersetCard m := fun x ↦ by
    rw [← List.mem_toFinset, List.toFinset_append, List.toFinset_append, heq1', ← heq2, ← heq3]
  let fo : FinsetOrder (V.powersetCard m) := ⟨L₁ ++ L₂ ++ L₃, hnd, hmem⟩
  have hpref_take : ∀ t ≤ (L₁ ++ L₂ ++ L₃).length,
      IsRealizable V m ((fo.toList.take t).toFinset) := fun t ht ↦ by
    change IsRealizable V m (((L₁ ++ L₂ ++ L₃).take t).toFinset)
    rw [List.length_append, List.length_append] at ht
    have hlen12 : (L₁ ++ L₂).length = L₁.length + L₂.length := List.length_append
    by_cases ht1 : t ≤ L₁.length
    · rw [List.append_assoc, List.take_append_of_le_length ht1]; simpa using hr1 t ht1
    · by_cases ht2 : t ≤ L₁.length + L₂.length
      · have ht2' : t ≤ (L₁ ++ L₂).length := hlen12.symm ▸ ht2
        rw [List.take_append_of_le_length ht2', List.take_append,
          List.take_of_length_le (by omega), List.toFinset_append, heq1']
        exact hr2 (t - L₁.length) (by omega)
      · rw [List.take_append, List.take_of_length_le (by rw [List.length_append]; omega),
          List.toFinset_append, List.toFinset_append, heq1', ← heq2]
        exact hr3 (t - (L₁ ++ L₂).length) (by omega)
  have hadm : IsAdmissible V m fo := (isAdmissible_iff_forall_prefix_isRealizable hm fo).mpr
    fun K hKsub hKpref ↦ (take_card_eq_of_isPrefixOf fo hKsub hKpref).1 ▸
      hpref_take K.card (take_card_eq_of_isPrefixOf fo hKsub hKpref).2
  exact ⟨⟨fo, hadm⟩, heq1' ▸ isPrefixOf_append_left (List.append_assoc L₁ L₂ L₃),
    (show J' = (L₁ ++ L₂).toFinset by rw [List.toFinset_append, heq1', ← heq2]) ▸
      isPrefixOf_append_left rfl⟩

/-- For `1 ≤ m` and realizable `m`-sets `J ⊆ J'`, `J ≤ J'` in `RealizableSet V m` iff there
exists an admissible `m`-order `ρ` with `J_s ∪ J'_s ⊆ invSet ρ` and
`Disjoint (J_p ∪ J'_p) (invSet ρ)`. -/
theorem singleStepLE_iff_suffixPackets_subset {V : Finset α} {m : ℕ} (hm : 1 ≤ m)
    {J J' : Finset (Finset α)} (hJsub : J ⊆ V.powersetCard m) (hJ'sub : J' ⊆ V.powersetCard m)
    (hJ : IsRealizable V m J) (hJ' : IsRealizable V m J') (hJJ' : J ⊆ J') :
    SingleStepLE ⟨J, hJsub, hJ⟩ ⟨J', hJ'sub, hJ'⟩ ↔
      ∃ ρ : AdmOrder V m,
        suffixPackets V m J ∪ suffixPackets V m J' ⊆ invSet ρ ∧
          Disjoint (prefixPackets V m J ∪ prefixPackets V m J') (invSet ρ) := by
  rw [singleStepLE_iff_exists_admOrder_prefixes hm hJsub hJ'sub hJ hJ' hJJ']
  refine ⟨fun ⟨ρ, h1, h2⟩ ↦ ?_, fun ⟨ρ, hs, hp⟩ ↦ ?_⟩
  · have hsuf : ∀ {K}, ρ.toFinsetOrder.IsPrefixOf K → suffixPackets V m K ⊆ invSet ρ :=
      fun {K} hK X hXs ↦ by
        rw [mem_suffixPackets] at hXs
        obtain ⟨u, hu⟩ := hXs.2.1; rw [Finset.mem_inter] at hu
        obtain ⟨v, hv⟩ := hXs.2.2.1; rw [Finset.mem_sdiff] at hv
        have hvu : lexLt v u := (lexLt_trichotomous v u).elim id fun h ↦ h.elim
          (fun e ↦ absurd (e ▸ hu.2) hv.2) (fun h ↦ absurd (hXs.2.2.2 hu.1 hv.1 h hu.2) hv.2)
        exact mem_invSet_iff.mpr ⟨hXs.1, v, hv.1, u, hu.1, hvu,
          hK hu.2 (packet_subset_powersetCard hXs.1 hv.1) hv.2⟩
    have hpref : ∀ {K}, ρ.toFinsetOrder.IsPrefixOf K → Disjoint (prefixPackets V m K) (invSet ρ) :=
      fun {K} hK ↦ Finset.disjoint_left.mpr fun X hXp hXinv ↦ by
        rw [mem_prefixPackets] at hXp
        obtain ⟨u, hu⟩ := hXp.2.1; rw [Finset.mem_inter] at hu
        obtain ⟨v, hv⟩ := hXp.2.2.1; rw [Finset.mem_sdiff] at hv
        have huv : lexLt u v := (lexLt_trichotomous u v).elim id fun h ↦ h.elim
          (fun e ↦ absurd (e ▸ hu.2) hv.2) (fun h ↦ absurd (hXp.2.2.2 hv.1 hu.1 h hu.2) hv.2)
        exact ρ.lt_asymm (hK hu.2 (packet_subset_powersetCard hXp.1 hv.1) hv.2)
          ((mem_invSet_iff_forall hm hXp.1).mp hXinv hu.1 hv.1 huv)
    exact ⟨ρ, Finset.union_subset (hsuf h1) (hsuf h2),
      Finset.disjoint_union_left.mpr ⟨hpref h1, hpref h2⟩⟩
  · obtain ⟨σ, _, h1, h2⟩ := exists_elemEquiv_two_prefixes hm hJJ' hJ'sub hJ hJ' ρ
      (Finset.subset_union_left.trans hs) (Finset.subset_union_right.trans hs)
      (Finset.disjoint_of_subset_left Finset.subset_union_left hp)
      (Finset.disjoint_of_subset_left Finset.subset_union_right hp)
    exact ⟨σ, h1, h2⟩

/-- `rMin V k` is the unique minimum element of `HigherBruhatOrder V k` (`1 ≤ k`). -/
theorem rMin_le {V : Finset α} {k : ℕ} [NeZero k] (r : HigherBruhatOrder V k) : rMin V k ≤ r := by
  rw [← (zieglerOrderIso (V := V) (k := k)).le_iff_le, le_realizableSet_iff]
  have hbot : (zieglerOrderIso (V := V) (k := k)) (rMin V k) =
      ⟨∅, Finset.empty_subset _, empty_isRealizable V (k + 1)⟩ := Subtype.ext (by simp)
  rw [hbot]; exact bot_singleStepLE (by omega) (zieglerOrderIso r)

/-- `rMax V k` is the unique maximum element of `HigherBruhatOrder V k` (`1 ≤ k`). -/
theorem le_rMax {V : Finset α} {k : ℕ} [NeZero k] (r : HigherBruhatOrder V k) : r ≤ rMax V k := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [← (zieglerOrderIso (V := V) (k := k)).le_iff_le, le_realizableSet_iff]
  have htop : (zieglerOrderIso (V := V) (k := k)) (rMax V k) =
      ⟨V.powersetCard (k + 1), Finset.Subset.rfl, powersetCard_isRealizable V (k + 1)⟩ :=
    Subtype.ext (by simp [hk])
  rw [htop]; exact singleStepLE_top (by omega) (zieglerOrderIso r)

/-- Covering relations in `HigherBruhatOrder V k` (`1 ≤ k`) are precisely single upward packet
flips. -/
theorem covBy_iff_upwardFlip {V : Finset α} {k : ℕ} [NeZero k]
    {r r' : HigherBruhatOrder V k} : r ⋖ r' ↔ ∃ X : Finset α, UpwardFlip r X r' := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  constructor
  · intro hcov
    have hlt : zieglerOrderIso r < zieglerOrderIso r' :=
      (zieglerOrderIso (V := V) (k := k)).lt_iff_lt.mpr hcov.1
    rcases Relation.ReflTransGen.cases_head hlt.le with heq | ⟨U, hstep, hrest⟩
    · exact absurd ((zieglerOrderIso (V := V) (k := k)).injective heq) hcov.1.ne
    · have hUr : r < (zieglerOrderIso (V := V) (k := k)).symm U := by
        rw [← (zieglerOrderIso (V := V) (k := k)).lt_iff_lt]; simp only [OrderIso.apply_symm_apply]
        refine lt_of_le_of_ne (Relation.ReflTransGen.single hstep) fun he ↦ ?_
        have hcard := hstep.2; rw [← he] at hcard; omega
      have hUr' : (zieglerOrderIso (V := V) (k := k)).symm U ≤ r' := by
        rw [← (zieglerOrderIso (V := V) (k := k)).le_iff_le]
        simp only [OrderIso.apply_symm_apply]
        exact hrest
      have hUeq : (zieglerOrderIso (V := V) (k := k)).symm U = r' := by
        by_contra hne; exact hcov.2 hUr (lt_of_le_of_ne hUr' hne)
      have hcov' : SingleStepCov (zieglerOrderIso r) (zieglerOrderIso r') :=
        (by simpa using congrArg (zieglerOrderIso (V := V) (k := k)) hUeq :
          U = zieglerOrderIso r') ▸ hstep
      obtain ⟨X, hX, hXnot, heq⟩ := singleStepCov_iff.mp hcov'
      have hreal' : IsRealizable V (k + 1) (insert X (invSetQ r)) := by
        have h1 : insert X (invSetQ r) = (zieglerOrderIso r').val := heq.symm
        rw [h1]; exact (zieglerOrderIso r').property.2
      obtain ⟨r₂, hflip⟩ := singleStep_flip hk r hX hXnot hreal'
      simp only [zieglerOrderIso_apply] at heq
      have hr2 : r₂ = r' := invSetQ_injective hk (by rw [(upwardFlip_invSetQ hk hflip).2.2, ← heq])
      subst hr2; exact ⟨X, hflip⟩
  · rintro ⟨X, hflip⟩
    have hle : r ≤ r' := Relation.ReflTransGen.single ⟨X, hflip⟩
    have hcard := upwardFlip_card_invSetQ hk hflip
    refine ⟨lt_of_le_of_ne hle fun he ↦ by subst he; omega, fun s hrs hsr' ↦ ?_⟩
    have hlt_card : ∀ {a b : HigherBruhatOrder V k}, a < b →
        (invSetQ a).card < (invSetQ b).card := fun {a b} hab ↦ by
      have hc := card_invSetQ_le_of_maninSchechtmanLE hk hab.le
      by_contra hn
      exact hab.ne (invSetQ_injective hk (Finset.eq_of_subset_of_card_le
        (invSetQ_subset_of_maninSchechtmanLE hk hab.le) (by omega)))
    have := hlt_card hrs; have := hlt_card hsr'; omega

/-- A maximal chain in `HigherBruhatOrder V k` from `rMin V k` to `rMax V k`. -/
@[ext]
structure MaxChain (V : Finset α) (k : ℕ) [NeZero k] where
  /-- Sequence of higher Bruhat classes along the chain. -/
  chain : Fin ((V.powersetCard (k + 1)).card + 1) → HigherBruhatOrder V k
  /-- The chain starts at `rMin V k`. -/
  start_eq : chain 0 = rMin V k
  /-- The chain ends at `rMax V k`. -/
  end_eq : chain ⟨(V.powersetCard (k + 1)).card, Nat.lt_succ_self _⟩ = rMax V k
  /-- Adjacent entries form covering steps. -/
  step_cov : ∀ i : Fin (V.powersetCard (k + 1)).card, chain i.castSucc ⋖ chain i.succ

private noncomputable def maxChainStepElem {V : Finset α} {k : ℕ} [NeZero k]
    (c : MaxChain V k) (i : Fin (V.powersetCard (k + 1)).card) : Finset α :=
  (covBy_iff_upwardFlip.mp (c.step_cov i)).choose

private lemma maxChainStepElem_spec {V : Finset α} {k : ℕ} [NeZero k]
    (c : MaxChain V k) (i : Fin (V.powersetCard (k + 1)).card) :
    UpwardFlip (c.chain i.castSucc) (maxChainStepElem c i) (c.chain i.succ) :=
  (covBy_iff_upwardFlip.mp (c.step_cov i)).choose_spec

private lemma maxChain_take_invSetQ {V : Finset α} {k : ℕ} [NeZero k] (c : MaxChain V k)
    (j : ℕ) (hj : j ≤ (V.powersetCard (k + 1)).card) :
    ((List.ofFn (maxChainStepElem c)).take j).Nodup ∧
      ((List.ofFn (maxChainStepElem c)).take j).toFinset =
        invSetQ (c.chain ⟨j, Nat.lt_succ_of_le hj⟩) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  induction j with
  | zero =>
    have hc0 : (⟨0, Nat.lt_succ_of_le hj⟩ : Fin ((V.powersetCard (k + 1)).card + 1)) = 0 := rfl
    simp [hc0, c.start_eq]
  | succ j ih =>
    obtain ⟨hnd, heq⟩ := ih (Nat.le_of_succ_le hj)
    have hjM : j < (V.powersetCard (k + 1)).card := hj
    let ji : Fin (V.powersetCard (k + 1)).card := ⟨j, hjM⟩
    have htake : (List.ofFn (maxChainStepElem c)).take (j + 1) =
        (List.ofFn (maxChainStepElem c)).take j ++ [maxChainStepElem c ji] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hjM),
        Option.toList_some, List.getElem_ofFn]
    have hflip := maxChainStepElem_spec c ji
    obtain ⟨_, hnot, hinv_succ⟩ := upwardFlip_invSetQ hk hflip
    have hnot_take : maxChainStepElem c ji ∉ (List.ofFn (maxChainStepElem c)).take j := fun hm ↦
      hnot (heq ▸ List.mem_toFinset.mpr hm)
    refine ⟨?_, ?_⟩
    · rw [htake]; exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton _,
        fun _ hx _ hy e ↦ hnot_take ((List.mem_singleton.mp hy) ▸ e ▸ hx)⟩
    · rw [htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        heq, Finset.union_comm, ← Finset.insert_eq]
      exact hinv_succ.symm

private noncomputable def maxChainToAdmOrder {V : Finset α} {k : ℕ} [NeZero k]
    (c : MaxChain V k) : AdmOrder V (k + 1) :=
  let L := List.ofFn (maxChainStepElem c)
  have hM := maxChain_take_invSetQ c (V.powersetCard (k + 1)).card le_rfl
  have hL_take : L.take (V.powersetCard (k + 1)).card = L := List.take_of_length_le (by simp [L])
  have hL_eq : L.toFinset = V.powersetCard (k + 1) := by
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    rw [← hL_take, hM.2, c.end_eq, invSetQ_rMax V hk]
  have hnd : L.Nodup := hL_take ▸ hM.1
  have hmem : ∀ x, x ∈ L ↔ x ∈ V.powersetCard (k + 1) := fun x ↦ by rw [← List.mem_toFinset, hL_eq]
  let fo : FinsetOrder (V.powersetCard (k + 1)) := ⟨L, hnd, hmem⟩
  have hadm : IsAdmissible V (k + 1) fo :=
    (isAdmissible_iff_forall_prefix_isRealizable (by omega : 1 ≤ k + 1) fo).mpr
      fun J hJsub hpref ↦ by
        obtain ⟨hJeq, hk_le⟩ := take_card_eq_of_isPrefixOf fo hJsub hpref
        have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
        have hJ_inv := (maxChain_take_invSetQ c J.card (by simpa [fo, L] using hk_le)).2
        rw [hJeq]; change IsRealizable V (k + 1) ((L.take J.card).toFinset)
        rw [hJ_inv]; exact invSetQ_isRealizable hk _
  ⟨fo, hadm⟩

private lemma getElem_notMem_take {β : Type*} [DecidableEq β] {l : List β} (hnd : l.Nodup) {i : ℕ}
    (hi : i < l.length) : l[i] ∉ (l.take i).toFinset := fun hm ↦ by
  obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm)
  rw [List.length_take] at hj; rw [List.getElem_take] at hjeq
  have := hnd.getElem_inj_iff.mp hjeq; omega

private lemma invSetQ_zieglerSymm {V : Finset α} {k : ℕ} [NeZero k]
    (U : RealizableSet V (k + 1)) :
    invSetQ ((zieglerOrderIso (V := V) (k := k)).symm U) = U.val := by
  rw [← zieglerOrderIso_apply]
  exact congrArg Subtype.val ((zieglerOrderIso (V := V) (k := k)).apply_symm_apply U)

private noncomputable def admOrderToMaxChain {V : Finset α} {k : ℕ} [NeZero k]
    (ρ : AdmOrder V (k + 1)) : MaxChain V k :=
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
  let M := (V.powersetCard (k + 1)).card
  have hlen : ρ.toFinsetOrder.toList.length = M := ρ.toFinsetOrder.length_toList
  let J : Fin (M + 1) → Finset (Finset α) := fun i ↦ (ρ.toFinsetOrder.toList.take i.val).toFinset
  have hJsub : ∀ i, J i ⊆ V.powersetCard (k + 1) := fun i x hx ↦
    (ρ.toFinsetOrder.mem_toList_iff x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hJpref : ∀ i, ρ.toFinsetOrder.IsPrefixOf (J i) :=
    fun i ↦ isPrefixOf_append_left (List.take_append_drop i.val _).symm
  let ch : Fin (M + 1) → HigherBruhatOrder V k := fun i ↦
    (zieglerOrderIso (V := V) (k := k)).symm ⟨J i, hJsub i, isRealizable_of_isPrefixOf ρ (hJpref i)⟩
  have hch_inv : ∀ i, invSetQ (ch i) = J i := fun i ↦ invSetQ_zieglerSymm _
  { chain := ch
    start_eq := invSetQ_injective hk (by rw [hch_inv, invSetQ_rMin]; simp [J])
    end_eq := invSetQ_injective hk (by
      change invSetQ (ch ⟨M, Nat.lt_succ_self M⟩) = invSetQ (rMax V k)
      rw [invSetQ_rMax V hk, hch_inv]; simp only [J, List.take_of_length_le hlen.le]
      ext x; exact List.mem_toFinset.trans (ρ.toFinsetOrder.mem_toList_iff x))
    step_cov := fun i ↦ by
      rw [covBy_iff_upwardFlip]
      have hiL : i.val < ρ.toFinsetOrder.toList.length := by omega
      let x := ρ.toFinsetOrder.toList[i.val]
      have hxV : x ∈ V.powersetCard (k + 1) :=
        (ρ.toFinsetOrder.mem_toList_iff x).mp (List.getElem_mem hiL)
      have htake : ρ.toFinsetOrder.toList.take i.succ.val =
          ρ.toFinsetOrder.toList.take i.val ++ [x] := by
        change ρ.toFinsetOrder.toList.take (i.val + 1) = _
        rw [List.take_add_one, List.getElem?_eq_getElem hiL, Option.toList_some]
      have hxnot : x ∉ invSetQ (ch i.castSucc) :=
        (hch_inv i.castSucc).symm ▸ getElem_notMem_take ρ.toFinsetOrder.nodup hiL
      have hJsucc : insert x (invSetQ (ch i.castSucc)) = invSetQ (ch i.succ) := by
        rw [hch_inv, hch_inv]; simp only [J, htake, List.toFinset_append, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq]
        ext y; simp [Finset.mem_insert, or_comm]
      have hreal' : IsRealizable V (k + 1) (insert x (invSetQ (ch i.castSucc))) :=
        hJsucc.symm ▸ invSetQ_isRealizable hk _
      obtain ⟨r₂, hflip⟩ := singleStep_flip hk (ch i.castSucc) hxV hxnot hreal'
      have hr2 : r₂ = ch i.succ :=
        invSetQ_injective hk (by rw [(upwardFlip_invSetQ hk hflip).2.2, hJsucc])
      subst hr2; exact ⟨x, hflip⟩ }

/-- Manin--Schechtman bijection between maximal chains in `HigherBruhatOrder V k` and
admissible `(k + 1)`-orders `AdmOrder V (k + 1)` (`1 ≤ k`). -/
noncomputable def maninSchechtmanMaxChainEquiv {V : Finset α} {k : ℕ} [NeZero k] :
    MaxChain V k ≃ AdmOrder V (k + 1) where
  toFun := maxChainToAdmOrder
  invFun := admOrderToMaxChain
  left_inv c := by
    ext1; funext i
    exact invSetQ_injective (Nat.pos_of_ne_zero (NeZero.ne k))
      ((invSetQ_zieglerSymm _).trans (maxChain_take_invSetQ c i.val (Nat.le_of_lt_succ i.isLt)).2)
  right_inv ρ := by
    ext1; apply FinsetOrder.ext
    refine List.ext_getElem
      (by simp [maxChainToAdmOrder, ρ.toFinsetOrder.length_toList]) fun i hi1 hi2 ↦ ?_
    simp only [maxChainToAdmOrder, List.getElem_ofFn]
    have hk : 1 ≤ k := Nat.pos_of_ne_zero (NeZero.ne k)
    let ii : Fin (V.powersetCard (k + 1)).card :=
      ⟨i, by simpa [maxChainToAdmOrder] using hi1⟩
    obtain ⟨_, hnot1, hins1⟩ :=
      upwardFlip_invSetQ hk (maxChainStepElem_spec (admOrderToMaxChain ρ) ii)
    have hJ : ∀ j : Fin ((V.powersetCard (k + 1)).card + 1),
        invSetQ ((admOrderToMaxChain ρ).chain j) = (ρ.toFinsetOrder.toList.take j.val).toFinset :=
      fun j ↦ invSetQ_zieglerSymm _
    rw [hJ ii.succ, hJ ii.castSucc] at hins1; rw [hJ ii.castSucc] at hnot1
    have htake : ρ.toFinsetOrder.toList.take ii.succ.val =
        ρ.toFinsetOrder.toList.take ii.val ++ [ρ.toFinsetOrder.toList[i]] := by
      change ρ.toFinsetOrder.toList.take (i + 1) = _
      rw [List.take_add_one, List.getElem?_eq_getElem hi2, Option.toList_some]
    have heq_ins : insert (maxChainStepElem (admOrderToMaxChain ρ) ii)
        (ρ.toFinsetOrder.toList.take ii.castSucc.val).toFinset =
        insert ρ.toFinsetOrder.toList[i]
            (ρ.toFinsetOrder.toList.take ii.castSucc.val).toFinset := by
      rw [← hins1, htake, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq]
      ext y; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    exact (Finset.mem_insert.mp (heq_ins ▸
      Finset.mem_insert_self (maxChainStepElem (admOrderToMaxChain ρ) ii) _)).resolve_right hnot1

end ZieglerCore

end HigherBruhat
