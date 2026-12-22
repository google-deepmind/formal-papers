module

public import PaperLib.Combinatorics.InfiniteMatching.TransfiniteString

/-!
# Half-Split Gluing, Single-Vertex Step, and the Countable-$S$ Matching Theorem

This file establishes the structural closure properties of Wojciechowski's $\mu$-admissibility
criterion (`BipartiteGraph.IsMuAdmissible`), the half-split gluing lemma across partitions of top
and bottom parts, the Zorn-lemma single-vertex matching step preserving $\mu$-admissibility of the
residual graph, and the unconditional countable-$S$ bipartite matching theorem with zero degree
restrictions on either part.

## Main declarations

- `BipartiteGraph.Iso.isSaturated_comp_iff`, `BipartiteGraph.Iso.isMuAdmissible_iff`: invariance of
  saturation and $\mu$-admissibility under part-preserving bipartite graph isomorphisms.
- `BipartiteGraph.IsMuAdmissible.induce_of_topNeighborSet_subset`,
  `BipartiteGraph.IsMuAdmissible.induce_univ`: closed-neighborhood induced-subgraph preservation.
- `BipartiteGraph.IsMuAdmissible.of_compl`, `BipartiteGraph.IsMuAdmissible.of_partition`,
  `BipartiteGraph.isMuAdmissible_iff_of_compl_closed`: half-split and block-partition gluing for
  $\mu$-admissibility.
- `BipartiteGraph.IsMuAdmissible.exists_adj_induce_compl_singleton`,
  `BipartiteGraph.IsMuAdmissible.exists_adj_induce_diff_singleton`: single-vertex matching step
  preserving $\mu$-admissibility on the residual induced subgraph.
- `BipartiteGraph.exists_injective_adj_iff_isMuAdmissible_of_countable`,
  `BipartiteGraph.exists_isMatching_coversTop_univ_iff_isMuAdmissible_of_countable`: countable-$S$
  bipartite matching theorem.

## References

* J. Pascal Gollin, Attila Joó, *Matching variables to equations in infinite linear equation
  systems*, arXiv:2211.12917 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

namespace BipartiteGraph

/-! ### 1. Isomorphism and Closed-Subgraph Transfer -/

section Transfer

private lemma Iso.isSaturated_comp {S₁ T₁ S₂ T₂ : Type*} {G₁ : BipartiteGraph S₁ T₁}
    {G₂ : BipartiteGraph S₂ T₂} (e : G₁.Iso G₂) {α : Ordinal.{w}}
    {f : Set.Iio α → S₁ ⊕ T₁} (hf : G₁.IsSaturated f) :
    G₂.IsSaturated (Sum.map e.topEquiv e.botEquiv ∘ f) := by
  rw [isSaturated_def] at hf ⊢
  intro ξ s₂ hs₂ t₂ ht₂
  rcases hfx : f ξ with s₁ | t₁
  · simp only [Function.comp_apply, hfx, Sum.map_inl, Sum.inl.injEq] at hs₂
    subst hs₂
    have ht : e.botEquiv (e.botEquiv.symm t₂) = t₂ := e.botEquiv.apply_symm_apply t₂
    have hadj₁ : e.botEquiv.symm t₂ ∈ G₁.topNeighborSet s₁ := by
      rw [mem_topNeighborSet, ← e.map_rel_iff, ht]; exact ht₂
    obtain ⟨η, hη⟩ := mem_botRange_iff.mp (hf ξ s₁ hfx hadj₁)
    rw [restrictLe_apply] at hη
    exact mem_botRange_iff.mpr ⟨η, by simp [restrictLe_apply, Function.comp_apply, hη, ht]⟩
  · simp [Function.comp_apply, hfx] at hs₂

/-- Transporting an ordinal-indexed sequence along a part-preserving bipartite graph isomorphism
preserves saturation. -/
theorem Iso.isSaturated_comp_iff {S₁ T₁ S₂ T₂ : Type*} {G₁ : BipartiteGraph S₁ T₁}
    {G₂ : BipartiteGraph S₂ T₂} (e : G₁.Iso G₂) {α : Ordinal.{w}}
    (f : Set.Iio α → S₁ ⊕ T₁) :
    G₂.IsSaturated (Sum.map e.topEquiv e.botEquiv ∘ f) ↔ G₁.IsSaturated f := by
  refine ⟨fun hf ↦ ?_, e.isSaturated_comp⟩
  have hcomp :
      Sum.map e.symm.topEquiv e.symm.botEquiv ∘ (Sum.map e.topEquiv e.botEquiv ∘ f) = f := by
    ext ξ; rcases hfx : f ξ with s | t <;> simp [hfx]
  exact hcomp ▸ e.symm.isSaturated_comp hf

/-- Part-preserving bipartite graph isomorphisms preserve $\mu$-admissibility across arbitrary
universes. -/
theorem Iso.isMuAdmissible_iff {S₁ T₁ S₂ T₂ : Type*} {G₁ : BipartiteGraph S₁ T₁}
    {G₂ : BipartiteGraph S₂ T₂} (e : G₁.Iso G₂) :
    G₁.IsMuAdmissible ↔ G₂.IsMuAdmissible := by
  refine ⟨fun h₁ ↦ (isMuAdmissible_def G₂).mpr fun _ f hf_inj hf_sat ↦ ?_,
    fun h₂ ↦ (isMuAdmissible_def G₁).mpr fun _ f hf_inj hf_sat ↦ ?_⟩
  · have hinj := (e.symm.topEquiv.injective.sumMap e.symm.botEquiv.injective).comp hf_inj
    simpa [mu_comp_sumMap] using h₁.mu_nonneg hinj (e.symm.isSaturated_comp hf_sat)
  · have hinj := (e.topEquiv.injective.sumMap e.botEquiv.injective).comp hf_inj
    simpa [mu_comp_sumMap] using h₂.mu_nonneg hinj (e.isSaturated_comp hf_sat)

/-- If `G` is $\mu$-admissible and every `s ∈ S'` has `G.topNeighborSet s ⊆ T'`, then the induced
bipartite subgraph `G.induce S' T'` is $\mu$-admissible. -/
theorem IsMuAdmissible.induce_of_topNeighborSet_subset {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hG : G.IsMuAdmissible) {S' : Set S} {T' : Set T}
    (hclosed : ∀ s ∈ S', G.topNeighborSet s ⊆ T') :
    (G.induce S' T').IsMuAdmissible :=
  (isMuAdmissible_def _).mpr fun _ f hf_inj hf_sat ↦ by
    have hinj := (Subtype.val_injective.sumMap Subtype.val_injective).comp hf_inj
    simpa [mu_comp_sumMap] using hG.mu_nonneg hinj (hf_sat.map_induce hclosed)

/-- Retaining the entire bottom part `Set.univ : Set T` preserves $\mu$-admissibility for any top
subset `S' : Set S`. -/
theorem IsMuAdmissible.induce_univ {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    (hG : G.IsMuAdmissible) (S' : Set S) :
    (G.induce S' Set.univ).IsMuAdmissible :=
  hG.induce_of_topNeighborSet_subset fun _ _ _ _ ↦ trivial

end Transfer

/-! ### 2. Extended Integer Arithmetic and Half-Split Gluing -/

section HalfSplitGluing

private lemma eint_exists_int_of_nonneg_of_ne_top {x : EInt} (h0 : 0 ≤ x) (htop : x ≠ ⊤) :
    ∃ z : ℤ, 0 ≤ z ∧ x = (z : EInt) := by
  induction x using WithBotTop.rec with
  | bot => exact False.elim ((WithBot.bot_lt_coe (0 : WithTop ℤ)).not_ge h0)
  | coe z => exact ⟨z, WithBotTop.coe_le_coe.mp h0, rfl⟩
  | top => exact False.elim (htop rfl)

private lemma eint_zero_add (x : EInt) : 0 + x = x := by
  induction x using WithBotTop.rec with
  | bot => rfl
  | coe z => change (((0 + z : ℤ)) : EInt) = (z : EInt); simp
  | top => rfl

private lemma eint_coe_zero_add (x : EInt) : ((0 : ℤ) : EInt) + x = x := eint_zero_add x

private lemma eint_add_comm (x y : EInt) : x + y = y + x := by
  induction x using WithBotTop.rec <;> induction y using WithBotTop.rec <;>
    first | rfl | (change (((_ + _ : ℤ)) : EInt) = (((_ + _ : ℤ)) : EInt); congr 1; omega)

private lemma eint_add_assoc (x y z : EInt) : x + y + z = x + (y + z) := by
  induction x using WithBotTop.rec <;> induction y using WithBotTop.rec <;>
    induction z using WithBotTop.rec <;>
    first | rfl | (change (((_ + _ + _ : ℤ)) : EInt) = (((_ + (_ + _) : ℤ)) : EInt); congr 1; omega)

private lemma eint_add_le_add {a b c d : EInt} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  refine (add_le_add_left h₁ c).trans ?_
  rw [eint_add_comm b c, eint_add_comm b d]
  exact add_le_add_left h₂ b

private lemma eint_top_add_of_nonneg {y : EInt} (hy : 0 ≤ y) : (⊤ : EInt) + y = ⊤ := by
  induction y using WithBotTop.rec with
  | bot => exact False.elim ((WithBot.bot_lt_coe (0 : WithTop ℤ)).not_ge hy)
  | coe _ => rfl
  | top => rfl

private lemma eint_int_le_of_sub_one_lt {z : ℤ} {x : EInt} (hx0 : 0 ≤ x)
    (hlt : ((z - 1 : ℤ) : EInt) < x) : ((z : ℤ) : EInt) ≤ x := by
  rcases eq_or_ne x ⊤ with rfl | hne
  · exact le_top
  · obtain ⟨w, _, rfl⟩ := eint_exists_int_of_nonneg_of_ne_top hx0 hne
    rw [WithBotTop.coe_lt_coe] at hlt; rw [WithBotTop.coe_le_coe]; omega

private lemma eint_int_add_le_iSup_iInf {ι : Type*} [SemilatticeSup ι]
    {A B M : ι → EInt} {p q : ℤ}
    (hp : ((p : ℤ) : EInt) ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, A j)
    (hq : ((q : ℤ) : EInt) ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, B j)
    (hA0 : ∀ i : ι, 0 ≤ A i) (hB0 : ∀ i : ι, 0 ≤ B i)
    (hle : ∀ i : ι, A i + B i ≤ M i) :
    ((p + q : ℤ) : EInt) ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, M j := by
  obtain ⟨i₁, hi₁⟩ :=
    lt_iSup_iff.mp ((WithBotTop.coe_lt_coe.mpr (by omega : p - 1 < p)).trans_le hp)
  obtain ⟨i₂, hi₂⟩ :=
    lt_iSup_iff.mp ((WithBotTop.coe_lt_coe.mpr (by omega : q - 1 < q)).trans_le hq)
  refine le_iSup_of_le (i₁ ⊔ i₂) (le_iInf₂ fun j (hj : i₁ ⊔ i₂ ≤ j) ↦ ?_)
  have hjA := eint_int_le_of_sub_one_lt (hA0 j) (hi₁.trans_le (iInf₂_le j (le_sup_left.trans hj)))
  have hjB := eint_int_le_of_sub_one_lt (hB0 j) (hi₂.trans_le (iInf₂_le j (le_sup_right.trans hj)))
  have hsum : ((p + q : ℤ) : EInt) = ((p : ℤ) : EInt) + ((q : ℤ) : EInt) := rfl
  exact (hsum ▸ eint_add_le_add hjA hjB).trans (hle j)

private lemma eint_add_le_iSup_iInf {ι : Type*} [SemilatticeSup ι]
    {A B M : ι → EInt} {a b : EInt} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, A j)
    (hb : b ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, B j)
    (hA0 : ∀ i : ι, 0 ≤ A i) (hB0 : ∀ i : ι, 0 ≤ B i)
    (hle : ∀ i : ι, A i + B i ≤ M i) :
    a + b ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, M j := by
  have h0_rhs : 0 ≤ ⨆ i : ι, ⨅ j ∈ Set.Ici i, M j :=
    eint_int_add_le_iSup_iInf (ha0.trans ha) (hb0.trans hb) hA0 hB0 hle
  rcases eq_or_ne a ⊤ with rfl | ha_ne
  · rw [eint_top_add_of_nonneg hb0, top_le_iff]
    by_contra hne_top
    obtain ⟨m, _, hm⟩ := eint_exists_int_of_nonneg_of_ne_top h0_rhs hne_top
    have hcontra :=
      eint_int_add_le_iSup_iInf (p := m + 1) (q := 0) (le_top.trans ha) (hb0.trans hb) hA0 hB0 hle
    rw [hm, WithBotTop.coe_le_coe] at hcontra; omega
  · rcases eq_or_ne b ⊤ with rfl | hb_ne
    · rw [eint_add_comm, eint_top_add_of_nonneg ha0, top_le_iff]
      by_contra hne_top
      obtain ⟨m, _, hm⟩ := eint_exists_int_of_nonneg_of_ne_top h0_rhs hne_top
      have hcontra :=
        eint_int_add_le_iSup_iInf (p := 0) (q := m + 1) (ha0.trans ha) (le_top.trans hb) hA0 hB0 hle
      rw [hm, WithBotTop.coe_le_coe] at hcontra; omega
    · obtain ⟨p, _, rfl⟩ := eint_exists_int_of_nonneg_of_ne_top ha0 ha_ne
      obtain ⟨q, _, rfl⟩ := eint_exists_int_of_nonneg_of_ne_top hb0 hb_ne
      exact eint_int_add_le_iSup_iInf ha hb hA0 hB0 hle

private def memPartSet {S : Type u} {T : Type v} (S' : Set S) (T' : Set T) : S ⊕ T → Prop
  | Sum.inl s => s ∈ S'
  | Sum.inr t => t ∈ T'

private def extractPartVal {S : Type u} {T : Type v} {S' : Set S} {T' : Set T}
    (x : S ⊕ T) (hx : memPartSet S' T' x) : S' ⊕ T' :=
  match x, hx with
  | Sum.inl s, hs => Sum.inl ⟨s, hs⟩
  | Sum.inr t, ht => Sum.inr ⟨t, ht⟩

private lemma map_extractPartVal {S : Type u} {T : Type v} {S' : Set S} {T' : Set T}
    (x : S ⊕ T) (hx : memPartSet S' T' x) :
    Sum.map Subtype.val Subtype.val (extractPartVal x hx) = x := by
  cases x <;> rfl

private lemma ord_sSup_le {s : Set Ordinal.{w}} {b : Ordinal.{w}} (h : ∀ x ∈ s, x ≤ b) :
    sSup s ≤ b := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · exact csSup_le hs h

private def cutSet {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (β : Ordinal.{w}) : Set Ordinal.{w + 1} :=
  {x | ∃ η : Set.Iio τ, (π η).val.val < β ∧ x = η.val + 1}

private noncomputable def cutOrd {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (β : Ordinal.{w}) : Ordinal.{w + 1} :=
  sSup (cutSet π β)

private lemma cutSet_bddAbove {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (β : Ordinal.{w}) : BddAbove (cutSet π β) :=
  ⟨τ, fun _ ⟨η, _, hx⟩ ↦ hx ▸ Order.add_one_le_of_lt η.property.out⟩

private lemma cutOrd_le {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (β : Ordinal.{w}) : cutOrd π β ≤ τ :=
  ord_sSup_le fun _ ⟨η, _, hx⟩ ↦ hx ▸ Order.add_one_le_of_lt η.property.out

private lemma lt_cutOrd_iff {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (β : Ordinal.{w}) (ζ : Ordinal.{w + 1}) :
    ζ < cutOrd π β ↔ ∃ hζ : ζ < τ, (π ⟨ζ, hζ⟩).val.val < β := by
  refine ⟨fun hlt ↦ ?_, fun ⟨hζ, hβ⟩ ↦
    (lt_add_one ζ).trans_le (le_csSup (cutSet_bddAbove π β) ⟨⟨ζ, hζ⟩, hβ, rfl⟩)⟩
  have hne : (cutSet π β).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    change ζ < sSup (cutSet π β) at hlt
    rw [hemp, sSup_empty] at hlt
    exact not_lt_bot hlt
  obtain ⟨_, ⟨η, hηβ, rfl⟩, hζη⟩ := (lt_csSup_iff (cutSet_bddAbove π β) hne).mp hlt
  have hle : ζ ≤ η.val := Order.lt_add_one_iff.mp hζη
  have hζ : ζ < τ := lt_of_le_of_lt hle η.property.out
  have hπ_le : π ⟨ζ, hζ⟩ ≤ π η := π.monotone (Subtype.mk_le_mk.mpr hle)
  exact ⟨hζ, lt_of_le_of_lt (Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hπ_le)) hηβ⟩

private lemma ord_eq_of_forall_lt_iff {o₁ o₂ : Ordinal.{w}} (h : ∀ ζ, ζ < o₁ ↔ ζ < o₂) :
    o₁ = o₂ :=
  le_antisymm (le_of_not_gt fun hlt ↦ ((h o₂).mp hlt).false)
    (le_of_not_gt fun hlt ↦ ((h o₁).mpr hlt).false)

private lemma cutOrd_zero {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) : cutOrd π 0 = 0 :=
  ord_eq_of_forall_lt_iff fun ζ ↦ by simp [lt_cutOrd_iff]

private lemma cutOrd_mono {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) {γ β : Ordinal.{w}} (h : γ ≤ β) : cutOrd π γ ≤ cutOrd π β :=
  le_of_not_gt fun hlt ↦ by
    obtain ⟨hζ, hζβ⟩ := (lt_cutOrd_iff π γ _).mp hlt
    exact ((lt_cutOrd_iff π β _).mpr ⟨hζ, lt_of_lt_of_le hζβ h⟩).false

private lemma cutOrd_apply_val {α : Ordinal.{w}} {I : Set (Set.Iio α)} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥I) (η : Set.Iio τ) : cutOrd π (π η).val.val = η.val :=
  ord_eq_of_forall_lt_iff fun ζ ↦ by
    rw [lt_cutOrd_iff]
    refine ⟨fun ⟨hζ, hlt⟩ ↦ ?_, fun hlt ↦ ?_⟩
    · have hπ : π ⟨ζ, hζ⟩ < π η := Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mpr hlt)
      exact Subtype.mk_lt_mk.mp (π.lt_iff_lt.mp hπ)
    · have hζ : ζ < τ := hlt.trans η.property.out
      have hπ : π ⟨ζ, hζ⟩ < π η := π.lt_iff_lt.mpr (Subtype.mk_lt_mk.mpr hlt)
      exact ⟨hζ, Subtype.mk_lt_mk.mp (Subtype.mk_lt_mk.mp hπ)⟩

private lemma cutOrd_add_one_of_notMem {α : Ordinal.{w}} {I : Set (Set.Iio α)}
    {τ : Ordinal.{w + 1}} (π : Set.Iio τ ≃o ↥I) (δ : Set.Iio α) (hnot : δ ∉ I) :
    cutOrd π (δ.val + 1) = cutOrd π δ.val :=
  ord_eq_of_forall_lt_iff fun ζ ↦ by
    simp only [lt_cutOrd_iff]
    refine ⟨fun ⟨hζ, hlt⟩ ↦ ⟨hζ, ?_⟩, fun ⟨hζ, hlt⟩ ↦ ⟨hζ, hlt.trans (lt_add_one δ.val)⟩⟩
    rcases (Order.lt_add_one_iff.mp hlt).lt_or_eq with h | hEq
    · exact h
    · exact False.elim (hnot (Subtype.ext hEq ▸ (π ⟨ζ, hζ⟩).property))

private lemma cutOrd_add_one_of_mem {α : Ordinal.{w}} {I : Set (Set.Iio α)}
    {τ : Ordinal.{w + 1}} (π : Set.Iio τ ≃o ↥I) (δ : Set.Iio α) (hmem : δ ∈ I) :
    cutOrd π (δ.val + 1) = (π.symm ⟨δ, hmem⟩).val + 1 := by
  let η₀ := π.symm ⟨δ, hmem⟩
  have hπη₀ : (π η₀).val.val = δ.val :=
      congrArg (fun x : ↥I ↦ x.val.val) (π.apply_symm_apply ⟨δ, hmem⟩)
  refine ord_eq_of_forall_lt_iff fun ζ ↦ ?_
  rw [lt_cutOrd_iff, Order.lt_add_one_iff]
  refine ⟨fun ⟨hζ, hlt⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hle_δ : (π ⟨ζ, hζ⟩).val.val ≤ (π η₀).val.val := hπη₀.symm ▸ Order.lt_add_one_iff.mp hlt
    have hπ : π ⟨ζ, hζ⟩ ≤ π η₀ := Subtype.mk_le_mk.mpr (Subtype.mk_le_mk.mpr hle_δ)
    exact Subtype.mk_le_mk.mp (π.le_iff_le.mp hπ)
  · have hζ : ζ < τ := lt_of_le_of_lt hle η₀.property.out
    have hπ : π ⟨ζ, hζ⟩ ≤ π η₀ := π.le_iff_le.mpr (Subtype.mk_le_mk.mpr hle)
    have hle_δ : (π ⟨ζ, hζ⟩).val.val ≤ δ.val :=
      hπη₀ ▸ Subtype.mk_le_mk.mp (Subtype.mk_le_mk.mp hπ)
    exact ⟨hζ, Order.lt_add_one_iff.mpr hle_δ⟩

private lemma mu_restrictLe_congr {X Y : Type*} {τ c₁ c₂ : Ordinal.{w}}
    (F : Set.Iio τ → X ⊕ Y) (hc₁ : c₁ ≤ τ) (hc₂ : c₂ ≤ τ) (hEq : c₁ = c₂) :
    mu (restrictLe F hc₁) = mu (restrictLe F hc₂) := by
  subst hEq; rfl

private lemma isSaturated_subStr {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {S' : Set S} {T' : Set T} {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T}
    (hf_sat : G.IsSaturated f) {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥{ξ : Set.Iio α | memPartSet S' T' (f ξ)}) :
    (G.induce S' T').IsSaturated (fun η : Set.Iio τ ↦ extractPartVal (f (π η).val)
        (π η).property) := by
  rw [isSaturated_def]
  intro η s' hs' t' ht'
  have hf_val : f (π η).val = Sum.inl s'.val := by
    have h := congrArg (Sum.map Subtype.val Subtype.val) hs'
    rwa [map_extractPartVal] at h
  have hadj : t'.val ∈ G.topNeighborSet s'.val := (induce_adj G S' T' s' t').mp ht'
  obtain ⟨ζ₀, hζ₀⟩ :=
      mem_botRange_iff.mp ((isSaturated_def G f).mp hf_sat (π η).val s'.val hf_val hadj)
  rw [restrictLe_apply] at hζ₀
  let ξ₀ : Set.Iio α := ⟨ζ₀.val, ζ₀.property.out.trans (π η).val.property.out⟩
  have hξ₀_mem : memPartSet S' T' (f ξ₀) := by
    change memPartSet S' T' (f ⟨ζ₀.val, _⟩); rw [hζ₀]; exact t'.property
  let η₀ : Set.Iio τ := π.symm ⟨ξ₀, hξ₀_mem⟩
  have hη₀_lt : η₀.val < η.val := by
    have hlt_I : (⟨ξ₀, hξ₀_mem⟩ : ↥{ξ : Set.Iio α | memPartSet S' T' (f ξ)}) < π η :=
      Subtype.mk_lt_mk.mpr (Subtype.mk_lt_mk.mpr ζ₀.property.out)
    exact Subtype.mk_lt_mk.mp (π.lt_iff_lt.mp ((π.apply_symm_apply ⟨ξ₀, hξ₀_mem⟩).symm ▸ hlt_I))
  refine mem_botRange_iff.mpr ⟨⟨η₀.val, hη₀_lt⟩, ?_⟩
  rw [restrictLe_apply]
  have hmap : Sum.map Subtype.val Subtype.val (extractPartVal (f (π η₀).val) (π η₀).property) =
      Sum.inr t'.val := by
    rw [map_extractPartVal]
    have hπ₀ : (π η₀).val = ξ₀ := congrArg Subtype.val (π.apply_symm_apply ⟨ξ₀, hξ₀_mem⟩)
    rw [hπ₀]; exact hζ₀
  rcases hex : extractPartVal (f (π η₀).val) (π η₀).property with a | b
  · simp [hex] at hmap
  · simp only [hex, Sum.map_inr, Sum.inr.injEq] at hmap
    exact congrArg Sum.inr (Subtype.ext hmap)

private lemma subMargin_succ_step {S : Type u} {T : Type v} {S' : Set S} {T' : Set T}
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} {τ : Ordinal.{w + 1}}
    (π : Set.Iio τ ≃o ↥{ξ : Set.Iio α | memPartSet S' T' (f ξ)})
    (δ : Set.Iio α) (v : S' ⊕ T') (hfv : f δ = Sum.map Subtype.val Subtype.val v) :
    ∃ (η₀ : Set.Iio τ) (hη_le : η₀.val + 1 ≤ τ),
      cutOrd π δ.val = η₀.val ∧
      cutOrd π (δ.val + 1) = η₀.val + 1 ∧
      restrictLe (fun η : Set.Iio τ ↦ extractPartVal (f (π η).val) (π η).property) hη_le
        ⟨η₀.val, lt_add_one η₀.val⟩ = v := by
  have hmem : δ ∈ {ξ : Set.Iio α | memPartSet S' T' (f ξ)} := by
    change memPartSet S' T' (f δ); rw [hfv]; rcases v with ⟨_, hs⟩ | ⟨_, ht⟩ <;> assumption
  let η₀ := π.symm ⟨δ, hmem⟩
  have hπ_val : (π η₀).val = δ := congrArg Subtype.val (π.apply_symm_apply ⟨δ, hmem⟩)
  have hcut_δ : cutOrd π δ.val = η₀.val := congrArg Subtype.val hπ_val ▸ cutOrd_apply_val π η₀
  have hη_le : η₀.val + 1 ≤ τ := Order.add_one_le_of_lt η₀.property.out
  refine ⟨η₀, hη_le, hcut_δ, cutOrd_add_one_of_mem π δ hmem, ?_⟩
  rw [restrictLe_apply]
  have hEq_η : (⟨η₀.val, lt_of_lt_of_le (lt_add_one η₀.val) hη_le⟩ : Set.Iio τ) = η₀ := rfl
  rw [hEq_η]
  have hmap : Sum.map Subtype.val Subtype.val (extractPartVal (f (π η₀).val) (π η₀).property) =
      Sum.map Subtype.val Subtype.val v := by
    rw [map_extractPartVal, hπ_val, hfv]
  exact (Subtype.val_injective.sumMap Subtype.val_injective) hmap

private lemma exists_subMargin {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {S' : Set S} {T' : Set T} (h_adm : (G.induce S' T').IsMuAdmissible)
    {α : Ordinal.{w}} {f : Set.Iio α → S ⊕ T} (hf_inj : Function.Injective f)
    (hf_sat : G.IsSaturated f) :
    ∃ a : Ordinal.{w} → EInt,
      a 0 = 0 ∧
      (∀ β ≤ α, 0 ≤ a β) ∧
      (∀ (δ : Ordinal.{w}) (hδ1 : δ + 1 ≤ α),
        (¬ memPartSet S' T' (f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩) → a (δ + 1) = a δ) ∧
        (∀ s ∈ S', f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩ = Sum.inl s →
          a (δ + 1) = a δ + ((-1 : ℤ) : EInt)) ∧
        (∀ t ∈ T', f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩ = Sum.inr t →
          a (δ + 1) = a δ + ((1 : ℤ) : EInt))) ∧
      (∀ (β : Ordinal.{w}), Order.IsSuccLimit β → β ≤ α →
        a β ≤ ⨆ γ : Set.Iio β, ⨅ δ ∈ Set.Ici γ, a δ.val) := by
  let I : Set (Set.Iio α) := {ξ | memPartSet S' T' (f ξ)}
  let τ : Ordinal.{w + 1} := Ordinal.type (· < · : ↥I → ↥I → Prop)
  let π : Set.Iio τ ≃o ↥I := OrderIso.ofRelIsoLT (Ordinal.enum (· < ·))
  let F : Set.Iio τ → S' ⊕ T' := fun η ↦ extractPartVal (f (π η).val) (π η).property
  have hF_inj : Function.Injective F := fun η₁ η₂ hEq ↦ by
    have hmap := congrArg (Sum.map Subtype.val Subtype.val) hEq
    rw [map_extractPartVal, map_extractPartVal] at hmap
    exact π.injective (Subtype.ext (hf_inj hmap))
  have hF_sat : (G.induce S' T').IsSaturated F := isSaturated_subStr hf_sat π
  let a : Ordinal.{w} → EInt := fun β ↦ mu (restrictLe F (cutOrd_le π β))
  have ha_nonneg : ∀ β : Ordinal.{w}, 0 ≤ a β := fun β ↦
    h_adm.mu_nonneg (injective_restrictLe hF_inj (cutOrd_le π β))
      (hF_sat.restrictLe (cutOrd_le π β))
  refine ⟨a, ?_, fun β _ ↦ ha_nonneg β, fun δ hδ1 ↦ ?_, fun β hβ _ ↦ ?_⟩
  · dsimp only [a]
    rw [mu_restrictLe_congr F (cutOrd_le π 0) bot_le (cutOrd_zero π), mu_zero]
  · let δ' : Set.Iio α := ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩
    refine ⟨fun hnot ↦ mu_restrictLe_congr F _ _ (cutOrd_add_one_of_notMem π δ' hnot),
      fun s hs hfs ↦ ?_, fun t ht hft ↦ ?_⟩
    · obtain ⟨η₀, hη_le, hcut_δ, hcut_succ, hlast⟩ :=
        subMargin_succ_step π δ' (Sum.inl ⟨s, hs⟩) hfs
      dsimp only [a]
      rw [mu_restrictLe_congr F _ hη_le hcut_succ, mu_add_one_inl hlast,
        restrictLe_restrictLe, mu_restrictLe_congr F _ _ hcut_δ.symm]
    · obtain ⟨η₀, hη_le, hcut_δ, hcut_succ, hlast⟩ :=
        subMargin_succ_step π δ' (Sum.inr ⟨t, ht⟩) hft
      dsimp only [a]
      rw [mu_restrictLe_congr F _ hη_le hcut_succ, mu_add_one_inr hlast,
        restrictLe_restrictLe, mu_restrictLe_congr F _ _ hcut_δ.symm]
  · by_cases hstab : ∃ γ₀ : Set.Iio β, cutOrd π β ≤ cutOrd π γ₀.val
    · obtain ⟨γ₀, hγ₀⟩ := hstab
      refine le_iSup_of_le γ₀ (le_iInf₂ fun δ (hδ : γ₀ ≤ δ) ↦ ?_)
      have hEq : cutOrd π β = cutOrd π δ.val :=
        le_antisymm (hγ₀.trans (cutOrd_mono π (Subtype.mk_le_mk.mp hδ)))
          (cutOrd_mono π δ.property.out.le)
      exact (mu_restrictLe_congr F _ _ hEq).le
    · push Not at hstab
      have hlim_cut : Order.IsSuccLimit (cutOrd π β) := by
        rw [Ordinal.isSuccLimit_iff]
        refine ⟨fun h0 ↦ (h0 ▸ hstab ⟨0, hβ.bot_lt⟩).not_ge bot_le, ?_⟩
        rw [Order.isSuccPrelimit_iff_succ_lt]
        intro ζ hζ
        obtain ⟨hζτ, hζβ⟩ := (lt_cutOrd_iff π β ζ).mp hζ
        have hγ₁ : (π ⟨ζ, hζτ⟩).val.val + 1 < β := hβ.add_one_lt hζβ
        have hζ_lt : ζ < cutOrd π ((π ⟨ζ, hζτ⟩).val.val + 1) :=
          (lt_cutOrd_iff π _ ζ).mpr ⟨hζτ, lt_add_one _⟩
        exact (Order.succ_le_of_lt hζ_lt).trans_lt (hstab ⟨_, hγ₁⟩)
      dsimp only [a]
      rw [mu_limit_eq_iSup_iInf hlim_cut]
      refine iSup_le fun η₀ ↦ ?_
      obtain ⟨hη₀τ, hη₀β⟩ := (lt_cutOrd_iff π β η₀.val).mp η₀.property.out
      let γ₀ : Set.Iio β := ⟨(π ⟨η₀.val, hη₀τ⟩).val.val, hη₀β⟩
      have hcut_γ₀ : cutOrd π γ₀.val = η₀.val := cutOrd_apply_val π ⟨η₀.val, hη₀τ⟩
      refine le_iSup_of_le γ₀ (le_iInf₂ fun δ (hδ : γ₀ ≤ δ) ↦ ?_)
      have hδ_lt : cutOrd π δ.val < cutOrd π β := hstab δ
      have hη₀_le : η₀ ≤ ⟨cutOrd π δ.val, hδ_lt⟩ :=
        Subtype.mk_le_mk.mpr (hcut_γ₀ ▸ cutOrd_mono π (Subtype.mk_le_mk.mp hδ))
      exact (iInf₂_le ⟨cutOrd π δ.val, hδ_lt⟩ hη₀_le).trans_eq (by rw [restrictLe_restrictLe])

/-- **Half-Split Gluing Lemma** (complement form, generalized without cross-edge restrictions): if
both `(G.induce S₁ T₁)` and `(G.induce S₁ᶜ T₁ᶜ)` are $\mu$-admissible, then `G` is
$\mu$-admissible. -/
theorem IsMuAdmissible.of_compl {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {S₁ : Set S} {T₁ : Set T}
    (h₁ : (G.induce S₁ T₁).IsMuAdmissible)
    (h₂ : (G.induce S₁ᶜ T₁ᶜ).IsMuAdmissible) :
    G.IsMuAdmissible := by
  rw [isMuAdmissible_def]
  intro α f hf_inj hf_sat
  obtain ⟨a, ha0, ha_nn, ha_succ, ha_lim⟩ := exists_subMargin h₁ hf_inj hf_sat
  obtain ⟨b, hb0, hb_nn, hb_succ, hb_lim⟩ := exists_subMargin h₂ hf_inj hf_sat
  have hmain : ∀ (β : Ordinal.{max u v}) (hβ : β ≤ α),
      a β + b β ≤ mu (restrictLe f hβ) := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => intro hβ; rw [ha0, hb0, eint_zero_add, mu_zero]
    | add_one δ ih =>
      intro hδ1
      have hδ : δ ≤ α := (lt_add_one δ).le.trans hδ1
      have hih := ih hδ
      have hrest : restrictLe (restrictLe f hδ1) (lt_add_one δ).le = restrictLe f hδ := rfl
      rcases hlast : f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩ with s | t
      · have hlast' : restrictLe f hδ1 ⟨δ, lt_add_one δ⟩ = Sum.inl s := hlast
        rw [mu_add_one_inl hlast', hrest]
        by_cases hs : s ∈ S₁
        · have hs_not : ¬ memPartSet S₁ᶜ T₁ᶜ (f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩) := by
            rw [hlast]; exact fun hc ↦ hc hs
          rw [(ha_succ δ hδ1).2.1 s hs hlast, (hb_succ δ hδ1).1 hs_not,
            eint_add_assoc, eint_add_comm ((-1 : ℤ) : EInt) (b δ), ← eint_add_assoc]
          exact add_le_add_left hih _
        · have hs_not : ¬ memPartSet S₁ T₁ (f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩) := by
            rw [hlast]; exact hs
          rw [(ha_succ δ hδ1).1 hs_not, (hb_succ δ hδ1).2.1 s hs hlast, ← eint_add_assoc]
          exact add_le_add_left hih _
      · have hlast' : restrictLe f hδ1 ⟨δ, lt_add_one δ⟩ = Sum.inr t := hlast
        rw [mu_add_one_inr hlast', hrest]
        by_cases ht : t ∈ T₁
        · have ht_not : ¬ memPartSet S₁ᶜ T₁ᶜ (f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩) := by
            rw [hlast]; exact fun hc ↦ hc ht
          rw [(ha_succ δ hδ1).2.2 t ht hlast, (hb_succ δ hδ1).1 ht_not,
            eint_add_assoc, eint_add_comm ((1 : ℤ) : EInt) (b δ), ← eint_add_assoc]
          exact add_le_add_left hih _
        · have ht_not : ¬ memPartSet S₁ T₁ (f ⟨δ, lt_of_lt_of_le (lt_add_one δ) hδ1⟩) := by
            rw [hlast]; exact ht
          rw [(ha_succ δ hδ1).1 ht_not, (hb_succ δ hδ1).2.2 t ht hlast, ← eint_add_assoc]
          exact add_le_add_left hih _
    | limit β hβ ih =>
      intro hβα
      have hne : Nonempty (Set.Iio β) := ⟨⟨0, hβ.bot_lt⟩⟩
      rw [mu_limit_eq_iSup_iInf hβ]
      refine eint_add_le_iSup_iInf (ha_nn β hβα) (hb_nn β hβα)
        (ha_lim β hβ hβα) (hb_lim β hβ hβα)
        (fun γ ↦ ha_nn γ.val (γ.property.out.le.trans hβα))
        (fun γ ↦ hb_nn γ.val (γ.property.out.le.trans hβα)) fun γ ↦ ?_
      rw [restrictLe_restrictLe]
      exact ih γ.val γ.property.out (γ.property.out.le.trans hβα)
  have h0 : (0 : EInt) ≤ a α + b α := by
    simpa [eint_zero_add] using eint_add_le_add (ha_nn α le_rfl) (hb_nn α le_rfl)
  simpa using h0.trans (hmain α le_rfl)

private lemma eq_compl_of_disjoint_union {X : Type*} {A B : Set X}
    (hd : Disjoint A B) (hu : A ∪ B = Set.univ) : B = Aᶜ := by
  ext x
  exact ⟨fun hxB hxA ↦ Set.disjoint_left.mp hd hxA hxB,
    fun hxA ↦ (Set.eq_univ_iff_forall.mp hu x).resolve_left hxA⟩

/-- **Half-Split Gluing Lemma** (partition form): if `S = S₁ ⊔ S₂` and `T = T₁ ⊔ T₂` are partitions
such that both `(G.induce S₁ T₁)` and `(G.induce S₂ T₂)` are $\mu$-admissible, then `G` is
$\mu$-admissible. -/
theorem IsMuAdmissible.of_partition {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {S₁ S₂ : Set S} {T₁ T₂ : Set T}
    (hS_disj : Disjoint S₁ S₂) (hS_univ : S₁ ∪ S₂ = Set.univ)
    (hT_disj : Disjoint T₁ T₂) (hT_univ : T₁ ∪ T₂ = Set.univ)
    (h₁ : (G.induce S₁ T₁).IsMuAdmissible)
    (h₂ : (G.induce S₂ T₂).IsMuAdmissible) :
    G.IsMuAdmissible := by
  rw [eq_compl_of_disjoint_union hS_disj hS_univ, eq_compl_of_disjoint_union hT_disj hT_univ] at h₂
  exact IsMuAdmissible.of_compl h₁ h₂

/-- Triangular $\mu$-admissibility equivalence: when `S₁` has all `G`-neighbors inside `T₁` and the
complementary block `G.induce S₁ᶜ T₁ᶜ` is $\mu$-admissible, `G` is $\mu$-admissible if and only if
`G.induce S₁ T₁` is $\mu$-admissible. -/
theorem isMuAdmissible_iff_of_compl_closed {S : Type u} {T : Type v} {G : BipartiteGraph S T}
    {S₁ : Set S} {T₁ : Set T}
    (hclosed : ∀ s ∈ S₁, G.topNeighborSet s ⊆ T₁)
    (h₂ : (G.induce S₁ᶜ T₁ᶜ).IsMuAdmissible) :
    G.IsMuAdmissible ↔ (G.induce S₁ T₁).IsMuAdmissible :=
  ⟨fun hG ↦ hG.induce_of_topNeighborSet_subset hclosed, fun h₁ ↦ IsMuAdmissible.of_compl h₁ h₂⟩

end HalfSplitGluing

/-! ### 3. Maximal Tight Saturated Subset and Single-Vertex Matching Step -/

section SingleVertexStep

private def eintAddIntIso (k : ℤ) : EInt ≃o EInt where
  toFun x := x + ((k : ℤ) : EInt)
  invFun x := x + ((-k : ℤ) : EInt)
  left_inv x := by
    induction x using WithBotTop.rec with
    | bot => rfl
    | coe z => change ((((z + k) + (-k) : ℤ)) : EInt) = (z : EInt); congr 1; omega
    | top => rfl
  right_inv x := by
    induction x using WithBotTop.rec with
    | bot => rfl
    | coe z => change ((((z + (-k)) + k : ℤ)) : EInt) = (z : EInt); congr 1; omega
    | top => rfl
  map_rel_iff' {x y} := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h _⟩
    change x + ((k : ℤ) : EInt) ≤ y + ((k : ℤ) : EInt) at h
    have h' := add_le_add_left h ((-k : ℤ) : EInt)
    rw [eint_add_assoc, eint_add_assoc] at h'
    have h0 : ((k : ℤ) : EInt) + ((-k : ℤ) : EInt) = 0 := by
      change (((k + (-k) : ℤ)) : EInt) = ((0 : ℤ) : EInt); congr 1; omega
    rw [h0, eint_add_comm x 0, eint_zero_add, eint_add_comm y 0, eint_zero_add] at h'
    exact h'

private noncomputable def concatStr {X : Type*} {α β : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) : Set.Iio (α + β) → X :=
  fun ξ ↦ by
    classical
    exact if h : ξ.val < α then f ⟨ξ.val, h⟩
      else g ⟨ξ.val - α, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr ξ.property.out⟩

private lemma concatStr_apply_lt {X : Type*} {α β : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) {ξ : Set.Iio (α + β)} (h : ξ.val < α) :
    concatStr f g ξ = f ⟨ξ.val, h⟩ := by
  unfold concatStr; simp only [h, ↓reduceDIte]

private lemma concatStr_apply_not_lt {X : Type*} {α β : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) {ξ : Set.Iio (α + β)} (h : ¬ ξ.val < α) :
    concatStr f g ξ = g ⟨ξ.val - α, (Ordinal.sub_lt_of_le (not_lt.mp h)).mpr ξ.property.out⟩ := by
  unfold concatStr; simp only [h, ↓reduceDIte]

private lemma concatStr_apply_add {X : Type*} {α β : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) (η : Set.Iio β) :
    concatStr f g ⟨α + η.val, (add_lt_add_iff_left α).mpr η.property.out⟩ = g η := by
  have hnot : ¬ α + η.val < α := not_lt_of_ge le_self_add
  rw [concatStr_apply_not_lt f g hnot]
  congr 1; ext; exact Ordinal.add_sub_cancel α η.val

private lemma injective_concatStr {X : Type*} {α β : Ordinal.{w}}
    {f : Set.Iio α → X} {g : Set.Iio β → X}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hdisj : ∀ ξ η, f ξ ≠ g η) :
    Function.Injective (concatStr f g) := by
  intro ξ₁ ξ₂ hEq
  by_cases h₁ : ξ₁.val < α <;> by_cases h₂ : ξ₂.val < α
  · rw [concatStr_apply_lt f g h₁, concatStr_apply_lt f g h₂] at hEq
    exact Subtype.ext (Subtype.mk.inj (hf hEq))
  · rw [concatStr_apply_lt f g h₁, concatStr_apply_not_lt f g h₂] at hEq
    exact False.elim (hdisj _ _ hEq)
  · rw [concatStr_apply_not_lt f g h₁, concatStr_apply_lt f g h₂] at hEq
    exact False.elim (hdisj _ _ hEq.symm)
  · rw [concatStr_apply_not_lt f g h₁, concatStr_apply_not_lt f g h₂] at hEq
    have hsub := Subtype.mk.inj (hg hEq)
    exact Subtype.ext (by
      rw [← Ordinal.add_sub_cancel_of_le (not_lt.mp h₁),
        ← Ordinal.add_sub_cancel_of_le (not_lt.mp h₂), hsub])

private lemma restrictLe_concatStr_left {X : Type*} {α β : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) :
    restrictLe (concatStr f g) (le_self_add : α ≤ α + β) = f := by
  ext ξ; exact concatStr_apply_lt f g ξ.property.out

private lemma restrictLe_concatStr_add {X : Type*} {α β γ : Ordinal.{w}}
    (f : Set.Iio α → X) (g : Set.Iio β → X) (hγ : γ ≤ β) :
    restrictLe (concatStr f g) ((add_le_add_iff_left α).mpr hγ) =
      concatStr f (restrictLe g hγ) := by
  ext ξ
  rw [restrictLe_apply]
  let ξ' : Set.Iio (α + β) :=
      ⟨ξ.val, lt_of_lt_of_le ξ.property.out ((add_le_add_iff_left α).mpr hγ)⟩
  change concatStr f g ξ' = concatStr f (restrictLe g hγ) ξ
  by_cases h : ξ.val < α
  · rw [concatStr_apply_lt (ξ := ξ') f g h, concatStr_apply_lt f (restrictLe g hγ) h]
  · rw [concatStr_apply_not_lt (ξ := ξ') f g h,
      concatStr_apply_not_lt f (restrictLe g hγ) h, restrictLe_apply]

private def iioEqIso {a b : Ordinal.{w}} (h : a = b) : Set.Iio a ≃o Set.Iio b where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma mu_concatStr_of_mu_eq_int {S : Type u} {T : Type v} {α β : Ordinal.{w}}
    {f : Set.Iio α → S ⊕ T} (g : Set.Iio β → S ⊕ T) {k : ℤ}
    (hf : mu f = ((k : ℤ) : EInt)) :
    mu (concatStr f g) = mu g + ((k : ℤ) : EInt) := by
  induction β using Ordinal.limitRecOn with
  | zero =>
    have hcomp : concatStr f g ∘ iioEqIso (add_zero α).symm = f := by
      ext ξ; simp only [Function.comp_apply, iioEqIso]; exact concatStr_apply_lt f g ξ.property.out
    rw [← mu_comp_orderIso (concatStr f g) (iioEqIso (add_zero α).symm), hcomp, hf, mu_zero,
      eint_zero_add]
  | add_one γ ih =>
    have he_eq : α + (γ + 1) = (α + γ) + 1 := (add_assoc α γ 1).symm
    let e' := iioEqIso he_eq.symm
    have hrest :
        restrictLe (concatStr f g ∘ e') (lt_add_one (α + γ)).le =
          concatStr f (restrictLe g (lt_add_one γ).le) := by
      ext ξ
      simp only [restrictLe_apply, Function.comp_apply, e', iioEqIso]
      exact congrFun (restrictLe_concatStr_add f g (lt_add_one γ).le) ξ
    have hlast_eq : (concatStr f g ∘ e') ⟨α + γ, lt_add_one (α + γ)⟩ = g ⟨γ, lt_add_one γ⟩ := by
      simp only [Function.comp_apply, e', iioEqIso]
      exact concatStr_apply_add f g ⟨γ, lt_add_one γ⟩
    rw [← mu_comp_orderIso (concatStr f g) e']
    rcases hlast : g ⟨γ, lt_add_one γ⟩ with s | t
    · rw [mu_add_one_inl (hlast_eq.trans hlast), mu_add_one_inl hlast, hrest, ih,
        eint_add_assoc, eint_add_comm ((k : ℤ) : EInt) ((-1 : ℤ) : EInt), ← eint_add_assoc]
    · rw [mu_add_one_inr (hlast_eq.trans hlast), mu_add_one_inr hlast, hrest, ih,
        eint_add_assoc, eint_add_comm ((k : ℤ) : EInt) ((1 : ℤ) : EInt), ← eint_add_assoc]
  | limit β hβ ih =>
    have hαβ : Order.IsSuccLimit (α + β) := Ordinal.isSuccLimit_add α hβ
    have hβ0 : 0 < β := hβ.bot_lt
    have hne : Nonempty (Set.Iio β) := ⟨⟨0, hβ0⟩⟩
    have htail : ∀ η : Set.Iio β,
        mu (restrictLe (concatStr f g) ((add_lt_add_iff_left α).mpr η.property.out).le) =
          eintAddIntIso k (mu (restrictLe g η.property.out.le)) := fun η ↦ by
      rw [restrictLe_concatStr_add f g η.property.out.le]
      exact ih η.val η.property.out (restrictLe g η.property.out.le)
    rw [mu_limit_eq_iSup_iInf hαβ, mu_limit_eq_iSup_iInf hβ]
    change _ = eintAddIntIso k _
    rw [(eintAddIntIso k).map_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun γ ↦ ?_
      by_cases hγα : γ.val < α
      · refine le_iSup_of_le ⟨0, hβ0⟩ ?_
        rw [(eintAddIntIso k).map_iInf]
        refine le_iInf fun η ↦ ?_
        rw [(eintAddIntIso k).map_iInf]
        refine le_iInf fun _ ↦ ?_
        let δ : Set.Iio (α + β) := ⟨α + η.val, (add_lt_add_iff_left α).mpr η.property.out⟩
        have hγδ : γ ≤ δ := Subtype.mk_le_mk.mpr (hγα.le.trans le_self_add)
        exact (iInf₂_le δ hγδ).trans_eq (htail η)
      · have hαγ : α ≤ γ.val := not_lt.mp hγα
        let η₀ : Set.Iio β := ⟨γ.val - α, (Ordinal.sub_lt_of_le hαγ).mpr γ.property.out⟩
        refine le_iSup_of_le η₀ ?_
        rw [(eintAddIntIso k).map_iInf]
        refine le_iInf fun η ↦ ?_
        rw [(eintAddIntIso k).map_iInf]
        refine le_iInf fun (hη : η₀ ≤ η) ↦ ?_
        let δ : Set.Iio (α + β) := ⟨α + η.val, (add_lt_add_iff_left α).mpr η.property.out⟩
        have hγδ : γ ≤ δ := Subtype.mk_le_mk.mpr <| by
          rw [← Ordinal.add_sub_cancel_of_le hαγ]
          exact (add_le_add_iff_left α).mpr (Subtype.mk_le_mk.mp hη)
        exact (iInf₂_le δ hγδ).trans_eq (htail η)
    · refine iSup_le fun η₀ ↦ ?_
      let γ₀ : Set.Iio (α + β) := ⟨α + η₀.val, (add_lt_add_iff_left α).mpr η₀.property.out⟩
      refine le_iSup_of_le γ₀ ?_
      rw [(eintAddIntIso k).map_iInf]
      refine le_iInf₂ fun δ (hδ : γ₀ ≤ δ) ↦ ?_
      have hαδ : α ≤ δ.val := le_self_add.trans (Subtype.mk_le_mk.mp hδ)
      let η : Set.Iio β := ⟨δ.val - α, (Ordinal.sub_lt_of_le hαδ).mpr δ.property.out⟩
      have hη₀_le : η₀ ≤ η := Subtype.mk_le_mk.mpr <| by
        have hle := Subtype.mk_le_mk.mp hδ
        rwa [Ordinal.le_sub_of_le hαδ]
      have hδ_eq : α + η.val = δ.val := Ordinal.add_sub_cancel_of_le hαδ
      have hmu_eq : mu (restrictLe (concatStr f g) δ.property.out.le) =
          eintAddIntIso k (mu (restrictLe g η.property.out.le)) := by
        rw [mu_restrictLe_congr (concatStr f g) δ.property.out.le
          ((add_lt_add_iff_left α).mpr η.property.out).le hδ_eq.symm]
        exact htail η
      exact ((iInf_le _ η).trans
        (by rw [(eintAddIntIso k).map_iInf]; exact iInf_le _ hη₀_le)).trans_eq hmu_eq.symm

private structure TightPrefix {A : Type u} {T : Type v}
    (H : BipartiteGraph A T) : Type (max u v + 1) where
  len : Ordinal.{max u v}
  str : Set.Iio len → A ⊕ T
  inj : Function.Injective str
  sat : H.IsSaturated str
  mu_zero : mu str = 0

private instance instPartialOrderTightPrefix {A : Type u} {T : Type v}
    (H : BipartiteGraph A T) : PartialOrder (TightPrefix H) where
  le p₁ p₂ := ∃ h : p₁.len ≤ p₂.len, restrictLe p₂.str h = p₁.str
  le_refl p := ⟨le_rfl, rfl⟩
  le_trans p₁ p₂ p₃ := fun ⟨h₁₂, heq₁₂⟩ ⟨h₂₃, heq₂₃⟩ ↦
    ⟨h₁₂.trans h₂₃, by rw [← restrictLe_restrictLe p₃.str h₂₃ h₁₂, heq₂₃, heq₁₂]⟩
  le_antisymm p₁ p₂ := fun ⟨h₁₂, heq₁₂⟩ ⟨h₂₁, _⟩ ↦ by
    cases p₁ with | mk l₁ s₁ i₁ sat₁ m₁ =>
    cases p₂ with | mk l₂ s₂ i₂ sat₂ m₂ =>
    dsimp only at h₁₂ h₂₁ heq₁₂
    have hl : l₁ = l₂ := le_antisymm h₁₂ h₂₁
    subst hl
    have hs : s₁ = s₂ := heq₁₂.symm
    subst hs; rfl

private def emptyTightPrefix {A : Type u} {T : Type v} (H : BipartiteGraph A T) :
    TightPrefix H where
  len := 0
  str ξ := False.elim (not_lt_bot ξ.property.out)
  inj ξ := False.elim (not_lt_bot ξ.property.out)
  sat := isSaturated_zero H _
  mu_zero := mu_zero _

private lemma tightPrefix_len_lt_ord_succ {A : Type u} {T : Type v} {H : BipartiteGraph A T}
    (p : TightPrefix H) :
    p.len < (Order.succ (Cardinal.mk (A ⊕ T))).ord := by
  rw [Cardinal.lt_ord, Order.lt_succ_iff]
  have hlift := Cardinal.lift_mk_le_lift_mk_of_injective.{max u v + 1, max u v} p.inj
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_id'.{max u v, max u v + 1}] at hlift
  exact Cardinal.lift_le.mp hlift

private lemma exists_max_tightPrefix {A : Type u} {T : Type v} {H : BipartiteGraph A T}
    (hH : H.IsMuAdmissible) :
    ∃ m : TightPrefix H, IsMax m := by
  have hne : Nonempty (TightPrefix H) := ⟨emptyTightPrefix H⟩
  refine zorn_le_nonempty fun C hC hCne ↦ ?_
  classical
  let L : Set Ordinal.{max u v} := TightPrefix.len '' C
  have hL_bdd : BddAbove L :=
    ⟨(Order.succ (Cardinal.mk (A ⊕ T))).ord,
      fun _ ⟨p, _, hp⟩ ↦ hp ▸ (tightPrefix_len_lt_ord_succ p).le⟩
  have hL_ne : L.Nonempty := hCne.image TightPrefix.len
  let αbar : Ordinal.{max u v} := sSup L
  have hp_le : ∀ p ∈ C, p.len ≤ αbar := fun p hp ↦ le_csSup hL_bdd ⟨p, hp, rfl⟩
  have hex_p : ∀ ξ : Set.Iio αbar, ∃ p ∈ C, ξ.val < p.len := fun ξ ↦ by
    obtain ⟨_, ⟨p, hp, rfl⟩, hlt⟩ := (lt_csSup_iff hL_bdd hL_ne).mp ξ.property.out
    exact ⟨p, hp, hlt⟩
  let pickP : Set.Iio αbar → TightPrefix H := fun ξ ↦ Classical.choose (hex_p ξ)
  have hpickP_mem : ∀ ξ, pickP ξ ∈ C := fun ξ ↦ (Classical.choose_spec (hex_p ξ)).1
  have hpickP_lt : ∀ ξ : Set.Iio αbar, ξ.val < (pickP ξ).len :=
    fun ξ ↦ (Classical.choose_spec (hex_p ξ)).2
  let hbar : Set.Iio αbar → A ⊕ T := fun ξ ↦ (pickP ξ).str ⟨ξ.val, hpickP_lt ξ⟩
  have hcompat : ∀ (p : TightPrefix H) (hp : p ∈ C), restrictLe hbar (hp_le p hp) = p.str := by
    intro p hp; ext ξ; rw [restrictLe_apply]
    let ξ' : Set.Iio αbar := ⟨ξ.val, lt_of_lt_of_le ξ.property.out (hp_le p hp)⟩
    change (pickP ξ').str ⟨ξ.val, hpickP_lt ξ'⟩ = p.str ξ
    rcases hC.total hp (hpickP_mem ξ') with ⟨_, hrest⟩ | ⟨_, hrest⟩ <;>
      rw [← hrest, restrictLe_apply]
  have hbar_inj : Function.Injective hbar := by
    intro ξ₁ ξ₂ hEq
    rcases hC.total (hpickP_mem ξ₁) (hpickP_mem ξ₂) with ⟨hle, _⟩ | ⟨hle, _⟩
    · have hlt₁ : ξ₁.val < (pickP ξ₂).len := lt_of_lt_of_le (hpickP_lt ξ₁) hle
      have hv₁ : hbar ξ₁ = (pickP ξ₂).str ⟨ξ₁.val, hlt₁⟩ := by
        simpa [restrictLe_apply] using congrFun (hcompat (pickP ξ₂) (hpickP_mem ξ₂)) ⟨ξ₁.val, hlt₁⟩
      exact Subtype.ext (Subtype.mk.inj ((pickP ξ₂).inj (hv₁.symm.trans hEq)))
    · have hlt₂ : ξ₂.val < (pickP ξ₁).len := lt_of_lt_of_le (hpickP_lt ξ₂) hle
      have hv₂ : hbar ξ₂ = (pickP ξ₁).str ⟨ξ₂.val, hlt₂⟩ := by
        simpa [restrictLe_apply] using congrFun (hcompat (pickP ξ₁) (hpickP_mem ξ₁)) ⟨ξ₂.val, hlt₂⟩
      exact Subtype.ext (Subtype.mk.inj ((pickP ξ₁).inj (hEq.trans hv₂)))
  have hbar_sat : H.IsSaturated hbar := by
    rw [isSaturated_def]
    intro ξ a ha
    let p := pickP ξ
    have hp : p ∈ C := hpickP_mem ξ
    have hξp : ξ.val < p.len := hpickP_lt ξ
    have hrest_ξ : restrictLe hbar ξ.property.out.le = restrictLe p.str hξp.le := by
      rw [← restrictLe_restrictLe hbar (hp_le p hp) hξp.le, hcompat p hp]
    rw [hrest_ξ]
    exact (isSaturated_def H p.str).mp p.sat ⟨ξ.val, hξp⟩ a ha
  have hbar_mu : mu hbar = 0 := by
    have h0_le : 0 ≤ mu hbar := hH.mu_nonneg hbar_inj hbar_sat
    by_cases hmax_mem : ∃ p ∈ C, αbar ≤ p.len
    · obtain ⟨p, hp, hle⟩ := hmax_mem
      have hmu_eq : mu hbar = mu (restrictLe hbar (hp_le p hp)) := by
        simpa using (mu_restrictLe_congr hbar le_rfl (hp_le p hp)
          (le_antisymm (hp_le p hp) hle).symm)
      rw [hmu_eq, hcompat p hp, p.mu_zero]
    · push Not at hmax_mem
      have hlim : Order.IsSuccLimit αbar := by
        rw [Ordinal.isSuccLimit_iff]
        refine ⟨fun h0 ↦ let ⟨p, hp⟩ := hCne; not_lt_bot (h0 ▸ hmax_mem p hp), ?_⟩
        rw [Order.isSuccPrelimit_iff_succ_lt]
        intro γ hγ
        obtain ⟨_, ⟨p, hp, rfl⟩, hγp⟩ := (lt_csSup_iff hL_bdd hL_ne).mp hγ
        exact (Order.succ_le_of_lt hγp).trans_lt (hmax_mem p hp)
      refine le_antisymm ?_ h0_le
      rw [mu_limit_eq_iSup_iInf hlim]
      refine iSup_le fun γ ↦ ?_
      obtain ⟨_, ⟨p, hp, rfl⟩, hγp⟩ := (lt_csSup_iff hL_bdd hL_ne).mp γ.property.out
      let β : Set.Iio αbar := ⟨p.len, hmax_mem p hp⟩
      exact (iInf₂_le β (Subtype.mk_le_mk.mpr hγp.le)).trans_eq (by rw [hcompat p hp, p.mu_zero])
  exact ⟨⟨αbar, hbar, hbar_inj, hbar_sat, hbar_mu⟩, fun p hp ↦ ⟨hp_le p hp, hcompat p hp⟩⟩

private lemma pos_margin_of_max_tightPrefix {A : Type u} {T : Type v} {H : BipartiteGraph A T}
    (hH : H.IsMuAdmissible) {m : TightPrefix H} (hm : IsMax m)
    {β : Ordinal.{max u v}} (hβ : 0 < β)
    {g : Set.Iio β → ↥(topRange m.str)ᶜ ⊕ ↥(botRange m.str)ᶜ}
    (hg_inj : Function.Injective g)
    (hg_sat : (H.induce (topRange m.str)ᶜ (botRange m.str)ᶜ).IsSaturated g) :
    ((1 : ℤ) : EInt) ≤ mu g := by
  let g' : Set.Iio β → A ⊕ T := Sum.map Subtype.val Subtype.val ∘ g
  have hc_inj : Function.Injective (concatStr m.str g') :=
    injective_concatStr m.inj ((Subtype.val_injective.sumMap Subtype.val_injective).comp hg_inj)
      fun ξ η hEq ↦ by
        rcases hgv : g η with ⟨a, ha⟩ | ⟨t, ht⟩
        · simp only [g', Function.comp_apply, hgv, Sum.map_inl] at hEq
          exact ha ⟨ξ, hEq⟩
        · simp only [g', Function.comp_apply, hgv, Sum.map_inr] at hEq
          exact ht ⟨ξ, hEq⟩
  have hc_sat : H.IsSaturated (concatStr m.str g') := by
    rw [isSaturated_def]
    intro ξ a ha t ht
    by_cases hξ : ξ.val < m.len
    · rw [concatStr_apply_lt m.str g' hξ] at ha
      obtain ⟨η, hη⟩ := mem_botRange_iff.mp ((isSaturated_def H m.str).mp m.sat ⟨ξ.val, hξ⟩ a ha ht)
      rw [restrictLe_apply] at hη
      refine mem_botRange_iff.mpr ⟨η, ?_⟩
      rw [restrictLe_apply, concatStr_apply_lt m.str g' (η.property.out.trans hξ)]
      exact hη
    · have hmξ : m.len ≤ ξ.val := not_lt.mp hξ
      let η : Set.Iio β := ⟨ξ.val - m.len, (Ordinal.sub_lt_of_le hmξ).mpr ξ.property.out⟩
      rw [concatStr_apply_not_lt m.str g' hξ] at ha
      change g' η = Sum.inl a at ha
      rcases hgx : g η with ⟨a', ha'⟩ | ⟨t', ht'⟩
      · simp only [g', Function.comp_apply, hgx, Sum.map_inl, Sum.inl.injEq] at ha
        subst ha
        by_cases ht_bot : t ∈ botRange m.str
        · obtain ⟨ζ, hζ⟩ := mem_botRange_iff.mp ht_bot
          refine mem_botRange_iff.mpr ⟨⟨ζ.val, lt_of_lt_of_le ζ.property.out hmξ⟩, ?_⟩
          rw [restrictLe_apply, concatStr_apply_lt m.str g' ζ.property.out]; exact hζ
        · have hadj₂ : (⟨t, ht_bot⟩ : ↥(botRange m.str)ᶜ) ∈
              (H.induce (topRange m.str)ᶜ (botRange m.str)ᶜ).topNeighborSet ⟨a', ha'⟩ := ht
          obtain ⟨ζ, hζ⟩ := mem_botRange_iff.mp
            ((isSaturated_def _ g).mp hg_sat η ⟨a', ha'⟩ hgx hadj₂)
          rw [restrictLe_apply] at hζ
          have hζ_lt : m.len + ζ.val < ξ.val := by
            conv_rhs => rw [← Ordinal.add_sub_cancel_of_le hmξ]
            exact (add_lt_add_iff_left m.len).mpr ζ.property.out
          refine mem_botRange_iff.mpr ⟨⟨m.len + ζ.val, hζ_lt⟩, ?_⟩
          rw [restrictLe_apply]
          change concatStr m.str g' ⟨m.len + ζ.val, _⟩ = Sum.inr t
          rw [concatStr_apply_add m.str g' ⟨ζ.val, ζ.property.out.trans η.property.out⟩]
          simp [g', Function.comp_apply, hζ]
      · simp [g', Function.comp_apply, hgx] at ha
  have hmu_c : mu (concatStr m.str g') = mu g := by
    rw [mu_concatStr_of_mu_eq_int g' m.mu_zero, eint_add_comm, eint_coe_zero_add, mu_comp_sumMap]
  have h0_le : 0 ≤ mu g := hmu_c ▸ hH.mu_nonneg hc_inj hc_sat
  rcases eq_or_ne (mu g) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  · obtain ⟨z, hz0, hz_eq⟩ := eint_exists_int_of_nonneg_of_ne_top h0_le hne_top
    have hz_ne : z ≠ 0 := fun hz0' ↦ by
      have hmu0 : mu (concatStr m.str g') = 0 := by rw [hmu_c, hz_eq, hz0']; rfl
      let cTight : TightPrefix H := ⟨m.len + β, concatStr m.str g', hc_inj, hc_sat, hmu0⟩
      obtain ⟨hle_back, _⟩ := hm (⟨le_self_add, restrictLe_concatStr_left m.str g'⟩ : m ≤ cTight)
      exact (lt_add_of_pos_right m.len hβ).not_ge hle_back
    rw [hz_eq, WithBotTop.coe_le_coe]; omega

private lemma isMuAdmissible_induce_compl_diff_singleton {A : Type u} {T : Type v}
    {H : BipartiteGraph A T} (hH : H.IsMuAdmissible) {m : TightPrefix H} (hm : IsMax m)
    {t₀ : T} (ht₀ : t₀ ∈ (botRange m.str)ᶜ) :
    (H.induce (topRange m.str)ᶜ ((botRange m.str)ᶜ \ {t₀})).IsMuAdmissible := by
  rw [isMuAdmissible_def]
  intro δ u hu_inj hu_sat
  let incT : ↥((botRange m.str)ᶜ \ {t₀}) → ↥(botRange m.str)ᶜ := fun y ↦ ⟨y.val, y.property.1⟩
  let u' : Set.Iio δ → ↥(topRange m.str)ᶜ ⊕ ↥(botRange m.str)ᶜ := Sum.map id incT ∘ u
  let first : Set.Iio (1 : Ordinal.{max u v}) → ↥(topRange m.str)ᶜ ⊕ ↥(botRange m.str)ᶜ :=
    fun _ ↦ Sum.inr ⟨t₀, ht₀⟩
  have hfirst_mu : mu first = ((1 : ℤ) : EInt) := by
    let e01 := iioEqIso (zero_add (1 : Ordinal.{max u v}))
    have h01_lt : (0 : Ordinal.{max u v}) < 0 + 1 := lt_add_one 0
    have hlast : (first ∘ e01) ⟨0, h01_lt⟩ = Sum.inr ⟨t₀, ht₀⟩ := rfl
    rw [← mu_comp_orderIso first e01, mu_add_one_inr hlast, mu_zero, eint_zero_add]
  have hutilde_inj : Function.Injective (concatStr first u') := by
    have hfirst_inj : Function.Injective first := fun ξ₁ ξ₂ _ ↦
      Subtype.ext ((Order.lt_one_iff.mp ξ₁.property.out).trans
          (Order.lt_one_iff.mp ξ₂.property.out).symm)
    have hu'_inj : Function.Injective u' :=
      (Function.injective_id.sumMap fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)).comp hu_inj
    exact injective_concatStr hfirst_inj hu'_inj fun _ η hEq ↦ by
      rcases huy : u η with a | ⟨y, hy⟩
      · simp [first, u', Function.comp_apply, huy] at hEq
      · simp only [first, u', incT, Function.comp_apply, huy, Sum.map_inr, Sum.inr.injEq,
          Subtype.mk.injEq] at hEq
        exact hy.2 hEq.symm
  have hutilde_sat :
      (H.induce (topRange m.str)ᶜ (botRange m.str)ᶜ).IsSaturated (concatStr first u') := by
    rw [isSaturated_def]
    intro ξ a ha t ht
    by_cases hξ : ξ.val < 1
    · rw [concatStr_apply_lt first u' hξ] at ha; nomatch ha
    · have h1ξ : (1 : Ordinal.{max u v}) ≤ ξ.val := not_lt.mp hξ
      let η : Set.Iio δ := ⟨ξ.val - 1, (Ordinal.sub_lt_of_le h1ξ).mpr ξ.property.out⟩
      rw [concatStr_apply_not_lt first u' hξ] at ha
      change u' η = Sum.inl a at ha
      rcases hux : u η with a' | b'
      · simp only [u', Function.comp_apply, hux, Sum.map_inl, id_eq, Sum.inl.injEq] at ha
        subst ha
        by_cases htt₀ : t.val = t₀
        · have ht_eq : t = ⟨t₀, ht₀⟩ := Subtype.ext htt₀
          subst ht_eq
          refine mem_botRange_iff.mpr ⟨⟨0, zero_lt_one.trans_le h1ξ⟩, ?_⟩
          rw [restrictLe_apply]
          exact concatStr_apply_lt first u' zero_lt_one
        · have hadj' : (⟨t.val, t.property, htt₀⟩ : ↥((botRange m.str)ᶜ \ {t₀})) ∈
              (H.induce (topRange m.str)ᶜ ((botRange m.str)ᶜ \ {t₀})).topNeighborSet a' := ht
          obtain ⟨ζ, hζ⟩ := mem_botRange_iff.mp ((isSaturated_def _ u).mp hu_sat η a' hux hadj')
          rw [restrictLe_apply] at hζ
          have hζ_lt : 1 + ζ.val < ξ.val := by
            conv_rhs => rw [← Ordinal.add_sub_cancel_of_le h1ξ]
            exact (add_lt_add_iff_left 1).mpr ζ.property.out
          refine mem_botRange_iff.mpr ⟨⟨1 + ζ.val, hζ_lt⟩, ?_⟩
          rw [restrictLe_apply]
          change concatStr first u' ⟨1 + ζ.val, _⟩ = Sum.inr t
          rw [concatStr_apply_add first u' ⟨ζ.val, ζ.property.out.trans η.property.out⟩]
          simp [u', incT, Function.comp_apply, hζ]
      · simp [u', Function.comp_apply, hux] at ha
  have h1_pos : (0 : Ordinal.{max u v}) < 1 + δ := zero_lt_one.trans_le le_self_add
  have hge1 : ((1 : ℤ) : EInt) ≤ mu (concatStr first u') :=
    pos_margin_of_max_tightPrefix hH hm h1_pos hutilde_inj hutilde_sat
  rw [mu_concatStr_of_mu_eq_int u' hfirst_mu, mu_comp_sumMap] at hge1
  have h01 : ((1 : ℤ) : EInt) = eintAddIntIso 1 0 := by simp [eintAddIntIso]
  rw [h01] at hge1
  exact (eintAddIntIso 1).le_iff_le.mp hge1

/-- **Single-Vertex Matching Step** (complement-singleton form): for any $\mu$-admissible bipartite
graph `G : BipartiteGraph S T` and any top vertex `s₀ : S`, there exists a neighbor
`t₀ ∈ G.topNeighborSet s₀` such that `G.induce ({s₀}ᶜ) ({t₀}ᶜ)` is $\mu$-admissible. -/
theorem IsMuAdmissible.exists_adj_induce_compl_singleton {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} (hG : G.IsMuAdmissible) (s₀ : S) :
    ∃ t₀ ∈ G.topNeighborSet s₀, (G.induce ({s₀}ᶜ) ({t₀}ᶜ)).IsMuAdmissible := by
  let A := ({s₀}ᶜ : Set S)
  let H : BipartiteGraph A T := G.comap Subtype.val id
  have hH_iso : (G.induce A Set.univ).Iso H :=
    { topEquiv := Equiv.refl A, botEquiv := Equiv.Set.univ T, map_rel_iff' := Iff.rfl }
  have hH : H.IsMuAdmissible := hH_iso.isMuAdmissible_iff.mp (hG.induce_univ A)
  obtain ⟨m, hm_max⟩ := exists_max_tightPrefix hH
  let U₁ : Set A := topRange m.str
  let T₁ : Set T := botRange m.str
  have hH₁ : (H.induce U₁ T₁).IsMuAdmissible :=
    hH.induce_of_topNeighborSet_subset fun _ ha ↦ m.sat.topNeighborSet_subset_botRange ha
  have hex_t₀ : ∃ t₀ ∈ G.topNeighborSet s₀, t₀ ∈ T₁ᶜ := by
    by_contra hsub
    push Not at hsub
    have hsub' : G.topNeighborSet s₀ ⊆ T₁ := fun t ht ↦ by_contra fun hnot ↦ hsub t ht hnot
    let mPush : Set.Iio m.len → S ⊕ T := Sum.map Subtype.val id ∘ m.str
    let lastS : Set.Iio (1 : Ordinal.{max u v}) → S ⊕ T := fun _ ↦ Sum.inl s₀
    have hmPush_inj : Function.Injective mPush :=
      (Subtype.val_injective.sumMap Function.injective_id).comp m.inj
    have hmPush_sat : G.IsSaturated mPush := by
      rw [isSaturated_def]
      intro ξ s hs t ht
      rcases hmx : m.str ξ with ⟨a, ha⟩ | t'
      · simp only [mPush, Function.comp_apply, hmx, Sum.map_inl, Sum.inl.injEq] at hs
        subst hs
        obtain ⟨η, hη⟩ := mem_botRange_iff.mp
          ((isSaturated_def H m.str).mp m.sat ξ ⟨a, ha⟩ hmx ht)
        rw [restrictLe_apply] at hη
        exact mem_botRange_iff.mpr ⟨η, by simp [mPush, restrictLe_apply, hη]⟩
      · simp [mPush, Function.comp_apply, hmx] at hs
    have hlastS_inj : Function.Injective lastS := fun ξ₁ ξ₂ _ ↦
      Subtype.ext ((Order.lt_one_iff.mp ξ₁.property.out).trans
          (Order.lt_one_iff.mp ξ₂.property.out).symm)
    have hfStar_inj : Function.Injective (concatStr mPush lastS) :=
      injective_concatStr hmPush_inj hlastS_inj fun ξ _ hEq ↦ by
        rcases hmx : m.str ξ with ⟨a, ha⟩ | t'
        · simp only [mPush, lastS, Function.comp_apply, hmx, Sum.map_inl, Sum.inl.injEq] at hEq
          exact ha (Set.mem_singleton_iff.mpr hEq)
        · simp [mPush, lastS, Function.comp_apply, hmx] at hEq
    have hrest_fStar : restrictLe (concatStr mPush lastS) (lt_add_one m.len).le = mPush :=
      restrictLe_concatStr_left mPush lastS
    have hlast_fStar : concatStr mPush lastS ⟨m.len, lt_add_one m.len⟩ = Sum.inl s₀ :=
      concatStr_apply_not_lt mPush lastS (lt_irrefl m.len)
    have hfStar_sat : G.IsSaturated (concatStr mPush lastS) := by
      rw [isSaturated_add_one_iff, hrest_fStar]
      refine ⟨hmPush_sat, fun s hs t ht ↦ ?_⟩
      rw [hlast_fStar, Sum.inl.injEq] at hs; subst hs
      obtain ⟨η, hη⟩ := mem_botRange_iff.mp (hsub' ht)
      exact mem_botRange_iff.mpr ⟨η, by simp [mPush, hη]⟩
    have hmu_neg : mu (concatStr mPush lastS) < 0 := by
      rw [mu_add_one_inl hlast_fStar, hrest_fStar, mu_comp_sumMap, m.mu_zero, eint_zero_add]
      exact WithBotTop.coe_lt_coe.mpr (by omega)
    exact hmu_neg.not_ge (hG.mu_nonneg hfStar_inj hfStar_sat)
  obtain ⟨t₀, ht₀_adj, ht₀_compl⟩ := hex_t₀
  have hH₂' : (H.induce U₁ᶜ (T₁ᶜ \ {t₀})).IsMuAdmissible :=
    isMuAdmissible_induce_compl_diff_singleton hH hm_max ht₀_compl
  refine ⟨t₀, ht₀_adj, ?_⟩
  let B := ({t₀}ᶜ : Set T)
  let V₁ : Set B := {b | b.val ∈ T₁}
  have hIso₁ : (H.induce U₁ T₁).Iso ((G.induce A B).induce U₁ V₁) :=
    { topEquiv := Equiv.refl ↥U₁
      botEquiv :=
        { toFun := fun t ↦ ⟨⟨t.val, fun h ↦ ht₀_compl
            (Set.mem_singleton_iff.mp h ▸ t.property)⟩, t.property⟩
          invFun := fun b ↦ ⟨b.val.val, b.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  have hIso₂ : (H.induce U₁ᶜ (T₁ᶜ \ {t₀})).Iso ((G.induce A B).induce U₁ᶜ V₁ᶜ) :=
    { topEquiv := Equiv.refl ↥U₁ᶜ
      botEquiv :=
        { toFun := fun t ↦ ⟨⟨t.val, t.property.2⟩, t.property.1⟩
          invFun := fun b ↦ ⟨b.val.val, b.property, b.val.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact IsMuAdmissible.of_compl (hIso₁.isMuAdmissible_iff.mp hH₁) (hIso₂.isMuAdmissible_iff.mp hH₂')

/-- **Single-Vertex Matching Step** (subset-removal form): if `G.induce S' T'` is $\mu$-admissible
and `s₀ ∈ S'`, there exists `t₀ ∈ T'` adjacent to `s₀` in `G` such that
`G.induce (S' \ {s₀}) (T' \ {t₀})` is $\mu$-admissible. -/
theorem IsMuAdmissible.exists_adj_induce_diff_singleton {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} {S' : Set S} {T' : Set T}
    (hG : (G.induce S' T').IsMuAdmissible) {s₀ : S} (hs₀ : s₀ ∈ S') :
    ∃ t₀ ∈ T', G.Adj s₀ t₀ ∧ (G.induce (S' \ {s₀}) (T' \ {t₀})).IsMuAdmissible := by
  obtain ⟨t', ht'_adj, ht'_adm⟩ := hG.exists_adj_induce_compl_singleton ⟨s₀, hs₀⟩
  let eIso :
      ((G.induce S' T').induce ({⟨s₀, hs₀⟩}ᶜ) ({t'}ᶜ)).Iso
        (G.induce (S' \ {s₀}) (T' \ {t'.val})) :=
    { topEquiv :=
        { toFun := fun s ↦ ⟨s.val.val, s.val.property, fun h ↦ s.property (Subtype.ext
            (Set.mem_singleton_iff.mp h))⟩
          invFun := fun s ↦ ⟨⟨s.val, s.property.1⟩, fun h ↦ s.property.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      botEquiv :=
        { toFun := fun t ↦ ⟨t.val.val, t.val.property, fun h ↦ t.property (Subtype.ext
            (Set.mem_singleton_iff.mp h))⟩
          invFun := fun t ↦ ⟨⟨t.val, t.property.1⟩, fun h ↦ t.property.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact ⟨t'.val, t'.property, ht'_adj, eIso.isMuAdmissible_iff.mp ht'_adm⟩

end SingleVertexStep

/-! ### 4. The Countable-$S$ Bipartite Matching Theorem -/

section CountableTop

private lemma exists_injective_adj_induce_of_finite {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} {S' : Set S} (hS' : S'.Finite) :
    ∀ {T' : Set T}, (G.induce S' T').IsMuAdmissible →
      ∃ φ : S' → T', Function.Injective φ ∧ ∀ s : S', G.Adj s.val (φ s).val := by
  refine Set.Finite.induction_on (motive := fun U _ ↦
    ∀ {T' : Set T}, (G.induce U T').IsMuAdmissible →
      ∃ φ : U → T', Function.Injective φ ∧ ∀ s : U, G.Adj s.val (φ s).val) S' hS' ?_ ?_
  · intro T' _
    exact ⟨fun s ↦ False.elim s.property, fun s ↦ False.elim s.property, fun s ↦ False.elim
        s.property⟩
  · intro s₀ S₀ hs₀ _ ih T' hG'
    classical
    obtain ⟨t₀, ht₀, hadj₀, hadm₀⟩ :=
      hG'.exists_adj_induce_diff_singleton (Set.mem_insert s₀ S₀)
    rw [Set.insert_sdiff_self_of_notMem hs₀] at hadm₀
    obtain ⟨φ₀, hφ₀_inj, hφ₀_adj⟩ := ih hadm₀
    have hmem_S₀ : ∀ {s : ↥(insert s₀ S₀)}, s.val ≠ s₀ → s.val ∈ S₀ := fun {s} hne ↦
      (Set.mem_insert_iff.mp s.property).resolve_left hne
    let φ : ↥(insert s₀ S₀) → T' := fun s ↦
      if h : s.val = s₀ then ⟨t₀, ht₀⟩
      else ⟨(φ₀ ⟨s.val, hmem_S₀ h⟩).val, (φ₀ ⟨s.val, hmem_S₀ h⟩).property.1⟩
    refine ⟨φ, fun s₁ s₂ hEq ↦ ?_, fun s ↦ ?_⟩
    · dsimp only [φ] at hEq
      split_ifs at hEq with h₁ h₂ h₂
      · exact Subtype.ext (h₁.trans h₂.symm)
      · exact False.elim ((φ₀ ⟨s₂.val, hmem_S₀ h₂⟩).property.2 (Subtype.mk.inj hEq).symm)
      · exact False.elim ((φ₀ ⟨s₁.val, hmem_S₀ h₁⟩).property.2 (Subtype.mk.inj hEq))
      · exact Subtype.ext (Subtype.mk.inj (hφ₀_inj (Subtype.ext (Subtype.mk.inj hEq))))
    · dsimp only [φ]
      split_ifs with h
      · rw [h]; exact hadj₀
      · exact hφ₀_adj ⟨s.val, hmem_S₀ h⟩

private structure NatStepState {S : Type u} {T : Type v}
    (G : BipartiteGraph S T) (e : ℕ ≃ S) (n : ℕ) where
  sel : Fin n → T
  inj : Function.Injective sel
  adj : ∀ i : Fin n, G.Adj (e i.val) (sel i)
  adm : (G.induce (Set.univ \ (e '' Set.Iio n)) (Set.univ \ Set.range sel)).IsMuAdmissible

private noncomputable def natStepNext {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} {e : ℕ ≃ S} {n : ℕ}
    (st : NatStepState G e n) : NatStepState G e (n + 1) := by
  classical
  have hen_mem : e n ∈ Set.univ \ (e '' Set.Iio n) :=
    ⟨trivial, fun ⟨_, hm, hEq⟩ ↦ hm.out.ne (e.injective hEq)⟩
  have hex := st.adm.exists_adj_induce_diff_singleton hen_mem
  let t_n : T := Classical.choose hex
  have ht_mem : t_n ∈ Set.univ \ Set.range st.sel := (Classical.choose_spec hex).1
  have ht_adj : G.Adj (e n) t_n := (Classical.choose_spec hex).2.1
  have ht_adm :
      (G.induce ((Set.univ \ (e '' Set.Iio n)) \ {e n})
        ((Set.univ \ Set.range st.sel) \ {t_n})).IsMuAdmissible :=
    (Classical.choose_spec hex).2.2
  let sel' : Fin (n + 1) → T := fun i ↦ if h : i.val < n then st.sel ⟨i.val, h⟩ else t_n
  have hsel'_inj : Function.Injective sel' := by
    intro i₁ i₂ hEq
    dsimp only [sel'] at hEq
    split_ifs at hEq with h₁ h₂ h₂
    · exact Fin.ext (Fin.mk.inj (st.inj hEq))
    · exact False.elim (ht_mem.2 ⟨⟨i₁.val, h₁⟩, hEq⟩)
    · exact False.elim (ht_mem.2 ⟨⟨i₂.val, h₂⟩, hEq.symm⟩)
    · have hi₁ : i₁.val = n := by omega
      have hi₂ : i₂.val = n := by omega
      exact Fin.ext (hi₁.trans hi₂.symm)
  have hsel'_adj : ∀ i : Fin (n + 1), G.Adj (e i.val) (sel' i) := fun i ↦ by
    dsimp only [sel']
    split_ifs with h
    · exact st.adj ⟨i.val, h⟩
    · have hi : i.val = n := by omega
      rw [hi]; exact ht_adj
  have hS_eq : (Set.univ \ (e '' Set.Iio n)) \ {e n} = Set.univ \ (e '' Set.Iio (n + 1)) := by
    ext s; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_image, Set.mem_Iio,
      Set.mem_singleton_iff, true_and]
    refine ⟨fun ⟨h₁, h₂⟩ ⟨m, hm, hms⟩ ↦ ?_, fun h ↦ ⟨fun ⟨m, hm, hms⟩ ↦
      h ⟨m, Nat.lt_succ_of_lt hm, hms⟩, fun hs ↦ h ⟨n, Nat.lt_succ_self n, hs.symm⟩⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · exact h₁ ⟨m, hlt, hms⟩
    · exact h₂ hms.symm
  have hT_eq : (Set.univ \ Set.range st.sel) \ {t_n} = Set.univ \ Set.range sel' := by
    ext t; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_range, Set.mem_singleton_iff, true_and]
    refine ⟨fun ⟨h₁, h₂⟩ ⟨i, hi⟩ ↦ ?_, fun h ↦ ⟨fun ⟨i, hi⟩ ↦ ?_, fun ht ↦ ?_⟩⟩
    · dsimp only [sel'] at hi
      split_ifs at hi with hlt
      · exact h₁ ⟨⟨i.val, hlt⟩, hi⟩
      · exact h₂ hi.symm
    · refine h ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_⟩
      dsimp only [sel']; simp only [i.isLt, ↓reduceDIte]; exact hi
    · refine h ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
      dsimp only [sel']; simp only [Nat.lt_irrefl n, ↓reduceDIte]; exact ht.symm
  rw [hS_eq, hT_eq] at ht_adm
  exact ⟨sel', hsel'_inj, hsel'_adj, ht_adm⟩

private lemma natStepNext_sel_lt {S : Type u} {T : Type v}
    {G : BipartiteGraph S T} {e : ℕ ≃ S} {n : ℕ}
    (st : NatStepState G e n) {m : ℕ} (hm : m < n) :
    (natStepNext st).sel ⟨m, Nat.lt_succ_of_lt hm⟩ = st.sel ⟨m, hm⟩ := by
  unfold natStepNext; dsimp only; simp only [hm, ↓reduceDIte]

/-- **Countable-$S$ Matching Theorem** (functional form): when the top part `S` is countable (with
zero cardinality or degree assumptions on `T` or `G`), `G` admits an injective neighbor selection
`φ : S → T` if and only if `G` is $\mu$-admissible. -/
theorem exists_injective_adj_iff_isMuAdmissible_of_countable {S : Type u} {T : Type v}
    [Countable S] (G : BipartiteGraph S T) :
    (∃ φ : S → T, Function.Injective φ ∧ ∀ s : S, G.Adj s (φ s)) ↔ G.IsMuAdmissible := by
  refine ⟨fun hφ ↦ isMuAdmissible_of_exists_isMatching_coversTop_univ
    ((exists_isMatching_coversTop_univ_iff G).mpr hφ), fun hG ↦ ?_⟩
  rcases finite_or_infinite S with hfin | hinf
  · obtain ⟨φ', hφ'_inj, hφ'_adj⟩ :=
      exists_injective_adj_induce_of_finite (G := G) Set.finite_univ (hG.induce_univ Set.univ)
    exact ⟨fun s ↦ (φ' ⟨s, trivial⟩).val,
      fun s₁ s₂ hEq ↦ Subtype.mk.inj (hφ'_inj (Subtype.ext hEq)),
      fun s ↦ hφ'_adj ⟨s, trivial⟩⟩
  · obtain ⟨e⟩ : Nonempty (ℕ ≃ S) := nonempty_equiv_of_countable
    have h0_adm :
        (G.induce (Set.univ \ (e '' Set.Iio 0))
          (Set.univ \ Set.range Fin.elim0)).IsMuAdmissible := by
      have hS0 : (Set.univ : Set S) \ (e '' Set.Iio 0) = Set.univ := by simp
      have hT0 : (Set.univ : Set T) \ Set.range Fin.elim0 = Set.univ := by simp
      rw [hS0, hT0]; exact hG.induce_univ Set.univ
    let stSeq : ∀ n : ℕ, NatStepState G e n :=
      Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, h0_adm⟩
        fun _ st ↦ natStepNext st
    have hcompat : ∀ {m n : ℕ} (hmn : m < n),
        (stSeq n).sel ⟨m, hmn⟩ = (stSeq (m + 1)).sel ⟨m, Nat.lt_succ_self m⟩ := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ k ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with hlt | rfl
        · exact (natStepNext_sel_lt (stSeq k) hlt).trans (ih hlt)
        · rfl
    let ψ : ℕ → T := fun n ↦ (stSeq (n + 1)).sel ⟨n, Nat.lt_succ_self n⟩
    have hψ_inj : Function.Injective ψ := by
      intro m n hEq
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hm := hcompat (Nat.lt_succ_of_lt hlt)
        exact False.elim (hlt.ne (Fin.mk.inj ((stSeq (n + 1)).inj (hm.trans hEq))))
      · rfl
      · have hn := hcompat (Nat.lt_succ_of_lt hgt)
        exact False.elim (hgt.ne (Fin.mk.inj ((stSeq (m + 1)).inj (hn.trans hEq.symm))))
    refine ⟨fun s ↦ ψ (e.symm s), hψ_inj.comp e.symm.injective, fun s ↦ ?_⟩
    simpa using (stSeq (e.symm s + 1)).adj ⟨e.symm s, Nat.lt_succ_self _⟩

/-- **Countable-$S$ Matching Theorem** (`IsMatching`/`CoversTop` form): when the top part `S` is
countable (with zero cardinality or degree assumptions on `T` or `G`), `G` admits a matching
covering `S` if and only if `G` is $\mu$-admissible. -/
theorem exists_isMatching_coversTop_univ_iff_isMuAdmissible_of_countable
    {S : Type u} {T : Type v} [Countable S] (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) ↔ G.IsMuAdmissible :=
  (exists_isMatching_coversTop_univ_iff G).trans
    (exists_injective_adj_iff_isMuAdmissible_of_countable G)

end CountableTop

end BipartiteGraph
