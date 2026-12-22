module

public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.CountablyDirected
public import PaperLib.Order.Filter.Tukey.Prod
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Additivity, Eventual Domination, and Tukey Calculus of Directed Posets

This module develops cardinal additivity (`PaperLib.Order.additivity`), textbook Tukey calculus
laws for directed preorders, the bounding and dominating numbers $\mathfrak{b}$ and $\mathfrak{d}$
via eventual domination on sequences (`PaperLib.Order.ModFiniteNatSeq`), and universal Tukey
embeddings into bounded-cardinality subset posets (`PaperLib.Order.BoundedCardSubsetPoset`).

## Main declarations

- `PaperLib.Order.additivity`, `PaperLib.Order.additivity_eq_one_iff`,
  `PaperLib.Order.additivity_eq_one_of_orderTop`, `PaperLib.Order.additivity_eq_zero_iff`,
  `PaperLib.Order.additivity_eq_sInf_of_noTopOrder`,
  `PaperLib.Order.bddAbove_of_cardinal_lt_additivity`,
  `PaperLib.Order.exists_not_bddAbove_cardinal_eq_additivity`,
  `PaperLib.Order.aleph0_le_additivity_of_noTopOrder`,
  `PaperLib.Order.isRegular_additivity_of_noTopOrder`, `PaperLib.Order.additivity_le_cof`,
  `PaperLib.Order.cof_eq_one_or_aleph0_le_of_isDirectedOrder`,
  `PaperLib.Order.additivity_le_cof_ord_cof`, `PaperLib.Order.cof_finset_of_infinite`: cardinal
  additivity, regularity, and cofinality comparison.
- `PaperLib.Order.tukeyGe_ord_toType_cof`, `PaperLib.Order.tukeyEquiv_ord_toType_cof_ord`,
  `PaperLib.Order.tukeyGe_ord_toType_additivity`,
  `PaperLib.Order.tukeyEquiv_pi_const_of_lift_lt_additivity`,
  `PaperLib.Order.tukeyEquiv_pi_const_of_lt_additivity`,
  `PaperLib.Order.tukeyGe_prod_of_tukeyGe`, `PaperLib.Order.tukeyEquiv_countable_directed`,
  `PaperLib.Order.tukeyEquiv_iff_exists_cofinal_orderEmbedding`: Tukey calculus laws for ordinals,
  powers, products, countable posets, and cofinal embeddings.
- `PaperLib.Order.ModFiniteNatSeq`, `PaperLib.Order.boundingNumber`,
  `PaperLib.Order.dominatingNumber`, `PaperLib.Order.aleph0_lt_boundingNumber`,
  `PaperLib.Order.boundingNumber_le_dominatingNumber`, `PaperLib.Order.isRegular_boundingNumber`,
  `PaperLib.Order.tukeyGe_fun_nat_modFiniteNatSeq`,
  `PaperLib.Order.cof_fun_nat_eq_dominatingNumber`: eventual domination on $\mathbb{N}^{\mathbb{N}}$
  and the cardinal characteristics $\mathfrak{b}$ and $\mathfrak{d}$.
- `PaperLib.Order.BoundedCardSubsetPoset`,
  `PaperLib.Order.tukeyGe_boundedCardSubsetPoset_of_additivity_le_cof`,
  `PaperLib.Order.tukeyGe_subtype_card_lt_of_additivity_le_cof`,
  `PaperLib.Order.tukeyGe_finset_of_cof_le`: bounded-cardinality subset posets
  $[\kappa]^{<\tau}$ and universal Tukey reductions.

## References

* Xuan Gong, Dekui Peng, *Cofinal types of topological groups*, arXiv:2605.25445 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Order

open Cardinal Ordinal

universe u v

section AdditivityAndCofinality

/-- The cardinal *additivity* $\mathrm{add}(P)$ of a preorder $P$: `1` when $P$ admits a top
element (`Order.cof P = 1`), and otherwise the least cardinality of an unbounded subset of $P$
(which equals `0` when $P$ is empty). -/
noncomputable def additivity (P : Type u) [Preorder P] : Cardinal.{u} :=
  if _root_.Order.cof P = 1 then 1 else sInf {#A | (A : Set P) (_ : ¬ BddAbove A)}

/-- Definitional unfolding of `PaperLib.Order.additivity`. -/
lemma additivity_def (P : Type u) [Preorder P] :
    additivity P =
      if _root_.Order.cof P = 1 then 1 else sInf {#A | (A : Set P) (_ : ¬ BddAbove A)} := by rfl

/-- Characterization of `PaperLib.Order.additivity P = 1` via existence of a greatest element in
$P$. -/
theorem additivity_eq_one_iff (P : Type u) [Preorder P] :
    additivity P = 1 ↔ ∃ t : P, ∀ x : P, x ≤ t := by
  rw [additivity_def]
  by_cases hcof : _root_.Order.cof P = 1
  · simp only [hcof, ↓reduceIte, true_iff]; exact _root_.Order.cof_eq_one_iff.mp hcof
  · simp only [hcof, ↓reduceIte]
    refine ⟨fun h ↦ False.elim ?_,
      fun ⟨t, ht⟩ ↦ False.elim (hcof (_root_.Order.cof_eq_one_iff.mpr ⟨t, ht⟩))⟩
    rcases isEmpty_or_nonempty P with hP | hP
    · have hle : sInf {#A | (A : Set P) (_ : ¬ BddAbove A)} ≤ 0 :=
        csInf_le' ⟨∅, fun ⟨u, _⟩ ↦ IsEmpty.elim hP u, by simp⟩
      exact one_ne_zero (le_bot_iff.mp (h ▸ hle))
    · have hne : {#A | (A : Set P) (_ : ¬ BddAbove A)}.Nonempty :=
        ⟨#Set.univ, Set.univ, fun ⟨t, ht⟩ ↦
          hcof (_root_.Order.cof_eq_one_iff.mpr ⟨t, fun x ↦ ht (Set.mem_univ x)⟩), rfl⟩
      rcases csInf_mem hne with ⟨A, hA, hA1⟩
      rw [h, Cardinal.mk_set_eq_one_iff] at hA1
      rcases hA1 with ⟨a, rfl⟩
      exact hA bddAbove_singleton

/-- Any preorder with a top element (`OrderTop P`) has additivity `1`. -/
theorem additivity_eq_one_of_orderTop (P : Type u) [Preorder P] [OrderTop P] :
    additivity P = 1 :=
  (additivity_eq_one_iff P).mpr ⟨⊤, fun _ ↦ le_top⟩

/-- A preorder has additivity `0` if and only if it is empty. -/
theorem additivity_eq_zero_iff (P : Type u) [Preorder P] :
    additivity P = 0 ↔ IsEmpty P := by
  refine ⟨fun h ↦ ?_, fun hP ↦ ?_⟩
  · by_contra hne
    rw [not_isEmpty_iff] at hne
    rw [additivity_def] at h
    split_ifs at h with hcof
    · exact one_ne_zero h
    · have hneS : {#A | (A : Set P) (_ : ¬ BddAbove A)}.Nonempty :=
        ⟨#Set.univ, Set.univ, fun ⟨t, ht⟩ ↦
          hcof (_root_.Order.cof_eq_one_iff.mpr ⟨t, fun x ↦ ht (Set.mem_univ x)⟩), rfl⟩
      rcases csInf_mem hneS with ⟨A, hA, hA0⟩
      rw [h, Cardinal.mk_eq_zero_iff, Set.isEmpty_coe_sort] at hA0
      exact hA (hA0 ▸ bddAbove_empty)
  · have hcof : _root_.Order.cof P ≠ 1 := by rw [_root_.Order.cof_eq_zero]; exact zero_ne_one
    rw [additivity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcof)]
    exact le_bot_iff.mp (csInf_le' ⟨∅, fun ⟨u, _⟩ ↦ IsEmpty.elim hP u, by simp⟩)

/-- When $P$ has no greatest element (`NoTopOrder P`), `additivity P` equals the least cardinality
of an unbounded subset of $P$. -/
theorem additivity_eq_sInf_of_noTopOrder (P : Type u) [Preorder P] [NoTopOrder P] :
    additivity P = sInf {#A | (A : Set P) (_ : ¬ BddAbove A)} := by
  rw [additivity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h _root_.Order.cof_ne_one)]

/-- Every subset of a preorder $P$ of cardinality strictly below `additivity P` is bounded above in
$P$. -/
theorem bddAbove_of_cardinal_lt_additivity {P : Type u} [Preorder P]
    {A : Set P} (hA : #A < additivity P) : BddAbove A := by
  by_cases hcof : _root_.Order.cof P = 1
  · rcases _root_.Order.cof_eq_one_iff.mp hcof with ⟨t, ht⟩
    exact ⟨t, fun a _ ↦ ht a⟩
  · by_contra hA_unb
    have hle : additivity P ≤ #A := by
      rw [additivity_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hcof)]
      exact csInf_le' ⟨A, hA_unb, rfl⟩
    exact hA.not_ge hle

/-- Every preorder with no greatest element (`NoTopOrder P`) admits an unbounded subset of
cardinality equal to `additivity P`. -/
theorem exists_not_bddAbove_cardinal_eq_additivity (P : Type u) [Preorder P] [NoTopOrder P] :
    ∃ A : Set P, ¬ BddAbove A ∧ #A = additivity P := by
  rw [additivity_eq_sInf_of_noTopOrder]
  have hne : {#A | (A : Set P) (_ : ¬ BddAbove A)}.Nonempty :=
    ⟨#Set.univ, Set.univ, fun ⟨t, ht⟩ ↦
      let ⟨x, hx⟩ := exists_not_le t; hx (ht (Set.mem_univ x)), rfl⟩
  rcases csInf_mem hne with ⟨A, hA, hmk⟩
  exact ⟨A, hA, hmk⟩

/-- Every nonempty upward-directed preorder without a top element has infinite additivity
($\aleph_0 \le \mathrm{add}(P)$). -/
theorem aleph0_le_additivity_of_noTopOrder (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] [NoTopOrder P] : ℵ₀ ≤ additivity P := by
  by_contra! hlt
  rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA, hmk⟩
  rw [← hmk, mk_set_lt_aleph0_iff] at hlt
  exact hA hlt.bddAbove

private lemma cardinalMk_Iio_toType_lt {κ : Cardinal.{u}} (α : κ.ord.ToType) :
    #(Set.Iio α) < κ := by
  simpa only [Cardinal.mk_ord_toType] using Cardinal.mk_Iio_lt α (by simp)

private lemma cardinalMk_Iic_toType_lt {κ : Cardinal.{u}} (hinf : ℵ₀ ≤ κ) (α : κ.ord.ToType) :
    #{x : κ.ord.ToType | x ≤ α} < κ := by
  have : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hinf
  have hsub : {x : κ.ord.ToType | x ≤ α} ⊆ Set.Iio (_root_.Order.succ α) :=
    fun _ hx ↦ hx.trans_lt (_root_.Order.lt_succ α)
  exact (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    (cardinalMk_Iio_toType_lt (_root_.Order.succ α))

/-- For every nonempty upward-directed preorder without a top element, `additivity P` is a regular
cardinal. -/
theorem isRegular_additivity_of_noTopOrder (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] [NoTopOrder P] : (additivity P).IsRegular := by
  have hinf : ℵ₀ ≤ additivity P := aleph0_le_additivity_of_noTopOrder P
  refine ⟨hinf, ?_⟩
  by_contra! hlt
  let κ := additivity P
  rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA_unb, hA_mk⟩
  have he : Nonempty (κ.ord.ToType ≃ A) := by
    rw [← Cardinal.eq, Cardinal.mk_ord_toType, hA_mk]
  rcases he with ⟨e⟩
  rcases _root_.Order.exists_cof_eq κ.ord.ToType with ⟨S, hS_cof, hS_mk⟩
  rw [Ordinal.cof_toType] at hS_mk
  have hbdd_S : ∀ s : S, BddAbove (Subtype.val '' (e '' {x : κ.ord.ToType | x ≤ s.val})) := fun s ↦
    bddAbove_of_cardinal_lt_additivity <|
      (Cardinal.mk_image_le.trans Cardinal.mk_image_le).trans_lt
          (cardinalMk_Iic_toType_lt hinf s.val)
  choose u hu using hbdd_S
  rcases bddAbove_of_cardinal_lt_additivity (Cardinal.mk_range_le.trans_lt (hS_mk ▸ hlt)) with
    ⟨U, hU⟩
  refine hA_unb ⟨U, fun a ha ↦ ?_⟩
  rcases hS_cof (e.symm ⟨a, ha⟩) with ⟨s, hs, hxs⟩
  have hmem : a ∈ Subtype.val '' (e '' {y : κ.ord.ToType | y ≤ s}) :=
    ⟨⟨a, ha⟩, ⟨e.symm ⟨a, ha⟩, hxs, e.apply_symm_apply ⟨a, ha⟩⟩, rfl⟩
  exact (hu (⟨s, hs⟩ : S) hmem).trans (hU (Set.mem_range_self (⟨s, hs⟩ : S)))

/-- The additivity of any preorder is at most its cofinality (`additivity P ≤ Order.cof P`). -/
theorem additivity_le_cof (P : Type u) [Preorder P] : additivity P ≤ _root_.Order.cof P := by
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [(additivity_eq_zero_iff P).mpr hP, _root_.Order.cof_eq_zero]
  · by_cases hcof : _root_.Order.cof P = 1
    · rw [additivity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcof h), hcof]
    · have : NoTopOrder P := _root_.Order.cof_ne_one_iff.mp hcof
      rcases _root_.Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
      have hC_unb : ¬ BddAbove C := fun ⟨u, hu⟩ ↦
        let ⟨p, hp⟩ := exists_not_le u
        let ⟨c, hc, hpc⟩ := hC_cof p
        hp (hpc.trans (hu hc))
      rw [← hC_mk, additivity_eq_sInf_of_noTopOrder]
      exact csInf_le' ⟨C, hC_unb, rfl⟩

/-- Every nonempty upward-directed preorder has either cofinality `1` (a top element) or infinite
cofinality ($\aleph_0 \le \mathrm{cof}(P)$). -/
theorem cof_eq_one_or_aleph0_le_of_isDirectedOrder (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : _root_.Order.cof P = 1 ∨ ℵ₀ ≤ _root_.Order.cof P := by
  by_cases hcof : _root_.Order.cof P = 1
  · exact Or.inl hcof
  · right; by_contra! hlt
    rcases _root_.Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
    rw [← hC_mk, mk_set_lt_aleph0_iff] at hlt
    rcases hlt.bddAbove with ⟨t, ht⟩
    exact hcof (_root_.Order.cof_eq_one_iff.mpr ⟨t, fun p ↦
      let ⟨c, hc, hpc⟩ := hC_cof p; hpc.trans (ht hc)⟩)

/-- Every preorder Tukey dominates the initial ordinal of its cofinality:
$P \ge_T (\mathrm{cof}(P)).\mathrm{ord}.\mathrm{ToType}$. -/
theorem tukeyGe_ord_toType_cof (P : Type u) [Preorder P] :
    TukeyGe P (_root_.Order.cof P).ord.ToType := by
  classical
  rcases isEmpty_or_nonempty P with hP | hP
  · rw [_root_.Order.cof_eq_zero, Cardinal.ord_zero]
    exact tukeyGe_iff_exists_forall_exists_le.mpr ⟨isEmptyElim, fun q ↦ isEmptyElim q⟩
  · rcases _root_.Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
    have he : Nonempty ((_root_.Order.cof P).ord.ToType ≃ C) := by
      rw [← Cardinal.eq, Cardinal.mk_ord_toType, hC_mk]
    rcases he with ⟨e⟩
    have hne_set : ∀ p : P, {α : (_root_.Order.cof P).ord.ToType | p ≤ (e α).val}.Nonempty :=
      fun p ↦ let ⟨c, hc, hpc⟩ := hC_cof p; ⟨e.symm ⟨c, hc⟩, by simpa using hpc⟩
    let φ : P → (_root_.Order.cof P).ord.ToType := fun p ↦
      (wellFounded_lt : WellFounded (α := (_root_.Order.cof P).ord.ToType) (· < ·)).min
        {α | p ≤ (e α).val} (hne_set p)
    rw [tukeyGe_iff_exists_forall_exists_le]
    refine ⟨φ, fun α₀ ↦ ?_⟩
    have hB_lt : #((fun β : Set.Iio α₀ ↦ (e β.val).val) '' Set.univ) < _root_.Order.cof P :=
      (Cardinal.mk_image_le.trans (by simp)).trans_lt (cardinalMk_Iio_toType_lt α₀)
    have hB_not_cof : ¬ IsCofinal ((fun β : Set.Iio α₀ ↦ (e β.val).val) '' Set.univ) :=
      fun hcof ↦ hB_lt.not_ge (_root_.Order.cof_le hcof)
    simp only [IsCofinal, not_forall, not_exists, not_and] at hB_not_cof
    rcases hB_not_cof with ⟨p₀, hp₀⟩
    refine ⟨p₀, fun p hp ↦ ?_⟩
    by_contra! hlt
    have hmem : p ≤ (e (φ p)).val :=
      (wellFounded_lt : WellFounded (α := (_root_.Order.cof P).ord.ToType) (· < ·)).min_mem
        {α | p ≤ (e α).val} (hne_set p)
    exact hp₀ (e (φ p)).val ⟨⟨φ p, hlt⟩, Set.mem_univ _, rfl⟩ (hp.trans hmem)

/-- Every ordinal of cardinality $\kappa$ is Tukey equivalent to its cofinality ordinal
$\mathrm{cof}(\kappa.\mathrm{ord})$: $\kappa.\mathrm{ord}.\mathrm{ToType} \equiv_T
\kappa.\mathrm{ord}.\mathrm{cof}.\mathrm{ord}.\mathrm{ToType}$. -/
theorem tukeyEquiv_ord_toType_cof_ord (κ : Cardinal.{u}) :
    TukeyEquiv κ.ord.ToType κ.ord.cof.ord.ToType := by
  rw [tukeyEquiv_iff_tukeyGe]
  refine ⟨?_, ?_⟩
  · have h := tukeyGe_ord_toType_cof κ.ord.ToType
    rwa [Ordinal.cof_toType] at h
  · rcases Ordinal.exists_ord_cof_eq κ.ord.ToType with ⟨s, hs_cof, hs_type⟩
    have htype : typeLT s = typeLT κ.ord.cof.ord.ToType := by
      rw [hs_type, Ordinal.cof_toType, Ordinal.type_toType]
    rcases Ordinal.type_eq.mp htype with ⟨r⟩
    exact (OrderIso.tukeyGe (OrderIso.ofRelIsoLT r).symm).trans
      (IsCofinal.tukeyEquiv_subtype hs_cof).1

/-- Whenever $\aleph_0 < \mathrm{cof}(P)$, `additivity P ≤ (Order.cof P).ord.cof`. -/
theorem additivity_le_cof_ord_cof {P : Type u} [Preorder P] (hcof : ℵ₀ < _root_.Order.cof P) :
    additivity P ≤ (_root_.Order.cof P).ord.cof := by
  have : NoTopOrder P := _root_.Order.cof_ne_one_iff.mp (one_lt_aleph0.trans hcof).ne'
  let μ := (_root_.Order.cof P).ord.cof
  have hP_ge : TukeyGe P μ.ord.ToType :=
    (tukeyGe_ord_toType_cof P).trans (tukeyEquiv_ord_toType_cof_ord (_root_.Order.cof P)).1
  rcases tukeyGe_iff_exists_isTukeyMap.mp hP_ge with ⟨ψ, hψ⟩
  have hμ_reg : μ.IsRegular := isRegular_cof (Cardinal.isSuccLimit_ord hcof.le)
  have : NoMaxOrder μ.ord.ToType := Cardinal.noMaxOrder hμ_reg.aleph0_le
  have hunb_P : ¬ BddAbove (ψ '' Set.univ) := fun hbdd ↦
    let ⟨u, hu⟩ := hψ (ψ '' Set.univ) hbdd
    let ⟨v, hv⟩ := exists_gt u
    hv.not_ge (hu (Set.mem_image_of_mem ψ (Set.mem_univ v)))
  rw [additivity_eq_sInf_of_noTopOrder]
  have hmem : #(ψ '' Set.univ) ∈ {#A | (A : Set P) (_ : ¬ BddAbove A)} :=
    ⟨ψ '' Set.univ, hunb_P, rfl⟩
  exact (csInf_le' hmem).trans (Cardinal.mk_image_le.trans (by simp [μ]))

/-- For any infinite type $\alpha$, the cofinality of $(\mathrm{Finset}\ \alpha, \subseteq)$
equals `#α`. -/
theorem cof_finset_of_infinite (α : Type u) [Infinite α] : _root_.Order.cof (Finset α) = #α := by
  apply le_antisymm
  · exact (_root_.Order.cof_le_cardinalMk (Finset α)).trans_eq (Cardinal.mk_finset_of_infinite α)
  · rw [_root_.Order.le_cof_iff]
    intro C hC_cof
    have hcov : (Set.univ : Set α) ⊆ ⋃ F ∈ C, (F : Set α) := fun a _ ↦
      let ⟨F, hFC, haF⟩ := hC_cof {a}
      Set.mem_biUnion hFC (Finset.singleton_subset_iff.mp haF)
    by_cases hC_inf : ℵ₀ ≤ #C
    · calc #α = #(Set.univ : Set α) := Cardinal.mk_univ.symm
        _ ≤ #(⋃ F ∈ C, (F : Set α)) := Cardinal.mk_le_mk_of_subset hcov
        _ ≤ #C * ℵ₀ := by
          rw [Set.biUnion_eq_iUnion]
          refine Cardinal.mk_iUnion_le_sum_mk.trans ((Cardinal.sum_le_mk_mul_iSup _).trans ?_)
          have hsub : ⨆ F : C, #((F.val : Finset α) : Set α) ≤ ℵ₀ :=
            ciSup_le' fun F ↦ F.val.finite_toSet.mk_lt_aleph0.le
          simpa using mul_le_mul_of_nonneg_left hsub zero_le
        _ = #C := Cardinal.mul_aleph0_eq hC_inf
    · exfalso
      have hC_fin : C.Finite := mk_set_lt_aleph0_iff.mp (not_le.mp hC_inf)
      exact Set.infinite_univ ((hC_fin.biUnion fun F _ ↦ F.finite_toSet).subset hcov)

/-- Every nonempty upward-directed preorder Tukey dominates the initial ordinal of its additivity:
$P \ge_T (\mathrm{add}(P)).\mathrm{ord}.\mathrm{ToType}$. -/
theorem tukeyGe_ord_toType_additivity (P : Type u) [Preorder P] [Nonempty P]
    [IsDirectedOrder P] : TukeyGe P (additivity P).ord.ToType := by
  classical
  by_cases hcof : _root_.Order.cof P = 1
  · rw [additivity_def, ite_eq_left_iff.mpr (fun h ↦ absurd hcof h),
      show (1 : Cardinal.{u}).ord = _root_.Order.succ 0 by simp]
    exact tukeyGe_of_orderTop P (_root_.Order.succ (0 : Ordinal.{u})).ToType
  · have : NoTopOrder P := _root_.Order.cof_ne_one_iff.mp hcof
    have hinf : ℵ₀ ≤ additivity P := aleph0_le_additivity_of_noTopOrder P
    rcases exists_not_bddAbove_cardinal_eq_additivity P with ⟨A, hA_unb, hA_mk⟩
    have he : Nonempty ((additivity P).ord.ToType ≃ A) := by
      rw [← Cardinal.eq, Cardinal.mk_ord_toType, hA_mk]
    rcases he with ⟨e⟩
    let wf : WellFounded (α := (additivity P).ord.ToType) (· < ·) := wellFounded_lt
    let stepBdd : ∀ (α : (additivity P).ord.ToType)
        (ih : ∀ β : (additivity P).ord.ToType, β < α → P),
        BddAbove (Set.range (fun β : Set.Iio α ↦ ih β.val β.property) ∪ {(e α).val}) := fun α ih ↦
      bddAbove_of_cardinal_lt_additivity <| (Cardinal.mk_union_le _ _).trans_lt <|
        Cardinal.add_lt_of_lt hinf
          ((Cardinal.mk_range_le.trans (by simp)).trans_lt (cardinalMk_Iio_toType_lt α))
          (by rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans_le hinf)
    let step : ∀ α : (additivity P).ord.ToType,
        (∀ β : (additivity P).ord.ToType, β < α → P) → P := fun α ih ↦ (stepBdd α ih).choose
    let ψ : (additivity P).ord.ToType → P := wf.fix step
    have hψ_spec : ∀ α, (∀ β < α, ψ β ≤ ψ α) ∧ (e α).val ≤ ψ α := fun α ↦ by
      have hfix : ψ α = step α (fun β _ ↦ ψ β) := WellFounded.fix_eq wf step α
      have hmem : ∀ x ∈ Set.range (fun β : Set.Iio α ↦ ψ β.val) ∪ {(e α).val}, x ≤ ψ α := by
        rw [hfix]
        exact (stepBdd α (fun β _ ↦ ψ β)).choose_spec
      exact ⟨fun β hβα ↦ hmem (ψ β) (Or.inl ⟨⟨β, hβα⟩, rfl⟩),
        hmem (e α).val (Or.inr (Set.mem_singleton _))⟩
    have hψ_mono : Monotone ψ := fun α β hαβ ↦
      (eq_or_lt_of_le hαβ).elim (fun h ↦ h ▸ le_rfl) (fun h ↦ (hψ_spec β).1 α h)
    rw [tukeyGe_iff_exists_isTukeyMap]
    refine ⟨ψ, isTukeyMap_iff_forall_exists_le.mpr fun p ↦ ?_⟩
    have hnot : ∃ α₀ : (additivity P).ord.ToType, ¬ ψ α₀ ≤ p := by
      by_contra! hle
      refine hA_unb ⟨p, fun a ha ↦ ?_⟩
      have heq : (e (e.symm ⟨a, ha⟩)).val = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      exact le_of_eq heq.symm |>.trans ((hψ_spec (e.symm ⟨a, ha⟩)).2.trans (hle _))
    rcases hnot with ⟨α₀, hα₀⟩
    exact ⟨α₀, fun α hα ↦ by by_contra! hlt; exact hα₀ ((hψ_mono hlt.le).trans hα)⟩

/-- Universe-polymorphic power invariance below additivity: for a preorder $P$ and
nonempty index type $\iota$ with $\mathrm{lift}(\#\iota) < \mathrm{lift}(\mathrm{add}(P))$,
the function preorder $\iota \to P$ is Tukey equivalent to $P$. -/
theorem tukeyEquiv_pi_const_of_lift_lt_additivity {ι : Type v} {P : Type u} [Preorder P]
    [Nonempty ι]
    (hι : Cardinal.lift.{u} #ι < Cardinal.lift.{v} (additivity P)) :
    TukeyEquiv (ι → P) P := by
  rw [tukeyEquiv_iff_tukeyGe, tukeyGe_iff_exists_forall_exists_le,
    tukeyGe_iff_exists_forall_exists_le]
  rcases ‹Nonempty ι› with ⟨i₀⟩
  refine ⟨⟨fun f ↦ f i₀, fun p ↦ ⟨fun _ ↦ p, fun _ hf ↦ hf i₀⟩⟩, ⟨fun p _ ↦ p, fun g ↦ ?_⟩⟩
  have hrange : #(Set.range g) < additivity P := by
    rw [← Cardinal.lift_lt.{u, v}]
    exact Cardinal.mk_range_le_lift.trans_lt hι
  rcases bddAbove_of_cardinal_lt_additivity hrange with ⟨p₀, hp₀⟩
  exact ⟨p₀, fun p hp i ↦ (hp₀ (Set.mem_range_self i)).trans hp⟩

/-- Same-universe power invariance below additivity: for a preorder $P$ and nonempty index
type $\iota$ with $\#\iota < \mathrm{add}(P)$, $(\iota \to P) \equiv_T P$. -/
theorem tukeyEquiv_pi_const_of_lt_additivity {ι P : Type u} [Preorder P]
    [Nonempty ι] (hι : #ι < additivity P) :
    TukeyEquiv (ι → P) P :=
  tukeyEquiv_pi_const_of_lift_lt_additivity (by simpa using hι)

/-- Binary products are least upper bounds in the Tukey order among directed preorders: if $R$ is
upward directed and satisfies $R \ge_T P$ and $R \ge_T Q$, then $R \ge_T P \times Q$. -/
theorem tukeyGe_prod_of_tukeyGe {R P Q : Type*} [Preorder R] [Preorder P] [Preorder Q]
    [IsDirectedOrder R] (hRP : TukeyGe R P) (hRQ : TukeyGe R Q) :
    TukeyGe R (P × Q) := by
  rw [tukeyGe_iff_exists_forall_exists_le] at hRP hRQ ⊢
  rcases hRP with ⟨φ₁, hφ₁⟩; rcases hRQ with ⟨φ₂, hφ₂⟩
  refine ⟨fun r ↦ (φ₁ r, φ₂ r), fun ⟨p, q⟩ ↦ ?_⟩
  rcases hφ₁ p with ⟨r₁, hr₁⟩; rcases hφ₂ q with ⟨r₂, hr₂⟩
  rcases exists_ge_ge r₁ r₂ with ⟨r₀, h₁, h₂⟩
  exact ⟨r₀, fun r hr ↦ ⟨hr₁ r (h₁.trans hr), hr₂ r (h₂.trans hr)⟩⟩

/-- Classification of countable nonempty directed preorders up to Tukey equivalence: every countable
nonempty upward-directed preorder is Tukey equivalent either to `Unit` or to `ℕ`. -/
theorem tukeyEquiv_countable_directed (P : Type*) [Preorder P] [Countable P] [Nonempty P]
    [IsDirectedOrder P] : TukeyEquiv P Unit ∨ TukeyEquiv P ℕ := by
  by_cases htop : ∃ t : P, ∀ x : P, x ≤ t
  · rcases htop with ⟨t, ht⟩
    exact Or.inl <| tukeyEquiv_iff_tukeyGe.mpr
      ⟨RelTukeyGe.of_nonempty_of_bddAbove Set.univ_nonempty ⟨(), fun _ _ ↦ le_rfl⟩,
       RelTukeyGe.of_nonempty_of_bddAbove Set.univ_nonempty ⟨t, fun x _ ↦ ht x⟩⟩
  · have : NoTopOrder P := ⟨fun a ↦ by by_contra! hle; exact htop ⟨a, hle⟩⟩
    exact Or.inr (tukeyEquiv_nat_of_countable_noTopOrder P)

private def BoundedDownsets (P : Type u) [Preorder P] : Type u :=
  {S : Set P // BddAbove S}

private instance (P : Type u) [Preorder P] : PartialOrder (BoundedDownsets P) :=
  Subtype.partialOrder _

private instance (P : Type u) [Preorder P] : IsDedekindCompletePoset (BoundedDownsets P) where
  exists_isLUB_of_bddAbove A := fun ⟨U, hU⟩ ↦ by
    have hbdd : BddAbove (⋃ S ∈ A, (S.val : Set P)) := by
      rcases U.property with ⟨u, hu⟩
      refine ⟨u, fun x hx ↦ ?_⟩
      rcases Set.mem_iUnion₂.mp hx with ⟨S, hSA, hxS⟩
      exact hu (hU hSA hxS)
    refine ⟨⟨⋃ S ∈ A, S.val, hbdd⟩, fun S hSA x hx ↦ Set.mem_biUnion hSA hx, fun W hW x hx ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨S, hSA, hxS⟩
    exact hW hSA hxS

private theorem tukeyEquiv_boundedDownsets (P : Type u) [Preorder P] :
    TukeyEquiv P (BoundedDownsets P) := by
  rw [tukeyEquiv_iff_tukeyGe, tukeyGe_iff_exists_forall_exists_le,
    tukeyGe_iff_exists_forall_exists_le]
  refine ⟨⟨fun p ↦ ⟨Set.Iic p, ⟨p, fun _ h ↦ h⟩⟩,
      fun S ↦ let ⟨u, hu⟩ := S.property; ⟨u, fun p hp x hx ↦ (hu hx).trans hp⟩⟩,
    ⟨fun S ↦ S.property.choose, fun p ↦ ⟨⟨Set.Iic p, ⟨p, fun _ h ↦ h⟩⟩,
      fun S hS ↦ S.property.choose_spec (hS (Set.mem_Iic.mpr le_rfl))⟩⟩⟩

private structure IndiscreteTag (α : Type*) where
  val : α

private instance (α : Type*) : Preorder (IndiscreteTag α) where
  le _ _ := True
  lt _ _ := False
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  lt_iff_le_not_ge _ _ := by simp

private instance (P : Type u) [Preorder P] [IsDirectedOrder P] :
    IsDirectedOrder (BoundedDownsets P) :=
  ⟨fun a b ↦ by
    rcases a.property with ⟨ua, hua⟩; rcases b.property with ⟨ub, hub⟩
    rcases exists_ge_ge ua ub with ⟨u, hua', hub'⟩
    exact ⟨⟨a.val ∪ b.val, ⟨u, fun x hx ↦ hx.elim (fun h ↦ (hua h).trans hua')
      (fun h ↦ (hub h).trans hub')⟩⟩, Set.subset_union_left, Set.subset_union_right⟩⟩

private lemma tukeyEquiv_of_cofinal_emb {A : Type u} {R : Type v} [Preorder A] [Preorder R]
    (e : A ↪o R) (hc : IsCofinal (Set.range e)) : TukeyEquiv A R :=
  ⟨TukeyGe.of_monotone_isCofinal e.monotone hc,
    tukeyGe_iff_exists_isTukeyMap.mpr ⟨e, isTukeyMap_iff_forall_exists_le.mpr fun r ↦
      let ⟨_, ⟨a₀, rfl⟩, ha₀⟩ := hc r
      ⟨a₀, fun _ ha ↦ e.le_iff_le.mp (ha.trans ha₀)⟩⟩⟩

/-- Tukey equivalence characterization via cofinal order embeddings (Tukey's theorem): two
upward-directed preorders $P$ and $Q$ are Tukey equivalent ($P \equiv_T Q$) if and only if both
admit order embeddings as cofinal subsets of a common upward-directed preorder $R$. -/
theorem tukeyEquiv_iff_exists_cofinal_orderEmbedding (P : Type u) (Q : Type v)
    [Preorder P] [Preorder Q] [IsDirectedOrder P] [IsDirectedOrder Q] :
    TukeyEquiv P Q ↔
      ∃ (R : Type (max u v)) (_ : Preorder R) (_ : IsDirectedOrder R)
        (eP : P ↪o R) (eQ : Q ↪o R),
        IsCofinal (Set.range eP) ∧ IsCofinal (Set.range eQ) := by
  refine ⟨fun heq ↦ ?_, fun ⟨R, _, _, eP, eQ, hcP, hcQ⟩ ↦
    (tukeyEquiv_of_cofinal_emb eP hcP).trans (tukeyEquiv_of_cofinal_emb eQ hcQ).symm⟩
  · rcases isEmpty_or_nonempty P with hPe | hPne
    · have hQe : IsEmpty Q := isEmpty_of_tukeyGe heq.1
      refine ⟨PEmpty.{max u v + 1}, inferInstance, inferInstance,
        ⟨⟨isEmptyElim, fun {a} _ h ↦ isEmptyElim a⟩, fun {a} ↦ isEmptyElim a⟩,
        ⟨⟨isEmptyElim, fun {a} _ h ↦ isEmptyElim a⟩, fun {a} ↦ isEmptyElim a⟩,
        IsCofinal.of_isEmpty, IsCofinal.of_isEmpty⟩
    · have hQne : Nonempty Q := by
        by_contra hQe; rw [not_nonempty_iff] at hQe
        exact isEmpty_of_tukeyGe heq.2 |>.elim (Classical.arbitrary P)
      rcases (tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset inferInstance).mp
        ((tukeyEquiv_boundedDownsets P).2.trans (heq.1.trans (tukeyEquiv_boundedDownsets Q).1)) with
        ⟨f, hf_mono, hf_cof⟩
      rcases (tukeyGe_iff_exists_monotone_of_isDedekindCompletePoset inferInstance).mp
        ((tukeyEquiv_boundedDownsets Q).2.trans (heq.2.trans (tukeyEquiv_boundedDownsets P).1)) with
        ⟨g, hg_mono, hg_cof⟩
      let R := BoundedDownsets P × BoundedDownsets Q × IndiscreteTag (P ⊕ Q)
      let iicP : P → BoundedDownsets P := fun p ↦ ⟨Set.Iic p, ⟨p, fun _ h ↦ h⟩⟩
      let iicQ : Q → BoundedDownsets Q := fun q ↦ ⟨Set.Iic q, ⟨q, fun _ h ↦ h⟩⟩
      let hdirR : IsDirectedOrder R := ⟨fun a b ↦ by
        rcases exists_ge_ge a.1 b.1 with ⟨c1, hc1a, hc1b⟩
        rcases exists_ge_ge a.2.1 b.2.1 with ⟨c2, hc2a, hc2b⟩
        exact ⟨(c1, c2, a.2.2), ⟨hc1a, hc2a, trivial⟩, ⟨hc1b, hc2b, trivial⟩⟩⟩
      let eP : P ↪o R :=
        { toFun := fun p ↦ (iicP p, f (iicP p), ⟨Sum.inl p⟩)
          inj' := fun _ _ h ↦ Sum.inl.inj (congrArg (fun x ↦ x.2.2.val) h)
          map_rel_iff' := fun {p₁ p₂} ↦ ⟨fun h ↦ h.1 (Set.mem_Iic.mpr le_rfl),
            fun hp ↦ ⟨fun _ hx ↦ le_trans hx hp, hf_mono (fun _ hx ↦ le_trans hx hp), trivial⟩⟩ }
      let eQ : Q ↪o R :=
        { toFun := fun q ↦ (g (iicQ q), iicQ q, ⟨Sum.inr q⟩)
          inj' := fun _ _ h ↦ Sum.inr.inj (congrArg (fun x ↦ x.2.2.val) h)
          map_rel_iff' := fun {q₁ q₂} ↦ ⟨fun h ↦ h.2.1 (Set.mem_Iic.mpr le_rfl),
            fun hq ↦ ⟨hg_mono (fun _ hx ↦ le_trans hx hq), fun _ hx ↦ le_trans hx hq, trivial⟩⟩ }
      refine ⟨R, inferInstance, hdirR, eP, eQ, ?_, ?_⟩
      · rintro ⟨A, B, _⟩
        rcases hf_cof B with ⟨_, ⟨A', rfl⟩, hB⟩
        rcases A.property with ⟨uA, huA⟩; rcases A'.property with ⟨uA', huA'⟩
        rcases exists_ge_ge uA uA' with ⟨p, hp1, hp2⟩
        exact ⟨eP p, Set.mem_range_self p, fun _ hx ↦ (huA hx).trans hp1,
          hB.trans (hf_mono fun _ hx ↦ (huA' hx).trans hp2), trivial⟩
      · rintro ⟨A, B, _⟩
        rcases hg_cof A with ⟨_, ⟨B', rfl⟩, hA⟩
        rcases B.property with ⟨uB, huB⟩; rcases B'.property with ⟨uB', huB'⟩
        rcases exists_ge_ge uB uB' with ⟨q, hq1, hq2⟩
        exact ⟨eQ q, Set.mem_range_self q, hA.trans (hg_mono fun _ hx ↦ (huB' hx).trans hq2),
          fun _ hy ↦ (huB hy).trans hq1, trivial⟩

end AdditivityAndCofinality

section BoundingDominatingAndSubsets

/-- Sequences $\mathbb{N} \to \mathbb{N}$ preordered by eventual pointwise domination
$f \le^* g$ (`∀ᶠ n in Filter.atTop, f n ≤ g n`). -/
@[ext]
structure ModFiniteNatSeq where
  /-- The underlying sequence $\mathbb{N} \to \mathbb{N}$. -/
  seq : ℕ → ℕ

namespace ModFiniteNatSeq

/-- Construct an element of `PaperLib.Order.ModFiniteNatSeq` from a sequence
$\mathbb{N} \to \mathbb{N}$. -/
def ofFun (f : ℕ → ℕ) : ModFiniteNatSeq := ⟨f⟩

/-- Definitional unfolding of `PaperLib.Order.ModFiniteNatSeq.ofFun`. -/
lemma ofFun_def (f : ℕ → ℕ) : ofFun f = ⟨f⟩ := by rfl

@[simp, grind =]
lemma seq_ofFun (f : ℕ → ℕ) : (ofFun f).seq = f := by rfl

@[simp]
lemma ofFun_seq (f : ModFiniteNatSeq) : ofFun f.seq = f := by rfl

@[simp]
lemma ofFun_inj {f g : ℕ → ℕ} : ofFun f = ofFun g ↔ f = g :=
  ⟨fun h ↦ congrArg ModFiniteNatSeq.seq h, fun h ↦ h ▸ rfl⟩

/-- Canonical bijection between `PaperLib.Order.ModFiniteNatSeq` and
$\mathbb{N} \to \mathbb{N}$. -/
def equivFun : ModFiniteNatSeq ≃ (ℕ → ℕ) where
  toFun := ModFiniteNatSeq.seq
  invFun := ModFiniteNatSeq.ofFun
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivFun_apply (f : ModFiniteNatSeq) : equivFun f = f.seq := by rfl

@[simp] lemma equivFun_symm_apply (f : ℕ → ℕ) : equivFun.symm f = ofFun f := by rfl

/-- Eventual pointwise domination preorder on `PaperLib.Order.ModFiniteNatSeq`. -/
instance instPreorder : Preorder ModFiniteNatSeq where
  le f g := ∀ᶠ n in Filter.atTop, f.seq n ≤ g.seq n
  le_refl _ := Filter.Eventually.of_forall fun _ ↦ le_rfl
  le_trans _ _ _ h1 h2 := (h1.and h2).mono fun _ h ↦ h.1.trans h.2

/-- Order characterization on `PaperLib.Order.ModFiniteNatSeq`: $f \le g$ iff $f(n) \le g(n)$
eventually along `Filter.atTop`. -/
@[grind =]
lemma le_iff {f g : ModFiniteNatSeq} :
    f ≤ g ↔ ∀ᶠ n in Filter.atTop, f.seq n ≤ g.seq n := by rfl

/-- Constant-zero inhabited instance on `PaperLib.Order.ModFiniteNatSeq`. -/
instance instInhabited : Inhabited ModFiniteNatSeq := ⟨⟨fun _ ↦ 0⟩⟩

/-- Nontriviality instance on `PaperLib.Order.ModFiniteNatSeq`. -/
instance instNontrivial : Nontrivial ModFiniteNatSeq :=
  ⟨⟨fun _ ↦ 0⟩, ⟨fun _ ↦ 1⟩, fun h ↦ by simpa using congrArg (fun x ↦ x.seq 0) h⟩

/-- Upward directedness of `PaperLib.Order.ModFiniteNatSeq` via pointwise maximum. -/
instance instIsDirectedOrder : IsDirectedOrder ModFiniteNatSeq where
  directed f g :=
    ⟨⟨fun n ↦ max (f.seq n) (g.seq n)⟩,
      Filter.Eventually.of_forall fun _ ↦ le_max_left _ _,
      Filter.Eventually.of_forall fun _ ↦ le_max_right _ _⟩

/-- Absence of a greatest element in `PaperLib.Order.ModFiniteNatSeq`. -/
instance instNoTopOrder : NoTopOrder ModFiniteNatSeq where
  exists_not_le f :=
    ⟨⟨fun n ↦ f.seq n + 1⟩, fun h ↦ by
      rw [ModFiniteNatSeq.le_iff, Filter.eventually_atTop] at h
      rcases h with ⟨N, hN⟩
      have hle : f.seq N + 1 ≤ f.seq N := hN N le_rfl
      omega⟩

end ModFiniteNatSeq

/-- The *bounding number* $\mathfrak{b} := \mathrm{add}(\mathbb{N}^{\mathbb{N}}, \le^*)$. -/
noncomputable def boundingNumber : Cardinal.{0} := additivity ModFiniteNatSeq

/-- Definitional unfolding of `PaperLib.Order.boundingNumber`. -/
lemma boundingNumber_def : boundingNumber = additivity ModFiniteNatSeq := by rfl

/-- The *dominating number* $\mathfrak{d} := \mathrm{cof}(\mathbb{N}^{\mathbb{N}}, \le^*)$. -/
noncomputable def dominatingNumber : Cardinal.{0} := _root_.Order.cof ModFiniteNatSeq

/-- Definitional unfolding of `PaperLib.Order.dominatingNumber`. -/
lemma dominatingNumber_def : dominatingNumber = _root_.Order.cof ModFiniteNatSeq := by rfl

/-- The bounding number $\mathfrak{b}$ is uncountable ($\aleph_0 < \mathfrak{b}$). -/
theorem aleph0_lt_boundingNumber : ℵ₀ < boundingNumber := by
  by_contra! hle
  rcases exists_not_bddAbove_cardinal_eq_additivity ModFiniteNatSeq with ⟨A, hA_unb, hA_mk⟩
  rw [← boundingNumber_def] at hA_mk
  have hA_cnt : A.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hA_mk.symm ▸ hle)
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · exact hA_unb bddAbove_empty
  · rcases hA_cnt.exists_eq_range hA_ne with ⟨f, rfl⟩
    refine hA_unb ⟨⟨fun n ↦ (Finset.range (n + 1)).sup fun k ↦ (f k).seq n⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [ModFiniteNatSeq.le_iff, Filter.eventually_atTop]
    exact ⟨k, fun n hn ↦ Finset.le_sup (f := fun j ↦ (f j).seq n)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩

/-- $\mathfrak{b} \le \mathfrak{d}$. -/
theorem boundingNumber_le_dominatingNumber : boundingNumber ≤ dominatingNumber :=
  additivity_le_cof ModFiniteNatSeq

/-- The bounding number $\mathfrak{b}$ is a regular cardinal. -/
theorem isRegular_boundingNumber : boundingNumber.IsRegular :=
  isRegular_additivity_of_noTopOrder ModFiniteNatSeq

private def patchSeq (g : ModFiniteNatSeq) (m n k : ℕ) : ℕ :=
  if k ≤ n then max (g.seq k) m else g.seq k

private lemma le_patchSeq_of_eventually {f : ℕ → ℕ} {g : ModFiniteNatSeq}
    (h : ModFiniteNatSeq.ofFun f ≤ g) : ∃ m n : ℕ, f ≤ patchSeq g m n := by
  rw [ModFiniteNatSeq.le_iff, Filter.eventually_atTop] at h
  rcases h with ⟨n, hn⟩
  refine ⟨(Finset.range (n + 1)).sup f, n, fun k ↦ ?_⟩
  by_cases hk : k ≤ n
  · simp only [patchSeq, hk, ↓reduceIte]
    exact (Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
      (le_max_right _ _)
  · simp only [patchSeq, hk, ↓reduceIte]; exact hn k (Nat.le_of_not_le hk)

/-- Pointwise domination on $\mathbb{N} \to \mathbb{N}$ Tukey dominates eventual domination
`PaperLib.Order.ModFiniteNatSeq`. -/
theorem tukeyGe_fun_nat_modFiniteNatSeq : TukeyGe (ℕ → ℕ) ModFiniteNatSeq :=
  TukeyGe.of_monotone_isCofinal
    (fun _ _ hf ↦ Filter.Eventually.of_forall fun n ↦ hf n)
    (fun g ↦ ⟨ModFiniteNatSeq.ofFun g.seq, ⟨g.seq, rfl⟩, le_rfl⟩)

/-- The cofinality of $(\mathbb{N} \to \mathbb{N}, \le)$ equals $\mathfrak{d}$. -/
theorem cof_fun_nat_eq_dominatingNumber : _root_.Order.cof (ℕ → ℕ) = dominatingNumber := by
  apply le_antisymm _ tukeyGe_fun_nat_modFiniteNatSeq.cof_le
  rcases _root_.Order.exists_cof_eq ModFiniteNatSeq with ⟨C, hC_cof, hC_mk⟩
  have hD_cof : IsCofinal (Set.range fun p : C × ℕ × ℕ ↦ patchSeq p.1.val p.2.1 p.2.2) := fun f ↦
    let ⟨g, hgC, hfg⟩ := hC_cof (ModFiniteNatSeq.ofFun f)
    let ⟨m, n, hle⟩ := le_patchSeq_of_eventually hfg
    ⟨patchSeq g m n, ⟨(⟨g, hgC⟩, m, n), rfl⟩, hle⟩
  have hC_inf : ℵ₀ ≤ #C := by
    rw [hC_mk, ← dominatingNumber_def]
    exact aleph0_lt_boundingNumber.le.trans boundingNumber_le_dominatingNumber
  calc _root_.Order.cof (ℕ → ℕ)
        ≤ #(Set.range fun p : C × ℕ × ℕ ↦ patchSeq p.1.val p.2.1 p.2.2) :=
          _root_.Order.cof_le hD_cof
    _ ≤ #(C × ℕ × ℕ) := Cardinal.mk_range_le
    _ = #C * (ℵ₀ * ℵ₀) := by simp [Cardinal.mk_prod]
    _ = dominatingNumber := by
        rw [Cardinal.aleph0_mul_aleph0, Cardinal.mul_aleph0_eq hC_inf, hC_mk, dominatingNumber_def]

/-- The poset $[\kappa]^{<\tau}$ of subsets of $\kappa.\mathrm{ord}.\mathrm{ToType}$ of
cardinality strictly less than $\tau$, ordered by inclusion. -/
@[ext]
structure BoundedCardSubsetPoset (κ τ : Cardinal.{u}) : Type u where
  /-- The underlying subset of `κ.ord.ToType`. -/
  carrier : Set κ.ord.ToType
  /-- The cardinality bound `#carrier < τ`. -/
  card_lt' : #carrier < τ

/-- `SetLike` membership instance for `PaperLib.Order.BoundedCardSubsetPoset`. -/
instance instSetLikeBoundedCardSubsetPoset (κ τ : Cardinal.{u}) :
    SetLike (BoundedCardSubsetPoset κ τ) κ.ord.ToType where
  coe := BoundedCardSubsetPoset.carrier
  coe_injective _ _ := BoundedCardSubsetPoset.ext

/-- Construct an element of `PaperLib.Order.BoundedCardSubsetPoset κ τ` from a subset of size
$< \tau$. -/
def BoundedCardSubsetPoset.ofCardLT {κ τ : Cardinal.{u}} (s : Set κ.ord.ToType) (hs : #s < τ) :
    BoundedCardSubsetPoset κ τ := ⟨s, hs⟩

@[simp]
lemma BoundedCardSubsetPoset.coe_ofCardLT {κ τ : Cardinal.{u}} (s : Set κ.ord.ToType)
    (hs : #s < τ) : ((BoundedCardSubsetPoset.ofCardLT s hs : BoundedCardSubsetPoset κ τ) :
    Set κ.ord.ToType) = s := by rfl

@[simp]
lemma BoundedCardSubsetPoset.mem_ofCardLT {κ τ : Cardinal.{u}} {s : Set κ.ord.ToType}
    {hs : #s < τ} {x : κ.ord.ToType} :
    x ∈ BoundedCardSubsetPoset.ofCardLT s hs ↔ x ∈ s := by rfl

/-- Inclusion partial order on `PaperLib.Order.BoundedCardSubsetPoset κ τ`. -/
instance instPartialOrderBoundedCardSubsetPoset (κ τ : Cardinal.{u}) :
    PartialOrder (BoundedCardSubsetPoset κ τ) :=
  .ofSetLike (BoundedCardSubsetPoset κ τ)

/-- Every element of `PaperLib.Order.BoundedCardSubsetPoset κ τ` has cardinality strictly less than
$\tau$. -/
@[simp]
theorem BoundedCardSubsetPoset.cardinalMk_lt {κ τ : Cardinal.{u}}
    (A : BoundedCardSubsetPoset κ τ) : #↥A < τ := by
  exact A.card_lt'

/-- Canonical order isomorphism identifying `PaperLib.Order.BoundedCardSubsetPoset κ ℵ₀` with
`Finset κ.ord.ToType`. -/
noncomputable def BoundedCardSubsetPoset.aleph0OrderIsoFinset (κ : Cardinal.{u}) :
    BoundedCardSubsetPoset κ ℵ₀ ≃o Finset κ.ord.ToType := by
  classical
  exact
    { toFun := fun s ↦ (mk_set_lt_aleph0_iff.mp s.card_lt').toFinset
      invFun := fun F ↦ ⟨(F : Set κ.ord.ToType), F.finite_toSet.mk_lt_aleph0⟩
      left_inv := fun s ↦ SetLike.ext'
        (Set.Finite.coe_toFinset (mk_set_lt_aleph0_iff.mp s.card_lt'))
      right_inv := fun F ↦ by ext x; simp
      map_rel_iff' := fun {s t} ↦
        ⟨fun h x hx ↦ (mk_set_lt_aleph0_iff.mp t.card_lt').mem_toFinset.mp
           (h ((mk_set_lt_aleph0_iff.mp s.card_lt').mem_toFinset.mpr hx)),
         fun h x hx ↦ (mk_set_lt_aleph0_iff.mp t.card_lt').mem_toFinset.mpr
           (h ((mk_set_lt_aleph0_iff.mp s.card_lt').mem_toFinset.mp hx))⟩ }

@[simp]
lemma BoundedCardSubsetPoset.aleph0OrderIsoFinset_symm_apply (κ : Cardinal.{u})
    (F : Finset κ.ord.ToType) :
    ((BoundedCardSubsetPoset.aleph0OrderIsoFinset κ).symm F : Set κ.ord.ToType) = F := by rfl

@[simp]
lemma BoundedCardSubsetPoset.mem_aleph0OrderIsoFinset {κ : Cardinal.{u}}
    (s : BoundedCardSubsetPoset κ ℵ₀) (x : κ.ord.ToType) :
    x ∈ BoundedCardSubsetPoset.aleph0OrderIsoFinset κ s ↔ x ∈ s :=
  (mk_set_lt_aleph0_iff.mp s.card_lt').mem_toFinset

/-- Universal embedding into bounded-cardinality subset posets: for any preorder $P$ and
infinite cardinals $\tau, \kappa$ with $\tau \le \mathrm{add}(P)$ and $\mathrm{cof}(P) \le
\kappa$, one has `BoundedCardSubsetPoset κ τ ≥_T P`. -/
theorem tukeyGe_boundedCardSubsetPoset_of_additivity_le_cof {P : Type u} [Preorder P]
    {τ κ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (h1 : τ ≤ additivity P) (h3 : _root_.Order.cof P ≤ κ) :
    TukeyGe (BoundedCardSubsetPoset κ τ) P := by
  rcases _root_.Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
  have hle_κ : #C ≤ #κ.ord.ToType := by rw [hC_mk, Cardinal.mk_ord_toType]; exact h3
  rw [Cardinal.le_def] at hle_κ
  rcases hle_κ with ⟨φ⟩
  have hC_tukey : TukeyEquiv C P := IsCofinal.tukeyEquiv_subtype hC_cof
  have hge_C : TukeyGe (BoundedCardSubsetPoset κ τ) C := by
    rw [tukeyGe_iff_exists_isTukeyMap]
    refine ⟨fun c ↦ BoundedCardSubsetPoset.ofCardLT {φ c}
      (by simpa using one_lt_aleph0.trans_le hτ),
      isTukeyMap_iff_forall_exists_le.mpr fun S ↦ ?_⟩
    have hA_lt : #(Subtype.val '' {c : C | φ c ∈ (S : Set κ.ord.ToType)}) < additivity P := by
      have hinj : Function.Injective (fun c : {c : C | φ c ∈ (S : Set κ.ord.ToType)} ↦
          (⟨φ c.val, c.property⟩ : (S : Set κ.ord.ToType))) :=
        fun _ _ h ↦ Subtype.ext (φ.injective (Subtype.ext_iff.mp h))
      calc #(Subtype.val '' {c : C | φ c ∈ (S : Set κ.ord.ToType)})
          ≤ #{c : C | φ c ∈ (S : Set κ.ord.ToType)} := Cardinal.mk_image_le
        _ ≤ #(S : Set κ.ord.ToType) := Cardinal.mk_le_of_injective hinj
        _ < τ := S.card_lt'
        _ ≤ additivity P := h1
    rcases bddAbove_of_cardinal_lt_additivity hA_lt with ⟨u, hu⟩
    rcases hC_cof u with ⟨c₀, hc₀C, huc₀⟩
    refine ⟨⟨c₀, hc₀C⟩, fun c hc ↦ huc₀.trans' (hu (Set.mem_image_of_mem Subtype.val ?_))⟩
    exact hc (BoundedCardSubsetPoset.mem_ofCardLT.mpr (Set.mem_singleton (φ c)))
  exact hge_C.trans hC_tukey.1

/-- Canonical order isomorphism between `PaperLib.Order.BoundedCardSubsetPoset κ τ` and
`{s : Set κ.ord.ToType // #s < τ}`. -/
def BoundedCardSubsetPoset.orderIsoSubtype (κ τ : Cardinal.{u}) :
    BoundedCardSubsetPoset κ τ ≃o {s : Set κ.ord.ToType // #s < τ} where
  toFun s := ⟨s.carrier, s.card_lt'⟩
  invFun s := ⟨s.val, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma BoundedCardSubsetPoset.orderIsoSubtype_apply {κ τ : Cardinal.{u}}
    (s : BoundedCardSubsetPoset κ τ) :
    (BoundedCardSubsetPoset.orderIsoSubtype κ τ s).val = s := by rfl

@[simp]
lemma BoundedCardSubsetPoset.orderIsoSubtype_symm_apply {κ τ : Cardinal.{u}}
    (s : {s : Set κ.ord.ToType // #s < τ}) :
    ((BoundedCardSubsetPoset.orderIsoSubtype κ τ).symm s : Set κ.ord.ToType) = s.val := by rfl

/-- Subtype form of `tukeyGe_boundedCardSubsetPoset_of_additivity_le_cof`: for any preorder $P$
and infinite cardinals $\tau, \kappa$ with $\tau \le \mathrm{add}(P)$ and
$\mathrm{cof}(P) \le \kappa$, `{s : Set κ.ord.ToType // #s < τ} ≥_T P`. -/
theorem tukeyGe_subtype_card_lt_of_additivity_le_cof {P : Type u} [Preorder P]
    {τ κ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (h1 : τ ≤ additivity P) (h3 : _root_.Order.cof P ≤ κ) :
    TukeyGe {s : Set κ.ord.ToType // #s < τ} P :=
  (OrderIso.tukeyGe (BoundedCardSubsetPoset.orderIsoSubtype κ τ).symm).trans
    (tukeyGe_boundedCardSubsetPoset_of_additivity_le_cof hτ h1 h3)

/-- `Finset` specialization: for any nonempty directed preorder $P$ and cardinal $\kappa$
with $\mathrm{cof}(P) \le \kappa$, `Finset κ.ord.ToType ≥_T P`. -/
theorem tukeyGe_finset_of_cof_le {P : Type u} [Preorder P] [Nonempty P] [IsDirectedOrder P]
    {κ : Cardinal.{u}} (hcof : _root_.Order.cof P ≤ κ) :
    TukeyGe (Finset κ.ord.ToType) P := by
  rcases _root_.Order.exists_cof_eq P with ⟨C, hC_cof, hC_mk⟩
  have hle : #C ≤ #κ.ord.ToType := by rw [hC_mk, Cardinal.mk_ord_toType]; exact hcof
  have : Nonempty C := hC_cof.nonempty.to_subtype
  have : IsDirectedOrder C := ⟨fun a b ↦
    let ⟨u, hua, hub⟩ := exists_ge_ge a.val b.val
    let ⟨c, hcC, huc⟩ := hC_cof u
    ⟨⟨c, hcC⟩, hua.trans huc, hub.trans huc⟩⟩
  exact (_root_.Order.tukeyGe_finset_of_isDirected_of_cardinal_le hle).trans
    (IsCofinal.tukeyEquiv_subtype hC_cof).1

end BoundingDominatingAndSubsets

end PaperLib.Order
