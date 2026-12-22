module

public import PaperLib.Combinatorics.SimpleGraph.Arboricity
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.StructuralDecomposition.TwinWidth.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases

/-!
# Twin-Width of Trees, Unicyclic Graphs, Cycles, and Pseudoforests

Upper bound `2` on the twin-width of finite trees (`SimpleGraph.IsTree`), finite unicyclic graphs
(`SimpleGraph.IsUnicyclic`), cycle graphs (`SimpleGraph.cycleGraph`), and arbitrary (finite or
infinite) pseudoforests (`SimpleGraph.IsPseudoforest`), together with tightness (`cycleGraph 5`) and
sharpness (`completeGraph (Fin 3) □ completeGraph (Fin 3)`) witnesses under standard Lean axioms.

## References

* Kajal Das, *On Ahn-Hendrey-Kim-Oum question for twin-width of graphs with 6 vertices*,
  arXiv:2309.05297 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace SimpleGraph

open scoped Trigraph

private lemma comap_adj_iff {V W : Type*} (T : Trigraph V) (f : W → V) (x y : W) :
    (T.comap f).Adj x y ↔ T.Adj (f x) (f y) := Iff.rfl

private lemma comap_red_iff {V W : Type*} (T : Trigraph V) (f : W → V) (x y : W) :
    (T.comap f).Red x y ↔ T.Red (f x) (f y) := Iff.rfl

private def comapEquivIso {V : Type u} {W : Type v} (T : Trigraph V) (e : V ≃ W) :
    T ≃ₜ T.comap e.symm :=
  ⟨e, fun {_ _} ↦ by simp [comap_adj_iff], fun {_ _} ↦ by simp [comap_red_iff]⟩

private lemma ncard_le_two_of_injOn_bool {V : Type*} [Finite V] {s : Set V}
    (f : V → Bool) (hf : s.InjOn f) : s.ncard ≤ 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V; rw [← Set.coe_toFinset s, Set.ncard_coe_finset]
  exact (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _)
    (by simpa [Set.InjOn] using hf)).trans (by simp)

private def contractIsoOf {V W : Type*} {T₁ : Trigraph V} {T₂ : Trigraph W}
    {u v : V} (huv : u ≠ v) (e : W ≃ {z : V // z ≠ v}) (w₀ : W) (hw₀ : e w₀ = ⟨u, huv⟩)
    (h_left : ∀ w : W, w ≠ w₀ → ((T₁.contract huv).Adj ⟨u, huv⟩ (e w) ↔ T₂.Adj w₀ w) ∧
      ((T₁.contract huv).Red ⟨u, huv⟩ (e w) ↔ T₂.Red w₀ w))
    (h_other : ∀ x y : W, x ≠ w₀ → y ≠ w₀ →
      (T₁.Adj (e x).val (e y).val ↔ T₂.Adj x y) ∧ (T₁.Red (e x).val (e y).val ↔ T₂.Red x y)) :
    T₁.contract huv ≃ₜ T₂ :=
  let aux (R₁ : {z : V // z ≠ v} → {z : V // z ≠ v} → Prop) (R₂ : W → W → Prop)
      (hs₁ : ∀ a b, R₁ a b ↔ R₁ b a) (hi₁ : ∀ a, ¬ R₁ a a) (hs₂ : ∀ a b, R₂ a b ↔ R₂ b a)
      (hi₂ : ∀ a, ¬ R₂ a a) (hl : ∀ w ≠ w₀, R₁ ⟨u, huv⟩ (e w) ↔ R₂ w₀ w)
      (ho : ∀ x y, x ≠ w₀ → y ≠ w₀ → (R₁ (e x) (e y) ↔ R₂ x y)) (x y : {z : V // z ≠ v}) :
      R₂ (e.symm x) (e.symm y) ↔ R₁ x y := by
    obtain ⟨a, rfl⟩ := e.surjective x; obtain ⟨b, rfl⟩ := e.surjective y
    simp only [Equiv.symm_apply_apply]; by_cases ha : a = w₀ <;> by_cases hb : b = w₀
    · subst ha hb; rw [hw₀]; exact ⟨fun h ↦ absurd h (hi₂ _), fun h ↦ absurd h (hi₁ _)⟩
    · subst ha; rw [hw₀]; exact (hl b hb).symm
    · subst hb; rw [hw₀, hs₂, hs₁]; exact (hl a ha).symm
    · exact (ho a b ha hb).symm
  let hne {z : W} (hz : z ≠ w₀) : (e z).val ≠ u :=
    fun h ↦ hz (e.injective ((Subtype.ext h).trans hw₀.symm))
  { equiv := e.symm
    map_adj_iff' {x y} := aux (T₁.contract huv).Adj T₂.Adj
      (fun _ _ ↦ (T₁.contract huv).adj_comm) (T₁.contract huv).adj_irrefl
      (fun _ _ ↦ T₂.adj_comm) T₂.adj_irrefl (fun w hw ↦ (h_left w hw).1)
      (fun _ _ hx hy ↦ (Trigraph.contract_adj_other huv (hne hx) (hne hy)).trans
        (h_other _ _ hx hy).1) x y
    map_red_iff' {x y} := aux (T₁.contract huv).Red T₂.Red
      (fun _ _ ↦ (T₁.contract huv).red_comm) (T₁.contract huv).red_irrefl
      (fun _ _ ↦ T₂.red_comm) T₂.red_irrefl (fun w hw ↦ (h_left w hw).2)
      (fun _ _ hx hy ↦ (Trigraph.contract_red_other huv (hne hx) (hne hy)).trans
        (h_other _ _ hx hy).2) x y }

private lemma isRedDegBounded_contract_pendant {V : Type*} [Finite V] (T : Trigraph V)
    (hbd : T.IsRedDegBounded 2) {u v : V} (huv : u ≠ v) (hv : ∀ y : V, T.Union v y ↔ y = u)
    (hu_deg : {y : V | y ≠ v ∧ T.Union u y}.ncard ≤ 2)
    (h_adj_red : ∀ z : V, T.Adj u z → (T.redNeighborSet z).ncard ≤ 1) :
    (T.contract huv).IsRedDegBounded 2 := by
  rw [Trigraph.isRedDegBounded_iff_ncard_le]; intro z
  rw [← Set.ncard_image_of_injective ((T.contract huv).redNeighborSet z) Subtype.val_injective]
  by_cases hzu : z.val = u
  · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans hu_deg; rintro _ ⟨y, hy, rfl⟩
    have hne : y.val ≠ u := fun h ↦ (T.contract huv).red_ne hy (Subtype.ext (hzu.trans h.symm))
    exact ⟨y.property, ((Trigraph.contract_union_left huv hzu hne).mp
      ((T.contract huv).union_iff.mpr (.inr hy))).elim id fun h ↦ absurd ((hv y.val).mp h) hne⟩
  · by_cases hadj : T.Adj u z.val
    · refine (Set.ncard_le_ncard (t := insert u (T.redNeighborSet z.val)) ?_ (Set.toFinite _)).trans
        ((Set.ncard_insert_le u _).trans (by have := h_adj_red z.val hadj; omega))
      rintro _ ⟨y, hy, rfl⟩; rw [Trigraph.mem_redNeighborSet] at hy
      by_cases hyu : y.val = u; · exact hyu ▸ Set.mem_insert _ _
      rw [Trigraph.contract_red_other huv hzu hyu] at hy; exact Set.mem_insert_of_mem _ hy
    · refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hbd z.val).2
      rintro _ ⟨y, hy, rfl⟩; rw [Trigraph.mem_redNeighborSet] at hy ⊢; by_cases hyu : y.val = u
      · rw [Trigraph.contract_red_right huv hzu hyu] at hy
        exact hy.1.elim (fun h ↦ hyu ▸ T.red_comm.mp ((T.union_iff.mp h).resolve_left hadj))
          fun h ↦ absurd ((hv z.val).mp h) hzu
      · rwa [Trigraph.contract_red_other huv hzu hyu] at hy

/-! ### 1. Partial Contraction Reductions and Rooted Forest Collapse -/

section ForestCollapse

private inductive TrigraphReduces (d : ℕ) : ∀ {V W : Type u}, Trigraph V → Trigraph W → Prop
  | iso {V W : Type u} {T₁ : Trigraph V} {T₂ : Trigraph W} (e : T₁ ≃ₜ T₂) :
      TrigraphReduces d T₁ T₂
  | step {V W : Type u} {T : Trigraph V} {T' : Trigraph W} (hT : T.IsRedDegBounded d)
      {u v : V} (huv : u ≠ v) (hnext : TrigraphReduces d (T.contract huv) T') :
      TrigraphReduces d T T'

private lemma trigraphReduces_hasContractionSeq {d : ℕ} {V W : Type u}
    {T₁ : Trigraph V} {T₂ : Trigraph W} (h : TrigraphReduces d T₁ T₂)
    (hseq : T₂.HasContractionSeq d) : T₁.HasContractionSeq d := by
  induction h with
  | iso e => exact e.hasContractionSeq_iff.mpr hseq
  | step hT huv _ ih => exact .step hT huv (ih hseq)

private lemma union_comm {V : Type u} (T : Trigraph V) {u v : V} : T.Union u v ↔ T.Union v u := by
  simp only [Trigraph.union_iff, T.adj_comm, T.red_comm]

private lemma contract_union_of_sub {V : Type u} (T : Trigraph V) {u v : V} (huv : u ≠ v)
    (hsub : ∀ y : V, y ≠ u → T.Union v y → T.Union u y) :
    ∀ x y : {z : V // z ≠ v}, (T.contract huv).Union x y ↔ T.Union x.val y.val := fun x y ↦ by
  by_cases hxu : x.val = u <;> by_cases hyu : y.val = u
  · rw [Subtype.ext (hxu.trans hyu.symm)]; simp [Trigraph.union_iff]
  · rw [Trigraph.contract_union_left huv hxu hyu, hxu]; exact ⟨(·.elim id (hsub y.val hyu)), .inl⟩
  · rw [union_comm (T.contract huv), Trigraph.contract_union_left huv hyu hxu, hyu,
      union_comm T (u := x.val) (v := u)]; exact ⟨(·.elim id (hsub x.val hxu)), .inl⟩
  · simp [Trigraph.union_iff, Trigraph.contract_adj_other huv hxu hyu,
      Trigraph.contract_red_other huv hxu hyu]

private def nonRootGraph {V : Type u} (T : Trigraph V) (R : Finset V) : SimpleGraph V where
  Adj x y := T.Union x y ∧ ¬ (x ∈ R ∧ y ∈ R)
  symm := ⟨fun _ _ h ↦ ⟨(union_comm T).mp h.1, fun ⟨hy, hx⟩ ↦ h.2 ⟨hx, hy⟩⟩⟩
  loopless := ⟨fun x h ↦ h.1.elim (T.adj_irrefl x) (T.red_irrefl x)⟩

private lemma nonRootGraph_adj_of_notMem {V : Type u} {T : Trigraph V} {R : Finset V}
    {x y : V} (hx : x ∉ R) : (nonRootGraph T R).Adj x y ↔ T.Union x y :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ⟨h', _⟩ ↦ hx h'⟩⟩

private lemma path_avoid_leaf {V : Type*} {F : SimpleGraph V} {v u : V}
    (hv : ∀ y, F.Adj v y ↔ y = u) :
    ∀ {a b : V} (w : F.Walk a b), w.IsPath → a ≠ v → b ≠ v → v ∉ w.support := by
  intro a b w hw ha hb hmem; induction w with
  | nil => exact hb (List.mem_singleton.mp hmem).symm
  | @cons a x b hax w' ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact ha rfl
    · by_cases hxv : x = v
      · subst hxv; cases w' with | nil => exact hb rfl | @cons _ y _ hvy w'' =>
          exact ((Walk.cons_isPath_iff hax _).mp hw).2
            (by rw [((hv a).mp hax.symm).trans ((hv y).mp hvy).symm]
                exact List.mem_cons_of_mem _ (Walk.start_mem_support w''))
      · exact ih hw.of_cons hxv hb hmem'

private lemma reach_induce_of_not_mem_support {V : Type*} {v : V} {F : SimpleGraph V}
    {F' : SimpleGraph {z : V // z ≠ v}} (hF' : ∀ x y : {z : V // z ≠ v}, F.Adj x.val y.val →
        F'.Adj x y)
    {a b : V} (w : F.Walk a b) (ha : a ≠ v) (hb : b ≠ v) (hw : v ∉ w.support) :
    F'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction w with
  | nil => exact .refl _
  | @cons _ x _ hax _ ih =>
    have hx : x ≠ v := fun h ↦ hw (h ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _))
    exact (hF' ⟨_, ha⟩ ⟨x, hx⟩ hax).reachable.trans (ih hx hb fun h ↦ hw (List.mem_cons_of_mem _ h))

private lemma isAcyclic_dist_eq_path_length {V : Type*} {F : SimpleGraph V} (hAcyc : F.IsAcyclic)
    {u v : V} (p : F.Path u v) : p.val.length = F.dist u v := by
  obtain ⟨q, hq_path, hq_len⟩ := p.val.reachable.exists_path_of_dist
  exact (congrArg (fun x : F.Path u v ↦ x.val.length)
    ((hAcyc.subsingleton_path u v).elim p ⟨q, hq_path⟩)).trans hq_len

private lemma exists_stem_or_two_leaves_forest {V : Type*} [Finite V]
    {F : SimpleGraph V} (hAcyc : F.IsAcyclic) (R : Finset V)
    (hReach : ∀ x : V, ∃ r ∈ R, F.Reachable x r)
    (hUniq : ∀ r₁ ∈ R, ∀ r₂ ∈ R, F.Reachable r₁ r₂ → r₁ = r₂) :
    (∃ u : V, ∃ a ∉ R, ∃ b ∉ R, a ≠ b ∧ (∀ y, F.Adj a y ↔ y = u) ∧ (∀ y, F.Adj b y ↔ y = u)) ∨
    (∃ s ∉ R, ∃ q : V, ∃ a ∉ R, s ≠ a ∧ a ≠ q ∧ s ≠ q ∧
      (∀ y, F.Adj a y ↔ y = s) ∧ (∀ y, F.Adj s y ↔ y = q ∨ y = a) ∧
      (∀ x ∉ R, ∀ y ∉ R, F.Adj q x → F.Adj q y →
        (∀ z, F.Adj x z ↔ z = q) → (∀ z, F.Adj y z ↔ z = q) → x = y)) ∨
    ((∀ x ∉ R, ∃ r ∈ R, ∀ y, F.Adj x y ↔ y = r) ∧
      (∀ x ∉ R, ∀ y ∉ R, ∀ r, F.Adj x r → F.Adj y r → x = y)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hleaf_iff (x : V) : F.degree x = 1 ↔ ∃ u, ∀ y, F.Adj x y ↔ y = u := by
    rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨u, fun y ↦ by rw [← mem_neighborFinset, hu, Finset.mem_singleton]⟩,
      fun ⟨u, hu⟩ ↦ ⟨u, by ext y; rw [mem_neighborFinset, Finset.mem_singleton, hu y]⟩⟩
  have hdeg_pos {x y : V} (h : F.Adj x y) : 0 < F.degree x :=
    card_neighborFinset_eq_degree F x ▸ Finset.card_pos.mpr ⟨_, (mem_neighborFinset ..).mpr h⟩
  by_cases hTwo : ∃ u : V, ∃ a ∉ R, ∃ b ∉ R, a ≠ b ∧
      (∀ y, F.Adj a y ↔ y = u) ∧ (∀ y, F.Adj b y ↔ y = u); · exact .inl hTwo
  right; let NL : Finset V := Finset.univ.filter fun x ↦ x ∉ R ∧ 2 ≤ F.degree x
  by_cases hNL_ne : NL.Nonempty
  · left; let root (x : V) : V := (hReach x).choose
    have hroot_mem (x : V) : root x ∈ R := (hReach x).choose_spec.1
    have hroot_reach (x : V) : F.Reachable (root x) x := (hReach x).choose_spec.2.symm
    obtain ⟨s, hsNL, hs_max⟩ := NL.exists_max_image (fun x ↦ F.dist (root x) x) hNL_ne
    obtain ⟨hsR, hs_deg⟩ := (Finset.mem_filter.mp hsNL).2
    obtain ⟨p, hp⟩ := (hroot_reach s).exists_isPath
    generalize hrs : root s = rs at p hp; have hrs_eq : rs = root s := hrs.symm
    cases hp_rev : p.reverse with
    | nil => exact absurd (hrs_eq ▸ hroot_mem s) hsR
    | @cons _ q _ hsq p' =>
      have hp_rev_path : (Walk.cons hsq p').IsPath := hp_rev ▸ hp.reverse
      have hw_leaf (w : V) (hsw : F.Adj s w) (hwq : w ≠ q) : w ∉ R ∧ (∀ z, F.Adj w z ↔ z = s) := by
        have hw_nmem : w ∉ p'.support := fun hwm ↦ by
          let p₂ : F.Path q w := ⟨Walk.cons hsq.symm (.cons hsw .nil),
            (Walk.cons_isPath_iff hsq.symm _).mpr ⟨.cons .nil (by simp [F.ne_of_adj hsw]),
              by simp [hwq.symm, (F.ne_of_adj hsq).symm]⟩⟩
          have hs2 : s ∈ p₂.val.support := by simp [p₂]
          rw [← congrArg Subtype.val ((hAcyc.subsingleton_path q w).elim
            ⟨p'.takeUntil w hwm, hp_rev_path.of_cons.takeUntil hwm⟩ p₂)] at hs2
          exact ((Walk.cons_isPath_iff hsq p').mp hp_rev_path).2
            (Walk.support_takeUntil_subset_support p' hwm hs2)
        let pw : F.Path rs w := ⟨_, ((Walk.cons_isPath_iff hsw.symm _).mpr
          ⟨hp_rev_path, by simp [F.ne_of_adj hsw.symm, hw_nmem]⟩).reverse⟩
        have hwr : w ∉ R := fun hwR ↦ by
          obtain rfl : rs = w := hUniq rs (hrs_eq ▸ hroot_mem s) w hwR pw.val.reachable
          simpa [pw] using congrArg (fun x : F.Path rs rs ↦ x.val.length)
            ((hAcyc.subsingleton_path rs rs).elim pw .nil)
        have hdw := isAcyclic_dist_eq_path_length hAcyc pw
        have hds := isAcyclic_dist_eq_path_length hAcyc ⟨p, hp⟩
        rw [← Walk.length_reverse, hp_rev] at hds
        simp only [pw, Walk.length_reverse, Walk.length_cons] at hdw hds
        have hw_lt : F.degree w < 2 := by_contra fun hge ↦ by
          have hmx := hs_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, by omega⟩)
          rw [hUniq _ (hroot_mem w) _ (hrs_eq ▸ hroot_mem s)
            ((hroot_reach w).trans pw.val.reachable.symm), hrs] at hmx; omega
        obtain ⟨u, hu⟩ := (hleaf_iff w).mp (by have := hdeg_pos hsw.symm; omega)
        exact ⟨hwr, fun z ↦ ((hu s).mp hsw.symm).symm ▸ hu z⟩
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (by rw [card_neighborFinset_eq_degree F s]; omega)
      obtain ⟨a, hsa, haq⟩ : ∃ a, F.Adj s a ∧ a ≠ q := by_cases
        (fun h : a = q ↦ ⟨b, (mem_neighborFinset ..).mp hb, fun hb' ↦ hab (h.trans hb'.symm)⟩)
        fun h ↦ ⟨a, (mem_neighborFinset ..).mp ha, h⟩; obtain ⟨haR, ha_leaf⟩ := hw_leaf a hsa haq
      refine ⟨s, hsR, q, a, haR, F.ne_of_adj hsa, haq, F.ne_of_adj hsq, ha_leaf, fun y ↦
        ⟨fun hsy ↦ by_cases (fun hyq : y = q ↦ .inl hyq) fun hyq ↦ .inr (by
          obtain ⟨hyR, hy_leaf⟩ := hw_leaf y hsy hyq
          exact by_contra fun hya ↦ hTwo ⟨s, a, haR, y, hyR, Ne.symm hya, ha_leaf, hy_leaf⟩),
        fun h ↦ h.elim (· ▸ hsq) (· ▸ hsa)⟩, fun x hx y hy hqx hqy hlx hly ↦
        by_contra fun hxy ↦ hTwo ⟨q, x, hx, y, hy, hxy, hlx, hly⟩⟩
  · right; rw [Finset.not_nonempty_iff_eq_empty] at hNL_ne
    have hdeg1 (x : V) (hxR : x ∉ R) : ∃ u, ∀ y, F.Adj x y ↔ y = u := by
      have hlt2 : F.degree x < 2 := by_contra fun hge ↦ Finset.notMem_empty x
        (hNL_ne ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxR, by omega⟩)
      obtain ⟨r, hrR, ⟨p⟩⟩ := hReach x; cases p with
      | nil => exact absurd hrR hxR
      | @cons _ _ _ hadj _ => exact (hleaf_iff x).mp (by have := hdeg_pos hadj; omega)
    refine ⟨fun x hxR ↦ ?_, fun x hxR y hyR r hxr hyr ↦ by_contra fun hxy ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hdeg1 x hxR; refine ⟨u, ?_, hu⟩; by_contra huR
      obtain ⟨v, hv⟩ := hdeg1 u huR; have hvu := ((hv x).mp ((hu u).mpr rfl).symm).symm
      have hcl {a b : V} (w : F.Walk a b) (h : a = x ∨ a = u) : b = x ∨ b = u := by
        induction w with | nil => exact h | @cons _ c _ hac _ ih =>
          exact ih (h.elim (fun ha ↦ .inr ((hu c).mp (ha ▸ hac)))
            fun ha ↦ .inl (((hv c).mp (ha ▸ hac)).trans hvu))
      obtain ⟨r, hrR, ⟨w⟩⟩ := hReach u
      exact (hcl w (.inr rfl)).elim (fun h ↦ hxR (h ▸ hrR)) (fun h ↦ huR (h ▸ hrR))
    · obtain ⟨ux, hux⟩ := hdeg1 x hxR; obtain ⟨uy, huy⟩ := hdeg1 y hyR
      exact hTwo ⟨r, x, hxR, y, hyR, hxy, ((hux r).mp hxr) ▸ hux, ((huy r).mp hyr) ▸ huy⟩

private def isLeafInF {V : Type u} (T : Trigraph V) (R : Finset V) (x : V) : Prop :=
  x ∉ R ∧ ∃ u : V, ∀ y : V, (nonRootGraph T R).Adj x y ↔ y = u

private abbrev ForestCollapsed {V : Type u} (T : Trigraph V) (R : Finset V) : Prop :=
  ∃ (W : Type u) (_ : Finite W) (T' : Trigraph W) (eR : R ↪ W),
    TrigraphReduces 2 T T' ∧ T'.IsRedDegBounded 2 ∧
    (∀ x y : R, (T'.Adj (eR x) (eR y) ↔ T.Adj x.val y.val) ∧ ¬ T'.Red (eR x) (eR y)) ∧
    (∀ w : W, w ∉ Set.range eR → ∃ r : R, (∀ y : W, T'.Union w y ↔ y = eR r) ∧
      (∀ w' : W, w' ∉ Set.range eR → T'.Union w' (eR r) → w' = w))

private lemma collapseForest_ind :
    ∀ n : ℕ, ∀ {V : Type u} [Finite V] (T : Trigraph V) (R : Finset V),
      Nat.card {x : V // x ∉ R} = n → T.IsRedDegBounded 2 → (nonRootGraph T R).IsAcyclic →
      (∀ x : V, ∃ r ∈ R, (nonRootGraph T R).Reachable x r) →
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, (nonRootGraph T R).Reachable r₁ r₂ → r₁ = r₂) →
      (∀ x ∈ R, ∀ y ∈ R, ¬ T.Red x y) →
      (∀ x y : V, T.Red x y → isLeafInF T R x ∨ isLeafInF T R y) → ForestCollapsed T R := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro V _ T R hcard hbd hAcyc hReach hUniq hNoRedR hLeafRed
    classical
    let _ : Fintype V := Fintype.ofFinite V; let F := nonRootGraph T R
    have step {u v : V} (huR : u ∉ R) (hvR : v ∉ R) (huv : u ≠ v)
        (hUnion : ∀ x y : {z : V // z ≠ v}, (T.contract huv).Union x y ↔ T.Union x.val y.val)
        (hbd₁ : (T.contract huv).IsRedDegBounded 2) (hv_leaf : ∃ w, ∀ y : V, F.Adj v y ↔ y = w)
        (hu_leaf : isLeafInF (T.contract huv)
          (Finset.univ.filter fun z : {z : V // z ≠ v} ↦ z.val ∈ R) ⟨u, huv⟩)
        (hw_ne : ∀ z : {w : V // w ≠ v}, z.val ≠ u → isLeafInF T R z.val →
          ∀ w, (∀ y, F.Adj z.val y ↔ y = w) → w ≠ v) : ForestCollapsed T R := by
      let R' : Finset {z : V // z ≠ v} := Finset.univ.filter fun z ↦ z.val ∈ R
      have hR'_mem (z : {z : V // z ≠ v}) : z ∈ R' ↔ z.val ∈ R := by simp [R']
      have hS'_lt : Nat.card {z : {z : V // z ≠ v} // z ∉ R'} < n := hcard ▸ by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_injective_of_notMem (b := ⟨v, hvR⟩)
          (fun z ↦ ⟨z.val.val, fun h ↦ z.property ((hR'_mem _).mpr h)⟩)
          (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
          fun ⟨z, hz⟩ ↦ z.val.property (Subtype.mk.inj hz)
      let F' := nonRootGraph (T.contract huv) R'
      have hF'_adj (x y) : F'.Adj x y ↔ F.Adj x.val y.val :=
        by simp only [F', F, nonRootGraph, hUnion, hR'_mem]
      let embF : F' ↪g F := ⟨⟨Subtype.val, Subtype.val_injective⟩, (hF'_adj _ _).symm⟩
      have hReach' : ∀ x : {z : V // z ≠ v}, ∃ r ∈ R', F'.Reachable x r := fun x ↦ by
        obtain ⟨r, hrR, hr_reach⟩ := hReach x.val; obtain ⟨p, hp⟩ := hr_reach.exists_isPath
        obtain ⟨w, hw⟩ := hv_leaf; have hrv : r ≠ v := fun h ↦ hvR (h ▸ hrR)
        exact ⟨⟨r, hrv⟩, (hR'_mem _).mpr hrR, reach_induce_of_not_mem_support
          (fun a b h ↦ (hF'_adj a b).mpr h) p x.property hrv
              (path_avoid_leaf hw p hp x.property hrv)⟩
      have hlift (z : {w : V // w ≠ v}) (hz : isLeafInF T R z.val)
          (hwne : ∀ w, (∀ y, F.Adj z.val y ↔ y = w) → w ≠ v) : isLeafInF (T.contract huv) R' z :=
        ⟨fun h ↦ hz.1 ((hR'_mem z).mp h), ⟨hz.2.choose, hwne _ hz.2.choose_spec⟩,
          fun y ↦ by rw [hF'_adj, hz.2.choose_spec y.val, Subtype.ext_iff]⟩
      obtain ⟨W, hWfin, T', eR', hRed', hbd', hPres', hLeaf'⟩ :=
        ih _ hS'_lt (T.contract huv) R' rfl hbd₁ (hAcyc.comap embF.toHom embF.injective) hReach'
          (fun r₁ hr₁ r₂ hr₂ hr ↦ Subtype.ext (hUniq r₁.val ((hR'_mem _).mp hr₁)
            r₂.val ((hR'_mem _).mp hr₂) (hr.map embF.toHom)))
          (fun x hx y hy hred ↦ by
            rw [Trigraph.contract_red_other huv (fun h ↦ huR (h ▸ (hR'_mem _).mp hx))
              (fun h ↦ huR (h ▸ (hR'_mem _).mp hy))] at hred
            exact hNoRedR x.val ((hR'_mem _).mp hx) y.val ((hR'_mem _).mp hy) hred)
          fun x y hred ↦ by
            by_cases hxu : x.val = u; · exact .inl ((Subtype.ext hxu : x = ⟨u, huv⟩) ▸ hu_leaf)
            by_cases hyu : y.val = u; · exact .inr ((Subtype.ext hyu : y = ⟨u, huv⟩) ▸ hu_leaf)
            rw [Trigraph.contract_red_other huv hxu hyu] at hred
            exact (hLeafRed x.val y.val hred).imp
              (fun hx ↦ hlift x hx (hw_ne x hxu hx)) (fun hy ↦ hlift y hy (hw_ne y hyu hy))
      let liftR : R ↪ R' :=
          ⟨fun r ↦ ⟨⟨r.val, fun h ↦ hvR (h ▸ r.property)⟩, (hR'_mem _).mpr r.property⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun p : R' ↦ p.val.val) h)⟩
      let eR : R ↪ W := liftR.trans eR'
      have hrange : Set.range eR = Set.range eR' := Set.ext fun w ↦
        ⟨fun ⟨r, hr⟩ ↦ ⟨liftR r, hr⟩, fun ⟨⟨⟨r, _⟩, hr⟩, hrw⟩ ↦ ⟨⟨r, (hR'_mem _).mp hr⟩, hrw⟩⟩
      refine ⟨W, hWfin, T', eR, .step hbd huv hRed', hbd', fun x y ↦
        ⟨(hPres' (liftR x) (liftR y)).1.trans (Trigraph.contract_adj_other huv
          (fun h ↦ huR (h ▸ x.property)) (fun h ↦ huR (h ▸ y.property))), (hPres' (liftR x)
              (liftR y)).2⟩,
        fun w hw ↦ by obtain ⟨r', hr1, hr2⟩ := hLeaf' w (hrange ▸ hw); exact ⟨⟨r'.val.val,
          (hR'_mem _).mp r'.property⟩, hr1, fun w' hw' hu ↦ hr2 w' (hrange ▸ hw') hu⟩⟩
    rcases exists_stem_or_two_leaves_forest hAcyc R hReach hUniq with
      ⟨u, a, haR, b, hbR, hab, ha_leaf, hb_leaf⟩ |
      ⟨s, hsR, q, a, haR, hsa, haq, hsq, ha_leaf, hs_adj, hq_uniq⟩ | ⟨hAllLeaf, hAtMostOne⟩
    · have ha_u (y : V) : T.Union a y ↔ y = u :=
        (nonRootGraph_adj_of_notMem haR).symm.trans (ha_leaf y)
      have hb_u (y : V) : T.Union b y ↔ y = u :=
        (nonRootGraph_adj_of_notMem hbR).symm.trans (hb_leaf y)
      have hub : u ≠ b := fun h ↦ F.loopless.irrefl b (h ▸ (hb_leaf u).mpr rfl)
      let T₁ := T.contract hab
      have hUnion₁ := contract_union_of_sub T hab (fun y _ h ↦ (ha_u y).mpr ((hb_u y).mp h))
      have hbd₁ : T₁.IsRedDegBounded 2 := by
        rw [Trigraph.isRedDegBounded_iff_ncard_le]; intro z; by_cases hza : z.val = a
        · exact (Set.ncard_le_ncard (t := {⟨u, hub⟩}) (fun y hy ↦ Set.mem_singleton_iff.mpr
            (Subtype.ext ((ha_u y.val).mp (hza ▸ (hUnion₁ z y).mp (T₁.union_iff.mpr (.inr hy))))))
            (Set.toFinite _)).trans ((Set.ncard_singleton _).le.trans (by omega))
        · let f : {v : V // v ≠ b} → V :=
            fun y ↦ if y.val = a then (if T.Red z.val a then a else b) else y.val
          have hf_inj : Function.Injective f := fun ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq ↦ Subtype.ext (by
            by_cases h1 : y₁ = a <;> by_cases h2 : y₂ = a <;>
              simp only [f, h1, h2, ↓reduceIte] at heq
            · exact h1.trans h2.symm
            · split_ifs at heq <;> [exact absurd heq.symm h2; exact absurd heq.symm hy₂]
            · split_ifs at heq <;> [exact absurd heq h1; exact absurd heq hy₁]
            · exact heq)
          rw [← Set.ncard_image_of_injective _ hf_inj]
          refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (hbd z.val).2
          rintro _ ⟨y, hy, rfl⟩; rw [Trigraph.mem_redNeighborSet] at hy ⊢; dsimp [f]
          by_cases hya : y.val = a
          · obtain rfl : y = ⟨a, hab⟩ := Subtype.ext hya
            rw [Trigraph.contract_red_right hab hza rfl] at hy
            have hzu : z.val = u := hy.1.elim (ha_u z.val).mp (hb_u z.val).mp
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; split_ifs with hr; · exact hr
            exact T.red_comm.mp ((T.union_iff.mp ((hb_u z.val).mpr hzu)).resolve_left fun h ↦
              hy.2 ⟨(T.union_iff.mp ((ha_u z.val).mpr hzu)).resolve_right
                (fun hr' ↦ hr (T.red_comm.mp hr')), h⟩)
          · simp only [hya, ↓reduceIte]; rwa [Trigraph.contract_red_other hab hza hya] at hy
      exact step haR hbR hab hUnion₁ hbd₁ ⟨u, hb_leaf⟩ ⟨by simp [haR], ⟨u, hub⟩, fun w ↦ by
        simp only [nonRootGraph, hUnion₁, ha_u w.val, Finset.mem_filter, Finset.mem_univ, true_and,
          haR, false_and, not_false_eq_true, and_true, Subtype.ext_iff]⟩
        fun z _ _ w hw heq ↦ hab (((hw a).mp (((hb_leaf z.val).mp ((hw b).mpr heq.symm).symm) ▸
          ((ha_leaf u).mpr rfl).symm)).trans heq)
    · have ha_u (y : V) : T.Union a y ↔ y = s :=
        (nonRootGraph_adj_of_notMem haR).symm.trans (ha_leaf y)
      have hs_u (y : V) : T.Union s y ↔ y = q ∨ y = a :=
        (nonRootGraph_adj_of_notMem hsR).symm.trans (hs_adj y); let T₁ := T.contract hsa
      have hUnion₁ := contract_union_of_sub T hsa (fun y hys h ↦ absurd ((ha_u y).mp h) hys)
      have hq_not_leaf : ¬ isLeafInF T R q := fun ⟨hqR, w, hw⟩ ↦ by
        rw [((hw s).mp ((hs_adj q).mpr (.inl rfl)).symm).symm] at hw
        have hcl {x z : V} (w' : F.Walk x z) (h : x = q ∨ x = s ∨ x = a) :
            z = q ∨ z = s ∨ z = a := by
          induction w' with | nil => exact h | @cons _ y _ hxy _ ih =>
            exact ih (h.elim (fun hx ↦ .inr (.inl ((hw y).mp (hx ▸ hxy))))
              (·.elim (fun hx ↦ ((hs_adj y).mp (hx ▸ hxy)).elim .inl (.inr ∘ .inr))
                fun hx ↦ .inr (.inl ((ha_leaf y).mp (hx ▸ hxy)))))
        obtain ⟨r, hrR, ⟨w'⟩⟩ := hReach q; rcases hcl w' (.inl rfl) with rfl | rfl | rfl <;>
          first | exact hqR hrR | exact hsR hrR | exact haR hrR
      have hq_red_le : (T.redNeighborSet q).ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite _)).mpr
        fun x hx y hy ↦ by
          have aux {w : V} (hw : w ∈ T.redNeighborSet q) :
              w ∉ R ∧ F.Adj q w ∧ ∀ z, F.Adj w z ↔ z = q := by
            rcases hLeafRed q w hw with hql | ⟨hwR, u', hu'⟩; · exact absurd hql hq_not_leaf
            have hfwq : F.Adj w q :=
              (nonRootGraph_adj_of_notMem hwR).mpr (T.union_iff.mpr (.inr (T.red_comm.mp hw)))
            exact ⟨hwR, hfwq.symm, ((hu' q).mp hfwq) ▸ hu'⟩
          have ⟨hxR, hxq, hxl⟩ := aux hx; have ⟨hyR, hyq, hyl⟩ := aux hy
          exact hq_uniq x hxR y hyR hxq hyq hxl hyl
      have hbd₁ : T₁.IsRedDegBounded 2 := isRedDegBounded_contract_pendant T hbd hsa ha_u
        ((Set.ncard_le_ncard (s := {y : V | y ≠ a ∧ T.Union s y}) (t := {q})
          (fun y hy ↦ Set.mem_singleton_iff.mpr ((hs_u y).mp hy.2 |>.resolve_right hy.1))
          (Set.toFinite _)).trans ((Set.ncard_singleton q).le.trans (by omega)))
        fun z hsz ↦ ((hs_u z).mp (Or.inl hsz)).elim (fun h ↦ h ▸ hq_red_le) fun h ↦
          (Set.ncard_le_ncard (t := {s}) (fun w hw ↦ Set.mem_singleton_iff.mpr
            ((ha_u w).mp (h ▸ Or.inr hw))) (Set.toFinite _)).trans (Set.ncard_singleton s).le
      exact step hsR haR hsa hUnion₁ hbd₁ ⟨s, ha_leaf⟩ ⟨by simp [hsR], ⟨q, haq.symm⟩, fun w ↦ by
        simp only [nonRootGraph, hUnion₁, hs_u w.val, Finset.mem_filter, Finset.mem_univ, true_and,
          hsR, false_and, not_false_eq_true, and_true, Subtype.ext_iff]
        exact ⟨fun h ↦ h.resolve_right w.property, Or.inl⟩⟩
        fun z hzs _ w hw heq ↦ hzs ((ha_leaf z.val).mp ((hw a).mpr heq.symm).symm)
    · refine ⟨V, inferInstance, T, ⟨Subtype.val, Subtype.val_injective⟩, .iso (.refl T), hbd,
        fun x y ↦ ⟨Iff.rfl, hNoRedR x.val x.property y.val y.property⟩, fun w hw ↦ ?_⟩
      have hwR : w ∉ R := fun h ↦ hw ⟨⟨w, h⟩, rfl⟩; obtain ⟨r, hrR, hr_adj⟩ := hAllLeaf w hwR
      exact ⟨⟨r, hrR⟩, fun y ↦ (nonRootGraph_adj_of_notMem hwR).symm.trans (hr_adj y),
        fun w' hw' hu ↦ have hw'R : w' ∉ R := fun h ↦ hw' ⟨⟨w', h⟩, rfl⟩;
          hAtMostOne w' hw'R w hwR r ((nonRootGraph_adj_of_notMem hw'R).mpr hu)
            ((hr_adj r).mpr rfl)⟩

end ForestCollapse

/-! ### 2. Twin-Width of Finite Trees -/

section TreeTwinWidth

/-- Every finite tree has twin-width at most `2`. -/
theorem IsTree.hasTrigraphTwwLe_two {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    T.HasTrigraphTwwLe 2 := by
  classical
  let r : V := hT.connected.nonempty.some; let R : Finset V := {r}
  obtain ⟨W, _, T', eR, hRed, hbd', _, hLeaf⟩ := collapseForest_ind _ T.toTrigraph R rfl
    (Trigraph.isRedDegBounded_toTrigraph T 2)
    (hT.isAcyclic.anti fun _ _ h ↦ by simpa [nonRootGraph, Trigraph.union_iff] using h.1)
    (fun x ↦ ⟨r, Finset.mem_singleton_self r, let ⟨p⟩ := hT.connected x r
      ⟨p.transfer _ fun e he ↦ by induction e using Sym2.ind with | _ a b =>
        have hadj := T.mem_edgeSet.mp (p.edges_subset_edgeSet he)
        exact ⟨Or.inl hadj, fun ⟨ha, hb⟩ ↦ T.ne_of_adj hadj
          ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)⟩⟩⟩)
    (fun r₁ h1 r₂ h2 _ ↦ (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm)
    (fun _ _ _ _ h ↦ h) (fun _ _ h ↦ False.elim h)
  let r₀ : R := ⟨r, Finset.mem_singleton_self r⟩; let f : W → Bool := fun w ↦ decide (w = eR r₀)
  have hf_inj : Function.Injective f := fun w₁ w₂ heq ↦ by
    have hnot {w : W} (hw : w ≠ eR r₀) : w ∉ Set.range eR :=
      fun ⟨s, hs⟩ ↦ hw (hs ▸ congrArg eR (Subtype.ext (Finset.mem_singleton.mp s.property)))
    by_cases h1 : w₁ = eR r₀ <;> by_cases h2 : w₂ = eR r₀ <;>
      first | exact h1.trans h2.symm | (simp [f, h1, h2] at heq; done) |
        (obtain ⟨s₁, _, hu1⟩ := hLeaf w₁ (hnot h1); obtain ⟨s₂, hs2, _⟩ := hLeaf w₂ (hnot h2)
         exact (hu1 w₂ (hnot h2) ((hs2 (eR s₁)).mpr (congrArg eR (Subtype.ext
           ((Finset.mem_singleton.mp s₁.property).trans
               (Finset.mem_singleton.mp s₂.property).symm))))).symm)
  have hneW : Nonempty W := ⟨eR r₀⟩; exact trigraphReduces_hasContractionSeq hRed
    (Trigraph.hasContractionSeq_of_isRedDegBounded_of_card_le_add_two hbd'
      ((Nat.card_le_card_of_injective f hf_inj).trans (by simp)))

/-- Every finite tree satisfies `T.trigraphTww ≤ 2`. -/
theorem IsTree.trigraphTww_le_two {V : Type*} [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    @SimpleGraph.trigraphTww V _ hT.connected.nonempty T ≤ 2 :=
  @SimpleGraph.trigraphTww_le_iff V _ hT.connected.nonempty T 2 |>.mpr hT.hasTrigraphTwwLe_two

end TreeTwinWidth

/-! ### 3. Twin-Width of Finite Unicyclic Graphs -/

section UnicyclicTwinWidth

private lemma cycleGraph_adj_zero {n : ℕ} (i : Fin (n + 2)) :
    (cycleGraph (n + 3)).Adj 0 i.succ ↔ i.val = 0 ∨ i.val = n + 1 := by
  rw [cycleGraph_adj', show (i.succ - 0).val = i.val + 1 by simp,
    Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by simp)), or_comm]
  have := i.isLt; simp only [Fin.val_zero, Fin.val_succ]; constructor <;> intro <;> omega

private lemma cycleGraph_succ_adj {n : ℕ} (i j : Fin (n + 2)) :
    (cycleGraph (n + 3)).Adj i.succ j.succ ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  have aux {a b : Fin (n + 2)} (h : a < b) :
      (cycleGraph (n + 3)).Adj a.succ b.succ ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
    have := a.isLt; have := b.isLt; have := Fin.lt_def.mp h
    rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr (Fin.succ_lt_succ_iff.mpr h),
      Fin.sub_val_of_le (Fin.succ_le_succ_iff.mpr h.le)]
    simp only [Fin.val_succ, Nat.reduceSubDiff]; constructor <;> intro <;> omega
  rcases lt_trichotomy i j with h | rfl | h <;>
    [exact aux h; simp; rw [SimpleGraph.adj_comm, aux h, or_comm]]

private def cycleWithAllLeaves (k : ℕ) : Trigraph (Fin k ⊕ Fin k) where
  Adj | .inl i, .inl j => (cycleGraph k).Adj i j | _, _ => False
  Red | .inl i, .inr j => i = j | .inr i, .inl j => i = j | _, _ => False
  symm_adj := ⟨by rintro (_ | _) (_ | _) h <;> first | exact SimpleGraph.Adj.symm h | exact h⟩
  loopless_adj := ⟨by rintro (i | _) h <;> [exact (cycleGraph k).loopless.irrefl i h; exact h]⟩
  symm_red := ⟨by rintro (_ | _) (_ | _) h <;> first | exact h.symm | exact h⟩
  loopless_red := ⟨by rintro (_ | _) h <;> exact h⟩
  disjoint x y := by rcases x with _ | _ <;> rcases y with _ | _ <;> simp

private lemma cycleWithAllLeaves_isRedDegBounded (k : ℕ) :
    (cycleWithAllLeaves k).IsRedDegBounded 2 := by
  rw [Trigraph.isRedDegBounded_iff_ncard_le]
  rintro (i | j) <;> exact ((Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ by
    rcases a with _ | _ <;> rcases b with _ | _ <;> simp_all [cycleWithAllLeaves]).trans (by omega)

private abbrev SweptPathVert (n : ℕ) := Unit ⊕ Fin (n + 2) ⊕ Fin (n + 2)

private def sweptPath (n : ℕ) : Trigraph (SweptPathVert n) where
  Adj | .inr (.inl i), .inr (.inl j) => i.val + 1 = j.val ∨ j.val + 1 = i.val | _, _ => False
  Red | .inl (), .inr (.inl i) => i.val = 0 ∨ i.val = n + 1
      | .inr (.inl i), .inl () => i.val = 0 ∨ i.val = n + 1
      | .inr (.inl i), .inr (.inr j) => i = j | .inr (.inr i), .inr (.inl j) => i = j
      | _, _ => False
  symm_adj := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h.symm | exact h⟩
  loopless_adj := ⟨by rintro (_ | i | _) h <;> first | exact h | omega⟩
  symm_red := ⟨by rintro (_ | _ | _) (_ | _ | _) h <;> first | exact h.symm | exact h⟩
  loopless_red := ⟨by rintro (_ | _ | _) h <;> exact h⟩
  disjoint x y := by rintro ⟨ha, hr⟩; rcases x with _ | i | _ <;> rcases y with _ | j | _ <;>
    first | exact ha | exact hr

private lemma sweptPath_isRedDegBounded (n : ℕ) : (sweptPath n).IsRedDegBounded 2 := by
  rw [Trigraph.isRedDegBounded_iff_ncard_le]; rintro (_ | i | j)
  · refine ncard_le_two_of_injOn_bool (fun | .inr (.inl i) => decide (i.val = 0) | _ => false) ?_
    rintro (_ | i₁ | _) h1 (_ | i₂ | _) h2 heq <;>
      first | exact False.elim h1 | exact False.elim h2 |
        exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext (by
          have : i₁.val = 0 ↔ i₂.val = 0 := by simpa [decide_eq_decide] using heq
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega)))
  · refine ncard_le_two_of_injOn_bool (fun | .inl () => true | _ => false) ?_
    intro a ha b hb heq; rw [Trigraph.mem_redNeighborSet] at ha hb
    rcases a with _ | _ | j₁ <;> rcases b with _ | _ | j₂ <;> dsimp only at heq <;>
      first | rfl | contradiction | exact congrArg Sum.inr (congrArg Sum.inr (ha.symm.trans hb))
  · exact ((Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ by
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;>
        first | exact congrArg Sum.inr (congrArg Sum.inl (ha.symm.trans hb)) |
          exact False.elim ha | exact False.elim hb).trans (by omega)

private def sweptPath0Equiv : SweptPathVert 0 ≃ Fin 5 where
  toFun | .inl () => 0 | .inr (.inl 0) => 1 | .inr (.inl 1) => 2
        | .inr (.inr 0) => 3 | .inr (.inr 1) => 4
  invFun | 0 => .inl () | 1 => .inr (.inl 0) | 2 => .inr (.inl 1)
         | 3 => .inr (.inr 0) | 4 => .inr (.inr 1)
  left_inv := by rintro (⟨⟩ | i | j) <;> [rfl; fin_cases i <;> rfl; fin_cases j <;> rfl]
  right_inv := by intro x; fin_cases x <;> rfl

private lemma sweptPath_hasContractionSeq (n : ℕ) : (sweptPath n).HasContractionSeq 2 := by
  induction n with
  | zero =>
    let _ : DecidableRel ((sweptPath 0).comap sweptPath0Equiv.symm).Adj := fun a b ↦
      decidable_of_iff (decide (a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 1) = true) (by
        fin_cases a <;> fin_cases b <;>
          simp only [comap_adj_iff] <;> dsimp [sweptPath, sweptPath0Equiv] <;> decide)
    let _ : DecidableRel ((sweptPath 0).comap sweptPath0Equiv.symm).Red := fun a b ↦
      decidable_of_iff
        (decide (a = 0 ∧ (b = 1 ∨ b = 2) ∨ (a = 1 ∨ a = 2) ∧ b = 0 ∨
          a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 4 ∨ a = 4 ∧ b = 2) = true) (by
        fin_cases a <;> fin_cases b <;>
          simp only [comap_red_iff] <;> dsimp [sweptPath, sweptPath0Equiv] <;> decide)
    exact (comapEquivIso (sweptPath 0) sweptPath0Equiv).hasContractionSeq_iff.mpr
      (Trigraph.hasContractionSeq_of_checkFinSeq (by decide : Trigraph.checkFinSeq
        ((sweptPath 0).comap sweptPath0Equiv.symm) 2 [(0, 1), (0, 1), (0, 1), (0, 1)] = true))
  | succ n ih =>
    let u₁ : SweptPathVert (n + 1) := .inr (.inl 0); let v₁ : SweptPathVert (n + 1) := .inr (.inr 0)
    have huv₁ : u₁ ≠ v₁ := by simp [u₁, v₁]
    let T₁ := (sweptPath (n + 1)).contract huv₁
    have hv_nb (y : SweptPathVert (n + 1)) : (sweptPath (n + 1)).Union v₁ y ↔ y = u₁ := by
      rcases y with _ | i | _ <;> simp [Trigraph.union_iff, sweptPath, u₁, v₁, eq_comm]
    let oneFin : Fin (n + 3) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
    have hbd₁ : T₁.IsRedDegBounded 2 := isRedDegBounded_contract_pendant (sweptPath (n + 1))
      (sweptPath_isRedDegBounded (n + 1)) huv₁ hv_nb
      ((Set.ncard_le_ncard (t := {.inl (), .inr (.inl oneFin)}) (fun y hy ↦ by
        rcases y with _ | i | _
        · exact .inl rfl
        · rcases hy.2 with h | h
          · have hi1 : i.val = 1 := by simp only [sweptPath, u₁, Fin.val_zero, zero_add] at h; omega
            exact .inr (Set.mem_singleton_iff.mpr (congrArg (Sum.inr ∘ Sum.inl) (Fin.ext hi1)))
          · exact False.elim h
        · exact hy.2.elim False.elim fun h ↦ absurd (congrArg (Sum.inr ∘ Sum.inr) h.symm) hy.1)
        (Set.toFinite _)).trans ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])))
      fun z hsz ↦ by
        rcases z with _ | i | _ <;> first | exact False.elim hsz |
          (have hi1 : i.val = 1 := by simp [sweptPath, u₁] at hsz; omega
           exact (Set.ncard_le_ncard (t := {.inr (.inr i)}) (fun w hw ↦ by
             rcases w with _ | _ | j <;> first | exact False.elim hw |
               (simp only [sweptPath] at hw; rcases hw with hw | hw <;> omega) |
               exact Set.mem_singleton_iff.mpr (congrArg Sum.inr (congrArg Sum.inr hw.symm)))
             (Set.toFinite _)).trans (Set.ncard_singleton _).le)
    let u₀' : {z : SweptPathVert (n + 1) // z ≠ v₁} := ⟨.inl (), by simp [v₁]⟩
    let u₁' : {z : SweptPathVert (n + 1) // z ≠ v₁} := ⟨u₁, huv₁⟩
    have huv₂ : u₀' ≠ u₁' := by simp [u₀', u₁', u₁]
    let e : SweptPathVert n ≃ {z : {z : SweptPathVert (n + 1) // z ≠ v₁} // z ≠ u₁'} :=
      { toFun
          | .inl () => ⟨u₀', huv₂⟩
          | .inr (.inl i) => ⟨⟨.inr (.inl i.succ), by simp [v₁]⟩,
              fun h ↦ Fin.succ_ne_zero i (by simpa [u₁', u₁] using congrArg Subtype.val h)⟩
          | .inr (.inr j) => ⟨⟨.inr (.inr j.succ), fun h ↦ Fin.succ_ne_zero j (by simp [v₁] at h)⟩,
              by simp [u₁', u₁]⟩
        invFun
          | ⟨⟨.inl (), _⟩, _⟩ => .inl ()
          | ⟨⟨.inr (.inl i), _⟩, h⟩ =>
              .inr (.inl (i.pred fun hi ↦ h (Subtype.ext (congrArg (Sum.inr ∘ Sum.inl) hi))))
          | ⟨⟨.inr (.inr j), hv⟩, _⟩ =>
              .inr (.inr (j.pred fun hj ↦ hv (congrArg (Sum.inr ∘ Sum.inr) hj)))
        left_inv := by rintro (⟨⟩ | i | j) <;> simp [u₀', Fin.pred_succ]
        right_inv := by rintro ⟨⟨⟨⟩ | i | j, _⟩, _⟩ <;> simp [u₀', Fin.succ_pred] }
    have ha₀ (z : {z : SweptPathVert (n + 1) // z ≠ v₁}) (hz : z ≠ u₁') : ¬ T₁.Adj u₀' z := by
      dsimp only [T₁]; rw [Trigraph.contract_adj_other huv₁ (by simp [u₀', u₁])
        (fun h ↦ hz (Subtype.ext h))]; rcases z with ⟨⟨⟩ | _ | _, _⟩ <;> simp [sweptPath, u₀']
    have hUnion₁ := contract_union_of_sub (sweptPath (n + 1)) huv₁ fun y hy h ↦
      absurd ((hv_nb y).mp h) hy
    have hiso : T₁.contract huv₂ ≃ₜ sweptPath n := by
      refine contractIsoOf huv₂ e (.inl ()) rfl (fun w hw ↦ ⟨?_, ?_⟩) (fun x y hx hy ↦ ?_)
      · rw [Trigraph.contract_adj_left huv₂ rfl (fun h ↦ hw (e.injective (Subtype.ext h)))]
        have hna0 := ha₀ _ (e w).property; dsimp [e] at hna0
        rcases w with ⟨⟩ | _ | _ <;> first | exact absurd rfl hw | simp [sweptPath, e, hna0]
      · rw [Trigraph.contract_red_left huv₂ rfl (fun h ↦ hw (e.injective (Subtype.ext h)))]
        have hna : ¬ (T₁.Adj u₀' (e w).val ∧ T₁.Adj u₁' (e w).val) :=
            fun ⟨h1, _⟩ ↦ ha₀ _ (e w).property h1
        simp only [hna, not_false_eq_true, and_true]; dsimp only [T₁]; simp only [hUnion₁]
        rcases w with ⟨⟩ | i | j; · exact absurd rfl hw
        · dsimp [e]; simp [Trigraph.union_iff, sweptPath, u₀', u₁', u₁, or_comm]
        · dsimp [e]; simp [Trigraph.union_iff, sweptPath, u₀', u₁', u₁, (Fin.succ_ne_zero j).symm]
      · have hx1 : (e x).val.val ≠ u₁ := fun h ↦ (e x).property (Subtype.ext h)
        have hy1 : (e y).val.val ≠ u₁ := fun h ↦ (e y).property (Subtype.ext h)
        dsimp only [T₁]; rw [Trigraph.contract_adj_other huv₁ hx1 hy1,
          Trigraph.contract_red_other huv₁ hx1 hy1]
        rcases x with ⟨⟩ | ix | jx <;> rcases y with ⟨⟩ | iy | jy <;> first
          | exact absurd rfl hx | exact absurd rfl hy | exact ⟨Iff.rfl, Iff.rfl⟩
          | exact ⟨by simp only [e, Equiv.coe_fn_mk, sweptPath, Fin.val_succ]
                      constructor <;> intro <;> omega, Iff.rfl⟩
          | exact ⟨Iff.rfl, by simp only [e, Equiv.coe_fn_mk, sweptPath, Fin.succ_inj]⟩
    exact .step (sweptPath_isRedDegBounded (n + 1)) huv₁
      (.step hbd₁ huv₂ (hiso.hasContractionSeq_iff.mpr ih))

private lemma cycleWithAllLeaves_hasContractionSeq (k : ℕ) (hk : 3 ≤ k) :
    (cycleWithAllLeaves k).HasContractionSeq 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  let u : Fin (n + 3) ⊕ Fin (n + 3) := .inl 0; let v : Fin (n + 3) ⊕ Fin (n + 3) := .inr 0
  have huv : u ≠ v := Sum.inl_ne_inr
  let e : SweptPathVert n ≃ {z // z ≠ v} :=
    { toFun | .inl () => ⟨u, huv⟩ | .inr (.inl i) => ⟨.inl i.succ, Sum.inl_ne_inr⟩
            | .inr (.inr j) => ⟨.inr j.succ, fun h ↦ Fin.succ_ne_zero j (Sum.inr.inj h)⟩
      invFun | ⟨.inl i, _⟩ => if hi : i = 0 then .inl () else .inr (.inl (i.pred hi))
             | ⟨.inr j, hv⟩ => .inr (.inr (j.pred fun hj ↦ hv (congrArg Sum.inr hj)))
      left_inv := by rintro (⟨⟩ | i | j) <;> simp [u, Fin.pred_succ]
      right_inv := by
        rintro ⟨i | j, _⟩ <;> [by_cases hi : i = 0 <;> simp [hi, u]; simp [Fin.succ_pred]] }
  have hiso : (cycleWithAllLeaves (n + 3)).contract huv ≃ₜ sweptPath n := by
    refine contractIsoOf huv e (.inl ()) rfl (fun w hw ↦ ⟨?_, ?_⟩) (fun x y hx hy ↦ ?_)
    · rw [Trigraph.contract_adj_left huv rfl (fun h ↦ hw (e.injective (Subtype.ext h)))]
      rcases w with ⟨⟩ | i | j <;> simp [cycleWithAllLeaves, sweptPath, u, v, e]
    · rw [Trigraph.contract_red_left huv rfl (fun h ↦ hw (e.injective (Subtype.ext h)))]
      have hna : ¬ ((cycleWithAllLeaves (n + 3)).Adj u (e w).val ∧
        (cycleWithAllLeaves (n + 3)).Adj v (e w).val) := fun ⟨_, h2⟩ ↦ by
        rcases (e w).val with _ | _ <;> exact h2
      simp only [hna, not_false_eq_true, and_true]; rcases w with ⟨⟩ | i | j; · exact absurd rfl hw
      · have hadj := cycleGraph_adj_zero i; dsimp [e]; simp only [Trigraph.union_iff,
          cycleWithAllLeaves, sweptPath, u, v, false_or, or_false]
        exact ⟨fun h ↦ h.elim hadj.mp fun h' ↦ absurd h'.symm (Fin.succ_ne_zero i), .inl ∘ hadj.mpr⟩
      · dsimp [e]; simp [Trigraph.union_iff, cycleWithAllLeaves, sweptPath, u, v,
          (Fin.succ_ne_zero j).symm]
    · rcases x with ⟨⟩ | ix | jx <;> rcases y with ⟨⟩ | iy | jy <;> first
        | exact absurd rfl hx | exact absurd rfl hy | exact ⟨Iff.rfl, Iff.rfl⟩
        | (dsimp [e]; simp [cycleWithAllLeaves, sweptPath, cycleGraph_succ_adj])
  exact .step (cycleWithAllLeaves_isRedDegBounded (n + 3)) huv
    (hiso.hasContractionSeq_iff.mpr (sweptPath_hasContractionSeq n))

private lemma walk_mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {v₀ : V}
    (c : G.Walk v₀ v₀) (hc : 3 ≤ c.length) :
    (∀ i j : Fin c.length, (cycleGraph c.length).Adj i j →
      s(c.getVert i.val, c.getVert j.val) ∈ c.edges) ∧
    (∀ e ∈ c.edges, ∃ i j : Fin c.length, (cycleGraph c.length).Adj i j ∧
      e = s(c.getVert i.val, c.getVert j.val)) := by
  let k := c.length
  have hget (m : ℕ) (hm : m < k) : c.getVert ((m + 1) % k) = c.getVert (m + 1) := by
    by_cases h1 : m + 1 < k; · rw [Nat.mod_eq_of_lt h1]
    · rw [show m + 1 = k by omega, Nat.mod_self, Walk.getVert_zero, Walk.getVert_length]
  have hmem_succ (i : Fin k) : s(c.getVert i.val, c.getVert ((i.val + 1) % k)) ∈ c.edges :=
    (c.mk_mem_edges_iff_exists).mpr ⟨i.val, i.isLt, by rw [hget i.val i.isLt]⟩
  have hsub_one {a b : Fin k} (h : (b - a).val = 1) : (b : ℕ) = (a.val + 1) % k := by
    rcases lt_or_ge b a with hlt | hle
    · rw [Fin.coe_sub_iff_lt.mpr hlt] at h
      rw [show b.val = 0 by omega, show a.val = k - 1 by omega, Nat.sub_add_cancel (by omega),
        Nat.mod_self]
    · rw [Fin.sub_val_of_le hle] at h; rw [show b.val =
        a.val + 1 by omega, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun i j hij ↦ (cycleGraph_adj'.mp hij).elim
    (fun h1 ↦ by rw [hsub_one h1, Sym2.eq_swap]; exact hmem_succ j)
    (fun h1 ↦ by rw [hsub_one h1]; exact hmem_succ i), fun e he ↦ ?_⟩
  induction e using Sym2.ind with | _ x y =>
    obtain ⟨m, hm, hsym⟩ := (c.mk_mem_edges_iff_exists).mp he
    refine ⟨⟨m, hm⟩, ⟨(m + 1) % k, Nat.mod_lt _ (by omega)⟩, ?_, by rw [← hsym, hget m hm]⟩
    rw [cycleGraph_adj']; right; by_cases h1 : m + 1 < k
    · have hmod : (m + 1) % k = m + 1 := Nat.mod_eq_of_lt h1
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]; dsimp; omega
    · have hmod : (m + 1) % k = 0 := by rw [show m + 1 = k by omega, Nat.mod_self]
      rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))]; dsimp; omega

/-- Every finite unicyclic simple graph has twin-width at most `2`. -/
theorem IsUnicyclic.hasTrigraphTwwLe_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : G.HasTrigraphTwwLe 2 := by
  classical
  obtain ⟨v₀, c_raw, hc_raw⟩ := not_isAcyclic_iff_exists_isCycle.mp hG.not_isAcyclic
  cases c_raw with | nil => exact absurd rfl hc_raw.ne_nil | @cons _ v₁ _ hv₀₁ c' =>
    let c : G.Walk v₀ v₀ := Walk.cons hv₀₁ c'; have hc : c.IsCycle := hc_raw
    let k := c.length; have hk : 3 ≤ k := hc.three_le_length
    let v : Fin k → V := fun i ↦ c.getVert i.val
    have hv_inj : Function.Injective v := fun i j h ↦
      Fin.ext (hc.getVert_injOn' (by simp; omega) (by simp; omega) h)
    obtain ⟨hc_edges_fwd, hc_edges_bwd⟩ := walk_mem_edges_iff_exists_getVert c hc.three_le_length
    let e₀ : Sym2 V := s(v ⟨0, by omega⟩, v ⟨1, by omega⟩); let T₀ := G.deleteEdges {e₀}
    have he₀_adj : (cycleGraph k).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      rw [cycleGraph_adj']; right; rw [Fin.sub_val_of_le (Fin.le_def.mpr (by simp))]; rfl
    have hT₀ : T₀.IsTree := hG.deleteEdge_isTree_of_mem ((SimpleCycle.mem_edges_ofWalk_iff c hc
      e₀).mpr (by simp [c, e₀, v]))
    have hp₀_edges : ∀ e ∈ c'.edges, e ∈ c.edges ∧ e ≠ e₀ := fun e he ↦
      ⟨List.mem_cons_of_mem _ he, fun h ↦ (List.nodup_cons.mp
        (by simpa [c, e₀, v] using hc.edges_nodup : (e₀ :: c'.edges).Nodup)).1 (h ▸ he)⟩
    let w₀ : T₀.Walk v₁ v₀ := c'.transfer T₀ fun e he ↦ by
      rw [edgeSet_deleteEdges]; exact ⟨c.edges_subset_edgeSet (hp₀_edges e he).1,
        fun h ↦ (hp₀_edges e he).2 (Set.mem_singleton_iff.mp h)⟩
    have hv_in_w₀ (i : Fin k) : v i ∈ w₀.support := by
      rw [Walk.support_transfer]; rcases Nat.eq_zero_or_pos i.val with hi0 | hpos
      · dsimp [v]; rw [hi0, Walk.getVert_zero]; exact Walk.end_mem_support c'
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; dsimp [v]; rw [hj]
        exact Walk.getVert_mem_support c' (by have : i.val < c'.length + 1 := i.isLt; omega)
    have hex_path_in_cycle (i j : Fin k) :
        ∃ p : T₀.Path (v i) (v j), ∀ e ∈ p.val.edges, e ∈ c.edges := by
      let q := (w₀.takeUntil (v i) (hv_in_w₀ i)).reverse.append (w₀.takeUntil (v j) (hv_in_w₀ j))
      refine ⟨q.toPath, fun e he ↦ (hp₀_edges e ?_).1⟩
      have hq := q.edges_toPath_subset_edges he
      rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at hq
      simpa [w₀, Walk.edges_transfer] using hq.elim
        (fun h ↦ Walk.edges_takeUntil_subset_edges w₀ (hv_in_w₀ i) h)
        (fun h ↦ Walk.edges_takeUntil_subset_edges w₀ (hv_in_w₀ j) h)
    have hno_chord (i j : Fin k) (hadj : G.Adj (v i) (v j)) : (cycleGraph k).Adj i j := by
      by_contra hnot
      have hne_e₀ : s(v i, v j) ≠ e₀ := fun heq ↦ (Sym2.eq_iff.mp heq).elim
        (fun ⟨h1, h2⟩ ↦ hnot ((hv_inj h1).symm ▸ (hv_inj h2).symm ▸ he₀_adj))
        fun ⟨h1, h2⟩ ↦ hnot ((hv_inj h1).symm ▸ (hv_inj h2).symm ▸ he₀_adj.symm)
      let q₁ : T₀.Path (v i) (v j) :=
        ⟨Walk.cons (deleteEdges_adj.mpr ⟨hadj, fun h ↦ hne_e₀ (Set.mem_singleton_iff.mp h)⟩) .nil,
          Walk.IsPath.cons .nil (by simp [G.ne_of_adj hadj])⟩
      obtain ⟨p, hp_edges⟩ := hex_path_in_cycle i j
      obtain ⟨a, b, hab, hsym⟩ := hc_edges_bwd s(v i, v j) (hp_edges _
        ((hT₀.isAcyclic.subsingleton_path (v i) (v j)).elim q₁ p ▸ List.mem_cons_self))
      exact (Sym2.eq_iff.mp hsym).elim (fun ⟨h1, h2⟩ ↦ hnot ((hv_inj h1) ▸ (hv_inj h2) ▸ hab))
        fun ⟨h1, h2⟩ ↦ hnot ((hv_inj h1) ▸ (hv_inj h2) ▸ hab.symm)
    let R : Finset V := Finset.univ.image v; let F := nonRootGraph G.toTrigraph R
    have hvR (i : Fin k) : v i ∈ R := Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hF_le_T₀ : F ≤ T₀ := fun x y ⟨hxy, hnot⟩ ↦ deleteEdges_adj.mpr
      ⟨by simpa [Trigraph.union_iff] using hxy, fun h ↦
        (Sym2.eq_iff.mp (Set.mem_singleton_iff.mp h)).elim
          (fun ⟨h1, h2⟩ ↦ hnot ⟨h1 ▸ hvR _, h2 ▸ hvR _⟩)
          fun ⟨h1, h2⟩ ↦ hnot ⟨h1 ▸ hvR _, h2 ▸ hvR _⟩⟩
    have hF_disj (i j : Fin k) : F.Reachable (v i) (v j) → i = j := fun ⟨w⟩ ↦ by
      let wT := w.transfer T₀ fun e he ↦ by induction e using Sym2.ind with | _ a b =>
        exact T₀.mem_edgeSet.mpr (hF_le_T₀ (F.mem_edgeSet.mp (w.edges_subset_edgeSet he)))
      obtain ⟨p, hp_edges⟩ := hex_path_in_cycle i j
      have heq := (hT₀.isAcyclic.subsingleton_path (v i) (v j)).elim wT.toPath p
      have hnil : wT.toPath.val.edges = [] := by_contra fun hne ↦ by
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
        have hw : e ∈ w.edges := by
          simpa [wT, Walk.edges_transfer] using Walk.edges_toPath_subset_edges wT he
        obtain ⟨i', j', _, hsym⟩ := hc_edges_bwd e (hp_edges e (heq ▸ he)); subst hsym
        exact (F.mem_edgeSet.mp (w.edges_subset_edgeSet hw)).2 ⟨hvR _, hvR _⟩
      exact hv_inj (Walk.eq_of_length_eq_zero (by rw [← Walk.length_edges, hnil]; rfl))
    have hReach : ∀ x : V, ∃ r ∈ R, F.Reachable x r := fun x ↦ by
      have hgen {a b : V} (w : G.Walk a b) (h : ∃ i : Fin k, F.Reachable b (v i)) :
          ∃ i : Fin k, F.Reachable a (v i) := by
        induction w with | nil => exact h | @cons a b _ hab _ ih =>
          by_cases hnot : ¬ (a ∈ R ∧ b ∈ R)
          · exact let ⟨i, hi⟩ := ih h
              ⟨i, (show F.Adj a b from ⟨Or.inl hab, hnot⟩).reachable.trans hi⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (not_not.mp hnot).1; exact ⟨i, .refl _⟩
      obtain ⟨w⟩ := hG.1 x (v ⟨0, by omega⟩)
      obtain ⟨i, hi⟩ := hgen w ⟨⟨0, by omega⟩, .refl _⟩; exact ⟨v i, hvR i, hi⟩
    obtain ⟨W, _, T', eR, hRed, _, hPres, hLeaf⟩ := collapseForest_ind _ G.toTrigraph R rfl
      (Trigraph.isRedDegBounded_toTrigraph G 2) (hT₀.isAcyclic.anti hF_le_T₀) hReach
      (fun r₁ hr1 r₂ hr2 hr ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr2; exact congrArg v (hF_disj i j hr))
      (fun _ _ _ _ h ↦ h) (fun _ _ h ↦ False.elim h)
    let eR' : Fin k → W := fun i ↦ eR ⟨v i, hvR i⟩
    have heR' : Function.Injective eR' := fun _ _ h ↦ hv_inj (congrArg Subtype.val (eR.injective h))
    have hrg : Set.range eR' = Set.range eR := Set.ext fun z ↦
      ⟨fun ⟨i, hi⟩ ↦ ⟨⟨v i, hvR i⟩, hi⟩, fun ⟨⟨_, hr⟩, hz⟩ ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp hr; ⟨i, (congrArg eR (Subtype.ext hi)).trans hz⟩⟩
    have hLeaf' (w : W) (hw : w ∉ Set.range eR') :
        ∃ i : Fin k, (∀ y : W, T'.Union w y ↔ y = eR' i) ∧
          (∀ w' : W, w' ∉ Set.range eR' → T'.Union w' (eR' i) → w' = w) := by
      obtain ⟨r, hr1, hr2⟩ := hLeaf w (hrg ▸ hw); obtain ⟨i, _, hi⟩ :=
          Finset.mem_image.mp r.property
      have her : eR r = eR' i := congrArg eR (Subtype.ext hi.symm)
      exact ⟨i, fun y ↦ (hr1 y).trans (by rw [her]),
        fun w' hw' ↦ by rw [← her]; exact hr2 w' (hrg ▸ hw')⟩
    let emb : W → Fin k ⊕ Fin k := fun w ↦
      if hw : w ∈ Set.range eR' then .inl hw.choose else .inr (hLeaf' w hw).choose
    have hemb_inl (i : Fin k) : emb (eR' i) = .inl i := by
      have hw : eR' i ∈ Set.range eR' := ⟨i, rfl⟩
      simp only [emb, hw, ↓reduceDIte]; exact congrArg Sum.inl (heR' hw.choose_spec)
    have hemb_inj : Function.Injective emb := fun w₁ w₂ heq ↦ by
      by_cases h1 : w₁ ∈ Set.range eR' <;> by_cases h2 : w₂ ∈ Set.range eR'
      · obtain ⟨i, rfl⟩ := h1; obtain ⟨j, rfl⟩ := h2; rw [hemb_inl, hemb_inl] at heq
        rw [Sum.inl.inj heq]
      · obtain ⟨i, rfl⟩ := h1; simp only [emb, h2, ↓reduceDIte, hemb_inl] at heq; cases heq
      · obtain ⟨j, rfl⟩ := h2; simp only [emb, h1, ↓reduceDIte, hemb_inl] at heq; cases heq
      · simp only [emb, h1, h2, ↓reduceDIte] at heq; exact ((hLeaf' w₁ h1).choose_spec.2 w₂ h2
          ((Sum.inr.inj heq) ▸ ((hLeaf' w₂ h2).choose_spec.1 _).mpr rfl)).symm
    let s : Set (Fin k ⊕ Fin k) := Set.range emb; let eqv : W ≃ s := Equiv.ofInjective emb hemb_inj
    have href : (T'.comap eqv.symm).IsRefinement ((cycleWithAllLeaves k).induce s) := by
      rintro ⟨a, wa, rfl⟩ ⟨b, wb, rfl⟩
      have heqv (w : W) : eqv.symm ⟨emb w, ⟨w, rfl⟩⟩ = w := eqv.symm_apply_apply w
      have hnu {x y : W} (h : ¬ T'.Union x y) : ¬ T'.Adj x y ∧ ¬ T'.Red x y :=
        ⟨fun ha ↦ h (T'.union_iff.mpr (.inl ha)), fun hr ↦ h (T'.union_iff.mpr (.inr hr))⟩
      simp only [comap_adj_iff, comap_red_iff, Trigraph.induce_adj, Trigraph.induce_red, heqv]
      by_cases hwa : wa ∈ Set.range eR' <;> by_cases hwb : wb ∈ Set.range eR'
      · obtain ⟨ia, rfl⟩ := hwa; obtain ⟨ib, rfl⟩ := hwb; simp only [hemb_inl, cycleWithAllLeaves]
        have hp := hPres ⟨v ia, hvR ia⟩ ⟨v ib, hvR ib⟩
        exact ⟨fun h ↦ hp.1.mpr (G.mem_edgeSet.mp (c.edges_subset_edgeSet (hc_edges_fwd ia ib h))),
          fun hna _ ↦ ⟨fun h ↦ hna (hno_chord ia ib (hp.1.mp h)), hp.2⟩⟩
      · obtain ⟨ia, rfl⟩ := hwa; simp only [emb, hwb, ↓reduceDIte, hemb_inl, cycleWithAllLeaves]
        exact ⟨fun h ↦ absurd h id, fun _ hnr ↦ hnu fun hu ↦
          hnr (heR' (((hLeaf' wb hwb).choose_spec.1 _).mp ((union_comm T').mp hu)))⟩
      · obtain ⟨ib, rfl⟩ := hwb; simp only [emb, hwa, ↓reduceDIte, hemb_inl, cycleWithAllLeaves]
        exact ⟨fun h ↦ absurd h id, fun _ hnr ↦ hnu fun hu ↦
          hnr (heR' (((hLeaf' wa hwa).choose_spec.1 _).mp hu)).symm⟩
      · simp only [emb, hwa, hwb, ↓reduceDIte, cycleWithAllLeaves]
        exact ⟨fun h ↦ absurd h id, fun _ _ ↦ hnu fun hu ↦
          hwb ⟨_, (((hLeaf' wa hwa).choose_spec.1 wb).mp hu).symm⟩⟩
    exact trigraphReduces_hasContractionSeq hRed ((comapEquivIso T' eqv).hasContractionSeq_iff.mpr
      (href.hasContractionSeq ((cycleWithAllLeaves_hasContractionSeq k hk).induce s
        ⟨emb (eR' ⟨0, by omega⟩), ⟨_, rfl⟩⟩)))

/-- Every finite unicyclic simple graph satisfies `G.trigraphTww ≤ 2`. -/
theorem IsUnicyclic.trigraphTww_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : @SimpleGraph.trigraphTww V _ hG.1.nonempty G ≤ 2 :=
  @SimpleGraph.trigraphTww_le_iff V _ hG.1.nonempty G 2 |>.mpr hG.hasTrigraphTwwLe_two

end UnicyclicTwinWidth

/-! ### 4. Twin-Width of Pseudoforests and Cycle Graphs -/

section PseudoforestAndCycle

/-- Every finite nonempty pseudoforest has twin-width at most `2`. -/
theorem IsPseudoforest.hasTrigraphTwwLe_two {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsPseudoforest) : G.HasTrigraphTwwLe 2 := by
  classical
  refine HasTrigraphTwwLe.of_forall_connectedComponent fun C ↦ ?_
  let _ : Fintype C.supp := Fintype.ofFinite _
  exact (isPseudoforest_iff_forall_connectedComponent_isAcyclic_or_isUnicyclic.mp hG C).elim
    (fun h ↦ IsTree.hasTrigraphTwwLe_two ⟨C.connected_toSimpleGraph, h⟩) (·.hasTrigraphTwwLe_two)

/-- Every finite nonempty pseudoforest satisfies `G.trigraphTww ≤ 2`. -/
theorem IsPseudoforest.trigraphTww_le_two {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsPseudoforest) : G.trigraphTww ≤ 2 :=
  trigraphTww_le_iff.mpr hG.hasTrigraphTwwLe_two

/-- Every (finite or infinite) pseudoforest has bounded twin-width `≤ 2`. -/
theorem IsPseudoforest.hasBoundedTwinWidth_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsPseudoforest) : G.HasBoundedTwinWidth 2 := fun S hS ↦
  have : Nonempty (S : Set V) := hS.coe_sort; (hG.induce (S : Set V)).hasTrigraphTwwLe_two

/-- Every (finite or infinite) pseudoforest satisfies `G.twinWidthInf ≤ 2`. -/
theorem IsPseudoforest.twinWidthInf_le_two {V : Type*} {G : SimpleGraph V}
    (hG : G.IsPseudoforest) : G.twinWidthInf ≤ 2 :=
  twinWidthInf_le_coe_iff.mpr hG.hasBoundedTwinWidth_two

/-- Every cycle graph `cycleGraph n` with `n ≥ 3` is unicyclic. -/
theorem cycleGraph_isUnicyclic {n : ℕ} (hn : 3 ≤ n) : (cycleGraph n).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  exact isUnicyclic_iff.mpr ⟨connected_cycleGraph_add_one, by rw [Fintype.card_fin]; omega⟩

/-- Every cycle graph `cycleGraph n` is a pseudoforest. -/
theorem isPseudoforest_cycleGraph (n : ℕ) : (cycleGraph n).IsPseudoforest :=
  (le_or_gt 3 n).elim (fun hn ↦ (cycleGraph_isUnicyclic hn).isPseudoforest) fun hn ↦
    (IsAcyclic.of_card_le_two (by simp [ENat.card_eq_coe_fintype_card]; omega)).isPseudoforest

/-- Every nonempty cycle graph `cycleGraph n` (`n ≥ 1`) has twin-width at most `2`. -/
theorem hasTrigraphTwwLe_two_cycleGraph (n : ℕ) [NeZero n] : (cycleGraph n).HasTrigraphTwwLe 2 :=
  (isPseudoforest_cycleGraph n).hasTrigraphTwwLe_two

/-- Every nonempty cycle graph `cycleGraph n` (`n ≥ 1`) satisfies
`(cycleGraph n).trigraphTww ≤ 2`. -/
theorem trigraphTww_cycleGraph_le_two (n : ℕ) [NeZero n] : (cycleGraph n).trigraphTww ≤ 2 :=
  trigraphTww_le_iff.mpr (hasTrigraphTwwLe_two_cycleGraph n)

/-- Every cycle graph `cycleGraph n` has bounded twin-width `≤ 2`. -/
theorem hasBoundedTwinWidth_two_cycleGraph (n : ℕ) : (cycleGraph n).HasBoundedTwinWidth 2 :=
  (isPseudoforest_cycleGraph n).hasBoundedTwinWidth_two

end PseudoforestAndCycle

/-! ### 5. Tightness and Sharpness Witnesses -/

section Witnesses

/-- Tightness witness: `cycleGraph 5` is a unicyclic graph achieving twin-width exactly `2`. -/
theorem isUnicyclic_and_trigraphTww_cycleGraph_five :
    (cycleGraph 5).IsUnicyclic ∧ (cycleGraph 5).trigraphTww = 2 :=
  ⟨cycleGraph_isUnicyclic (by omega), trigraphTww_cycleGraph_five⟩

private def boxProdFin3 : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩; loopless := ⟨fun _ h ↦ h.1 rfl⟩

private local instance instDecidableRelBoxProdFin3Adj : DecidableRel boxProdFin3.Adj := fun i j ↦
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)))

private def boxProdFin3Iso : (completeGraph (Fin 3) □ completeGraph (Fin 3)) ≃g boxProdFin3 where
  toFun | (a, b) => ⟨3 * a.val + b.val, by omega⟩
  invFun i := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
  left_inv := fun (a, b) ↦ by fin_cases a <;> fin_cases b <;> decide
  right_inv := fun i ↦ by fin_cases i <;> decide
  map_rel_iff' {x y} := by
    rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
    simp only [boxProd_adj, completeGraph_eq_top, top_adj, ne_eq, boxProdFin3, Equiv.coe_fn_mk]
    have hd (u v : Fin 3) : (⟨3 * u.val + v.val, by omega⟩ : Fin 9).val / 3 = u.val ∧
        (⟨3 * u.val + v.val, by omega⟩ : Fin 9).val % 3 = v.val := by
            fin_cases u <;> fin_cases v <;> decide
    have hval : (⟨3 * a.val + b.val, by omega⟩ : Fin 9) = ⟨3 * c.val + d.val, by omega⟩ ↔
        a = c ∧ b = d :=
      by rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]; dsimp only; omega
    rw [not_congr hval, (hd a b).1, (hd a b).2, (hd c d).1, (hd c d).2,
      ← Fin.ext_iff, ← Fin.ext_iff]; tauto

/-- Sharpness witness: `completeGraph (Fin 3) □ completeGraph (Fin 3)` is not a pseudoforest. -/
theorem not_isPseudoforest_boxProd_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3) □ completeGraph (Fin 3)).IsPseudoforest := by
  let _ : DecidableRel (completeGraph (Fin 3) □ completeGraph (Fin 3)).Adj := fun a b ↦
    decidable_of_iff (a.1 = b.1 ∧ a.2 ≠ b.2 ∨ a.1 ≠ b.1 ∧ a.2 = b.2)
      (by simp [boxProd_adj, completeGraph_eq_top]; tauto)
  exact not_isPseudoforest_of_connected_of_card_lt_ncard_edgeSet
    ((connected_top (V := Fin 3)).boxProd (connected_top (V := Fin 3))) (by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, ← coe_edgeFinset,
        Set.ncard_coe_finset]; decide)

private lemma boxProdFin3_differ_ge_four (u v : Fin 9) (huv : u ≠ v) :
    4 ≤ {w : Fin 9 | w ≠ u ∧ w ≠ v ∧ ¬ (boxProdFin3.Adj u w ↔ boxProdFin3.Adj v w)}.ncard := by
  have heq : ({w : Fin 9 | w ≠ u ∧ w ≠ v ∧ ¬ (boxProdFin3.Adj u w ↔ boxProdFin3.Adj v w)} :
      Set (Fin 9)) = ↑(Finset.univ.filter fun w : Fin 9 ↦
      w ≠ u ∧ w ≠ v ∧ ¬ (boxProdFin3.Adj u w ↔ boxProdFin3.Adj v w)) := by ext w; simp
  rw [heq, Set.ncard_coe_finset]; clear heq; revert u v huv; decide

/-- `completeGraph (Fin 3) □ completeGraph (Fin 3)` does not have twin-width at most `3`. -/
theorem not_hasTrigraphTwwLe_three_boxProd_completeGraph_fin_three :
    ¬ (completeGraph (Fin 3) □ completeGraph (Fin 3)).HasTrigraphTwwLe 3 := by
  intro h; cases boxProdFin3Iso.toTrigraph.hasContractionSeq_iff.mp h with
  | single => exact absurd (Subsingleton.elim (0 : Fin 9) (1 : Fin 9)) (by decide)
  | @step _ _ _ _ u v huv hnext =>
    have hsub : {w : Fin 9 | w ≠ u ∧ w ≠ v ∧ ¬ (boxProdFin3.Adj u w ↔ boxProdFin3.Adj v w)} ⊆
        Subtype.val '' (boxProdFin3.toTrigraph.contract huv).redNeighborSet ⟨u, huv⟩ :=
      fun w hw ↦ ⟨⟨w, hw.2.1⟩, by
        rw [Trigraph.mem_redNeighborSet, Trigraph.contract_red_left huv rfl hw.1]
        simp only [Trigraph.union_iff, toTrigraph_adj, toTrigraph_red, or_false]
        have := hw.2.2; tauto, rfl⟩
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_image_of_injective _ Subtype.val_injective).trans_le
        (hnext.isRedDegBounded ⟨u, huv⟩).2)
    have := boxProdFin3_differ_ge_four u v huv; omega

/-- Sharpness witness: `completeGraph (Fin 3) □ completeGraph (Fin 3)` has twin-width `4`. -/
theorem trigraphTww_boxProd_completeGraph_fin_three :
    (completeGraph (Fin 3) □ completeGraph (Fin 3)).trigraphTww = 4 :=
  le_antisymm (trigraphTww_le_iff.mpr (boxProdFin3Iso.toTrigraph.hasContractionSeq_iff.mpr
    (Trigraph.hasContractionSeq_of_checkFinSeq (by decide : Trigraph.checkFinSeq
      boxProdFin3.toTrigraph 4
        [(0, 1), (2, 3), (4, 5), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1)] = true))))
    (Nat.not_lt.mp fun hlt ↦ not_hasTrigraphTwwLe_three_boxProd_completeGraph_fin_three
      (trigraphTww_le_iff.mp (Nat.lt_succ_iff.mp hlt)))

end Witnesses

end SimpleGraph
