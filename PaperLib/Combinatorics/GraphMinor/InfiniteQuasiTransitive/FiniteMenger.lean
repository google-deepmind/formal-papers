module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Finite Vertex Menger's Theorem

Pure-proof under standard Lean axioms of the vertex form of Menger's theorem on finite simple
graphs via Göring's
edge-deletion induction: if every vertex set separating `A` from `B` in a finite simple graph `G`
has cardinality at least `k`, then `G` contains `k` pairwise vertex-disjoint `A`–`B` paths.

## Main declarations

* `SimpleGraph.IsABSeparator`: vertex separator between subsets `A` and `B`.
* `SimpleGraph.exists_disjoint_paths_menger`: finite vertex Menger's theorem.
-/

@[expose] public section

namespace SimpleGraph

universe u

section FiniteMenger

variable {V : Type u}

/-- `S` separates `A` from `B` in `G` if every walk from `A` to `B` intersects `S`. -/
def IsABSeparator (G : SimpleGraph V) (A B S : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ S

@[simp, grind =] lemma isABSeparator_iff {G : SimpleGraph V} {A B S : Set V} :
    G.IsABSeparator A B S ↔
      ∀ ⦃a b : V⦄, a ∈ A → b ∈ B → ∀ p : G.Walk a b, ∃ z ∈ p.support, z ∈ S := Iff.rfl

private lemma walk_exists_first_mem [DecidableEq V] {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {S : Set V} (h : ∃ z ∈ p.support, z ∈ S) :
    ∃ (x : V) (hx : x ∈ p.support), x ∈ S ∧
      ∀ y ∈ (p.takeUntil x hx).support, y ∈ S → y = x := by
  induction p with
  | @nil a =>
    obtain ⟨z, hz, hzS⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    refine ⟨z, Walk.start_mem_support _, hzS, fun y hy _ ↦ ?_⟩
    simpa using hy
  | @cons a b c hab q ih =>
    by_cases haS : a ∈ S
    · refine ⟨a, Walk.start_mem_support _, haS, fun y hy _ ↦ ?_⟩
      simpa [Walk.takeUntil_first] using hy
    · have hq : ∃ z ∈ q.support, z ∈ S := by
        obtain ⟨z, hz, hzS⟩ := h
        rcases List.mem_cons.mp hz with rfl | hzq
        · exact (haS hzS).elim
        · exact ⟨z, hzq, hzS⟩
      obtain ⟨x, hxq, hxS, hfirst⟩ := ih hq
      have hne : a ≠ x := fun hax ↦ haS (hax ▸ hxS)
      refine ⟨x, List.mem_cons_of_mem a hxq, hxS, fun y hy hyS ↦ ?_⟩
      rw [Walk.takeUntil_cons hxq hne] at hy
      rcases List.mem_cons.mp hy with rfl | hyq
      · exact (haS hyS).elim
      · exact hfirst y hyq hyS

private lemma walk_exists_last_mem {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {S : Set V} (h : ∃ z ∈ p.support, z ∈ S) :
    ∃ (x : V) (q : G.Walk x v), x ∈ S ∧ (∀ y ∈ q.support, y ∈ p.support) ∧
      ∀ y ∈ q.support, y ∈ S → y = x := by
  classical
  have hrev : ∃ z ∈ p.reverse.support, z ∈ S := by
    obtain ⟨z, hz, hzS⟩ := h; exact ⟨z, by simpa using hz, hzS⟩
  obtain ⟨x, hxrev, hxS, hfirst⟩ := walk_exists_first_mem p.reverse hrev
  refine ⟨x, (p.reverse.takeUntil x hxrev).reverse, hxS, fun y hy ↦ ?_, fun y hy hyS ↦ ?_⟩
  · have hy' : y ∈ (p.reverse.takeUntil x hxrev).support := by simpa using hy
    have h1 := Walk.support_takeUntil_subset_support p.reverse hxrev hy'
    simpa using h1
  · exact hfirst y (by simpa using hy) hyS

private lemma walk_of_deleteEdges_avoid {G : SimpleGraph V} {u v a b : V} (p : G.Walk a b)
    (havoid : s(u, v) ∉ p.edges) :
    ∃ q : (G.deleteEdges {s(u, v)}).Walk a b, q.support = p.support := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z hxy q ih =>
    have h1 : s(u, v) ≠ s(x, y) := fun h ↦ havoid (by rw [h]; exact List.mem_cons_self)
    have h2 : s(u, v) ∉ q.edges := fun h ↦ havoid (List.mem_cons_of_mem _ h)
    obtain ⟨q', hq'⟩ := ih h2
    refine ⟨Walk.cons (deleteEdges_adj.mpr ⟨hxy, fun hm ↦ h1 (Set.mem_singleton_iff.mp hm).symm⟩)
      q', ?_⟩
    simp [hq']

private lemma mem_support_append_or {G : SimpleGraph V} {a b c : V} {p : G.Walk a b}
    {q : G.Walk b c} {z : V} (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  rw [Walk.support_append, List.mem_append] at hz
  exact hz.imp id List.mem_of_mem_tail

private lemma exists_disjoint_paths_menger_aux [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V) (k : ℕ),
      G.edgeFinset.card ≤ m →
      (∀ S : Set V, G.IsABSeparator A B S → k ≤ S.ncard) →
      ∃ (a b : Fin k → V) (p : ∀ i : Fin k, G.Walk (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
        (∀ i, (p i).IsPath) ∧
        ∀ i j : Fin k, i ≠ j → Disjoint (p i).support.toFinset (p j).support.toFinset := by
  intro m
  induction m with
  | zero =>
    intro G _ A B k hcard hsep
    have hedge0 : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hGbot : ∀ x y : V, ¬ G.Adj x y := fun x y hadj ↦ by
      have hm : s(x, y) ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
      rw [hedge0] at hm; exact Finset.notMem_empty _ hm
    have hABsep : G.IsABSeparator A B (A ∩ B) := by
      intro x y hx hy p
      cases p with
      | nil => exact ⟨x, Walk.start_mem_support _, hx, hy⟩
      | cons hadj _ => exact (hGbot _ _ hadj).elim
    have hk : k ≤ (A ∩ B).ncard := hsep (A ∩ B) hABsep
    have hfin : (A ∩ B).Finite := Set.toFinite _
    have hcard_fin : k ≤ hfin.toFinset.card := by
      rwa [Set.ncard_eq_toFinset_card _ hfin] at hk
    obtain ⟨s, hsSub, hsCard⟩ := Finset.exists_subset_card_eq hcard_fin
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simp [hsCard])).symm
    refine ⟨fun i ↦ (e i).val, fun i ↦ (e i).val, fun _ ↦ .nil,
      fun i ↦ (hfin.mem_toFinset.mp (hsSub (e i).property)).1,
      fun i ↦ (hfin.mem_toFinset.mp (hsSub (e i).property)).2,
      fun _ ↦ Walk.IsPath.nil, fun i j hij ↦ ?_⟩
    simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.disjoint_singleton]
    exact fun hEq ↦ hij (e.injective (Subtype.ext hEq))
  | succ m ih =>
    intro G _ A B k hcard hsep
    by_cases hempty : G.edgeFinset = ∅
    · exact ih G A B k (by simp [hempty]) hsep
    · obtain ⟨e, he⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := mem_edgeFinset.mp he
        let G' : SimpleGraph V := G.deleteEdges {s(u, v)}
        let _ : DecidableRel G'.Adj := fun x y ↦ by
          dsimp only [G', deleteEdges_adj]; exact inferInstance
        have hlt : G'.edgeFinset.card < G.edgeFinset.card := by
          refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
          · rw [mem_edgeFinset] at hx ⊢
            exact edgeSet_mono (deleteEdges_le _) hx
          · have hmem := hsub he
            rw [mem_edgeFinset] at hmem
            exact (deleteEdges_adj.mp hmem).2 rfl
        have hcard' : G'.edgeFinset.card ≤ m := by omega
        by_cases hG'sep : ∀ S : Set V, G'.IsABSeparator A B S → k ≤ S.ncard
        · obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := ih G' A B k hcard' hG'sep
          let ι : G' →g G := Hom.ofLE (deleteEdges_le _)
          refine ⟨a, b, fun i ↦ (p i).map ι, ha, hb,
            fun i ↦ (hp i).map (fun _ _ h ↦ h), fun i j hij ↦ ?_⟩
          have hsupp (t : Fin k) : ((p t).map ι).support = (p t).support := by
            rw [Walk.support_map]; exact List.map_id _
          rw [hsupp i, hsupp j]; exact hdisj i j hij
        · push Not at hG'sep
          obtain ⟨S, hSsep, hSlt⟩ := hG'sep
          have hSu_sep : G.IsABSeparator A B (insert u S) := by
            intro x y hx hy p
            by_cases huse : s(u, v) ∈ p.edges
            · exact ⟨u, Walk.fst_mem_support_of_mem_edges p huse, Set.mem_insert u S⟩
            · obtain ⟨q, hq⟩ := walk_of_deleteEdges_avoid p huse
              obtain ⟨z, hz, hzS⟩ := hSsep hx hy q
              exact ⟨z, hq ▸ hz, Set.mem_insert_of_mem u hzS⟩
          have hSv_sep : G.IsABSeparator A B (insert v S) := by
            intro x y hx hy p
            by_cases huse : s(u, v) ∈ p.edges
            · exact ⟨v, Walk.snd_mem_support_of_mem_edges p huse, Set.mem_insert v S⟩
            · obtain ⟨q, hq⟩ := walk_of_deleteEdges_avoid p huse
              obtain ⟨z, hz, hzS⟩ := hSsep hx hy q
              exact ⟨z, hq ▸ hz, Set.mem_insert_of_mem v hzS⟩
          have hk_le_Su : k ≤ (insert u S).ncard := hsep _ hSu_sep
          have hk_le_Sv : k ≤ (insert v S).ncard := hsep _ hSv_sep
          have huS : u ∉ S := fun hu ↦ by
            rw [Set.insert_eq_of_mem hu] at hk_le_Su; omega
          have hvS : v ∉ S := fun hv ↦ by
            rw [Set.insert_eq_of_mem hv] at hk_le_Sv; omega
          have hSfin : S.Finite := Set.toFinite S
          have hScard : S.ncard + 1 = k := by
            have := Set.ncard_insert_of_notMem huS hSfin; omega
          -- Since `S` does not separate `A` from `B` in `G`, there is a walk in `G - S` from `A`
          -- to `B`; taking its first and last visits to `{u, v}` orients `(u, v)` from `A` to `B`.
          have hnotGsep : ¬ G.IsABSeparator A B S := fun h ↦ by have := hsep S h; omega
          simp only [isABSeparator_iff, not_forall, not_exists, not_and] at hnotGsep
          obtain ⟨a₀, b₀, ha₀, hb₀, p₀, hp₀⟩ := hnotGsep
          have hp₀_hit : ∃ z ∈ p₀.support, z ∈ ({u, v} : Set V) := by
            by_contra hno
            have huse : s(u, v) ∉ p₀.edges := fun hm ↦
              hno ⟨u, Walk.fst_mem_support_of_mem_edges p₀ hm, Set.mem_insert u _⟩
            obtain ⟨q₀, hq₀⟩ := walk_of_deleteEdges_avoid p₀ huse
            obtain ⟨z, hz, hzS⟩ := hSsep ha₀ hb₀ q₀
            exact hp₀ z (hq₀ ▸ hz) hzS
          obtain ⟨x₁, hx₁, hx₁mem, hx₁first⟩ := walk_exists_first_mem p₀ hp₀_hit
          obtain ⟨x₂, q₂, hx₂mem, hq₂sub, hx₂last⟩ := walk_exists_last_mem p₀ hp₀_hit
          -- Prefix up to `x₁` avoids `{u, v}` except at `x₁`, hence avoids `s(u, v)`.
          have hreach_G' : ∀ {a' b' : V} (q : G.Walk a' b'),
              (∀ z ∈ q.support, z ∉ S) →
              (∀ z ∈ q.support, z ∈ ({u, v} : Set V) → z = b') →
              ∃ q' : G'.Walk a' b', ∀ z ∈ q'.support, z ∉ S := by
            intro a' b' q hqS hquv
            have hno_edge : s(u, v) ∉ q.edges := fun hm ↦ by
              have huq : u ∈ q.support := Walk.fst_mem_support_of_mem_edges q hm
              have hvq : v ∈ q.support := Walk.snd_mem_support_of_mem_edges q hm
              exact huv.ne ((hquv u huq (Set.mem_insert u _)).trans
                (hquv v hvq (Set.mem_insert_of_mem u rfl)).symm)
            obtain ⟨q', hq'⟩ := walk_of_deleteEdges_avoid q hno_edge
            exact ⟨q', fun z hz ↦ hqS z (hq' ▸ hz)⟩
          have hA_to_x1 : ∃ q' : G'.Walk a₀ x₁, ∀ z ∈ q'.support, z ∉ S :=
            hreach_G' (p₀.takeUntil x₁ hx₁)
              (fun z hz ↦ hp₀ z (Walk.support_takeUntil_subset_support p₀ hx₁ hz)) hx₁first
          have hx2_to_B : ∃ q' : G'.Walk x₂ b₀, ∀ z ∈ q'.support, z ∉ S := by
            have hrev : ∃ q' : G'.Walk b₀ x₂, ∀ z ∈ q'.support, z ∉ S :=
              hreach_G' q₂.reverse
                (fun z hz ↦ hp₀ z (hq₂sub z (by simpa using hz)))
                (fun z hz hzuv ↦ hx₂last z (by simpa using hz) hzuv)
            obtain ⟨q', hq'⟩ := hrev
            exact ⟨q'.reverse, fun z hz ↦ hq' z (by simpa using hz)⟩
          have hx12_ne : x₁ ≠ x₂ := by
            intro heq; subst heq
            obtain ⟨q1, hq1⟩ := hA_to_x1; obtain ⟨q2, hq2⟩ := hx2_to_B
            obtain ⟨z, hz, hzS⟩ := hSsep ha₀ hb₀ (q1.append q2)
            rcases mem_support_append_or hz with h1 | h2
            · exact hq1 z h1 hzS
            · exact hq2 z h2 hzS
          -- Orient `(x₁, x₂)` so `A` reaches `x₁` and `x₂` reaches `B` in `G' - S`.
          have hpair_eq : s(x₁, x₂) = s(u, v) := by
            rcases hx₁mem with rfl | rfl <;> rcases hx₂mem with rfl | rfl
            · exact (hx12_ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hx12_ne rfl).elim
          have hx1x2_adj : G.Adj x₁ x₂ := by
            rcases hx₁mem with rfl | rfl <;> rcases hx₂mem with rfl | rfl
            · exact (hx12_ne rfl).elim
            · exact huv
            · exact huv.symm
            · exact (hx12_ne rfl).elim
          have hx1S : x₁ ∉ S := hx₁mem.elim (· ▸ huS) (· ▸ hvS)
          have hx2S : x₂ ∉ S := hx₂mem.elim (· ▸ huS) (· ▸ hvS)
          have hG'_eq : G' = G.deleteEdges {s(x₁, x₂)} := by rw [hpair_eq]
          -- No `A`–`x₂` walk in `G' - S` and no `x₁`–`B` walk in `G' - S`.
          have hno_A_x2 : ∀ a ∈ A, ∀ q : G'.Walk a x₂, ∃ z ∈ q.support, z ∈ S := by
            intro a ha q
            obtain ⟨q2, hq2⟩ := hx2_to_B
            obtain ⟨z, hz, hzS⟩ := hSsep ha hb₀ (q.append q2)
            rcases mem_support_append_or hz with h1 | h2
            · exact ⟨z, h1, hzS⟩
            · exact (hq2 z h2 hzS).elim
          have hno_x1_B : ∀ b ∈ B, ∀ q : G'.Walk x₁ b, ∃ z ∈ q.support, z ∈ S := by
            intro b hb q
            obtain ⟨q1, hq1⟩ := hA_to_x1
            obtain ⟨z, hz, hzS⟩ := hSsep ha₀ hb (q1.append q)
            rcases mem_support_append_or hz with h1 | h2
            · exact (hq1 z h1 hzS).elim
            · exact ⟨z, h2, hzS⟩
          -- Every `A`–`(insert x₁ S)` separator `T` in `G'` separates `A` from `B` in `G`.
          have hsepL : ∀ T : Set V, G'.IsABSeparator A (insert x₁ S) T → k ≤ T.ncard := by
            intro T hT
            refine hsep T fun a b ha hb p ↦ ?_
            have hhit : ∃ z ∈ p.support, z ∈ insert x₁ (insert x₂ S) := by
              have h1 : G.IsABSeparator A B (insert x₁ S) :=
                hx₁mem.elim (· ▸ hSu_sep) (· ▸ hSv_sep)
              obtain ⟨z, hz, hz1⟩ := h1 ha hb p
              exact ⟨z, hz, hz1.elim (fun h ↦ .inl h) (fun h ↦ .inr (.inr h))⟩
            obtain ⟨x, hx, hxmem, hfirst⟩ := walk_exists_first_mem p hhit
            have hno_edge : s(u, v) ∉ (p.takeUntil x hx).edges := fun hm ↦ by
              have h1 : x₁ ∈ (p.takeUntil x hx).support :=
                Walk.fst_mem_support_of_mem_edges _ (hpair_eq.symm ▸ hm)
              have h2 : x₂ ∈ (p.takeUntil x hx).support :=
                Walk.snd_mem_support_of_mem_edges _ (hpair_eq.symm ▸ hm)
              exact hx12_ne ((hfirst x₁ h1 (.inl rfl)).trans (hfirst x₂ h2 (.inr (.inl rfl))).symm)
            obtain ⟨q', hq'⟩ := walk_of_deleteEdges_avoid (p.takeUntil x hx) hno_edge
            have hx_ne_x2 : x ≠ x₂ := by
              intro hxeq; subst hxeq
              obtain ⟨z, hz, hzS⟩ := hno_A_x2 a ha q'
              have hzeq := hfirst z (hq' ▸ hz) (.inr (.inr hzS))
              exact hx2S (hzeq ▸ hzS)
            have hx_in : x ∈ insert x₁ S := by
              rcases hxmem with rfl | rfl | h
              · exact .inl rfl
              · exact (hx_ne_x2 rfl).elim
              · exact .inr h
            obtain ⟨z, hz, hzT⟩ := hT ha hx_in q'
            exact ⟨z, Walk.support_takeUntil_subset_support p hx (hq' ▸ hz), hzT⟩
          -- Symmetrically, every `(insert x₂ S)`–`B` separator `T` in `G'` has size ≥ `k`.
          have hsepR : ∀ T : Set V, G'.IsABSeparator (insert x₂ S) B T → k ≤ T.ncard := by
            intro T hT
            refine hsep T fun a b ha hb p ↦ ?_
            have hhit : ∃ z ∈ p.support, z ∈ insert x₁ (insert x₂ S) := by
              have h2 : G.IsABSeparator A B (insert x₂ S) :=
                hx₂mem.elim (· ▸ hSu_sep) (· ▸ hSv_sep)
              obtain ⟨z, hz, hz2⟩ := h2 ha hb p
              exact ⟨z, hz, hz2.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr h))⟩
            obtain ⟨x, q, hxmem, hqsub, hlast⟩ := walk_exists_last_mem p hhit
            have hno_edge : s(u, v) ∉ q.edges := fun hm ↦ by
              have h1 : x₁ ∈ q.support :=
                Walk.fst_mem_support_of_mem_edges _ (hpair_eq.symm ▸ hm)
              have h2 : x₂ ∈ q.support :=
                Walk.snd_mem_support_of_mem_edges _ (hpair_eq.symm ▸ hm)
              exact hx12_ne ((hlast x₁ h1 (.inl rfl)).trans (hlast x₂ h2 (.inr (.inl rfl))).symm)
            obtain ⟨q', hq'⟩ := walk_of_deleteEdges_avoid q hno_edge
            have hx_ne_x1 : x ≠ x₁ := by
              intro hxeq; subst hxeq
              obtain ⟨z, hz, hzS⟩ := hno_x1_B b hb q'
              have hzeq := hlast z (hq' ▸ hz) (.inr (.inr hzS))
              exact hx1S (hzeq ▸ hzS)
            have hx_in : x ∈ insert x₂ S := by
              rcases hxmem with rfl | rfl | h
              · exact (hx_ne_x1 rfl).elim
              · exact .inl rfl
              · exact .inr h
            obtain ⟨z, hz, hzT⟩ := hT hx_in hb q'
            exact ⟨z, hqsub z (hq' ▸ hz), hzT⟩
          -- Apply IH on `G'` to get `k` disjoint `A`–`(insert x₁ S)` paths and `k` disjoint
          -- `(insert x₂ S)`–`B` paths.
          obtain ⟨aL, bL, pL, haL, hbL, hpL, hdisjL⟩ := ih G' A (insert x₁ S) k hcard' hsepL
          obtain ⟨aR, bR, pR, haR, hbR, hpR, hdisjR⟩ := ih G' (insert x₂ S) B k hcard' hsepR
          -- Note `bL` is injective and maps `Fin k` into `insert x₁ S` (card `k`), hence bijective!
          have hbL_inj : Function.Injective bL := fun i j hEq ↦ by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjL i j hne)
              (List.mem_toFinset.mpr (Walk.end_mem_support (pL i)))
              (List.mem_toFinset.mpr (by rw [hEq]; exact Walk.end_mem_support (pL j)))
          have haR_inj : Function.Injective aR := fun i j hEq ↦ by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjR i j hne)
              (List.mem_toFinset.mpr (Walk.start_mem_support (pR i)))
              (List.mem_toFinset.mpr (by rw [hEq]; exact Walk.start_mem_support (pR j)))
          -- Because `pL` are pairwise disjoint and hit `insert x₁ S` of card `k`, each `pL i` hits
          -- `insert x₁ S` ONLY at its endpoint `bL i`, and `bL` surjects onto `insert x₁ S`.
          have hcardL : (insert x₁ S).ncard = k := by
            rw [Set.ncard_insert_of_notMem hx1S hSfin]; exact hScard
          have hcardR : (insert x₂ S).ncard = k := by
            rw [Set.ncard_insert_of_notMem hx2S hSfin]; exact hScard
          have hbL_surj : ∀ y ∈ insert x₁ S, ∃ i : Fin k, bL i = y := by
            have hfin1 : (insert x₁ S).Finite := Set.toFinite _
            have hsub : Finset.univ.image bL ⊆ hfin1.toFinset := by
              intro y hy; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
              exact hfin1.mem_toFinset.mpr (hbL i)
            have heq : Finset.univ.image bL = hfin1.toFinset :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_image_of_injective _ hbL_inj, Finset.card_fin,
                  ← Set.ncard_eq_toFinset_card _ hfin1, hcardL])
            intro y hy
            obtain ⟨i, -, hEq⟩ := Finset.mem_image.mp (heq.symm ▸ hfin1.mem_toFinset.mpr hy)
            exact ⟨i, hEq⟩
          have haR_surj : ∀ y ∈ insert x₂ S, ∃ j : Fin k, aR j = y := by
            have hfin2 : (insert x₂ S).Finite := Set.toFinite _
            have hsub : Finset.univ.image aR ⊆ hfin2.toFinset := by
              intro y hy; obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
              exact hfin2.mem_toFinset.mpr (haR j)
            have heq : Finset.univ.image aR = hfin2.toFinset :=
              Finset.eq_of_subset_of_card_le hsub (by
                rw [Finset.card_image_of_injective _ haR_inj, Finset.card_fin,
                  ← Set.ncard_eq_toFinset_card _ hfin2, hcardR])
            intro y hy
            obtain ⟨j, -, hEq⟩ := Finset.mem_image.mp (heq.symm ▸ hfin2.mem_toFinset.mpr hy)
            exact ⟨j, hEq⟩
          -- Each `pL i` intersects `insert x₁ S` ONLY at `bL i`, and each `pR j` intersects
          -- `insert x₂ S` ONLY at `aR j`.
          have hpL_only (i : Fin k) {z : V} (hz : z ∈ (pL i).support) (hz1 : z ∈ insert x₁ S) :
              z = bL i := by
            obtain ⟨i', hi'⟩ := hbL_surj z hz1
            by_cases hEq : i = i'
            · exact hi'.symm.trans (congrArg bL hEq.symm)
            · exact (Finset.disjoint_left.mp (hdisjL i i' hEq) (List.mem_toFinset.mpr hz)
                (List.mem_toFinset.mpr (hi' ▸ Walk.end_mem_support (pL i')))).elim
          have hpR_only (j : Fin k) {z : V} (hz : z ∈ (pR j).support) (hz2 : z ∈ insert x₂ S) :
              z = aR j := by
            obtain ⟨j', hj'⟩ := haR_surj z hz2
            by_cases hEq : j = j'
            · exact hj'.symm.trans (congrArg aR hEq.symm)
            · exact (Finset.disjoint_left.mp (hdisjR j j' hEq) (List.mem_toFinset.mpr hz)
                (List.mem_toFinset.mpr (hj' ▸ Walk.start_mem_support (pR j')))).elim
          -- Any shared vertex of `pL i` and `pR j` lies in `S` (hence equals `bL i` and `aR j`).
          have hLR_inter (i j : Fin k) {z : V} (hzL : z ∈ (pL i).support)
              (hzR : z ∈ (pR j).support) : z ∈ S ∧ z = bL i ∧ z = aR j := by
            let hw : G'.Walk (aL i) (bR j) :=
              ((pL i).takeUntil z hzL).append ((pR j).dropUntil z hzR)
            obtain ⟨w, hw_supp, hwS⟩ := hSsep (haL i) (hbR j) hw
            rcases mem_support_append_or hw_supp with hwL | hwR
            · have hwL' : w ∈ (pL i).support := Walk.support_takeUntil_subset_support _ _ hwL
              have hwb : w = bL i := hpL_only i hwL' (.inr hwS)
              have hzb : z = bL i := by
                by_contra hne
                have hnodup : (pL i).support.Nodup := (hpL i).support_nodup
                rw [← Walk.take_spec (pL i) hzL, Walk.support_append, List.nodup_append] at hnodup
                have hmem_tail : bL i ∈ ((pL i).dropUntil z hzL).support.tail := by
                  have hne_cons : ((pL i).dropUntil z hzL).support =
                      z :: ((pL i).dropUntil z hzL).support.tail := by
                    cases ((pL i).dropUntil z hzL) <;> rfl
                  have hmem := Walk.end_mem_support ((pL i).dropUntil z hzL)
                  rw [hne_cons] at hmem
                  exact (List.mem_cons.mp hmem).resolve_left (Ne.symm hne)
                exact hnodup.2.2 (bL i) (hwb ▸ hwL) (bL i) hmem_tail rfl
              exact ⟨hzb ▸ hwb ▸ hwS, hzb, hpR_only j hzR (.inr (hzb ▸ hwb ▸ hwS))⟩
            · have hwR' : w ∈ (pR j).support := Walk.support_dropUntil_subset_support _ _ hwR
              have hwa : w = aR j := hpR_only j hwR' (.inr hwS)
              have hza : z = aR j := by
                by_contra hne
                have hnodup : (pR j).support.Nodup := (hpR j).support_nodup
                rw [← Walk.take_spec (pR j) hzR, Walk.support_append, List.nodup_append] at hnodup
                have hmem_tail : aR j ∈ ((pR j).dropUntil z hzR).support.tail := by
                  have hne_cons : ((pR j).dropUntil z hzR).support =
                      z :: ((pR j).dropUntil z hzR).support.tail := by
                    cases ((pR j).dropUntil z hzR) <;> rfl
                  have hmem : aR j ∈ ((pR j).dropUntil z hzR).support := hwa ▸ hwR
                  rw [hne_cons] at hmem
                  exact (List.mem_cons.mp hmem).resolve_left (Ne.symm hne)
                exact hnodup.2.2 (aR j) (Walk.start_mem_support ((pR j).takeUntil z hzR))
                  (aR j) hmem_tail rfl
              exact ⟨hza ▸ hwa ▸ hwS, hpL_only i hzL (.inr (hza ▸ hwa ▸ hwS)), hza⟩
          -- Match `i` to `matchIdx i` via `bL i = x₁ ↦ aR⁻¹ x₂` and `s ∈ S ↦ aR⁻¹ s`.
          let matchVal : Fin k → V := fun i ↦ if bL i = x₁ then x₂ else bL i
          have hmatch_mem (i : Fin k) : matchVal i ∈ insert x₂ S := by
            dsimp only [matchVal]
            split_ifs with h
            · exact .inl rfl
            · rcases hbL i with h1 | hS
              · exact (h h1).elim
              · exact .inr hS
          let matchIdx : Fin k → Fin k := fun i ↦ (haR_surj (matchVal i) (hmatch_mem i)).choose
          have haR_match (i : Fin k) : aR (matchIdx i) = matchVal i :=
            (haR_surj (matchVal i) (hmatch_mem i)).choose_spec
          have hmatch_inj : Function.Injective matchIdx := by
            intro i j hEq
            have hmv : matchVal i = matchVal j := by rw [← haR_match i, ← haR_match j, hEq]
            dsimp only [matchVal] at hmv
            split_ifs at hmv with hi hj hj
            · exact hbL_inj (hi.trans hj.symm)
            · rcases hbL j with hj1 | hjS
              · exact (hj hj1).elim
              · exact (hx2S (hmv ▸ hjS)).elim
            · rcases hbL i with hi1 | hiS
              · exact (hi hi1).elim
              · exact (hx2S (hmv.symm ▸ hiS)).elim
            · exact hbL_inj hmv
          let ι : G' →g G := Hom.ofLE (deleteEdges_le _)
          -- Build the glued `G`-walk `q i` from `aL i` to `bR (matchIdx i)`.
          let q : ∀ i : Fin k, G.Walk (aL i) (bR (matchIdx i)) := fun i ↦
            if h : bL i = x₁ then
              ((pL i).map ι).append
                (Walk.cons (h ▸ hx1x2_adj)
                  (((pR (matchIdx i)).map ι).copy
                    (by rw [haR_match i]; simp [ι, matchVal, h]) rfl))
            else
              ((pL i).map ι).append
                (((pR (matchIdx i)).map ι).copy
                  (by rw [haR_match i]; simp [ι, matchVal, h]) rfl)
          have hq_supp (i : Fin k) : ∀ z ∈ (q i).support,
              z ∈ (pL i).support ∨ z ∈ (pR (matchIdx i)).support := by
            intro z hz
            dsimp only [q] at hz
            split_ifs at hz with h
            · rcases mem_support_append_or hz with hL | hR
              · left; simpa [ι, Walk.support_map] using hL
              · rcases List.mem_cons.mp hR with rfl | hR'
                · left; exact h ▸ Walk.end_mem_support (pL i)
                · right; simpa [ι, Walk.support_map, Walk.support_copy] using hR'
            · rcases mem_support_append_or hz with hL | hR
              · left; simpa [ι, Walk.support_map] using hL
              · right; simpa [ι, Walk.support_map, Walk.support_copy] using hR
          refine ⟨aL, fun i ↦ bR (matchIdx i), fun i ↦ (q i).toPath.val, haL,
            fun i ↦ hbR (matchIdx i), fun i ↦ (q i).toPath.property, fun i j hij ↦ ?_⟩
          rw [Finset.disjoint_left]
          intro z hzi hzj
          have hzi' : z ∈ (q i).support :=
            Walk.support_toPath_subset_support (q i) (List.mem_toFinset.mp hzi)
          have hzj' : z ∈ (q j).support :=
            Walk.support_toPath_subset_support (q j) (List.mem_toFinset.mp hzj)
          rcases hq_supp i z hzi' with hLi | hRi <;> rcases hq_supp j z hzj' with hLj | hRj
          · exact Finset.disjoint_left.mp (hdisjL i j hij)
              (List.mem_toFinset.mpr hLi) (List.mem_toFinset.mpr hLj)
          · obtain ⟨hzS, hzb, hza⟩ := hLR_inter i (matchIdx j) hLi hRj
            have hneq : bL i ≠ x₁ := fun h ↦ hx1S (h ▸ hzb ▸ hzS)
            have hmv : matchVal i = matchVal j := by
              rw [← haR_match j, ← hza, hzb]; simp [matchVal, hneq]
            have hmj : matchVal j = bL j := by
              by_cases hj : bL j = x₁
              · exfalso
                have hEq : bL i = x₂ := by simpa [matchVal, hneq, hj] using hmv
                exact hx2S (hEq ▸ hzb ▸ hzS)
              · simp [matchVal, hj]
            have hmi : matchVal i = bL i := by simp [matchVal, hneq]
            exact hij (hbL_inj (hmi.symm.trans (hmv.trans hmj)))
          · obtain ⟨hzS, hzb, hza⟩ := hLR_inter j (matchIdx i) hLj hRi
            have hneq : bL j ≠ x₁ := fun h ↦ hx1S (h ▸ hzb ▸ hzS)
            have hmv : matchVal j = matchVal i := by
              rw [← haR_match i, ← hza, hzb]; simp [matchVal, hneq]
            have hmi : matchVal i = bL i := by
              by_cases hi : bL i = x₁
              · exfalso
                have hEq : bL j = x₂ := by simpa [matchVal, hneq, hi] using hmv
                exact hx2S (hEq ▸ hzb ▸ hzS)
              · simp [matchVal, hi]
            have hmj : matchVal j = bL j := by simp [matchVal, hneq]
            exact hij (hbL_inj (hmi.symm.trans (hmv.symm.trans hmj)))
          · exact Finset.disjoint_left.mp (hdisjR (matchIdx i) (matchIdx j) (hmatch_inj.ne hij))
              (List.mem_toFinset.mpr hRi) (List.mem_toFinset.mpr hRj)

/-- **Finite Vertex Menger's Theorem**: in a finite simple graph `G`, if every vertex set
separating `A` from `B` has cardinality at least `k`, then there exist `k` pairwise vertex-disjoint
paths from `A` to `B`. -/
theorem exists_disjoint_paths_menger [Finite V] (G : SimpleGraph V) (A B : Set V) (k : ℕ)
    (hsep : ∀ S : Set V, G.IsABSeparator A B S → k ≤ S.ncard) :
    ∃ (a b : Fin k → V) (p : ∀ i : Fin k, G.Walk (a i) (b i)),
      (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      (∀ i, (p i).IsPath) ∧
      ∀ i j : Fin k, i ≠ j → ∀ z, z ∈ (p i).support → z ∉ (p j).support := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ :=
    exists_disjoint_paths_menger_aux G.edgeFinset.card G A B k le_rfl hsep
  refine ⟨a, b, p, ha, hb, hp, fun i j hij z hzi hzj ↦
    Finset.disjoint_left.mp (hdisj i j hij) (List.mem_toFinset.mpr hzi) (List.mem_toFinset.mpr hzj)⟩

end FiniteMenger

end SimpleGraph
