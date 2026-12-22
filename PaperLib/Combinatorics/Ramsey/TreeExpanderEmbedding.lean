module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander and Matching Tools for Bounded-Degree Tree Embeddings

This module establishes four foundational finite-combinatorial ingredients used to construct
bounded-degree vertex-resilient universal Ramsey hosts, proved entirely under standard Lean axioms:

* `PaperLib.SimpleGraph.friedman_pippenger_tree_embedding`: Friedman–Pippenger (1987) theorem
  embedding every tree on at most `n` vertices of maximum degree at most `D` into any nonempty
  finite graph expanding all sets of size at most `2 * n` by `2 * D + 1`.
* `PaperLib.SimpleGraph.exists_expander_or_disjoint_anticomplete`: greedy non-expander
  decomposition into either a nonempty `(m, K)`-expander or `q` pairwise disjoint, pairwise
  anticomplete subsets of size at least `m`.
* `PaperLib.SimpleGraph.exists_boundedDegree_bipartite_biexpander`: elementary integer-counting
  existence of linear-aspect bounded-degree bipartite bi-expanders.
* `PaperLib.SimpleGraph.exists_hall_defect_matching`: Hall's defect matching theorem.

## References

* J. Friedman and N. Pippenger, *Expanding graphs contain all small trees*, Combinatorica **7**
  (1987), no. 1, 71–76. DOI: `10.1007/BF02579295`.
* P. Hall, *On representatives of subsets*, J. London Math. Soc. **10** (1935), no. 1, 26–30.
  DOI: `10.1112/jlms/s1-10.37.26`.
* Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner,
  *Size‐Ramsey Numbers of Structurally Sparse Graphs* (`arXiv:2307.12028v1` header:
  *\vspace{-0.85 cm} Size-Ramsey numbers of structurally sparse graphs*)*, arXiv:2307.12028
  (2023) (source licensed under CC BY 4.0).
-/

namespace PaperLib.SimpleGraph

public section

/-! ### 1. Friedman–Pippenger Tree Embedding -/

private lemma exists_leaf_of_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ y x : V, T.Adj x y ∧ ∀ z : V, T.Adj z y → z = x := by
  classical
  let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun ℓ ↦
    ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ p.length = ℓ
  obtain ⟨u₀, v₀, hne₀⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  obtain ⟨p₀, hp₀⟩ := (hT.connected u₀ v₀).exists_isPath
  have hp₀_len : p₀.length < Fintype.card V := by
    have hnd := hp₀.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support] at hnd
    omega
  have hp₀_pos : 1 ≤ p₀.length := by
    cases p₀ with
    | nil => exact absurd rfl hne₀
    | cons _ _ => simp
  have hL_ne : L.Nonempty := ⟨p₀.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), u₀, v₀, p₀, hp₀, rfl⟩⟩
  let m := L.max' hL_ne
  have hm_mem : m ∈ L := Finset.max'_mem L hL_ne
  have hm_ge : p₀.length ≤ m := Finset.le_max' L p₀.length (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), u₀, v₀, p₀, hp₀, rfl⟩)
  obtain ⟨u, y, p, hp, hplen⟩ := (Finset.mem_filter.mp hm_mem).right
  have hrev_path : p.reverse.IsPath := hp.reverse
  have hrev_len : p.reverse.length = m := by rw [SimpleGraph.Walk.length_reverse, hplen]
  cases hrev : p.reverse with
  | nil =>
    have : m = 0 := by rw [← hrev_len, hrev]; rfl
    omega
  | @cons _ x _ hyx q =>
    refine ⟨y, x, hyx.symm, fun z hzy ↦ ?_⟩
    by_contra hzx
    have hrev_path' : (SimpleGraph.Walk.cons hyx q).IsPath := hrev ▸ hrev_path
    have hq_path : q.IsPath := hrev_path'.of_cons
    have hy_not_q : y ∉ q.support := by
      have hnd := hrev_path'.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.left
    by_cases hz_mem : z ∈ p.support
    · have hz_rev : z ∈ p.reverse.support := by
        rw [SimpleGraph.Walk.support_reverse]; exact List.mem_reverse.mpr hz_mem
      rw [hrev, SimpleGraph.Walk.support_cons] at hz_rev
      have hz_q : z ∈ q.support :=
        (List.mem_cons.mp hz_rev).resolve_left (T.ne_of_adj hzy)
      let q₁ := q.takeUntil z hz_q
      have hq₁_path : q₁.IsPath := hq_path.takeUntil hz_q
      have hq₁_sub : ∀ w ∈ q₁.support, w ∈ q.support := fun w hw ↦
        SimpleGraph.Walk.support_takeUntil_subset_support q hz_q hw
      have hy_not_q₁ : y ∉ q₁.support := fun hy ↦ hy_not_q (hq₁_sub y hy)
      let c : T.Walk y y := SimpleGraph.Walk.cons hyx (q₁.concat hzy)
      have hc_sup_nd : c.support.tail.Nodup := by
        change (q₁.concat hzy).support.Nodup
        rw [SimpleGraph.Walk.support_concat, List.nodup_append]
        refine ⟨hq₁_path.support_nodup, List.nodup_singleton y, fun a ha b hb ↦ ?_⟩
        rw [List.mem_singleton.mp hb]
        exact fun heq ↦ hy_not_q₁ (heq ▸ ha)
      have hc_ed_nd : c.edges.Nodup := by
        change (s(y, x) :: (q₁.concat hzy).edges).Nodup
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_cons,
          List.nodup_append]
        refine ⟨?_, hq₁_path.edges_nodup, List.nodup_singleton _, ?_⟩
        · intro hmem
          rcases List.mem_append.mp hmem with hq₁_e | hsing
          · exact hy_not_q₁ (SimpleGraph.Walk.fst_mem_support_of_mem_edges q₁ hq₁_e)
          · have heq := List.mem_singleton.mp hsing
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hyz, -⟩ | ⟨-, hxz⟩
            · exact T.ne_of_adj hzy hyz.symm
            · exact hzx hxz.symm
        · intro e he e' he' heq
          rw [List.mem_singleton.mp he'] at heq
          rw [heq] at he
          exact hy_not_q₁ (SimpleGraph.Walk.snd_mem_support_of_mem_edges q₁ he)
      exact hT.isAcyclic c ⟨⟨⟨hc_ed_nd⟩, by simp [c]⟩, hc_sup_nd⟩
    · let p' : T.Walk u z := p.concat hzy.symm
      have hp'_path : p'.IsPath := SimpleGraph.Walk.IsPath.concat hp hz_mem hzy.symm
      have hp'_len : p'.length = m + 1 := by
        rw [SimpleGraph.Walk.length_concat, hplen]
      have hp'_lt : p'.length < Fintype.card V := by
        have hnd := hp'_path.support_nodup.length_le_card
        rw [SimpleGraph.Walk.length_support] at hnd
        omega
      have hle : m + 1 ≤ m := Finset.le_max' L (m + 1) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), u, z, p', hp'_path, hp'_len⟩)
      omega

private lemma isTree_induce_compl_leaf {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {y x : V} (hxy : T.Adj x y) (hleaf : ∀ z : V, T.Adj z y → z = x) :
    (T.induce ({y}ᶜ : Set V)).IsTree := by
  classical
  refine ⟨@SimpleGraph.Connected.mk _ _ ?_ ⟨⟨x, T.ne_of_adj hxy⟩⟩, hT.isAcyclic.induce _⟩
  intro a b
  obtain ⟨p, hp⟩ := (hT.connected a.val b.val).exists_isPath
  have hy_not : y ∉ p.support := by
    intro hy
    have hya : y ≠ a.val := Ne.symm a.property
    have hyb : y ≠ b.val := Ne.symm b.property
    let p₁ := p.takeUntil y hy
    let p₂ := p.dropUntil y hy
    have hsplit : p₁.append p₂ = p := SimpleGraph.Walk.take_spec p hy
    have hex_cons : ∀ {u v : V} (w : T.Walk u v), u ≠ v →
        ∃ (z : V) (h : T.Adj u z) (w' : T.Walk z v), w = .cons h w' := by
      intro u v w huv
      cases w with
      | nil => exact absurd rfl huv
      | @cons _ z _ h w' => exact ⟨z, h, w', rfl⟩
    obtain ⟨w₁, hyw₁, q₁, hr₁⟩ := hex_cons p₁.reverse hya
    obtain ⟨w₂, hyw₂, q₂, hr₂⟩ := hex_cons p₂ hyb
    have hw₁ : w₁ = x := hleaf w₁ hyw₁.symm
    have hw₂ : w₂ = x := hleaf w₂ hyw₂.symm
    have hx_in_p₁ : x ∈ p₁.support := by
      rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hr₁,
        SimpleGraph.Walk.support_cons, ← hw₁]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q₁)
    have hx_in_p₂_tail : x ∈ p₂.support.tail := by
      rw [hr₂, SimpleGraph.Walk.support_cons, List.tail_cons, ← hw₂]
      exact SimpleGraph.Walk.start_mem_support q₂
    have hnd := hp.support_nodup
    rw [← hsplit, SimpleGraph.Walk.support_append, List.nodup_append] at hnd
    exact hnd.right.right x hx_in_p₁ x hx_in_p₂_tail rfl
  have hlift : ∀ {u v : V} (w : T.Walk u v) (hu : u ≠ y) (hv : v ≠ y),
      y ∉ w.support → (T.induce ({y}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v w
    induction w with
    | nil => intro hu hv _; exact .refl _
    | @cons u v' z huv tail ih =>
      intro hu hz hny
      have hv' : v' ≠ y := fun h ↦ hny (by rw [SimpleGraph.Walk.support_cons, ← h]; simp)
      have hny' : y ∉ tail.support := fun h ↦
        hny (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h)
      exact (SimpleGraph.Adj.reachable (show (T.induce ({y}ᶜ : Set V)).Adj ⟨u, hu⟩ ⟨v', hv'⟩ from
        huv)).trans (ih hv' hz hny')
  exact hlift p a.property b.property hy_not

private def finAllNeighbors {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) : Finset V :=
  Finset.univ.filter fun v ↦ ∃ u ∈ X, G.Adj u v

private lemma card_finAllNeighbors_sdiff_submodular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A X Y : Finset V) :
    (finAllNeighbors G (X ∪ Y) \ A).card + (finAllNeighbors G (X ∩ Y) \ A).card ≤
      (finAllNeighbors G X \ A).card + (finAllNeighbors G Y \ A).card := by
  have hunion : finAllNeighbors G (X ∪ Y) \ A =
      (finAllNeighbors G X \ A) ∪ (finAllNeighbors G Y \ A) := by
    ext v
    simp only [finAllNeighbors, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨⟨u, hu | hu, huv⟩, hvA⟩
      · exact Or.inl ⟨⟨u, hu, huv⟩, hvA⟩
      · exact Or.inr ⟨⟨u, hu, huv⟩, hvA⟩
    · rintro (⟨⟨u, hu, huv⟩, hvA⟩ | ⟨⟨u, hu, huv⟩, hvA⟩)
      · exact ⟨⟨u, Or.inl hu, huv⟩, hvA⟩
      · exact ⟨⟨u, Or.inr hu, huv⟩, hvA⟩
  have hinter : finAllNeighbors G (X ∩ Y) \ A ⊆
      (finAllNeighbors G X \ A) ∩ (finAllNeighbors G Y \ A) := by
    intro v hv
    simp only [finAllNeighbors, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter] at hv ⊢
    rcases hv with ⟨⟨u, ⟨huX, huY⟩, huv⟩, hvA⟩
    exact ⟨⟨⟨u, huX, huv⟩, hvA⟩, ⟨⟨u, huY, huv⟩, hvA⟩⟩
  rw [hunion]
  calc ((finAllNeighbors G X \ A) ∪ (finAllNeighbors G Y \ A)).card +
        (finAllNeighbors G (X ∩ Y) \ A).card
      ≤ ((finAllNeighbors G X \ A) ∪ (finAllNeighbors G Y \ A)).card +
        ((finAllNeighbors G X \ A) ∩ (finAllNeighbors G Y \ A)).card :=
        Nat.add_le_add_left (Finset.card_le_card hinter) _
    _ = (finAllNeighbors G X \ A).card + (finAllNeighbors G Y \ A).card :=
        Finset.card_union_add_card_inter _ _

private lemma friedman_pippenger_aux {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D n : ℕ} (hn : 1 ≤ n)
    (hexp : ∀ X : Finset V, X.card ≤ 2 * n → (2 * D + 1) * X.card ≤ (finAllNeighbors G X).card) :
    ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ∀ {U : Type} [Fintype U] (T : SimpleGraph U) [DecidableRel T.Adj],
        Fintype.card U = m → T.IsTree →
        (∀ u : U, (Finset.univ.filter (T.Adj u)).card ≤ D) →
        ∃ f : U → V, Function.Injective f ∧ (∀ u v : U, T.Adj u v → G.Adj (f u) (f v)) ∧
          ∀ X : Finset V, X.card ≤ 2 * n →
            D * X.card ≤ (finAllNeighbors G X \ Finset.univ.image f).card +
              ∑ u : U, if f u ∈ X then (Finset.univ.filter (T.Adj u)).card else 0 := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ m ih =>
    intro _ hmn U _ T _ hcard hT hdeg
    classical
    by_cases hm0 : m = 0
    · subst hm0
      let v₀ : V := Classical.arbitrary V
      refine ⟨fun _ ↦ v₀, ?_, ?_, ?_⟩
      · intro a b _
        exact (Fintype.card_le_one_iff.mp (by omega : Fintype.card U ≤ 1)) a b
      · intro a b hab
        exact absurd ((Fintype.card_le_one_iff.mp (by omega : Fintype.card U ≤ 1)) a b)
          (T.ne_of_adj hab)
      · intro X hX
        by_cases hXe : X = ∅
        · subst hXe; simp
        · have hXpos : 1 ≤ X.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hXe)
          have himg : (Finset.univ.image (fun _ : U ↦ v₀)).card ≤ 1 := by
            calc (Finset.univ.image (fun _ : U ↦ v₀)).card ≤ Finset.univ.card :=
                  Finset.card_image_le
              _ = 1 := hcard
          have hsdiff : (finAllNeighbors G X).card ≤
              (finAllNeighbors G X \ Finset.univ.image (fun _ : U ↦ v₀)).card + 1 := by
            have h1 := Finset.card_sdiff_add_card_inter (finAllNeighbors G X)
              (Finset.univ.image (fun _ : U ↦ v₀))
            have h2 : (finAllNeighbors G X ∩ Finset.univ.image (fun _ : U ↦ v₀)).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_right).trans himg
            omega
          have hex := hexp X hX
          have hle1 : D * X.card + 1 ≤ (2 * D + 1) * X.card := by nlinarith
          have hle2 : D * X.card ≤
              (finAllNeighbors G X \ Finset.univ.image (fun _ : U ↦ v₀)).card := by omega
          exact hle2.trans (Nat.le_add_right _ _)
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨y, x, hxy, hleaf⟩ := exists_leaf_of_isTree hT (by omega)
      let U' := {u : U // u ≠ y}
      let T' : SimpleGraph U' := T.induce ({y}ᶜ : Set U)
      have hcard' : Fintype.card U' = m := by
        have h1 : Fintype.card U' = Fintype.card U - 1 := by
          simp [U', Fintype.card_subtype_compl]
        omega
      have hT' : T'.IsTree := isTree_induce_compl_leaf hT hxy hleaf
      have hdeg_eq_ne : ∀ u : U', u.val ≠ x →
          (Finset.univ.filter (T'.Adj u)).card = (Finset.univ.filter (T.Adj u.val)).card := by
        intro u hux
        refine Finset.card_bij (fun (w : U') _ ↦ w.val) (fun w hw ↦ ?_)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).right⟩
        · have hadj : T.Adj u.val w := (Finset.mem_filter.mp hw).right
          have hwy : w ≠ y := fun h ↦ hux (hleaf u.val (h ▸ hadj))
          exact ⟨⟨w, hwy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
      have hx_ne_y : x ≠ y := T.ne_of_adj hxy
      let x' : U' := ⟨x, hx_ne_y⟩
      have hdeg_x : (Finset.univ.filter (T'.Adj x')).card + 1 =
          (Finset.univ.filter (T.Adj x)).card := by
        have hmap : (Finset.univ.filter (T'.Adj x')).map ⟨Subtype.val, Subtype.coe_injective⟩ =
            (Finset.univ.filter (T.Adj x)).erase y := by
          ext w
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          constructor
          · rintro ⟨⟨w, hwy⟩, hadj, rfl⟩; exact ⟨hwy, hadj⟩
          · rintro ⟨hwy, hadj⟩; exact ⟨⟨w, hwy⟩, hadj, rfl⟩
        have hy_mem : y ∈ Finset.univ.filter (T.Adj x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        have h1 := Finset.card_erase_add_one hy_mem
        rw [← hmap, Finset.card_map] at h1
        exact h1
      have hdeg' : ∀ u : U', (Finset.univ.filter (T'.Adj u)).card ≤ D := by
        intro u
        by_cases hux : u.val = x
        · have : u = x' := Subtype.ext hux
          subst this; have := hdeg x; omega
        · rw [hdeg_eq_ne u hux]; exact hdeg u.val
      obtain ⟨f', hf'_inj, hf'_hom, hf'_inv⟩ := ih hm1 (by omega) T' hcard' hT' hdeg'
      let A : Finset V := Finset.univ.image f'
      have hA_card : A.card = m := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcard']
      let v : V := f' x'
      let score : Finset V → ℕ := fun X ↦
        (finAllNeighbors G X \ A).card +
          ∑ u : U', if f' u ∈ X then (Finset.univ.filter (T'.Adj u)).card else 0
      have hscore_submod : ∀ X Y : Finset V, score (X ∪ Y) + score (X ∩ Y) ≤ score X + score Y := by
        intro X Y
        have h1 := card_finAllNeighbors_sdiff_submodular G A X Y
        have h2 : (∑ u : U', if f' u ∈ X ∪ Y then (Finset.univ.filter (T'.Adj u)).card else 0) +
            (∑ u : U', if f' u ∈ X ∩ Y then (Finset.univ.filter (T'.Adj u)).card else 0) =
            (∑ u : U', if f' u ∈ X then (Finset.univ.filter (T'.Adj u)).card else 0) +
            (∑ u : U', if f' u ∈ Y then (Finset.univ.filter (T'.Adj u)).card else 0) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hx : f' u ∈ X <;> by_cases hy : f' u ∈ Y <;>
            simp [Finset.mem_union, Finset.mem_inter, hx, hy]
        dsimp only [score]; omega
      have htight_le_n : ∀ X : Finset V, X.card ≤ 2 * n → score X = D * X.card → X.card ≤ n := by
        intro X hX hsc
        by_contra hgt
        have hXgt : n < X.card := Nat.lt_of_not_ge hgt
        have hsdiff : (finAllNeighbors G X).card ≤ (finAllNeighbors G X \ A).card + m := by
          have h1 := Finset.card_sdiff_add_card_inter (finAllNeighbors G X) A
          have h2 : (finAllNeighbors G X ∩ A).card ≤ m :=
            (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq hA_card)
          omega
        have hex := hexp X hX
        have hsc_ge : (finAllNeighbors G X \ A).card ≤ score X := Nat.le_add_right _ _
        nlinarith
      let tightSets : Finset (Finset V) :=
        Finset.univ.filter fun X : Finset V ↦ X.card ≤ 2 * n ∧ v ∉ X ∧ score X = D * X.card
      have hemp_mem : (∅ : Finset V) ∈ tightSets := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp, ?_⟩
        simp [score, finAllNeighbors]
      obtain ⟨Xstar, hXs_mem, hXs_max⟩ :=
        Finset.exists_max_image tightSets Finset.card ⟨∅, hemp_mem⟩
      obtain ⟨hXs_2n, hv_not_Xs, hXs_eq⟩ := (Finset.mem_filter.mp hXs_mem).right
      have hXs_le_n : Xstar.card ≤ n := htight_le_n Xstar hXs_2n hXs_eq
      have htight_sub : ∀ X : Finset V, X.card ≤ 2 * n → v ∉ X → score X = D * X.card →
          X ⊆ Xstar := by
        intro X hX_2n hvX hX_eq
        have hX_le_n : X.card ≤ n := htight_le_n X hX_2n hX_eq
        have hunion_2n : (X ∪ Xstar).card ≤ 2 * n :=
          (Finset.card_union_le X Xstar).trans (by omega)
        have hinter_2n : (X ∩ Xstar).card ≤ 2 * n :=
          (Finset.card_le_card Finset.inter_subset_left).trans (by omega)
        have h1 := hf'_inv (X ∪ Xstar) hunion_2n
        have h2 := hf'_inv (X ∩ Xstar) hinter_2n
        have h3 := hscore_submod X Xstar
        have h4 := Finset.card_union_add_card_inter X Xstar
        have hunion_eq : score (X ∪ Xstar) = D * (X ∪ Xstar).card := by
          change D * (X ∪ Xstar).card ≤ score (X ∪ Xstar) at h1
          change D * (X ∩ Xstar).card ≤ score (X ∩ Xstar) at h2
          nlinarith
        have hunion_mem : X ∪ Xstar ∈ tightSets := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hunion_2n, by simp [hvX, hv_not_Xs], hunion_eq⟩
        have hle_max : (X ∪ Xstar).card ≤ Xstar.card := hXs_max (X ∪ Xstar) hunion_mem
        have heq_union : X ∪ Xstar = Xstar :=
          (Finset.eq_of_subset_of_card_le Finset.subset_union_right hle_max).symm
        intro z hz; rw [← heq_union]; exact Finset.mem_union_left Xstar hz
      let Xplus : Finset V := insert v Xstar
      have hXp_card : Xplus.card = Xstar.card + 1 := Finset.card_insert_of_notMem hv_not_Xs
      have hXp_2n : Xplus.card ≤ 2 * n := by omega
      have hXp_inv : D * (Xstar.card + 1) ≤ score Xplus := by
        rw [← hXp_card]; exact hf'_inv Xplus hXp_2n
      let fresh : Finset V := (finAllNeighbors G {v}) \ (A ∪ finAllNeighbors G Xstar)
      have hnbr_split : finAllNeighbors G Xplus \ A =
          (finAllNeighbors G Xstar \ A) ∪ fresh := by
        ext z
        simp only [Xplus, fresh, finAllNeighbors, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl | hu, huz⟩, hzA⟩
          · by_cases hzx : ∃ u' ∈ Xstar, G.Adj u' z
            · exact Or.inl ⟨hzx, hzA⟩
            · exact Or.inr ⟨⟨v, rfl, huz⟩, fun h ↦ h.elim hzA hzx⟩
          · exact Or.inl ⟨⟨u, hu, huz⟩, hzA⟩
        · rintro (⟨⟨u, hu, huz⟩, hzA⟩ | ⟨⟨u, rfl, huz⟩, hznot⟩)
          · exact ⟨⟨u, Or.inr hu, huz⟩, hzA⟩
          · exact ⟨⟨v, Or.inl rfl, huz⟩, fun hzA ↦ hznot (Or.inl hzA)⟩
      have hnbr_disj : Disjoint (finAllNeighbors G Xstar \ A) fresh := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        exact (Finset.mem_sdiff.mp hz₂).right
          (Finset.mem_union_right A (Finset.mem_sdiff.mp hz₁).left)
      have hdegsum_split :
          (∑ u : U', if f' u ∈ Xplus then (Finset.univ.filter (T'.Adj u)).card else 0) =
          (∑ u : U', if f' u ∈ Xstar then (Finset.univ.filter (T'.Adj u)).card else 0) +
            (Finset.univ.filter (T'.Adj x')).card := by
        have h1 : ∀ u : U',
            (if f' u ∈ Xplus then (Finset.univ.filter (T'.Adj u)).card else 0) =
            (if f' u ∈ Xstar then (Finset.univ.filter (T'.Adj u)).card else 0) +
              if u = x' then (Finset.univ.filter (T'.Adj u)).card else 0 := by
          intro u
          by_cases hux : u = x'
          · subst hux
            have hv_in : f' x' ∈ Xplus := Finset.mem_insert_self v Xstar
            simp [hv_in, v, hv_not_Xs]
          · have hfne : f' u ≠ v := fun h ↦ hux (hf'_inj h)
            have hmem : (f' u ∈ Xplus) ↔ (f' u ∈ Xstar) := by simp [Xplus, hfne]
            simp [hux, hmem]
        simp_rw [h1, Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      have hscore_Xp : score Xplus = score Xstar + fresh.card +
          (Finset.univ.filter (T'.Adj x')).card := by
        dsimp only [score]
        rw [hnbr_split, Finset.card_union_of_disjoint hnbr_disj, hdegsum_split]
        omega
      have hfresh_pos : 1 ≤ fresh.card := by
        have hdx : (Finset.univ.filter (T'.Adj x')).card < D := by
          have := hdeg x; omega
        nlinarith
      obtain ⟨w, hw_fresh⟩ := Finset.card_pos.mp hfresh_pos
      have hw_adj : G.Adj v w := by
        rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw_fresh).left).right with ⟨u, hu, huv⟩
        rw [Finset.mem_singleton.mp hu] at huv
        exact huv
      have hw_not_A : w ∉ A := fun h ↦
        (Finset.mem_sdiff.mp hw_fresh).right (Finset.mem_union_left _ h)
      have hw_not_Xs : w ∉ finAllNeighbors G Xstar := fun h ↦
        (Finset.mem_sdiff.mp hw_fresh).right (Finset.mem_union_right _ h)
      let f : U → V := fun u ↦ if hu : u = y then w else f' ⟨u, hu⟩
      have hf_inj : Function.Injective f := by
        intro a b hab
        dsimp only [f] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · exact absurd (hab ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hb⟩ : U'))) hw_not_A
        · exact absurd (hab.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, ha⟩ : U')))
            hw_not_A
        · exact congrArg Subtype.val (hf'_inj hab)
      have hf_hom : ∀ a b : U, T.Adj a b → G.Adj (f a) (f b) := by
        intro a b hab
        dsimp only [f]
        split_ifs with ha hb hb
        · exact absurd (ha.trans hb.symm) (T.ne_of_adj hab)
        · have hbx : b = x := hleaf b (ha ▸ hab.symm)
          have hbe : (⟨b, hb⟩ : U') = x' := Subtype.ext hbx
          rw [hbe]; exact hw_adj.symm
        · have hax : a = x := hleaf a (hb ▸ hab)
          have hae : (⟨a, ha⟩ : U') = x' := Subtype.ext hax
          rw [hae]; exact hw_adj
        · exact hf'_hom ⟨a, ha⟩ ⟨b, hb⟩ hab
      refine ⟨f, hf_inj, hf_hom, fun X hX ↦ ?_⟩
      have himg_eq : Finset.univ.image f = insert w A := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, A]
        constructor
        · rintro ⟨u, rfl⟩
          by_cases hu : u = y
          · left; simp [f, hu]
          · right; exact ⟨⟨u, hu⟩, by simp [f, hu]⟩
        · rintro (rfl | ⟨u, rfl⟩)
          · exact ⟨y, by simp [f]⟩
          · exact ⟨u.val, by simp [f, u.property]⟩
      have hsdiff_eq : finAllNeighbors G X \ Finset.univ.image f =
          (finAllNeighbors G X \ A).erase w := by
        rw [himg_eq]; ext z
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hdeg_new_ge :
          (∑ u : U', if f' u ∈ X then (Finset.univ.filter (T'.Adj u)).card else 0) +
            (if v ∈ X then 1 else 0) ≤
          ∑ u : U, if f u ∈ X then (Finset.univ.filter (T.Adj u)).card else 0 := by
        have hsplit_sum :
            (∑ u : U, if f u ∈ X then (Finset.univ.filter (T.Adj u)).card else 0) =
            (if f y ∈ X then (Finset.univ.filter (T.Adj y)).card else 0) +
              ∑ u ∈ Finset.univ.erase y,
                if f u ∈ X then (Finset.univ.filter (T.Adj u)).card else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
        have hbij_sum :
            (∑ u ∈ Finset.univ.erase y,
                if f u ∈ X then (Finset.univ.filter (T.Adj u)).card else 0) =
            ∑ u : U', if f' u ∈ X then (Finset.univ.filter (T.Adj u.val)).card else 0 := by
          refine Finset.sum_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).left⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun u _ ↦ ⟨u.val, Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩, rfl⟩)
            (fun u hu ↦ ?_)
          have huy : u ≠ y := (Finset.mem_erase.mp hu).left
          simp [f, huy]
        have hterm_eq :
            (∑ u : U', if f' u ∈ X then (Finset.univ.filter (T.Adj u.val)).card else 0) =
            (∑ u : U', if f' u ∈ X then (Finset.univ.filter (T'.Adj u)).card else 0) +
              (if v ∈ X then 1 else 0) := by
          have h1 : ∀ u : U',
              (if f' u ∈ X then (Finset.univ.filter (T.Adj u.val)).card else 0) =
              (if f' u ∈ X then (Finset.univ.filter (T'.Adj u)).card else 0) +
                (if u = x' then (if v ∈ X then 1 else 0) else 0) := by
            intro u
            by_cases hux : u = x'
            · subst hux; by_cases hvX : v ∈ X <;> simp [x', v, hvX, ← hdeg_x]
            · have hne : u.val ≠ x := fun h ↦ hux (Subtype.ext h)
              simp [hux, hdeg_eq_ne u hne]
          simp_rw [h1, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        rw [hsplit_sum, hbij_sum, hterm_eq]
        omega
      rw [hsdiff_eq]
      have hsc_inv : D * X.card ≤ score X := hf'_inv X hX
      by_cases hvX : v ∈ X
      · have herase : (finAllNeighbors G X \ A).card ≤
            ((finAllNeighbors G X \ A).erase w).card + 1 := by
          by_cases hw_in : w ∈ finAllNeighbors G X \ A
          · exact le_of_eq (Finset.card_erase_add_one hw_in).symm
          · rw [Finset.erase_eq_of_notMem hw_in]; omega
        simp only [hvX, ↓reduceIte] at hdeg_new_ge
        dsimp only [score] at hsc_inv
        omega
      · by_cases htight : score X = D * X.card
        · have hsub : X ⊆ Xstar := htight_sub X hX hvX htight
          have hw_not_X : w ∉ finAllNeighbors G X \ A := by
            intro hmem
            rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).left).right with ⟨u, huX, huw⟩
            exact hw_not_Xs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hsub huX, huw⟩)
          rw [Finset.erase_eq_of_notMem hw_not_X]
          simp only [hvX, ↓reduceIte, add_zero] at hdeg_new_ge
          dsimp only [score] at hsc_inv
          omega
        · have hstrict : D * X.card + 1 ≤ score X := by omega
          have herase : (finAllNeighbors G X \ A).card ≤
              ((finAllNeighbors G X \ A).erase w).card + 1 := by
            by_cases hw_in : w ∈ finAllNeighbors G X \ A
            · exact le_of_eq (Finset.card_erase_add_one hw_in).symm
            · rw [Finset.erase_eq_of_notMem hw_in]; omega
          simp only [hvX, ↓reduceIte, add_zero] at hdeg_new_ge
          dsimp only [score] at hstrict
          omega

/-- **Friedman–Pippenger Tree Embedding Theorem** (Friedman and Pippenger 1987, *Combinatorica*
**7**(1), 71–76): if a nonempty finite simple graph `G` satisfies
`(2 * D + 1) * |X| ≤ |Γ_G(X)|` for every subset `X` of cardinality at most `2 * n`, then `G`
contains every tree `T` on `1 ≤ s ≤ n` vertices of maximum degree at most `D`. -/
theorem friedman_pippenger_tree_embedding {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) {D n : ℕ} (hn : 1 ≤ n)
    (hexp : ∀ X : Finset V, X.card ≤ 2 * n →
      (2 * D + 1) * X.card ≤ (⋃ u ∈ (X : Set V), G.neighborSet u).ncard) :
    ∀ {s : ℕ} (T : SimpleGraph (Fin s)),
      1 ≤ s → s ≤ n → T.IsTree → (∀ u : Fin s, (T.neighborSet u).ncard ≤ D) →
      T.IsContained G := by
  classical
  cases nonempty_fintype V
  have hexp' : ∀ X : Finset V, X.card ≤ 2 * n →
      (2 * D + 1) * X.card ≤ (finAllNeighbors G X).card := by
    intro X hX
    have hnc : (finAllNeighbors G X).card = (⋃ u ∈ (X : Set V), G.neighborSet u).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v
      simp [finAllNeighbors]
    rw [hnc]
    exact hexp X hX
  intro s T hs hsn hT hdeg
  have hdeg' : ∀ u : Fin s, (Finset.univ.filter (T.Adj u)).card ≤ D := by
    intro u
    have hnc : (Finset.univ.filter (T.Adj u)).card = (T.neighborSet u).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1; ext v; simp
    rw [hnc]; exact hdeg u
  obtain ⟨f, hf_inj, hf_hom, -⟩ :=
    friedman_pippenger_aux G hn hexp' s hs hsn T (Fintype.card_fin s) hT hdeg'
  exact ⟨⟨⟨f, fun {a b} hab ↦ hf_hom a b hab⟩, hf_inj⟩⟩

/-! ### 2. Greedy Non-Expander Decomposition -/

private def extNeighbors {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (W Y : Finset V) : Finset V :=
  W.filter fun v ↦ v ∉ Y ∧ ∃ u ∈ Y, H.Adj u v

/-- **Greedy Non-Expander Decomposition**: if a finite graph `H` on `V` has order strictly
exceeding `(2 * K + 2) * q * m + (K + 1) * m`, then either there exists a nonempty induced
subgraph `H[V']` expanding every subset of size at most `m` externally by a factor of `K`, or
there exist `q` pairwise disjoint subsets of size at least `m` with no edges of `H` between any
two distinct subsets. -/
theorem exists_expander_or_disjoint_anticomplete {m K : ℕ} (hm : 1 ≤ m) :
    ∀ (q : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V),
      (2 * K + 2) * q * m + (K + 1) * m < Fintype.card V →
      (∃ V' : Finset V, V'.Nonempty ∧
        ∀ Y : Finset V, Y ⊆ V' → Y.card ≤ m →
          K * Y.card ≤
            ((V' : Set V) ∩ ((⋃ u ∈ (Y : Set V), H.neighborSet u) \ (Y : Set V))).ncard) ∨
      (∃ U : Fin q → Finset V,
        Set.PairwiseDisjoint (Set.univ : Set (Fin q)) U ∧
        (∀ j : Fin q, m ≤ (U j).card) ∧
        ∀ a b : Fin q, a ≠ b → ∀ u ∈ U a, ∀ v ∈ U b, ¬ H.Adj u v) := by
  intro q
  induction q with
  | zero =>
    intro V _ H _
    exact Or.inr ⟨Fin.elim0, fun a _ _ _ _ ↦ a.elim0, fun j ↦ j.elim0, fun a ↦ a.elim0⟩
  | succ q ih =>
    intro V _ H hcard
    classical
    let cands : Finset (Finset V) := Finset.univ.filter fun U : Finset V ↦
      U.card ≤ 2 * m ∧ (U.Nonempty → (extNeighbors H Finset.univ U).card < K * U.card)
    have hemp : (∅ : Finset V) ∈ cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp, fun h ↦ absurd h Finset.not_nonempty_empty⟩
    obtain ⟨U₀, hU₀_mem, hU₀_max⟩ := Finset.exists_max_image cands Finset.card ⟨∅, hemp⟩
    obtain ⟨hU₀_2m, hU₀_lt⟩ := (Finset.mem_filter.mp hU₀_mem).right
    let N₀ : Finset V := extNeighbors H Finset.univ U₀
    have hN₀_le : N₀.card ≤ K * U₀.card := by
      by_cases hne : U₀.Nonempty
      · exact Nat.le_of_lt (hU₀_lt hne)
      · have hU₀e : U₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hN₀e : N₀ = ∅ := by simp [N₀, extNeighbors, hU₀e]
        rw [hU₀e, hN₀e]; simp
    let rem : Finset V := Finset.univ \ (U₀ ∪ N₀)
    by_cases hsmall : U₀.card < m
    · left
      have hU₀N₀ : (U₀ ∪ N₀).card ≤ (K + 1) * m := by
        calc (U₀ ∪ N₀).card ≤ U₀.card + N₀.card := Finset.card_union_le _ _
          _ ≤ U₀.card + K * U₀.card := Nat.add_le_add_left hN₀_le _
          _ = (K + 1) * U₀.card := by ring
          _ ≤ (K + 1) * m := Nat.mul_le_mul_left (K + 1) (Nat.le_of_lt hsmall)
      have hrem_ne : rem.Nonempty := by
        rw [← Finset.card_pos]
        have h1 : rem.card = Fintype.card V - (U₀ ∪ N₀).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        have : (K + 1) * m < Fintype.card V := by
          have : 0 ≤ (2 * K + 2) * (q + 1) * m := Nat.zero_le _
          omega
        omega
      refine ⟨rem, hrem_ne, fun Y hYsub hYm ↦ ?_⟩
      have hnc : (extNeighbors H rem Y).card =
          ((rem : Set V) ∩ ((⋃ u ∈ (Y : Set V), H.neighborSet u) \ (Y : Set V))).ncard := by
        rw [← Set.ncard_coe_finset]
        congr 1; ext v
        simp only [Finset.mem_coe, extNeighbors, Finset.mem_filter, Set.mem_inter_iff,
          Set.mem_sdiff, Set.mem_iUnion, exists_prop, SimpleGraph.mem_neighborSet]
        tauto
      rw [← hnc]
      by_cases hYne : Y.Nonempty
      · have hdisj : Disjoint U₀ Y := by
          rw [Finset.disjoint_left]
          intro z hzU hzY
          exact (Finset.mem_sdiff.mp (hYsub hzY)).right (Finset.mem_union_left N₀ hzU)
        have hUY_card : (U₀ ∪ Y).card = U₀.card + Y.card := Finset.card_union_of_disjoint hdisj
        have hUY_2m : (U₀ ∪ Y).card ≤ 2 * m := by omega
        have hUY_gt : U₀.card < (U₀ ∪ Y).card := by
          have := Finset.card_pos.mpr hYne; omega
        have hnot_cand : U₀ ∪ Y ∉ cands := fun hc ↦
          not_le_of_gt hUY_gt (hU₀_max (U₀ ∪ Y) hc)
        have hUY_ge : K * (U₀ ∪ Y).card ≤ (extNeighbors H Finset.univ (U₀ ∪ Y)).card := by
          by_contra hlt
          push Not at hlt
          exact hnot_cand (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hUY_2m, fun _ ↦ hlt⟩)
        have hsub : extNeighbors H Finset.univ (U₀ ∪ Y) ⊆ N₀ ∪ extNeighbors H rem Y := by
          intro v hv
          rcases (Finset.mem_filter.mp hv).right with ⟨hv_not, u, hu, huv⟩
          have hv_notU : v ∉ U₀ := fun h ↦ hv_not (Finset.mem_union_left Y h)
          have hv_notY : v ∉ Y := fun h ↦ hv_not (Finset.mem_union_right U₀ h)
          by_cases hvN : v ∈ N₀
          · exact Finset.mem_union_left _ hvN
          · rcases Finset.mem_union.mp hu with huU | huY
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notU, u, huU, huv⟩) hvN
            · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, hv_notY, u, huY, huv⟩)
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦
                (Finset.mem_union.mp h).elim hv_notU hvN⟩
        have hle :=
          (Finset.card_le_card hsub).trans (Finset.card_union_le N₀ (extNeighbors H rem Y))
        rw [hUY_card, Nat.mul_add] at hUY_ge
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hYne]; simp
    · have hU₀_ge : m ≤ U₀.card := Nat.le_of_not_lt hsmall
      have hU₀_ne : U₀.Nonempty := Finset.card_pos.mp (by omega)
      have hU₀N₀_card : (U₀ ∪ N₀).card ≤ (2 * K + 2) * m := by
        have hlt := hU₀_lt hU₀_ne
        calc (U₀ ∪ N₀).card ≤ U₀.card + N₀.card := Finset.card_union_le _ _
          _ ≤ U₀.card + K * U₀.card := Nat.add_le_add_left (Nat.le_of_lt hlt) _
          _ = (K + 1) * U₀.card := by ring
          _ ≤ (K + 1) * (2 * m) := Nat.mul_le_mul_left (K + 1) hU₀_2m
          _ = (2 * K + 2) * m := by ring
      let R := {v : V // v ∉ U₀ ∪ N₀}
      let HR : SimpleGraph R := H.induce (((U₀ ∪ N₀ : Finset V) : Set V)ᶜ)
      have hR_card : (2 * K + 2) * q * m + (K + 1) * m < Fintype.card R := by
        have h1 : Fintype.card R + (U₀ ∪ N₀).card = Fintype.card V := by
          have hc : Fintype.card R = rem.card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr ⟨fun x ↦ ⟨x.val, Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ _, x.property⟩⟩,
              fun x ↦ ⟨x.val, (Finset.mem_sdiff.mp x.property).right⟩,
              fun _ ↦ rfl, fun _ ↦ rfl⟩
          rw [hc, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          exact Nat.sub_add_cancel (Finset.card_le_univ _)
        have h2 : (2 * K + 2) * (q + 1) * m = (2 * K + 2) * q * m + (2 * K + 2) * m := by ring
        omega
      rcases ih HR hR_card with ⟨V'R, hV'R_ne, hV'R_exp⟩ | ⟨U', hU'_disj, hU'_card, hU'_anti⟩
      · left
        let embR : R ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
        let V' : Finset V := V'R.map embR
        refine ⟨V', hV'R_ne.map, fun Y hYsub hYm ↦ ?_⟩
        let YR : Finset R := V'R.filter fun x ↦ x.val ∈ Y
        have hYR_map : YR.map embR = Y := by
          ext v
          simp only [YR, Finset.mem_map, Finset.mem_filter, embR, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, ⟨-, hxY⟩, rfl⟩; exact hxY
          · intro hvY
            rcases Finset.mem_map.mp (hYsub hvY) with ⟨x, hxV', rfl⟩
            exact ⟨x, ⟨hxV', hvY⟩, rfl⟩
        have hYR_card : YR.card = Y.card := by rw [← hYR_map, Finset.card_map]
        have h1 := hV'R_exp YR (Finset.filter_subset _ _) (hYR_card.le.trans hYm)
        rw [hYR_card] at h1
        have hnc_eq :
            ((V'R : Set R) ∩ ((⋃ u ∈ (YR : Set R), HR.neighborSet u) \ (YR : Set R))).ncard =
            ((V' : Set V) ∩ ((⋃ u ∈ (Y : Set V), H.neighborSet u) \ (Y : Set V))).ncard := by
          rw [← Set.ncard_image_of_injective _ Subtype.coe_injective]
          congr 1; ext v
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iUnion, exists_prop,
            Finset.mem_coe, SimpleGraph.mem_neighborSet, V', Finset.mem_map, embR,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, ⟨hxV', ⟨u, huYR, hux⟩, hxYR⟩, rfl⟩
            refine ⟨⟨x, hxV', rfl⟩, ⟨u.val, (Finset.mem_filter.mp huYR).right, hux⟩, fun hvY ↦ ?_⟩
            exact hxYR (Finset.mem_filter.mpr ⟨hxV', hvY⟩)
          · rintro ⟨⟨x, hxV', rfl⟩, ⟨u, huY, hux⟩, hxY⟩
            rcases Finset.mem_map.mp (hYsub huY) with ⟨uR, huRV', rfl⟩
            exact ⟨x, ⟨hxV', ⟨uR, Finset.mem_filter.mpr ⟨huRV', huY⟩, hux⟩,
              fun h ↦ hxY (Finset.mem_filter.mp h).right⟩, rfl⟩
        rw [← hnc_eq]; exact h1
      · right
        let embR : R ↪ V := ⟨Subtype.val, Subtype.coe_injective⟩
        let U : Fin (q + 1) → Finset V := Fin.cases U₀ (fun j ↦ (U' j).map embR)
        refine ⟨U, ?_, ?_, ?_⟩
        · intro a _ b _ hab
          change Disjoint (U a) (U b)
          revert hab
          refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;> intro hab
          · exact absurd rfl hab
          · simp only [U, Fin.cases_zero, Fin.cases_succ, Finset.disjoint_left]
            intro v hv₀ hv'
            rcases Finset.mem_map.mp hv' with ⟨x, -, rfl⟩
            exact x.property (Finset.mem_union_left N₀ hv₀)
          · simp only [U, Fin.cases_zero, Fin.cases_succ, Finset.disjoint_left]
            intro v hv' hv₀
            rcases Finset.mem_map.mp hv' with ⟨x, -, rfl⟩
            exact x.property (Finset.mem_union_left N₀ hv₀)
          · simp only [U, Fin.cases_succ, Finset.disjoint_left]
            intro v hva hvb
            rcases Finset.mem_map.mp hva with ⟨x, hxa, rfl⟩
            rcases Finset.mem_map.mp hvb with ⟨y, hyb, hyx⟩
            have hne' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
            have hxy : x = y := Subtype.ext hyx.symm
            exact Finset.disjoint_left.mp (hU'_disj (Set.mem_univ a') (Set.mem_univ b') hne')
              hxa (hxy ▸ hyb)
        · intro j
          refine Fin.cases hU₀_ge (fun j' ↦ ?_) j
          simp only [U, Fin.cases_succ, Finset.card_map]
          exact hU'_card j'
        · intro a b hab u hu v hv huv
          revert hab hu hv
          refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b <;>
            intro hab hu hv
          · exact hab rfl
          · simp only [U, Fin.cases_zero, Fin.cases_succ] at hu hv
            rcases Finset.mem_map.mp hv with ⟨x, -, rfl⟩
            have hv_notU : x.val ∉ U₀ := fun h ↦ x.property (Finset.mem_union_left N₀ h)
            have hv_N₀ : x.val ∈ N₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notU, u, hu, huv⟩
            exact x.property (Finset.mem_union_right U₀ hv_N₀)
          · simp only [U, Fin.cases_zero, Fin.cases_succ] at hu hv
            rcases Finset.mem_map.mp hu with ⟨x, -, rfl⟩
            have hu_notU : x.val ∉ U₀ := fun h ↦ x.property (Finset.mem_union_left N₀ h)
            have hu_N₀ : x.val ∈ N₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_notU, v, hv, huv.symm⟩
            exact x.property (Finset.mem_union_right U₀ hu_N₀)
          · simp only [U, Fin.cases_succ] at hu hv
            rcases Finset.mem_map.mp hu with ⟨x, hxa, rfl⟩
            rcases Finset.mem_map.mp hv with ⟨y, hyb, rfl⟩
            have hne' : a' ≠ b' := fun h ↦ hab (congrArg Fin.succ h)
            exact hU'_anti a' b' hne' x hxa y hyb huv

/-! ### 3. Pure-`ℕ` Bipartite Bi-Expanders and Hall's Defect Theorem -/

private lemma two_mul_pow_le_succ_pow (r : ℕ) (hr : 1 ≤ r) : 2 * r ^ r ≤ (r + 1) ^ r := by
  have haux : ∀ k : ℕ, 1 ≤ k → r ^ k + k * r ^ (k - 1) ≤ (r + 1) ^ k := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero => simp
      | succ k' =>
        have h1 := ih (Nat.succ_pos k')
        have h2 : (r + 1) ^ (k' + 2) = (r + 1) ^ (k' + 1) * (r + 1) := pow_succ _ _
        have h3 : r ^ (k' + 2) = r ^ (k' + 1) * r := pow_succ _ _
        have h4 : r ^ (k' + 1) = r ^ k' * r := pow_succ _ _
        have h5 : (k' + 1) * r ^ k' * r = (k' + 1) * r ^ (k' + 1) := by rw [h4]; ring
        have h6 : (r ^ (k' + 1) + (k' + 1) * r ^ k') * (r + 1) ≤
            (r + 1) ^ (k' + 1) * (r + 1) := Nat.mul_le_mul_right (r + 1) h1
        rw [h2]
        have h7 : r ^ (k' + 2) + (k' + 2) * r ^ (k' + 1) ≤
            (r ^ (k' + 1) + (k' + 1) * r ^ k') * (r + 1) := by
          have : (r ^ (k' + 1) + (k' + 1) * r ^ k') * (r + 1) =
              r ^ (k' + 2) + (k' + 2) * r ^ (k' + 1) + (k' + 1) * r ^ k' := by
            rw [h3]; linarith
          omega
        exact h7.trans h6
  have h := haux r hr
  have hpow : r * r ^ (r - 1) = r ^ r := by
    calc r * r ^ (r - 1) = r ^ (r - 1) * r := mul_comm _ _
      _ = r ^ (r - 1 + 1) := (pow_succ _ _).symm
      _ = r ^ r := by rw [Nat.sub_add_cancel hr]
  omega

/-- **Bounded-Degree Bipartite Bi-Expanders**: for all `1 ≤ C₀, a₂` and `a₁ : ℕ`, there exists
`d_B ≥ 1` such that for every `N₁ ≥ 1` with `N₂ = C₀ * N₁`, there is a bipartite relation `B`
between `Fin N₁` and `Fin N₂` of maximum degree at most `d_B` on both sides such that every
`S ⊆ Fin N₁` with `N₁ ≤ a₁ * |S|` and every `T ⊆ Fin N₂` with `N₂ ≤ a₂ * |T|` share an edge of
`B`. -/
theorem exists_boundedDegree_bipartite_biexpander (C₀ a₁ a₂ : ℕ)
    (hC₀ : 1 ≤ C₀) (ha₂ : 1 ≤ a₂) :
    ∃ d_B : ℕ, 1 ≤ d_B ∧ ∀ N₁ : ℕ, 1 ≤ N₁ →
      let N₂ := C₀ * N₁
      ∃ B : Fin N₁ → Fin N₂ → Prop,
        (∀ u : Fin N₁, {v : Fin N₂ | B u v}.ncard ≤ d_B) ∧
        (∀ v : Fin N₂, {u : Fin N₁ | B u v}.ncard ≤ d_B) ∧
        ∀ (S : Finset (Fin N₁)) (T : Finset (Fin N₂)),
          N₁ ≤ a₁ * S.card → N₂ ≤ a₂ * T.card → ∃ u ∈ S, ∃ v ∈ T, B u v := by
  let r : ℕ := 4 * a₂ - 1
  have hr : 1 ≤ r := by omega
  have hr1 : r + 1 = 4 * a₂ := by omega
  let M : ℕ := r * (2 * a₁ * (C₀ + 1) + 1)
  have hM : 1 ≤ M := Nat.mul_pos hr (Nat.succ_pos _)
  let d_B : ℕ := 4 * a₂ * M
  have hd_B : 1 ≤ d_B := Nat.mul_pos (by omega) hM
  refine ⟨d_B, hd_B, fun N₁ hN₁ ↦ ?_⟩
  classical
  dsimp only
  let N₂ : ℕ := C₀ * N₁
  have hN₂ : 1 ≤ N₂ := Nat.mul_pos hC₀ hN₁
  let Ω := (Fin N₁ × Fin M) → Fin N₂
  let validPairs : Finset (Finset (Fin N₁) × Finset (Fin N₂)) :=
    Finset.univ.filter fun p ↦ N₁ ≤ a₁ * p.fst.card ∧ N₂ ≤ 4 * a₂ * p.snd.card
  let badFor : Finset (Fin N₁) × Finset (Fin N₂) → Finset Ω := fun p ↦
    Finset.univ.filter fun f : Ω ↦ ∀ u ∈ p.fst, ∀ i : Fin M, f (u, i) ∉ p.snd
  have hbad_bound : ∀ p ∈ validPairs,
      2 ^ (N₁ + N₂) * (badFor p).card < Fintype.card Ω := by
    intro p hp
    obtain ⟨hS, hT⟩ := (Finset.mem_filter.mp hp).right
    have hScard_pos : 1 ≤ p.fst.card := by nlinarith
    have hbad_card : (badFor p).card =
        (N₂ - p.snd.card) ^ (p.fst.card * M) * N₂ ^ ((N₁ - p.fst.card) * M) := by
      let dom₁ := {q : Fin N₁ × Fin M // q.fst ∈ p.fst}
      let dom₂ := {q : Fin N₁ × Fin M // q.fst ∉ p.fst}
      let cod₁ := {v : Fin N₂ // v ∉ p.snd}
      let e : badFor p ≃ (dom₁ → cod₁) × (dom₂ → Fin N₂) :=
        { toFun := fun f ↦
            (fun q ↦ ⟨f.val q.val, (Finset.mem_filter.mp f.property).right q.val.fst q.property
                q.val.snd⟩,
             fun q ↦ f.val q.val)
          invFun := fun g ↦
            ⟨fun q ↦ if hq : q.fst ∈ p.fst then (g.fst ⟨q, hq⟩).val else g.snd ⟨q, hq⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu i ↦ by
               dsimp only; simp only [hu, ↓reduceDIte]; exact (g.fst ⟨(u, i), hu⟩).property⟩⟩
          left_inv := fun f ↦ by
            apply Subtype.ext; funext q
            by_cases hq : q.fst ∈ p.fst <;> simp [hq]
          right_inv := fun g ↦ by
            apply Prod.ext
            · funext q; apply Subtype.ext; simp [q.property]
            · funext q; simp [q.property] }
      have hc_dom₁ : Fintype.card dom₁ = p.fst.card * M := by
        have e1 : dom₁ ≃ p.fst × Fin M :=
          ⟨fun q ↦ (⟨q.val.fst, q.property⟩, q.val.snd),
           fun q ↦ ⟨(q.fst.val, q.snd), q.fst.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_congr e1, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have hc_dom₂ : Fintype.card dom₂ = (N₁ - p.fst.card) * M := by
        have e2 : dom₂ ≃ {u : Fin N₁ // u ∉ p.fst} × Fin M :=
          ⟨fun q ↦ (⟨q.val.fst, q.property⟩, q.val.snd),
           fun q ↦ ⟨(q.fst.val, q.snd), q.fst.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [Fintype.card_congr e2, Fintype.card_prod, Fintype.card_fin]
        have hc : Fintype.card {u : Fin N₁ // u ∉ p.fst} = N₁ - p.fst.card := by
          rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
        rw [hc]
      have hc_cod₁ : Fintype.card cod₁ = N₂ - p.snd.card := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fun, hc_dom₁, hc_dom₂, hc_cod₁, Fintype.card_fin]
    have hΩ_card : Fintype.card Ω = N₂ ^ (p.fst.card * M) * N₂ ^ ((N₁ - p.fst.card) * M) := by
      have hle : p.fst.card ≤ N₁ := (Finset.card_le_univ p.fst).trans_eq (Fintype.card_fin _)
      rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, ← pow_add, ← Nat.add_mul, Nat.add_sub_of_le hle]
    rw [hbad_card, hΩ_card, ← mul_assoc]
    have htail_pos : 0 < N₂ ^ ((N₁ - p.fst.card) * M) := pow_pos hN₂ _
    refine Nat.mul_lt_mul_of_pos_right ?_ htail_pos
    by_cases hrem0 : N₂ - p.snd.card = 0
    · rw [hrem0, zero_pow (Nat.mul_pos hScard_pos hM).ne', mul_zero]
      exact pow_pos hN₂ _
    · have hrem_pos : 0 < (N₂ - p.snd.card) ^ (p.fst.card * M) :=
        Nat.pos_of_ne_zero (pow_ne_zero _ hrem0)
      have hstep : (r + 1) * (N₂ - p.snd.card) ≤ r * N₂ := by
        have hle : p.snd.card ≤ N₂ := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        have h1 : (r + 1) * (N₂ - p.snd.card) + (r + 1) * p.snd.card = (r + 1) * N₂ := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have h2 : N₂ ≤ (r + 1) * p.snd.card := by rwa [hr1]
        have h3 : (r + 1) * N₂ = r * N₂ + N₂ := by ring
        omega
      let t := (2 * a₁ * (C₀ + 1) + 1) * p.fst.card
      have hMt : p.fst.card * M = r * t := by dsimp only [M, t]; ring
      have hpow_step : (r + 1) ^ (r * t) * (N₂ - p.snd.card) ^ (r * t) ≤
          r ^ (r * t) * N₂ ^ (r * t) := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hstep _
      have h2r : 2 ^ t * r ^ (r * t) ≤ (r + 1) ^ (r * t) := by
        calc 2 ^ t * r ^ (r * t) = (2 * r ^ r) ^ t := by rw [mul_pow, ← pow_mul]
          _ ≤ ((r + 1) ^ r) ^ t := Nat.pow_le_pow_left (two_mul_pow_le_succ_pow r hr) t
          _ = (r + 1) ^ (r * t) := (pow_mul _ _ _).symm
      have h2_le : 2 ^ t * (N₂ - p.snd.card) ^ (p.fst.card * M) ≤ N₂ ^ (p.fst.card * M) := by
        rw [hMt]
        have hr_pos : 0 < r ^ (r * t) := pow_pos hr _
        have hmul : r ^ (r * t) * (2 ^ t * (N₂ - p.snd.card) ^ (r * t)) ≤
            r ^ (r * t) * N₂ ^ (r * t) := by
          calc r ^ (r * t) * (2 ^ t * (N₂ - p.snd.card) ^ (r * t))
              = (2 ^ t * r ^ (r * t)) * (N₂ - p.snd.card) ^ (r * t) := by ring
            _ ≤ (r + 1) ^ (r * t) * (N₂ - p.snd.card) ^ (r * t) :=
                Nat.mul_le_mul_right _ h2r
            _ ≤ r ^ (r * t) * N₂ ^ (r * t) := hpow_step
        exact Nat.le_of_mul_le_mul_left hmul hr_pos
      have ht_gt : N₁ + N₂ < t := by
        dsimp only [t, N₂]
        have h1 : N₁ + C₀ * N₁ = (C₀ + 1) * N₁ := by ring
        have h2 : (C₀ + 1) * N₁ ≤ (C₀ + 1) * (a₁ * p.fst.card) := Nat.mul_le_mul_left _ hS
        nlinarith
      have h2_lt : 2 ^ (N₁ + N₂) < 2 ^ t := Nat.pow_lt_pow_right (by omega) ht_gt
      exact (Nat.mul_lt_mul_of_pos_right h2_lt hrem_pos).trans_le h2_le
  have hvalid_card : validPairs.card ≤ 2 ^ (N₁ + N₂) := by
    calc validPairs.card ≤ Fintype.card (Finset (Fin N₁) × Finset (Fin N₂)) := Finset.card_le_univ _
      _ = 2 ^ N₁ * 2 ^ N₂ := by
          rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_finset,
            Fintype.card_fin, Fintype.card_fin]
      _ = 2 ^ (N₁ + N₂) := (pow_add 2 N₁ N₂).symm
  have hunion_lt : (validPairs.biUnion badFor).card < Fintype.card Ω := by
    have hsum_le : (validPairs.biUnion badFor).card ≤ ∑ p ∈ validPairs, (badFor p).card :=
      Finset.card_biUnion_le
    by_cases hve : validPairs = ∅
    · rw [hve, Finset.biUnion_empty, Finset.card_empty]
      exact Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨0, hN₂⟩⟩
    · have hv_ne : validPairs.Nonempty := Finset.ne_empty_iff_nonempty.mp hve
      have hmul_lt : 2 ^ (N₁ + N₂) * (∑ p ∈ validPairs, (badFor p).card) <
          validPairs.card * Fintype.card Ω := by
        rw [Finset.mul_sum]
        have hc : validPairs.card * Fintype.card Ω = ∑ _p ∈ validPairs, Fintype.card Ω := by simp
        rw [hc]
        exact Finset.sum_lt_sum_of_nonempty hv_ne hbad_bound
      have hmul_le : validPairs.card * Fintype.card Ω ≤ 2 ^ (N₁ + N₂) * Fintype.card Ω :=
        Nat.mul_le_mul_right _ hvalid_card
      exact hsum_le.trans_lt (Nat.lt_of_mul_lt_mul_left (hmul_lt.trans_le hmul_le))
  have hex_good : (Finset.univ \ validPairs.biUnion badFor).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨f, hf⟩ := hex_good
  have hf_good : ∀ p ∈ validPairs, ∃ u ∈ p.fst, ∃ i : Fin M, f (u, i) ∈ p.snd := by
    intro p hp
    have hnot : f ∉ badFor p := fun h ↦
      (Finset.mem_sdiff.mp hf).right (Finset.mem_biUnion.mpr ⟨p, hp, h⟩)
    have h1 := Finset.mem_filter.not.mp hnot
    push Not at h1
    exact h1 (Finset.mem_univ f)
  let degf : Fin N₂ → ℕ := fun v ↦ (Finset.univ.filter fun q : Fin N₁ × Fin M ↦ f q = v).card
  let Bad : Finset (Fin N₂) := Finset.univ.filter fun v ↦ d_B < degf v
  have hBad_card : 4 * a₂ * Bad.card ≤ N₂ := by
    have hsum : ∑ v : Fin N₂, degf v = N₁ * M := by
      have h1 := (Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)).symm
      simpa [degf, Fintype.card_prod, Fintype.card_fin] using h1
    have h1 : Bad.card * d_B ≤ ∑ v ∈ Bad, degf v := by
      calc Bad.card * d_B = ∑ _v ∈ Bad, d_B := by simp
        _ ≤ ∑ v ∈ Bad, degf v := Finset.sum_le_sum fun v hv ↦
            Nat.le_of_lt (Finset.mem_filter.mp hv).right
    have h2 : ∑ v ∈ Bad, degf v ≤ N₁ * M := by
      rw [← hsum]; exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have h3 : Bad.card * (4 * a₂ * M) ≤ N₂ * M := by
      have hN12 : N₁ ≤ N₂ := Nat.le_mul_of_pos_left N₁ hC₀
      exact (h1.trans h2).trans (Nat.mul_le_mul_right M hN12)
    have h4 : (4 * a₂ * Bad.card) * M ≤ N₂ * M := by linarith
    exact Nat.le_of_mul_le_mul_right h4 hM
  let B : Fin N₁ → Fin N₂ → Prop := fun u v ↦ (∃ i : Fin M, f (u, i) = v) ∧ v ∉ Bad
  refine ⟨B, ?_, ?_, ?_⟩
  · intro u
    have hsub : {v : Fin N₂ | B u v} ⊆ Set.range (fun i : Fin M ↦ f (u, i)) := by
      rintro v ⟨⟨i, rfl⟩, -⟩; exact ⟨i, rfl⟩
    calc {v : Fin N₂ | B u v}.ncard
        ≤ (Set.range (fun i : Fin M ↦ f (u, i))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ M := by
          have h1 := Set.ncard_image_le (f := fun i : Fin M ↦ f (u, i)) (s := Set.univ)
            (Set.toFinite _)
          simpa [Set.image_univ] using h1
      _ ≤ d_B := by dsimp only [d_B]; nlinarith
  · intro v
    by_cases hv : v ∈ Bad
    · have hemp : {u : Fin N₁ | B u v} = ∅ := by ext u; simp [B, hv]
      rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
    · have hle : degf v ≤ d_B := Nat.le_of_not_lt fun h ↦ hv (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩)
      have hsub : Finset.univ.filter (fun u : Fin N₁ ↦ B u v) ⊆
          (Finset.univ.filter fun q : Fin N₁ × Fin M ↦ f q = v).image Prod.fst := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).right with ⟨⟨i, hi⟩, -⟩
        exact Finset.mem_image.mpr ⟨(u, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
      have hnc : {u : Fin N₁ | B u v}.ncard =
          (Finset.univ.filter (fun u : Fin N₁ ↦ B u v)).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp
      rw [hnc]
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hle
  · intro S T hS hT
    let T' : Finset (Fin N₂) := T \ Bad
    have hT'_card : N₂ ≤ 4 * a₂ * T'.card := by
      have h1 : T.card ≤ T'.card + Bad.card := by
        have hsub : T ⊆ T' ∪ Bad := fun x hx ↦ by
          by_cases hxB : x ∈ Bad
          · exact Finset.mem_union_right _ hxB
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hxB⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : 4 * a₂ * T.card ≤ 4 * a₂ * T'.card + 4 * a₂ * Bad.card := by
        have := Nat.mul_le_mul_left (4 * a₂) h1
        rw [Nat.mul_add] at this
        exact this
      have h3 : 4 * N₂ ≤ 4 * a₂ * T.card := by
        dsimp only [N₂]; linarith [Nat.mul_le_mul_left 4 hT]
      omega
    have hmem : (S, T') ∈ validPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, hT'_card⟩
    obtain ⟨u, huS, i, hfi⟩ := hf_good (S, T') hmem
    exact ⟨u, huS, f (u, i), (Finset.mem_sdiff.mp hfi).left, ⟨i, rfl⟩,
      (Finset.mem_sdiff.mp hfi).right⟩

/-- **Hall's Defect Matching Theorem**: for finite types `L` and `R`, a relation `E : L → R → Prop`,
and defect `d : ℕ`, if every `S : Finset L` satisfies `|S| ≤ |N_E(S)| + d`, then there exists
`L' : Finset L` with `|L| - |L'| ≤ d` and an injection `φ : L' → R` satisfying `E u (φ u)` for
all `u ∈ L'`. -/
theorem exists_hall_defect_matching {L R : Type*} [Fintype L] [Finite R]
    (E : L → R → Prop) (d : ℕ)
    (hhall : ∀ S : Finset L, S.card ≤ {v : R | ∃ u ∈ S, E u v}.ncard + d) :
    ∃ (L' : Finset L) (φ : L' → R),
      Fintype.card L - L'.card ≤ d ∧
      Function.Injective φ ∧
      ∀ u : L', E u.val (φ u) := by
  classical
  cases nonempty_fintype R
  let E' : L → R ⊕ Fin d → Prop := fun u y ↦
    match y with
    | .inl v => E u v
    | .inr _ => True
  have hcond : ∀ S : Finset L,
      S.card ≤ (Finset.univ.filter fun y : R ⊕ Fin d ↦ ∃ u ∈ S, E' u y).card := by
    intro S
    by_cases hSe : S = ∅
    · subst hSe; simp
    · obtain ⟨u₀, hu₀⟩ := Finset.ne_empty_iff_nonempty.mp hSe
      let imgR : Finset R := Finset.univ.filter fun v : R ↦ ∃ u ∈ S, E u v
      have hcard_eq : (Finset.univ.filter fun y : R ⊕ Fin d ↦ ∃ u ∈ S, E' u y).card =
          imgR.card + d := by
        have hsplit : (Finset.univ.filter fun y : R ⊕ Fin d ↦ ∃ u ∈ S, E' u y) =
            imgR.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            (Finset.univ : Finset (Fin d)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (v | j)
          · simp [imgR, E']
          · constructor
            · intro _
              exact Finset.mem_union_right _
                (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
            · intro _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u₀, hu₀, trivial⟩
        rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map,
          Finset.card_univ, Fintype.card_fin]
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_map.mp hy1 with ⟨_, -, rfl⟩
        rcases Finset.mem_map.mp hy2 with ⟨_, -, h⟩
        exact Sum.inl_ne_inr h.symm
      have hnc : imgR.card = {v : R | ∃ u ∈ S, E u v}.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [imgR]
      rw [hcard_eq, hnc]
      exact hhall S
  obtain ⟨g, hg_inj, hg_rel⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective E').mp hcond
  let L' : Finset L := Finset.univ.filter fun u ↦ ∃ v : R, g u = Sum.inl v
  let bad : Finset L := Finset.univ \ L'
  have hbad_le : bad.card ≤ d := by
    have hinj : ∀ u ∈ bad, ∃ j : Fin d, g u = Sum.inr j := by
      intro u hu
      cases hgu : g u with
      | inl v =>
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hgu⟩)
          (Finset.mem_sdiff.mp hu).right
      | inr j => exact ⟨j, rfl⟩
    let toFin : bad → Fin d := fun u ↦ Classical.choose (hinj u.val u.property)
    have htoFin_eq : ∀ u : bad, g u.val = Sum.inr (toFin u) := fun u ↦
      Classical.choose_spec (hinj u.val u.property)
    have htoFin_inj : Function.Injective toFin := by
      intro a b hab
      apply Subtype.ext
      apply hg_inj
      rw [htoFin_eq a, htoFin_eq b, hab]
    have hc := Fintype.card_le_of_injective toFin htoFin_inj
    simpa [Fintype.card_coe, Fintype.card_fin] using hc
  have hdiff : Fintype.card L - L'.card ≤ d := by
    have h1 : bad.card = Fintype.card L - L'.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  let φ : L' → R := fun u ↦ Classical.choose (Finset.mem_filter.mp u.property).right
  have hφ_eq : ∀ u : L', g u.val = Sum.inl (φ u) := fun u ↦
    Classical.choose_spec (Finset.mem_filter.mp u.property).right
  refine ⟨L', φ, hdiff, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    exact hg_inj ((hφ_eq a).trans (by rw [hab, ← hφ_eq b]))
  · intro u
    have hrel := hg_rel u.val
    rw [hφ_eq u] at hrel
    exact hrel

end

end PaperLib.SimpleGraph
