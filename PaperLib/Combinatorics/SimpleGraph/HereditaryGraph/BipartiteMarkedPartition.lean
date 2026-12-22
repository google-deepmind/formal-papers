module

public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteStarCovering
public import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.BipartiteJoinTemplate

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Bipartite Forward $d$-Join Templates and Marked-Vertex Partitions

Foundational library for one-sided forward $d$-join templates
(`PaperLib.BipartiteGraph.ForwardJoinTemplate`), marked and unmarked vertex sets (`markedTop`,
`markedBot`), restriction of forward templates and $q$-part subdivisions to unmarked vertices
yielding full two-sided `PaperLib.BipartiteGraph.JoinTemplate` and
`PaperLib.BipartiteGraph.RefinedJoinTemplate` structures, trace-slice cardinality bounds
($n k d^2$), and $3 n k d^2$-part partitions of marked vertex sets into $2\Lambda_s$-free (and
$2\varUpsilon_s$-free) induced bipartite subgraphs. All results use standard Lean axioms.

## Main definitions

- `PaperLib.BipartiteGraph.ForwardJoinTemplate`: one-sided forward $d$-join templates.
- `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedTop`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedBot`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedTop`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedBot`: marked and unmarked vertex sets.
- `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedJoinTemplate`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedRefinedJoinTemplate`: restriction of forward
  templates and $q$-part refinements to unmarked vertices.

## Main results

- `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_nLambda_two_iff`,
  `PaperLib.BipartiteGraph.isInducedSubgraphFree_compl_nUpsilon_two_iff`: complement
  characterizations of $2\Lambda_s$-freeness and $2\varUpsilon_s$-freeness.
- `PaperLib.BipartiteGraph.JoinTemplate.toForwardJoinTemplate`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.monoNat`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.induce`: basic operations on forward templates.
- `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedTop_zero`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedBot_zero`: vanishing of marked sets at
  $d = 0$.
- `PaperLib.BipartiteGraph.exists_marked_partition_of_monotone_prefix`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.ncard_markedTop_trace_le`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.ncard_markedBot_trace_le`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.ncard_markedTop_le`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.ncard_markedBot_le`: trace-slice and marked-set
  bounds.
- `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedTop_partition_of_top_dJoined`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedTop_partition`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedTop_partition_two_mul_add_one`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedBot_partition_of_bot_dCoJoined`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedBot_partition`,
  `PaperLib.BipartiteGraph.ForwardJoinTemplate.exists_markedBot_partition_two_mul_add_one`:
  $3 n k d^2$-part partitions of marked vertex sets.

## References

- A. Atminas, *Discrete Mathematics* **345** (2022), 113089, `doi:10.1016/j.disc.2022.113089`.
-/

public section

namespace PaperLib.BipartiteGraph

open _root_.BipartiteGraph

section PrivateHelpers

variable {A B : Type*}

private lemma iUnion_ite_eq_biUnion {ι α : Type*} (p : ι → Prop) [DecidablePred p]
    (f : ι → Set α) : (⋃ h : ι, if p h then f h else ∅) = ⋃ (h : ι) (_ : p h), f h := by
  ext x; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨h, hx⟩ ↦ by split_ifs at hx with hp; exacts [⟨h, hp, hx⟩, False.elim hx],
    fun ⟨h, hp, hx⟩ ↦ ⟨h, by simp [hp, hx]⟩⟩

private lemma exists_embedding_fin_of_le_ncard [Finite B] {S : Set B} {s : ℕ} (hs : s ≤ S.ncard) :
    ∃ e : Fin s ↪ B, ∀ j, e j ∈ S := by
  have hF : Fintype S := Fintype.ofFinite S
  have hcard : s ≤ Fintype.card S := by simpa [Set.ncard, Nat.card_eq_fintype_card] using hs
  let e0 : Fin s ↪ S := (Fin.castLEEmb hcard).trans (Fintype.equivFin S).symm.toEmbedding
  exact ⟨e0.trans (Function.Embedding.subtype _), fun j ↦ (e0 j).property⟩

private lemma le_ncard_of_injective_fin [Finite B] {S : Set B} {s : ℕ} (e : Fin s → B)
    (hinj : Function.Injective e) (he : ∀ j, e j ∈ S) : s ≤ S.ncard := by
  have hsub : Set.range e ⊆ S := by rintro _ ⟨j, rfl⟩; exact he j
  calc s = (Set.univ : Set (Fin s)).ncard := by simp
    _ = (e '' Set.univ).ncard := (Set.ncard_image_of_injective Set.univ hinj).symm
    _ ≤ S.ncard := Set.ncard_le_ncard (by simpa using hsub)

private lemma exists_maximal_of_le {α : Type*} (P : α → Prop) (f : α → ℕ) (ub : ℕ)
    (hub : ∀ x, P x → f x ≤ ub) {x₀ : α} (hx₀ : P x₀) :
    ∃ x, P x ∧ ∀ y, P y → f y ≤ f x := by
  suffices ∀ d x₀, P x₀ → ub - f x₀ ≤ d → ∃ x, P x ∧ ∀ y, P y → f y ≤ f x from
    this (ub - f x₀) x₀ hx₀ le_rfl
  intro d; induction d with
  | zero => intro x₀ hx₀ hd; exact ⟨x₀, hx₀, fun y hy ↦ by have := hub y hy; omega⟩
  | succ d ih =>
    intro x₀ hx₀ hd
    by_cases hmax : ∀ y, P y → f y ≤ f x₀
    · exact ⟨x₀, hx₀, hmax⟩
    · push Not at hmax; rcases hmax with ⟨x₁, hx₁, hlt⟩
      have := hub x₁ hx₁; exact ih x₁ hx₁ (by omega)

private lemma exists_max_on_nonempty {α : Type*} [Finite α] (f : α → ℕ) {M : Set α}
    (hM : M.Nonempty) : ∃ v₀ ∈ M, ∀ w ∈ M, f w ≤ f v₀ := by
  rcases hM with ⟨x₀, hx₀⟩
  obtain ⟨v₀, hv₀M, hv₀_max⟩ := exists_maximal_of_le (fun v ↦ v ∈ M)
    (fun v ↦ {w ∈ M | f w ≤ f v}.ncard) M.ncard
    (fun _ _ ↦ Set.ncard_le_ncard (fun _ h ↦ h.1)) hx₀
  refine ⟨v₀, hv₀M, fun w₀ hw₀ ↦ ?_⟩
  by_contra! hlt
  have h_sub : insert w₀ {w ∈ M | f w ≤ f v₀} ⊆ {w ∈ M | f w ≤ f w₀} := fun w hw ↦ by
    rcases Set.mem_insert_iff.mp hw with rfl | ⟨hwM, hwle⟩
    · exact ⟨hw₀, le_rfl⟩
    · exact ⟨hwM, hwle.trans hlt.le⟩
  have h_notMem : w₀ ∉ {w ∈ M | f w ≤ f v₀} := fun h ↦ by have := h.2; omega
  have h_card := (Set.ncard_insert_of_notMem h_notMem).symm.le.trans (Set.ncard_le_ncard h_sub)
  have h_le := hv₀_max w₀ hw₀
  omega

private lemma ncard_iUnion_fin_le {α : Type*} {r c : ℕ} (F : Fin r → Set α)
    (hF : ∀ i, (F i).ncard ≤ c) : (⋃ i : Fin r, F i).ncard ≤ c * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h_eq : (⋃ i : Fin (r + 1), F i) = F 0 ∪ ⋃ i : Fin r, F i.succ := by
      ext; simp [Fin.exists_fin_succ]
    rw [h_eq]
    calc (F 0 ∪ ⋃ i : Fin r, F i.succ).ncard
        ≤ (F 0).ncard + (⋃ i : Fin r, F i.succ).ncard := Set.ncard_union_le _ _
      _ ≤ c + c * r := Nat.add_le_add (hF 0) (ih (fun i ↦ F i.succ) (fun i ↦ hF i.succ))
      _ = c * (r + 1) := by rw [Nat.add_comm, ← Nat.mul_succ]

private lemma exists_disjoint_interval_partition {α : Type*} [Finite α] (j i : α → ℕ) (c : ℕ)
    (M : Set α) (hji : ∀ v ∈ M, j v ≤ i v)
    (hcap : ∀ l : ℕ, {v ∈ M | j v ≤ l ∧ l ≤ i v}.ncard ≤ c) :
    ∃ P : Fin c → Set α,
      Pairwise (fun s t ↦ Disjoint (P s) (P t)) ∧ (⋃ s : Fin c, P s) = M ∧
      ∀ (s : Fin c) (u v : α), u ∈ P s → v ∈ P s → u ≠ v → i u < j v ∨ i v < j u := by
  suffices ∀ (m : ℕ) (M : Set α), M.ncard = m → (∀ v ∈ M, j v ≤ i v) →
      (∀ l : ℕ, {v ∈ M | j v ≤ l ∧ l ≤ i v}.ncard ≤ c) →
      ∃ P : Fin c → Set α, Pairwise (fun s t ↦ Disjoint (P s) (P t)) ∧ (⋃ s : Fin c, P s) = M ∧
        ∀ (s : Fin c) (u v : α), u ∈ P s → v ∈ P s → u ≠ v → i u < j v ∨ i v < j u from
    this M.ncard M rfl hji hcap
  intro m; induction m with
  | zero =>
    intro M hM _ _; rw [Set.ncard_eq_zero] at hM; subst hM
    exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ disjoint_bot_left, by simp, fun _ _ _ hu ↦ False.elim hu⟩
  | succ m ih =>
    intro M hM hji hcap
    have hM_ne : M.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨v₀, hv₀M, hv₀_max⟩ := exists_max_on_nonempty j hM_ne
    have hM₀_card : (M \ {v₀}).ncard = m := by
      have := Set.ncard_sdiff_singleton_add_one hv₀M; omega
    have hM₀_sub : M \ {v₀} ⊆ M := Set.sdiff_subset
    have hcap₀ : ∀ l : ℕ, {v ∈ M \ {v₀} | j v ≤ l ∧ l ≤ i v}.ncard ≤ c := fun l ↦ by
      refine (Set.ncard_le_ncard ?_).trans (hcap l); exact fun _ hv ↦ ⟨hM₀_sub hv.1, hv.2⟩
    obtain ⟨P₀, hP₀_disj, hP₀_union, hP₀_sep⟩ :=
      ih (M \ {v₀}) hM₀_card (fun v hv ↦ hji v (hM₀_sub hv)) hcap₀
    have h_exists_bag : ∃ s₀ : Fin c, ∀ w ∈ P₀ s₀, i w < j v₀ ∨ i v₀ < j w := by
      by_contra! h_all
      choose w hw_mem hw_ov using h_all
      have hw_M₀ : ∀ s : Fin c, w s ∈ M \ {v₀} := fun s ↦
        hP₀_union ▸ Set.mem_iUnion.mpr ⟨s, hw_mem s⟩
      have hw_inj : Function.Injective w := fun s₁ s₂ heq ↦ by
        by_contra hne; exact Set.disjoint_left.mp (hP₀_disj hne) (hw_mem s₁) (heq ▸ hw_mem s₂)
      let T : Set α := {v ∈ M | j v ≤ j v₀ ∧ j v₀ ≤ i v}
      have hv₀_not_range : v₀ ∉ Set.range w := by rintro ⟨s, rfl⟩; exact (hw_M₀ s).2 rfl
      have h_sub : insert v₀ (Set.range w) ⊆ T := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | ⟨s, rfl⟩
        · exact ⟨hv₀M, le_rfl, hji x hv₀M⟩
        · exact ⟨(hw_M₀ s).1, hv₀_max (w s) (hw_M₀ s).1, (hw_ov s).1⟩
      have h_ins_card : (insert v₀ (Set.range w)).ncard = c + 1 := by
        rw [Set.ncard_insert_of_notMem hv₀_not_range, ← Set.image_univ,
          Set.ncard_image_of_injective Set.univ hw_inj, Set.ncard_univ, Nat.card_fin]
      have h_le : c + 1 ≤ c :=
        h_ins_card.symm.le.trans ((Set.ncard_le_ncard h_sub).trans (hcap (j v₀)))
      omega
    rcases h_exists_bag with ⟨s₀, hs₀⟩
    let P : Fin c → Set α := fun s ↦ if s = s₀ then insert v₀ (P₀ s₀) else P₀ s
    refine ⟨P, fun s₁ s₂ hne ↦ ?_, ?_, fun s u v hu hv huv ↦ ?_⟩
    · dsimp [P]
      have hv₀_not_P₀ : ∀ s, v₀ ∉ P₀ s := fun s hv ↦
        (hP₀_union ▸ Set.mem_iUnion.mpr ⟨s, hv⟩).2 rfl
      split_ifs with h₁ h₂ h₂
      · exact False.elim (hne (h₁.trans h₂.symm))
      · exact Set.disjoint_insert_left.mpr ⟨hv₀_not_P₀ s₂, h₁ ▸ hP₀_disj hne⟩
      · exact Set.disjoint_insert_right.mpr ⟨hv₀_not_P₀ s₁, h₂ ▸ hP₀_disj hne⟩
      · exact hP₀_disj hne
    · ext x; simp only [Set.mem_iUnion, P]
      constructor
      · rintro ⟨s, hs⟩; split_ifs at hs with h_eq
        · rcases Set.mem_insert_iff.mp hs with rfl | hx
          · exact hv₀M
          · exact hM₀_sub (hP₀_union ▸ Set.mem_iUnion.mpr ⟨s₀, hx⟩)
        · exact hM₀_sub (hP₀_union ▸ Set.mem_iUnion.mpr ⟨s, hs⟩)
      · intro hxM
        by_cases hxv : x = v₀
        · subst hxv; exact ⟨s₀, by simp⟩
        · have hxM₀ : x ∈ M \ {v₀} := ⟨hxM, hxv⟩
          rw [← hP₀_union] at hxM₀
          rcases Set.mem_iUnion.mp hxM₀ with ⟨s, hs⟩
          by_cases hs₀_eq : s = s₀
          · subst hs₀_eq; exact ⟨s, by simp [hs]⟩
          · exact ⟨s, by simp [hs₀_eq, hs]⟩
    · dsimp [P] at hu hv; split_ifs at hu hv with hs
      · rcases Set.mem_insert_iff.mp hu with rfl | hu' <;>
          rcases Set.mem_insert_iff.mp hv with rfl | hv'
        · exact False.elim (huv rfl)
        · exact (hs₀ v hv').symm
        · exact hs₀ u hu'
        · exact hP₀_sep s₀ u v hu' hv' huv
      · exact hP₀_sep s u v hu hv huv

private lemma exists_gap_three_subpartition {α : Type*} [Finite α] (j i : α → ℕ)
    (S : Set α) (hji : ∀ v ∈ S, j v ≤ i v)
    (hsep : ∀ (u v : α), u ∈ S → v ∈ S → u ≠ v → i u < j v ∨ i v < j u) :
    ∃ Q : Fin 3 → Set α,
      Pairwise (fun r₁ r₂ ↦ Disjoint (Q r₁) (Q r₂)) ∧ (⋃ r : Fin 3, Q r) = S ∧
      ∀ (r : Fin 3) (u v : α), u ∈ Q r → v ∈ Q r → u ≠ v → i u + 3 ≤ j v ∨ i v + 3 ≤ j u := by
  let rk : α → ℕ := fun u ↦ {w ∈ S | i w < i u}.ncard
  let Q : Fin 3 → Set α := fun r ↦ {u ∈ S | rk u % 3 = r.val}
  refine ⟨Q, fun _ _ hne ↦ Set.disjoint_left.mpr
      (fun _ hu₁ hu₂ ↦ hne (Fin.ext (hu₁.2.symm.trans hu₂.2))), ?_, ?_⟩
  · ext u; simp only [Set.mem_iUnion, Q, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun huS ↦ ⟨⟨rk u % 3, Nat.mod_lt _ (by decide)⟩, huS, rfl⟩⟩
  · intro r u v ⟨huS, hur⟩ ⟨hvS, hvr⟩ huv
    have h_step : ∀ a b : α, a ∈ S → b ∈ S → rk a % 3 = rk b % 3 → i a < j b →
        i a + 3 ≤ j b := by
      intro a b haS hbS hmod hab
      have hab_i : i a < i b := lt_of_lt_of_le hab (hji b hbS)
      let L_a : Set α := {w ∈ S | i w < i a}
      let L_b : Set α := {w ∈ S | i w < i b}
      let B_ab : Set α := {w ∈ S | i a < i w ∧ i w < i b}
      have ha_not_La : a ∉ L_a := fun h ↦ Nat.lt_irrefl _ h.2
      have h_disj : Disjoint (insert a L_a) B_ab := Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
        rcases Set.mem_insert_iff.mp hw₁ with rfl | hwLa
        · exact Nat.lt_irrefl _ hw₂.2.1
        · exact absurd (hwLa.2.trans hw₂.2.1) (Nat.lt_irrefl _)
      have h_union : L_b = insert a L_a ∪ B_ab := by
        ext w; simp only [L_a, L_b, B_ab, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff]
        constructor
        · intro ⟨hwS, hw_lt⟩
          by_cases hwa : w = a
          · exact Or.inl (Or.inl hwa)
          · rcases hsep w a hwS haS hwa with h_lt | h_gt
            · exact Or.inl (Or.inr ⟨hwS, lt_of_lt_of_le h_lt (hji a haS)⟩)
            · exact Or.inr ⟨hwS, lt_of_lt_of_le h_gt (hji w hwS), hw_lt⟩
        · rintro ((rfl | ⟨hwS, hw_lt⟩) | ⟨hwS, _, hw_lt⟩)
          · exact ⟨haS, hab_i⟩
          · exact ⟨hwS, hw_lt.trans hab_i⟩
          · exact ⟨hwS, hw_lt⟩
      have hrk_eq : rk b = (rk a + 1) + B_ab.ncard := by
        dsimp [rk]; change L_b.ncard = (L_a.ncard + 1) + B_ab.ncard
        rw [h_union, Set.ncard_union_eq h_disj, Set.ncard_insert_of_notMem ha_not_La]
      obtain ⟨e, he⟩ := exists_embedding_fin_of_le_ncard (by omega : 2 ≤ B_ab.ncard)
      have hw₁ := he 0; have hw₂ := he 1
      have hw_ne : e 0 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
      have hw₁_lt_jb : i (e 0) < j b := by
        rcases hsep (e 0) b hw₁.1 hbS (fun h ↦ Nat.lt_irrefl _ (h ▸ hw₁.2.2)) with h_lt | h_gt
        · exact h_lt
        · have := hji (e 0) hw₁.1; have := hw₁.2.2; omega
      have hw₂_lt_jb : i (e 1) < j b := by
        rcases hsep (e 1) b hw₂.1 hbS (fun h ↦ Nat.lt_irrefl _ (h ▸ hw₂.2.2)) with h_lt | h_gt
        · exact h_lt
        · have := hji (e 1) hw₂.1; have := hw₂.2.2; omega
      have hi_ne : i (e 0) ≠ i (e 1) := by
        rcases hsep (e 0) (e 1) hw₁.1 hw₂.1 hw_ne with h_lt | h_gt
        · exact ne_of_lt (lt_of_lt_of_le h_lt (hji (e 1) hw₂.1))
        · exact ne_of_gt (lt_of_lt_of_le h_gt (hji (e 0) hw₁.1))
      have h1 := hw₁.2.1; have h2 := hw₂.2.1; omega
    rcases hsep u v huS hvS huv with h_uv | h_vu
    · exact Or.inl (h_step u v huS hvS (hur.trans hvr.symm) h_uv)
    · exact Or.inr (h_step v u hvS huS (hvr.trans hur.symm) h_vu)

private lemma exists_gap_three_interval_partition {α : Type*} [Finite α] (j i : α → ℕ) (c : ℕ)
    (M : Set α) (hji : ∀ v ∈ M, j v ≤ i v)
    (hcap : ∀ l : ℕ, {v ∈ M | j v ≤ l ∧ l ≤ i v}.ncard ≤ c) :
    ∃ R : Fin (3 * c) → Set α,
      Pairwise (fun s t ↦ Disjoint (R s) (R t)) ∧ (⋃ s : Fin (3 * c), R s) = M ∧
      ∀ (s : Fin (3 * c)) (u v : α), u ∈ R s → v ∈ R s → u ≠ v →
        i u + 3 ≤ j v ∨ i v + 3 ≤ j u := by
  obtain ⟨P, hP_disj, hP_union, hP_sep⟩ := exists_disjoint_interval_partition j i c M hji hcap
  have hP_sub : ∀ s : Fin c, P s ⊆ M := fun s ↦ hP_union ▸ Set.subset_iUnion P s
  choose Q hQ_disj hQ_union hQ_sep using fun s : Fin c ↦
    exists_gap_three_subpartition j i (P s) (fun v hv ↦ hji v (hP_sub s hv)) (hP_sep s)
  let e : Fin (3 * c) ≃ Fin 3 × Fin c := finProdFinEquiv.symm
  refine ⟨fun idx ↦ Q (e idx).2 (e idx).1, fun idx₁ idx₂ hne ↦ ?_, ?_,
    fun idx u v hu hv huv ↦ hQ_sep (e idx).2 (e idx).1 u v hu hv huv⟩
  · dsimp
    have h_pair_ne : e idx₁ ≠ e idx₂ := e.injective.ne hne
    by_cases hs : (e idx₁).2 = (e idx₂).2
    · rw [hs]; exact hQ_disj (e idx₂).2 (fun hr ↦ h_pair_ne (Prod.ext hr hs))
    · exact Set.disjoint_of_subset
        (hQ_union (e idx₁).2 ▸ Set.subset_iUnion (Q (e idx₁).2) (e idx₁).1)
        (hQ_union (e idx₂).2 ▸ Set.subset_iUnion (Q (e idx₂).2) (e idx₂).1) (hP_disj hs)
  · ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨idx, hx⟩ ↦
      hP_sub (e idx).2 (hQ_union (e idx).2 ▸ Set.mem_iUnion.mpr ⟨(e idx).1, hx⟩), fun hxM ↦ ?_⟩
    rcases Set.mem_iUnion.mp (hP_union.symm ▸ hxM) with ⟨s, hxs⟩
    rcases Set.mem_iUnion.mp ((hQ_union s).symm ▸ hxs) with ⟨r, hxr⟩
    exact ⟨e.symm (r, s), by simp [hxr]⟩

private lemma isInducedSubgraphFree_nLambda_two_of_min_sdiff_lt [Finite B]
    {G : BipartiteGraph A B} {s : ℕ} {M' : Set A}
    (h : ∀ u ∈ M', ∀ v ∈ M', u ≠ v →
      (G.topNeighborSet u \ G.topNeighborSet v).ncard < s ∨
      (G.topNeighborSet v \ G.topNeighborSet u).ncard < s) :
    (G.induce M' Set.univ).IsInducedSubgraphFree (nLambda 2 s) := by
  rintro ⟨f⟩
  have hu₀ : (f.topEmbedding (0, ())).val ∈ M' := (f.topEmbedding (0, ())).property
  have hu₁ : (f.topEmbedding (1, ())).val ∈ M' := (f.topEmbedding (1, ())).property
  have hne : (f.topEmbedding (0, ())).val ≠ (f.topEmbedding (1, ())).val := fun heq ↦
    absurd (congrArg Prod.fst (f.topEmbedding.injective (Subtype.ext heq))) (by decide)
  have h_ge : ∀ (r₁ r₂ : Fin 2), r₁ ≠ r₂ →
      s ≤ (G.topNeighborSet (f.topEmbedding (r₁, ())).val \
        G.topNeighborSet (f.topEmbedding (r₂, ())).val).ncard := fun r₁ r₂ hr ↦
    le_ncard_of_injective_fin (fun l ↦ (f.botEmbedding (r₁, l)).val)
      (fun _ _ heq ↦ congrArg Prod.snd (f.botEmbedding.injective (Subtype.ext heq)))
      (fun l ↦ ⟨(f.map_rel_iff (a := (r₁, ())) (b := (r₁, l))).mpr (by simp [nLambda_adj]),
        fun h2 ↦ by
          have h3 := (f.map_rel_iff (a := (r₂, ())) (b := (r₁, l))).mp h2
          simp [nLambda_adj, hr.symm] at h3⟩)
  have h01 := h_ge 0 1 (by decide)
  have h10 := h_ge 1 0 (by decide)
  rcases h _ hu₀ _ hu₁ hne with hlt | hlt <;> omega

private def complNLambdaTwoIso (s : ℕ) : (nLambda 2 s).compl.Iso (nLambda 2 s) where
  topEquiv := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl Unit)
  botEquiv := Equiv.refl (Fin 2 × Fin s)
  map_rel_iff' {p q} := by
    rcases p with ⟨i, ⟨⟩⟩; rcases q with ⟨j, _⟩; fin_cases i <;> fin_cases j <;> simp

private def complNUpsilonTwoIso (s : ℕ) : (nUpsilon 2 s).compl.Iso (nUpsilon 2 s) where
  topEquiv := Equiv.refl (Fin 2 × Fin s)
  botEquiv := Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl Unit)
  map_rel_iff' {p q} := by
    rcases p with ⟨i, _⟩; rcases q with ⟨j, ⟨⟩⟩; fin_cases i <;> fin_cases j <;> simp

end PrivateHelpers

section ForwardJoinTemplates

variable {A B : Type*}

/-- Bipartite complement characterization of $2\Lambda_s$-freeness: $G$ is
$\overline{2\Lambda_s}^{\mathrm{bip}}$-free if and only if $G$ is $2\Lambda_s$-free. -/
@[simp]
theorem isInducedSubgraphFree_compl_nLambda_two_iff (s : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nLambda 2 s).compl ↔ G.IsInducedSubgraphFree (nLambda 2 s) :=
  (complNLambdaTwoIso s).isInducedSubgraphFree_iff_right G

/-- Bipartite complement characterization of $2\varUpsilon_s$-freeness: $G$ is
$\overline{2\varUpsilon_s}^{\mathrm{bip}}$-free if and only if $G$ is $2\varUpsilon_s$-free. -/
@[simp]
theorem isInducedSubgraphFree_compl_nUpsilon_two_iff (s : ℕ) (G : BipartiteGraph A B) :
    G.IsInducedSubgraphFree (nUpsilon 2 s).compl ↔ G.IsInducedSubgraphFree (nUpsilon 2 s) :=
  (complNUpsilonTwoIso s).isInducedSubgraphFree_iff_right G

/-- A forward $d$-join template of length $z$ for a bipartite graph $G = (A, B, \mathcal{E})$,
consisting of pairwise-disjoint bag partitions $A = \bigcup_{i=0}^{z-1} A_i$ and
$B = \bigcup_{i=0}^{z-1} B_i$ satisfying the two one-sided forward $d$-boundedness conditions:
- `top_dJoined`: every $a \in A_i$ has at most $d$ non-neighbors in $\bigcup_{h \ge i + 2} B_h$;
- `bot_dCoJoined`: every $b \in B_i$ has at most $d$ neighbors in $\bigcup_{h > i} A_h$. -/
@[ext]
structure ForwardJoinTemplate (G : BipartiteGraph A B) (z d : ℕ) where
  /-- The indexed partition $A_0, \dots, A_{z-1}$ of the top part $A$. -/
  bagA : Fin z → Set A
  /-- The indexed partition $B_0, \dots, B_{z-1}$ of the bottom part $B$. -/
  bagB : Fin z → Set B
  /-- The top bags $A_i$ are pairwise disjoint. -/
  pairwise_disjoint_bagA : Pairwise (fun i j ↦ Disjoint (bagA i) (bagA j))
  /-- The top bags $A_i$ cover $A$. -/
  iUnion_bagA : (⋃ i : Fin z, bagA i) = Set.univ
  /-- The bottom bags $B_i$ are pairwise disjoint. -/
  pairwise_disjoint_bagB : Pairwise (fun i j ↦ Disjoint (bagB i) (bagB j))
  /-- The bottom bags $B_i$ cover $B$. -/
  iUnion_bagB : (⋃ i : Fin z, bagB i) = Set.univ
  /-- Each bag $A_i$ is $d$-joined to $\bigcup_{h \ge i + 2} B_h$. -/
  top_dJoined : ∀ i : Fin z,
    IsTopDJoined G d (bagA i) (⋃ h : Fin z, if i.val + 2 ≤ h.val then bagB h else ∅)
  /-- Each bag $B_i$ is $d$-co-joined to $\bigcup_{h > i} A_h$. -/
  bot_dCoJoined : ∀ i : Fin z,
    IsBotDCoJoined G d (bagB i) (⋃ h : Fin z, if i.val < h.val then bagA h else ∅)

/-- Forget the backward $d$-boundedness conditions of a two-sided `JoinTemplate` to obtain its
underlying `ForwardJoinTemplate`. -/
def JoinTemplate.toForwardJoinTemplate {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) : ForwardJoinTemplate G z d where
  bagA := T.partA
  bagB := T.partB
  pairwise_disjoint_bagA := T.pairwise_disjoint_partA
  iUnion_bagA := T.iUnion_partA
  pairwise_disjoint_bagB := T.pairwise_disjoint_partB
  iUnion_bagB := T.iUnion_partB
  top_dJoined i := by rw [iUnion_ite_eq_biUnion]; exact T.top_dJoined i
  bot_dCoJoined i := by rw [iUnion_ite_eq_biUnion]; exact T.bot_dCoJoined i

@[simp]
lemma JoinTemplate.toForwardJoinTemplate_bagA {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) : T.toForwardJoinTemplate.bagA = T.partA := by rfl

@[simp]
lemma JoinTemplate.toForwardJoinTemplate_bagB {G : BipartiteGraph A B} {z d : ℕ}
    (T : JoinTemplate G z d) : T.toForwardJoinTemplate.bagB = T.partB := by rfl

namespace ForwardJoinTemplate

variable {G : BipartiteGraph A B} {z d : ℕ}

/-- Every top vertex $a \in A$ belongs to at least one bag `P.bagA i`. -/
lemma exists_mem_bagA (P : ForwardJoinTemplate G z d) (a : A) : ∃ i : Fin z, a ∈ P.bagA i :=
  Set.mem_iUnion.mp (P.iUnion_bagA.symm ▸ Set.mem_univ a)

/-- Every bottom vertex $b \in B$ belongs to at least one bag `P.bagB i`. -/
lemma exists_mem_bagB (P : ForwardJoinTemplate G z d) (b : B) : ∃ i : Fin z, b ∈ P.bagB i :=
  Set.mem_iUnion.mp (P.iUnion_bagB.symm ▸ Set.mem_univ b)

/-- Bag indices for top vertices are unique. -/
lemma eq_of_mem_bagA (P : ForwardJoinTemplate G z d) {i j : Fin z} {a : A}
    (hai : a ∈ P.bagA i) (haj : a ∈ P.bagA j) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (P.pairwise_disjoint_bagA hne) hai haj

/-- Bag indices for bottom vertices are unique. -/
lemma eq_of_mem_bagB (P : ForwardJoinTemplate G z d) {i j : Fin z} {b : B}
    (hbi : b ∈ P.bagB i) (hbj : b ∈ P.bagB j) : i = j := by
  by_contra hne; exact Set.disjoint_left.mp (P.pairwise_disjoint_bagB hne) hbi hbj

/-- Every top vertex $a \in A$ belongs to a unique bag `P.bagA i`. -/
lemma existsUnique_mem_bagA (P : ForwardJoinTemplate G z d) (a : A) :
    ∃! i : Fin z, a ∈ P.bagA i := by
  rcases P.exists_mem_bagA a with ⟨i, hai⟩
  exact ⟨i, hai, fun j haj ↦ P.eq_of_mem_bagA haj hai⟩

/-- Every bottom vertex $b \in B$ belongs to a unique bag `P.bagB i`. -/
lemma existsUnique_mem_bagB (P : ForwardJoinTemplate G z d) (b : B) :
    ∃! i : Fin z, b ∈ P.bagB i := by
  rcases P.exists_mem_bagB b with ⟨i, hbi⟩
  exact ⟨i, hbi, fun j hbj ↦ P.eq_of_mem_bagB hbj hbi⟩

/-- Bounded-union form of `ForwardJoinTemplate.top_dJoined` matching `JoinTemplate.top_dJoined`.
-/
lemma top_dJoined_biUnion (P : ForwardJoinTemplate G z d) (i : Fin z) :
    IsTopDJoined G d (P.bagA i) (⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), P.bagB h) := by
  simpa only [← iUnion_ite_eq_biUnion] using P.top_dJoined i

/-- Bounded-union form of `ForwardJoinTemplate.bot_dCoJoined` matching
`JoinTemplate.bot_dCoJoined`. -/
lemma bot_dCoJoined_biUnion (P : ForwardJoinTemplate G z d) (i : Fin z) :
    IsBotDCoJoined G d (P.bagB i) (⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h) := by
  simpa only [← iUnion_ite_eq_biUnion] using P.bot_dCoJoined i

/-- Forward co-degree bound for a single non-consecutive bag pair: `P.bagA i` is $d$-joined to
`P.bagB j` whenever `i.1 + 2 ≤ j.1`. -/
lemma isTopDJoined_of_add_two_le [Finite B] (P : ForwardJoinTemplate G z d) {i j : Fin z}
    (hij : i.val + 2 ≤ j.val) : IsTopDJoined G d (P.bagA i) (P.bagB j) :=
  (P.top_dJoined_biUnion i).mono_right (fun _ hb ↦ Set.mem_iUnion₂.mpr ⟨j, hij, hb⟩)

/-- Forward degree bound for a single strictly later bag: `P.bagB i` is $d$-co-joined to `P.bagA j`
whenever `i.1 < j.1`. -/
lemma isBotDCoJoined_of_lt [Finite A] (P : ForwardJoinTemplate G z d) {i j : Fin z}
    (hij : i.val < j.val) : IsBotDCoJoined G d (P.bagB i) (P.bagA j) :=
  (P.bot_dCoJoined_biUnion i).mono_right (fun _ ha ↦ Set.mem_iUnion₂.mpr ⟨j, hij, ha⟩)

/-- Monotonicity of a `ForwardJoinTemplate` in the degree/co-degree parameter $d$. -/
def monoNat {d' : ℕ} (P : ForwardJoinTemplate G z d) (hd : d ≤ d') :
    ForwardJoinTemplate G z d' where
  bagA := P.bagA
  bagB := P.bagB
  pairwise_disjoint_bagA := P.pairwise_disjoint_bagA
  iUnion_bagA := P.iUnion_bagA
  pairwise_disjoint_bagB := P.pairwise_disjoint_bagB
  iUnion_bagB := P.iUnion_bagB
  top_dJoined i := (P.top_dJoined i).mono_nat hd
  bot_dCoJoined i := (P.bot_dCoJoined i).mono_nat hd

@[simp] lemma monoNat_bagA {d' : ℕ} (P : ForwardJoinTemplate G z d) (hd : d ≤ d') :
    (P.monoNat hd).bagA = P.bagA := by rfl

@[simp] lemma monoNat_bagB {d' : ℕ} (P : ForwardJoinTemplate G z d) (hd : d ≤ d') :
    (P.monoNat hd).bagB = P.bagB := by rfl

/-- Restricting a `ForwardJoinTemplate` on $G$ to subsets $A' \subseteq A$ and $B' \subseteq B$
yields a `ForwardJoinTemplate` on the induced bipartite graph $G[A', B']$. -/
def induce [Finite A] [Finite B] (P : ForwardJoinTemplate G z d) (A' : Set A) (B' : Set B) :
    ForwardJoinTemplate (G.induce A' B') z d where
  bagA i := {a : ↑A' | a.val ∈ P.bagA i}
  bagB i := {b : ↑B' | b.val ∈ P.bagB i}
  pairwise_disjoint_bagA _ _ hij :=
    Set.disjoint_left.mpr (fun _ hai haj ↦
      Set.disjoint_left.mp (P.pairwise_disjoint_bagA hij) hai haj)
  iUnion_bagA := by
    ext a; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact P.exists_mem_bagA a.val
  pairwise_disjoint_bagB _ _ hij :=
    Set.disjoint_left.mpr (fun _ hbi hbj ↦
      Set.disjoint_left.mp (P.pairwise_disjoint_bagB hij) hbi hbj)
  iUnion_bagB := by
    ext b; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact P.exists_mem_bagB b.val
  top_dJoined i := by
    rw [isTopDJoined_iff]
    intro a ha
    rw [iUnion_ite_eq_biUnion, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_).trans
      ((isTopDJoined_iff _ _ _ _).mp (P.top_dJoined_biUnion i) a.val ha)
    rintro _ ⟨b, ⟨hb_union, hb_not_adj⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp hb_union with ⟨h, hh, hbh⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨h, hh, hbh⟩, hb_not_adj⟩
  bot_dCoJoined i := by
    rw [isBotDCoJoined_iff]
    intro b hb
    rw [iUnion_ite_eq_biUnion, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_).trans
      ((isBotDCoJoined_iff _ _ _ _).mp (P.bot_dCoJoined_biUnion i) b.val hb)
    rintro _ ⟨a, ⟨ha_adj, ha_union⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp ha_union with ⟨h, hh, hah⟩
    exact ⟨ha_adj, Set.mem_iUnion₂.mpr ⟨h, hh, hah⟩⟩

/-- Definition of the induced top bags `(P.induce A' B').bagA i`. -/
lemma induce_bagA_def [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (A' : Set A) (B' : Set B) (i : Fin z) :
    (P.induce A' B').bagA i = {a : ↑A' | a.val ∈ P.bagA i} := by rfl

/-- Definition of the induced bottom bags `(P.induce A' B').bagB i`. -/
lemma induce_bagB_def [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (A' : Set A) (B' : Set B) (i : Fin z) :
    (P.induce A' B').bagB i = {b : ↑B' | b.val ∈ P.bagB i} := by rfl

@[simp] lemma mem_induce_bagA [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (A' : Set A) (B' : Set B) (i : Fin z) (a : ↑A') :
    a ∈ (P.induce A' B').bagA i ↔ a.val ∈ P.bagA i := Iff.rfl

@[simp] lemma mem_induce_bagB [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (A' : Set A) (B' : Set B) (i : Fin z) (b : ↑B') :
    b ∈ (P.induce A' B').bagB i ↔ b.val ∈ P.bagB i := Iff.rfl

/-- The set $M \subseteq A$ of marked top vertices in a forward $d$-join template, consisting of
vertices $a \in A_i$ having strictly more than $d$ neighbors in $\bigcup_{h < i} B_h$. -/
def markedTop (P : ForwardJoinTemplate G z d) : Set A :=
  ⋃ i : Fin z,
    {a ∈ P.bagA i | d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < i.val), P.bagB h).ncard}

/-- The set $N \subseteq B$ of marked bottom vertices in a forward $d$-join template, consisting of
vertices $b \in B_i$ having strictly more than $d$ non-neighbors in
$\bigcup_{h + 2 \le i} A_h$. -/
def markedBot (P : ForwardJoinTemplate G z d) : Set B :=
  ⋃ i : Fin z,
    {b ∈ P.bagB i |
      d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \ G.botNeighborSet b).ncard}

/-- The unmarked top vertex subset $A \setminus M$. -/
def unmarkedTop (P : ForwardJoinTemplate G z d) : Set A := P.markedTopᶜ

/-- The unmarked bottom vertex subset $B \setminus N$. -/
def unmarkedBot (P : ForwardJoinTemplate G z d) : Set B := P.markedBotᶜ

/-- Definitional unfolding of `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedTop`. -/
lemma markedTop_def (P : ForwardJoinTemplate G z d) :
    P.markedTop = ⋃ i : Fin z,
      {a ∈ P.bagA i |
        d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < i.val), P.bagB h).ncard} := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedBot`. -/
lemma markedBot_def (P : ForwardJoinTemplate G z d) :
    P.markedBot = ⋃ i : Fin z,
      {b ∈ P.bagB i |
        d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \ G.botNeighborSet b).ncard} := by
            rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedTop`. -/
lemma unmarkedTop_def (P : ForwardJoinTemplate G z d) : P.unmarkedTop = P.markedTopᶜ := by rfl

/-- Definitional unfolding of `PaperLib.BipartiteGraph.ForwardJoinTemplate.unmarkedBot`. -/
lemma unmarkedBot_def (P : ForwardJoinTemplate G z d) : P.unmarkedBot = P.markedBotᶜ := by rfl

/-- Membership characterization for `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedTop`. -/
@[grind =]
lemma mem_markedTop (P : ForwardJoinTemplate G z d) (a : A) :
    a ∈ P.markedTop ↔ ∃ i : Fin z, a ∈ P.bagA i ∧
      d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < i.val), P.bagB h).ncard := by
  simp [markedTop]

/-- Membership characterization for `PaperLib.BipartiteGraph.ForwardJoinTemplate.markedBot`. -/
@[grind =]
lemma mem_markedBot (P : ForwardJoinTemplate G z d) (b : B) :
    b ∈ P.markedBot ↔ ∃ i : Fin z, b ∈ P.bagB i ∧
      d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \ G.botNeighborSet b).ncard := by
  simp [markedBot]

@[simp, grind =]
lemma mem_unmarkedTop (P : ForwardJoinTemplate G z d) (a : A) :
    a ∈ P.unmarkedTop ↔ a ∉ P.markedTop := Iff.rfl

@[simp, grind =]
lemma mem_unmarkedBot (P : ForwardJoinTemplate G z d) (b : B) :
    b ∈ P.unmarkedBot ↔ b ∉ P.markedBot := Iff.rfl

/-- Characterization of membership in `markedTop` for a vertex already known to lie in `P.bagA i`.
-/
lemma mem_markedTop_iff_of_mem_bagA (P : ForwardJoinTemplate G z d) {i : Fin z} {a : A}
    (ha : a ∈ P.bagA i) :
    a ∈ P.markedTop ↔
      d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < i.val), P.bagB h).ncard := by
  rw [mem_markedTop]
  exact ⟨fun ⟨j, haj, hgt⟩ ↦ P.eq_of_mem_bagA haj ha ▸ hgt, fun hgt ↦ ⟨i, ha, hgt⟩⟩

/-- Characterization of membership in `markedBot` for a vertex already known to lie in `P.bagB i`.
-/
lemma mem_markedBot_iff_of_mem_bagB (P : ForwardJoinTemplate G z d) {i : Fin z} {b : B}
    (hb : b ∈ P.bagB i) :
    b ∈ P.markedBot ↔
      d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \ G.botNeighborSet b).ncard := by
  rw [mem_markedBot]
  exact ⟨fun ⟨j, hbj, hgt⟩ ↦ P.eq_of_mem_bagB hbj hb ▸ hgt, fun hgt ↦ ⟨i, hb, hgt⟩⟩

/-- When $d = 0$ and $A$ is finite, the forward $0$-co-join condition forces `P.markedTop = ∅`
unconditionally. -/
@[simp]
lemma markedTop_zero [Finite A] (P : ForwardJoinTemplate G z 0) : P.markedTop = ∅ := by
  ext a
  simp only [mem_markedTop, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt,
    Nat.le_zero]
  intro i hai; by_contra hne
  rcases Set.nonempty_of_ncard_ne_zero hne with ⟨b, hb_adj, hb_union⟩
  rcases Set.mem_iUnion₂.mp hb_union with ⟨h, hlt, hbh⟩
  have h_le := (isBotDCoJoined_iff _ _ _ _).mp (P.bot_dCoJoined_biUnion h) b hbh
  have h0 : G.botNeighborSet b ∩ (⋃ (j : Fin z) (_ : h.val < j.val), P.bagA j) = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp h_le)
  exact Set.notMem_empty a (h0 ▸ ⟨hb_adj, Set.mem_iUnion₂.mpr ⟨i, hlt, hai⟩⟩)

/-- When $d = 0$ and $B$ is finite, the forward $0$-join condition forces `P.markedBot = ∅`
unconditionally. -/
@[simp]
lemma markedBot_zero [Finite B] (P : ForwardJoinTemplate G z 0) : P.markedBot = ∅ := by
  ext b
  simp only [mem_markedBot, Set.mem_empty_iff_false, iff_false, not_exists, not_and, not_lt,
    Nat.le_zero]
  intro i hbi; by_contra hne
  rcases Set.nonempty_of_ncard_ne_zero hne with ⟨a, ha_union, ha_nadj⟩
  rcases Set.mem_iUnion₂.mp ha_union with ⟨h, hle, hah⟩
  have h_le := (isTopDJoined_iff _ _ _ _).mp (P.top_dJoined_biUnion h) a hah
  have h0 : (⋃ (j : Fin z) (_ : h.val + 2 ≤ j.val), P.bagB j) \ G.topNeighborSet a = ∅ :=
    (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp h_le)
  exact Set.notMem_empty b (h0 ▸ ⟨Set.mem_iUnion₂.mpr ⟨i, hle, hbi⟩, ha_nadj⟩)

/-- Restricting the bags `P.bagA` and `P.bagB` of a `ForwardJoinTemplate` to $A \setminus M$
(`P.unmarkedTop`) and $B \setminus N$ (`P.unmarkedBot`) equips $G[A \setminus M, B \setminus N]$
with a full two-sided `JoinTemplate`. -/
def unmarkedJoinTemplate [Finite A] [Finite B] (P : ForwardJoinTemplate G z d) :
    JoinTemplate (G.induce P.unmarkedTop P.unmarkedBot) z d where
  partA := (P.induce P.unmarkedTop P.unmarkedBot).bagA
  partB := (P.induce P.unmarkedTop P.unmarkedBot).bagB
  pairwise_disjoint_partA := (P.induce P.unmarkedTop P.unmarkedBot).pairwise_disjoint_bagA
  iUnion_partA := (P.induce P.unmarkedTop P.unmarkedBot).iUnion_bagA
  pairwise_disjoint_partB := (P.induce P.unmarkedTop P.unmarkedBot).pairwise_disjoint_bagB
  iUnion_partB := (P.induce P.unmarkedTop P.unmarkedBot).iUnion_bagB
  top_dJoined := (P.induce P.unmarkedTop P.unmarkedBot).top_dJoined_biUnion
  top_dCoJoined i := by
    rw [isTopDCoJoined_iff]
    intro a ha
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_).trans
      (Nat.le_of_not_lt (fun hgt ↦ a.property (Set.mem_iUnion.mpr ⟨i, ha, hgt⟩)))
    rintro _ ⟨b, ⟨hb_adj, hb_union⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp hb_union with ⟨h, hh, hbh⟩
    exact ⟨hb_adj, Set.mem_iUnion₂.mpr ⟨h, hh, hbh⟩⟩
  bot_dJoined i := by
    rw [isBotDJoined_iff]
    intro b hb
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_).trans
      (Nat.le_of_not_lt (fun hgt ↦ b.property (Set.mem_iUnion.mpr ⟨i, hb, hgt⟩)))
    rintro _ ⟨a, ⟨ha_union, ha_not_adj⟩, rfl⟩
    rcases Set.mem_iUnion₂.mp ha_union with ⟨h, hh, hah⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨h, hh, hah⟩, ha_not_adj⟩
  bot_dCoJoined := (P.induce P.unmarkedTop P.unmarkedBot).bot_dCoJoined_biUnion

/-- Definition of the top bags `P.unmarkedJoinTemplate.partA i`. -/
lemma unmarkedJoinTemplate_partA_def [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (i : Fin z) : P.unmarkedJoinTemplate.partA i = {a : ↑P.unmarkedTop | a.val ∈ P.bagA i} := by
  rfl

/-- Definition of the bottom bags `P.unmarkedJoinTemplate.partB i`. -/
lemma unmarkedJoinTemplate_partB_def [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (i : Fin z) : P.unmarkedJoinTemplate.partB i = {b : ↑P.unmarkedBot | b.val ∈ P.bagB i} := by
  rfl

@[simp]
lemma mem_unmarkedJoinTemplate_partA [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (i : Fin z) (a : ↑P.unmarkedTop) :
    a ∈ P.unmarkedJoinTemplate.partA i ↔ a.val ∈ P.bagA i := Iff.rfl

@[simp]
lemma mem_unmarkedJoinTemplate_partB [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    (i : Fin z) (b : ↑P.unmarkedBot) :
    b ∈ P.unmarkedJoinTemplate.partB i ↔ b.val ∈ P.bagB i := Iff.rfl

end ForwardJoinTemplate

section UnmarkedRefinement

variable {A B : Type*} {G : BipartiteGraph A B} {z d : ℕ}

/-- In any two-sided `JoinTemplate`, the marked top set of its underlying `ForwardJoinTemplate` is
empty. -/
@[simp]
lemma JoinTemplate.markedTop_toForwardJoinTemplate (T : JoinTemplate G z d) :
    T.toForwardJoinTemplate.markedTop = ∅ := by
  ext a
  simp only [ForwardJoinTemplate.mem_markedTop, JoinTemplate.toForwardJoinTemplate_bagA,
    JoinTemplate.toForwardJoinTemplate_bagB, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and, not_lt]
  exact fun i hai ↦ (isTopDCoJoined_iff _ _ _ _).mp (T.top_dCoJoined i) a hai

/-- In any two-sided `JoinTemplate`, the marked bottom set of its underlying `ForwardJoinTemplate`
is empty. -/
@[simp]
lemma JoinTemplate.markedBot_toForwardJoinTemplate (T : JoinTemplate G z d) :
    T.toForwardJoinTemplate.markedBot = ∅ := by
  ext b
  simp only [ForwardJoinTemplate.mem_markedBot, JoinTemplate.toForwardJoinTemplate_bagA,
    JoinTemplate.toForwardJoinTemplate_bagB, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and, not_lt]
  exact fun i hbi ↦ (isBotDJoined_iff _ _ _ _).mp (T.bot_dJoined i) b hbi

/-- Transfer induced-subgraph freeness of `G.induce A₁ B₁` to a nested induced subgraph of
`G.induce U V`. -/
lemma IsInducedSubgraphFree.induce_subtype {U A₁ : Set A} {V B₁ : Set B}
    {C D : Type*} {H : BipartiteGraph C D}
    (h : (G.induce A₁ B₁).IsInducedSubgraphFree H) :
    ((G.induce U V).induce {a : ↑U | a.val ∈ A₁} {b : ↑V | b.val ∈ B₁}).IsInducedSubgraphFree H :=
  h.of_embedding
    ⟨⟨fun a ↦ ⟨a.val.val, a.property⟩, fun _ _ heq ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↑A₁ → A) heq))⟩,
     ⟨fun b ↦ ⟨b.val.val, b.property⟩, fun _ _ heq ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : ↑B₁ → B) heq))⟩,
      Iff.rfl⟩

namespace ForwardJoinTemplate

/-- Restricting a $q$-part refinement `(subA, subB)` of `P.bagA` and `P.bagB` satisfying the
diagonal and superdiagonal freeness conditions on $G$ to the unmarked vertex sets $A \setminus M$
and $B \setminus N$ yields a `RefinedJoinTemplate` on $G[A \setminus M, B \setminus N]$. -/
def unmarkedRefinedJoinTemplate [Finite A] [Finite B] {n' m' m'' k q : ℕ}
    (P : ForwardJoinTemplate G z d) (I : Set (Fin z))
    (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B)
    (hA_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h)))
    (hA_union : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i)
    (hB_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h)))
    (hB_union : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i)
    (h_diag : ∀ (i : Fin z) (g h : Fin q),
      (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k))
    (h_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl)
    (h_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl) :
    RefinedJoinTemplate (G.induce P.unmarkedTop P.unmarkedBot) z n' m' m'' k q d where
  toJoinTemplate := P.unmarkedJoinTemplate
  subA i g := {a : ↑P.unmarkedTop | a.val ∈ subA i g}
  subB i h := {b : ↑P.unmarkedBot | b.val ∈ subB i h}
  indexSet := I
  pairwise_disjoint_subA i _ _ hgh :=
    Set.disjoint_left.mpr (fun _ hag hah ↦ Set.disjoint_left.mp (hA_disj i hgh) hag hah)
  iUnion_subA i := by
    ext a; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_unmarkedJoinTemplate_partA]
    exact ⟨fun ⟨g, hag⟩ ↦ hA_union i ▸ Set.mem_iUnion.mpr ⟨g, hag⟩,
      fun ha ↦ Set.mem_iUnion.mp ((hA_union i).symm ▸ ha)⟩
  pairwise_disjoint_subB i _ _ hgh :=
    Set.disjoint_left.mpr (fun _ hbg hbh ↦ Set.disjoint_left.mp (hB_disj i hgh) hbg hbh)
  iUnion_subB i := by
    ext b; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_unmarkedJoinTemplate_partB]
    exact ⟨fun ⟨h, hbh⟩ ↦ hB_union i ▸ Set.mem_iUnion.mpr ⟨h, hbh⟩,
      fun hb ↦ Set.mem_iUnion.mp ((hB_union i).symm ▸ hb)⟩
  isInducedSubgraphFree_diag i g h := IsInducedSubgraphFree.induce_subtype (h_diag i g h)
  isInducedSubgraphFree_superdiag_mem i j hij hi g h :=
    IsInducedSubgraphFree.induce_subtype (h_mem i j hij hi g h)
  isInducedSubgraphFree_superdiag_notMem i j hij hi g h :=
    IsInducedSubgraphFree.induce_subtype (h_notMem i j hij hi g h)

@[simp]
lemma unmarkedRefinedJoinTemplate_toJoinTemplate [Finite A] [Finite B] {n' m' m'' k q : ℕ}
    (P : ForwardJoinTemplate G z d) (I : Set (Fin z))
    (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B)
    (hA_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h)))
    (hA_union : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i)
    (hB_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h)))
    (hB_union : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i)
    (h_diag : ∀ (i : Fin z) (g h : Fin q),
      (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k))
    (h_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl)
    (h_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl) :
    (P.unmarkedRefinedJoinTemplate I subA subB hA_disj hA_union hB_disj hB_union h_diag h_mem
      h_notMem).toJoinTemplate = P.unmarkedJoinTemplate := by rfl

@[simp]
lemma unmarkedRefinedJoinTemplate_indexSet [Finite A] [Finite B] {n' m' m'' k q : ℕ}
    (P : ForwardJoinTemplate G z d) (I : Set (Fin z))
    (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B)
    (hA_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h)))
    (hA_union : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i)
    (hB_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h)))
    (hB_union : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i)
    (h_diag : ∀ (i : Fin z) (g h : Fin q),
      (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k))
    (h_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl)
    (h_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl) :
    (P.unmarkedRefinedJoinTemplate I subA subB hA_disj hA_union hB_disj hB_union h_diag h_mem
      h_notMem).indexSet = I := by rfl

@[simp]
lemma mem_unmarkedRefinedJoinTemplate_subA [Finite A] [Finite B] {n' m' m'' k q : ℕ}
    (P : ForwardJoinTemplate G z d) (I : Set (Fin z))
    (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B)
    (hA_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h)))
    (hA_union : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i)
    (hB_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h)))
    (hB_union : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i)
    (h_diag : ∀ (i : Fin z) (g h : Fin q),
      (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k))
    (h_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl)
    (h_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl)
    (i : Fin z) (g : Fin q) (a : ↑P.unmarkedTop) :
    a ∈ (P.unmarkedRefinedJoinTemplate I subA subB hA_disj hA_union hB_disj hB_union h_diag h_mem
      h_notMem).subA i g ↔ a.val ∈ subA i g := Iff.rfl

@[simp]
lemma mem_unmarkedRefinedJoinTemplate_subB [Finite A] [Finite B] {n' m' m'' k q : ℕ}
    (P : ForwardJoinTemplate G z d) (I : Set (Fin z))
    (subA : Fin z → Fin q → Set A) (subB : Fin z → Fin q → Set B)
    (hA_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subA i g) (subA i h)))
    (hA_union : ∀ i : Fin z, (⋃ g : Fin q, subA i g) = P.bagA i)
    (hB_disj : ∀ i : Fin z, Pairwise (fun g h ↦ Disjoint (subB i g) (subB i h)))
    (hB_union : ∀ i : Fin z, (⋃ h : Fin q, subB i h) = P.bagB i)
    (h_diag : ∀ (i : Fin z) (g h : Fin q),
      (G.induce (subA i g) (subB i h)).IsInducedSubgraphFree (nUpsilon (n' - 1) k))
    (h_mem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∈ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nUpsilon (m' - 1) k).compl)
    (h_notMem : ∀ (i j : Fin z), j.val = i.val + 1 → i ∉ I → ∀ g h : Fin q,
      (G.induce (subA i g) (subB j h)).IsInducedSubgraphFree (nLambda (m'' - 1) k).compl)
    (i : Fin z) (h : Fin q) (b : ↑P.unmarkedBot) :
    b ∈ (P.unmarkedRefinedJoinTemplate I subA subB hA_disj hA_union hB_disj hB_union h_diag h_mem
      h_notMem).subB i h ↔ b.val ∈ subB i h := Iff.rfl

end ForwardJoinTemplate

end UnmarkedRefinement

end ForwardJoinTemplates

section MarkedVerticesBoundsAndPartitions

variable {A B : Type*}

private lemma ncard_monotone_trace_le [Finite A] [Finite B]
    {G : BipartiteGraph A B} {n k d₂ d₃ : ℕ} (hk : 1 ≤ k) (hkd₃ : k ≤ d₃ + 1)
    (hG : G.IsInducedSubgraphFree (nLambda n k)) (A_high : Set A) (B_low : Set B)
    (hbwd : ∀ b ∈ B_low, (G.botNeighborSet b ∩ A_high).ncard ≤ d₂) :
    {a ∈ A_high | d₃ < (G.topNeighborSet a ∩ B_low).ncard}.ncard ≤ n * k * d₂ ^ 2 := by
  let S : Set A := {a ∈ A_high | d₃ < (G.topNeighborSet a ∩ B_low).ncard}
  let H : BipartiteGraph ↑S ↑B_low := G.induce S B_low
  have hH_bot : ∀ b : ↑B_low, (H.botNeighborSet b).ncard ≤ d₂ := fun b ↦ by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    refine (Set.ncard_le_ncard ?_).trans (hbwd b.val b.property)
    rintro _ ⟨v, hv_adj, rfl⟩; exact ⟨hv_adj, v.property.1⟩
  have hH_top : ∀ v : ↑S, k ≤ (H.topNeighborSet v).ncard := fun v ↦ by
    have h_eq : Subtype.val '' H.topNeighborSet v = G.topNeighborSet v.val ∩ B_low := by
      ext b; simp [H, mem_topNeighborSet]
    have h_card : (H.topNeighborSet v).ncard = (G.topNeighborSet v.val ∩ B_low).ncard := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h_eq]
    have hgt : d₃ < (G.topNeighborSet v.val ∩ B_low).ncard := v.property.2; omega
  have h_univ : {v : ↑S | k ≤ (H.topNeighborSet v).ncard} = Set.univ :=
    Set.eq_univ_of_forall hH_top
  have h_bound := ncard_le_of_isInducedSubgraphFree_nLambda_of_botNeighborSet_ncard_le hk
    (hG.induce S B_low) hH_bot
  rwa [h_univ, Set.ncard_univ, Nat.card_coe_set_eq] at h_bound

/-- General trace-partitioning theorem for marked top vertices: given pairwise-disjoint bags
`bagA : Fin z → Set A` and a monotone family of bottom prefix sets `prefB : ℕ → Set B` in an
$n\Lambda_k$-free finite bipartite graph $G = (A, B, \mathcal{E})$ (with $1 \le k \le d_3 + 1$)
such that every $a \in \mathrm{bagA}\,i$ has at most $d_1$ non-neighbors outside `prefB (i + 2)` and
every $b \in \mathrm{prefB}\,l$ has at most $d_2$ neighbors in $\bigcup_{h \ge l} \mathrm{bagA}\,h$,
the marked set
$M = \bigcup_i \{a \in \mathrm{bagA}\,i \mid |N_G(a) \cap \mathrm{prefB}\,i| > d_3\}$ partitions
into $3 n k d_2^2$ bags $M_s$ such that each $G[M_s, B]$ is $2\Lambda_{d_1 + d_3 + 1}$-free. -/
theorem exists_marked_partition_of_monotone_prefix [Finite A] [Finite B]
    {G : BipartiteGraph A B} {z n k d₁ d₂ d₃ : ℕ} (hk : 1 ≤ k) (hkd₃ : k ≤ d₃ + 1)
    (hG : G.IsInducedSubgraphFree (nLambda n k))
    (bagA : Fin z → Set A) (hA_disj : Pairwise (fun i j ↦ Disjoint (bagA i) (bagA j)))
    (prefB : ℕ → Set B) (hpref_mono : Monotone prefB)
    (hfwd : ∀ (i : Fin z) (a : A), a ∈ bagA i →
      ((prefB (i.val + 2))ᶜ \ G.topNeighborSet a).ncard ≤ d₁)
    (hbwd : ∀ (l : ℕ) (b : B), b ∈ prefB l →
      (G.botNeighborSet b ∩ ⋃ (h : Fin z) (_ : l ≤ h.val), bagA h).ncard ≤ d₂) :
    let M : Set A :=
      ⋃ i : Fin z, {a ∈ bagA i | d₃ < (G.topNeighborSet a ∩ prefB i.val).ncard}
    ∃ partM : Fin (3 * (n * k * d₂ ^ 2)) → Set A,
      Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
      (⋃ s : Fin (3 * (n * k * d₂ ^ 2)), partM s) = M ∧
      ∀ s : Fin (3 * (n * k * d₂ ^ 2)),
        (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (d₁ + d₃ + 1)) := by
  intro M
  let bagIdx : A → ℕ := fun a ↦ sInf {l : ℕ | ∃ i : Fin z, i.val = l ∧ a ∈ bagA i}
  have hbag_eq : ∀ (i : Fin z) (a : A), a ∈ bagA i → bagIdx a = i.val := fun i a ha ↦ by
    have h_singleton : {l : ℕ | ∃ m : Fin z, m.val = l ∧ a ∈ bagA m} = {i.val} := by
      ext l; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨m, hm, ham⟩ ↦ hm ▸ by
          by_contra hne; exact Set.disjoint_left.mp (hA_disj (Fin.ne_of_val_ne hne)) ham ha,
        fun hl ↦ ⟨i, hl.symm, ha⟩⟩
    dsimp [bagIdx]; rw [h_singleton, csInf_singleton]
  have hM_bag : ∀ a ∈ M, ∃ i : Fin z, a ∈ bagA i ∧ bagIdx a = i.val ∧
      d₃ < (G.topNeighborSet a ∩ prefB i.val).ncard := fun a ha ↦ by
    rcases Set.mem_iUnion.mp ha with ⟨i, hai, hdeg⟩
    exact ⟨i, hai, hbag_eq i a hai, hdeg⟩
  let trSet : A → Set ℕ := fun a ↦ {l : ℕ | d₃ < (G.topNeighborSet a ∩ prefB l).ncard}
  let trMin : A → ℕ := fun a ↦ sInf (trSet a)
  have htr_le_bag : ∀ a ∈ M, trMin a ≤ bagIdx a := fun a ha ↦ by
    rcases hM_bag a ha with ⟨i, _, hbi, hdeg⟩; rw [hbi]; exact Nat.sInf_le (s := trSet a) hdeg
  have htr_gt_of_le : ∀ a ∈ M, ∀ l : ℕ, trMin a ≤ l →
      d₃ < (G.topNeighborSet a ∩ prefB l).ncard := fun a ha l hle ↦ by
    rcases hM_bag a ha with ⟨i, _, _, hdeg⟩
    have h_ne : (trSet a).Nonempty := ⟨i.val, hdeg⟩
    exact lt_of_lt_of_le (Nat.sInf_mem h_ne)
      (Set.ncard_le_ncard (Set.inter_subset_inter_right _ (hpref_mono hle)))
  have htr_le_of_lt : ∀ a ∈ M, ∀ l : ℕ, l < trMin a →
      (G.topNeighborSet a ∩ prefB l).ncard ≤ d₃ := fun a _ l hlt ↦ by
    by_contra! hgt; exact not_le_of_gt hlt (Nat.sInf_le (s := trSet a) hgt)
  have hcap : ∀ l : ℕ, {v ∈ M | trMin v ≤ l ∧ l ≤ bagIdx v}.ncard ≤ n * k * d₂ ^ 2 := fun l ↦ by
    refine (Set.ncard_le_ncard ?_).trans
      (ncard_monotone_trace_le hk hkd₃ hG (⋃ (h : Fin z) (_ : l ≤ h.val), bagA h) (prefB l)
        (hbwd l))
    intro v ⟨hvM, htr, hbi⟩
    rcases hM_bag v hvM with ⟨i, hvi, hbi_eq, _⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨i, hbi_eq ▸ hbi, hvi⟩, htr_gt_of_le v hvM l htr⟩
  obtain ⟨partM, hM_disj, hM_union, hM_sep⟩ :=
    exists_gap_three_interval_partition trMin bagIdx (n * k * d₂ ^ 2) M htr_le_bag hcap
  refine ⟨partM, hM_disj, hM_union, fun s ↦ ?_⟩
  have hs_sub : partM s ⊆ M := hM_union ▸ Set.subset_iUnion partM s
  refine isInducedSubgraphFree_nLambda_two_of_min_sdiff_lt (fun u hu v hv huv ↦ ?_)
  have h_step : ∀ x y : A, x ∈ M → y ∈ M → bagIdx x + 3 ≤ trMin y →
      (G.topNeighborSet y \ G.topNeighborSet x).ncard < d₁ + d₃ + 1 := fun x y hxM hyM hgap ↦ by
    rcases hM_bag x hxM with ⟨ix, hxi, hbix, _⟩
    have hy_low := htr_le_of_lt y hyM (ix.val + 2) (by omega)
    have h_sub : G.topNeighborSet y \ G.topNeighborSet x ⊆
        (G.topNeighborSet y ∩ prefB (ix.val + 2)) ∪
          ((prefB (ix.val + 2))ᶜ \ G.topNeighborSet x) := fun b ⟨hby, hbx⟩ ↦ by
      by_cases hb_pref : b ∈ prefB (ix.val + 2)
      · exact Set.mem_union_left _ ⟨hby, hb_pref⟩
      · exact Set.mem_union_right _ ⟨hb_pref, hbx⟩
    have h_le : (G.topNeighborSet y \ G.topNeighborSet x).ncard ≤ d₃ + d₁ :=
      (Set.ncard_le_ncard h_sub).trans
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add hy_low (hfwd ix x hxi)))
    omega
  rcases hM_sep s u v hu hv huv with h_uv | h_vu
  · exact Or.inr (h_step u v (hs_sub hu) (hs_sub hv) h_uv)
  · exact Or.inl (h_step v u (hs_sub hv) (hs_sub hu) h_vu)

namespace ForwardJoinTemplate

variable {G : BipartiteGraph A B} {z d : ℕ}

/-- Trace-slice bound (`|T_l| ≤ n * k * d^2`) for marked top vertices: when $G$ is finite and
$n''\Lambda_k$-free with $1 \le k \le d + 1$ and $n'' \le n$, for every index $l$, at most
$n k d^2$ vertices in $\bigcup_{h \ge l} A_h$ have strictly more than $d$ neighbors in
$\bigcup_{h < l} B_h$. -/
theorem ncard_markedTop_trace_le [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    {n n'' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1) (hn'' : n'' ≤ n)
    (hG : G.IsInducedSubgraphFree (nLambda n'' k)) (l : ℕ) :
    {a ∈ ⋃ (h : Fin z) (_ : l ≤ h.val), P.bagA h |
      d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < l), P.bagB h).ncard}.ncard ≤
      n * k * d ^ 2 := by
  refine ncard_monotone_trace_le hk hkd (IsInducedSubgraphFree.nLambda_mono hG hn'' le_rfl) _ _
    fun b hb ↦ ?_
  rcases Set.mem_iUnion₂.mp hb with ⟨h₀, hh₀, hbh₀⟩
  refine (Set.ncard_le_ncard (Set.inter_subset_inter_right _ fun _ ha ↦ ?_)).trans
    ((isBotDCoJoined_iff _ _ _ _).mp (P.bot_dCoJoined_biUnion h₀) b hbh₀)
  rcases Set.mem_iUnion₂.mp ha with ⟨h, hle, hah⟩
  exact Set.mem_iUnion₂.mpr ⟨h, lt_of_lt_of_le hh₀ hle, hah⟩

/-- Trace-slice bound (`|T_l| ≤ n * k * d^2`) for marked bottom vertices: when $G$ is finite and
$\overline{m'\varUpsilon_k}^{\mathrm{bip}}$-free with $1 \le k \le d + 1$ and $m' \le n$, for every
index $l$, at most $n k d^2$ vertices in $\bigcup_{h \ge l} B_h$ have strictly more than $d$
non-neighbors in $\bigcup_{h + 2 \le l} A_h$. -/
theorem ncard_markedBot_trace_le [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    {n m' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1) (hm' : m' ≤ n)
    (hG : G.IsInducedSubgraphFree (nUpsilon m' k).compl) (l : ℕ) :
    {b ∈ ⋃ (h : Fin z) (_ : l ≤ h.val), P.bagB h |
      d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ l), P.bagA h) \ G.botNeighborSet b).ncard}.ncard ≤
      n * k * d ^ 2 := by
  have hG_cs : G.compl.swap.IsInducedSubgraphFree (nLambda n k) := by
    rw [← isInducedSubgraphFree_swap_iff, swap_swap, nLambda_swap,
      ← isInducedSubgraphFree_compl_iff, compl_compl]
    exact IsInducedSubgraphFree.compl_nUpsilon_mono hG hm' le_rfl
  refine (Set.ncard_le_ncard ?_).trans
    (ncard_monotone_trace_le hk hkd hG_cs (⋃ (h : Fin z) (_ : l ≤ h.val), P.bagB h)
      (⋃ (h : Fin z) (_ : h.val + 2 ≤ l), P.bagA h) fun a ha ↦ ?_)
  · intro b ⟨hb_u, hgt⟩
    have h_eq : G.compl.swap.topNeighborSet b ∩ (⋃ (h : Fin z) (_ : h.val + 2 ≤ l), P.bagA h) =
        (⋃ (h : Fin z) (_ : h.val + 2 ≤ l), P.bagA h) \ G.botNeighborSet b := by
      ext a; simp [Set.mem_sdiff, and_comm]
    exact ⟨hb_u, h_eq.symm ▸ hgt⟩
  · rcases Set.mem_iUnion₂.mp ha with ⟨h₀, hh₀, hah₀⟩
    refine (Set.ncard_le_ncard ?_).trans
      ((isTopDJoined_iff _ _ _ _).mp (P.top_dJoined_biUnion h₀) a hah₀)
    intro b ⟨hb_nadj, hb_u⟩
    rcases Set.mem_iUnion₂.mp hb_u with ⟨h, hle, hbh⟩
    exact ⟨Set.mem_iUnion₂.mpr ⟨h, hh₀.trans hle, hbh⟩, hb_nadj⟩

/-- Cardinality upper bound on the marked top vertex set $M$ (`P.markedTop`): when $G$ is finite
and $n''\Lambda_k$-free with $1 \le k \le d + 1$ and
$n = \max(\max(n', n''), \max(m', m''))$, the marked top set satisfies
$|M| \le z \cdot (n \cdot k \cdot d^2)$. -/
theorem ncard_markedTop_le [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    {n' n'' m' m'' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hG_lam : G.IsInducedSubgraphFree (nLambda n'' k)) :
    let n : ℕ := max (max n' n'') (max m' m'')
    P.markedTop.ncard ≤ z * (n * k * d ^ 2) := by
  intro n
  have hn'' : n'' ≤ n := (le_max_right n' n'').trans (le_max_left _ _)
  have h_each : ∀ i : Fin z,
      {a ∈ P.bagA i |
        d < (G.topNeighborSet a ∩ ⋃ (h : Fin z) (_ : h.val < i.val), P.bagB h).ncard}.ncard ≤
        n * k * d ^ 2 := fun i ↦ by
    refine (Set.ncard_le_ncard ?_).trans (P.ncard_markedTop_trace_le hk hkd hn'' hG_lam i.val)
    exact fun _ ⟨hai, hgt⟩ ↦ ⟨Set.mem_iUnion₂.mpr ⟨i, le_rfl, hai⟩, hgt⟩
  exact (ncard_iUnion_fin_le _ h_each).trans_eq (Nat.mul_comm _ z)

/-- Cardinality upper bound on the marked bottom vertex set $N$ (`P.markedBot`): when $G$ is finite
and $\overline{m'\varUpsilon_k}^{\mathrm{bip}}$-free with $1 \le k \le d + 1$ and
$n = \max(\max(n', n''), \max(m', m''))$, the marked bottom set satisfies
$|N| \le z \cdot (n \cdot k \cdot d^2)$. -/
theorem ncard_markedBot_le [Finite A] [Finite B] (P : ForwardJoinTemplate G z d)
    {n' n'' m' m'' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hG_cu : G.IsInducedSubgraphFree (nUpsilon m' k).compl) :
    let n : ℕ := max (max n' n'') (max m' m'')
    P.markedBot.ncard ≤ z * (n * k * d ^ 2) := by
  intro n
  have hm' : m' ≤ n := (le_max_left m' m'').trans (le_max_right _ _)
  have h_each : ∀ i : Fin z,
      {b ∈ P.bagB i |
        d < ((⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \
          G.botNeighborSet b).ncard}.ncard ≤
        n * k * d ^ 2 := fun i ↦ by
    refine (Set.ncard_le_ncard ?_).trans (P.ncard_markedBot_trace_le hk hkd hm' hG_cu i.val)
    exact fun _ ⟨hbi, hgt⟩ ↦ ⟨Set.mem_iUnion₂.mpr ⟨i, le_rfl, hbi⟩, hgt⟩
  exact (ncard_iUnion_fin_le _ h_each).trans_eq (Nat.mul_comm _ z)

/-- General top marked-vertex partition theorem under a forward $d_1$-join parameter: if each
`P.bagA i` is $d_1$-joined to $\bigcup_{h \ge i + 2} B_h$, then `P.markedTop` partitions into
$3 n k d^2$ bags $M_s$ such that each $G[M_s, B]$ is $2\Lambda_{d_1 + d + 1}$-free. -/
theorem exists_markedTop_partition_of_top_dJoined [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n n'' k d₁ : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hn'' : n'' ≤ n) (hG : G.IsInducedSubgraphFree (nLambda n'' k))
    (htop : ∀ i : Fin z,
      IsTopDJoined G d₁ (P.bagA i) (⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), P.bagB h)) :
    ∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
      Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partM s) = P.markedTop ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (d₁ + d + 1)) := by
  let prefB : ℕ → Set B := fun l ↦ ⋃ (h : Fin z) (_ : h.val < l), P.bagB h
  have hpref_mono : Monotone prefB := fun _ _ hle _ hb ↦ by
    rcases Set.mem_iUnion₂.mp hb with ⟨h, hh, hbh⟩
    exact Set.mem_iUnion₂.mpr ⟨h, lt_of_lt_of_le hh hle, hbh⟩
  have hpref_compl : ∀ l : ℕ, (prefB l)ᶜ = ⋃ (h : Fin z) (_ : l ≤ h.val), P.bagB h := fun l ↦ by
    ext b; rcases P.exists_mem_bagB b with ⟨hb_idx, hbb⟩
    simp only [prefB, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
    exact ⟨fun hn ↦ ⟨hb_idx, Nat.le_of_not_lt (fun hlt ↦ hn hb_idx hlt hbb), hbb⟩,
      fun ⟨h, hle, hbh⟩ h' hlt hbh' ↦ not_le_of_gt hlt (P.eq_of_mem_bagB hbh hbh' ▸ hle)⟩
  have hfwd : ∀ (i : Fin z) (a : A), a ∈ P.bagA i →
      ((prefB (i.val + 2))ᶜ \ G.topNeighborSet a).ncard ≤ d₁ := fun i a ha ↦ by
    rw [hpref_compl]; exact (isTopDJoined_iff _ _ _ _).mp (htop i) a ha
  have hbwd : ∀ (l : ℕ) (b : B), b ∈ prefB l →
      (G.botNeighborSet b ∩ ⋃ (h : Fin z) (_ : l ≤ h.val), P.bagA h).ncard ≤ d := fun l b hb ↦ by
    rcases Set.mem_iUnion₂.mp hb with ⟨h₀, hh₀, hbh₀⟩
    refine (Set.ncard_le_ncard (Set.inter_subset_inter_right _ fun _ ha ↦ ?_)).trans
      ((isBotDCoJoined_iff _ _ _ _).mp (P.bot_dCoJoined_biUnion h₀) b hbh₀)
    rcases Set.mem_iUnion₂.mp ha with ⟨h, hle, hah⟩
    exact Set.mem_iUnion₂.mpr ⟨h, lt_of_lt_of_le hh₀ hle, hah⟩
  exact exists_marked_partition_of_monotone_prefix hk hkd
    (IsInducedSubgraphFree.nLambda_mono hG hn'' le_rfl)
    P.bagA P.pairwise_disjoint_bagA prefB hpref_mono hfwd hbwd

/-- Top marked-vertex partition ($2\Lambda_{2d}$-free form): when $G$ is finite and
$n''\Lambda_k$-free ($1 \le k \le d + 1$, $1 \le d$, $n'' \le n$) and each `P.bagA i` satisfies
the strict $(d - 1)$-joined forward bound, `P.markedTop` partitions into $3 n k d^2$ bags $M_s$
such that each $G[M_s, B]$ is $2\Lambda_{2d}$-free. -/
theorem exists_markedTop_partition [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n n'' k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hkd : k ≤ d + 1)
    (hn'' : n'' ≤ n) (hG : G.IsInducedSubgraphFree (nLambda n'' k))
    (htop : ∀ i : Fin z,
      IsTopDJoined G (d - 1) (P.bagA i) (⋃ (h : Fin z) (_ : i.val + 2 ≤ h.val), P.bagB h)) :
    ∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
      Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partM s) = P.markedTop ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * d)) := by
  have h_eq : d - 1 + d + 1 = 2 * d := by omega
  rw [← h_eq]
  exact P.exists_markedTop_partition_of_top_dJoined hk hkd hn'' hG htop

/-- Top marked-vertex partition from `ForwardJoinTemplate` alone ($d_1 = d$): `P.markedTop`
partitions into $3 n k d^2$ bags $M_s$ such that each $G[M_s, B]$ is $2\Lambda_{2d + 1}$-free. -/
theorem exists_markedTop_partition_two_mul_add_one [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n n'' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hn'' : n'' ≤ n) (hG : G.IsInducedSubgraphFree (nLambda n'' k)) :
    ∃ partM : Fin (3 * (n * k * d ^ 2)) → Set A,
      Pairwise (fun s t ↦ Disjoint (partM s) (partM t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partM s) = P.markedTop ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce (partM s) Set.univ).IsInducedSubgraphFree (nLambda 2 (2 * d + 1)) := by
  obtain ⟨partM, h_disj, h_union, h_free⟩ :=
    P.exists_markedTop_partition_of_top_dJoined hk hkd hn'' hG P.top_dJoined_biUnion
  exact ⟨partM, h_disj, h_union, fun s ↦ by rw [Nat.two_mul]; exact h_free s⟩

/-- General bottom marked-vertex partition theorem under a forward $d_1$-co-join parameter: if each
`P.bagB i` is $d_1$-co-joined to $\bigcup_{h > i} A_h$, then `P.markedBot` partitions into
$3 n k d^2$ bags $N_s$ such that each $G[A, N_s]$ is $2\varUpsilon_{d_1 + d + 1}$-free. -/
theorem exists_markedBot_partition_of_bot_dCoJoined [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n m' k d₁ : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hm' : m' ≤ n) (hG : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hbot : ∀ i : Fin z,
      IsBotDCoJoined G d₁ (P.bagB i) (⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h)) :
    ∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
      Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partN s) = P.markedBot ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (d₁ + d + 1)) := by
  let prefA : ℕ → Set A := fun l ↦ ⋃ (h : Fin z) (_ : h.val + 2 ≤ l), P.bagA h
  have hpref_mono : Monotone prefA := fun _ _ hle _ ha ↦ by
    rcases Set.mem_iUnion₂.mp ha with ⟨h, hh, hah⟩
    exact Set.mem_iUnion₂.mpr ⟨h, hh.trans hle, hah⟩
  have hpref_compl : ∀ i : Fin z, (prefA (i.val + 2))ᶜ =
      ⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h :=
    fun i ↦ by
      ext a; rcases P.exists_mem_bagA a with ⟨ha_idx, haa⟩
      simp only [prefA, Set.mem_compl_iff, Set.mem_iUnion, exists_prop, not_exists, not_and]
      exact ⟨fun hn ↦ ⟨ha_idx, by
          by_contra! hle; exact hn ha_idx (Nat.add_le_add_right hle 2) haa, haa⟩,
        fun ⟨h, hlt, hah⟩ h' hle hah' ↦ by have := P.eq_of_mem_bagA hah hah'; subst this; omega⟩
  have hfwd : ∀ (i : Fin z) (b : B), b ∈ P.bagB i →
      ((prefA (i.val + 2))ᶜ \ G.compl.swap.topNeighborSet b).ncard ≤ d₁ := fun i b hb ↦ by
    rw [hpref_compl]
    have h_eq : (⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h) \ G.compl.swap.topNeighborSet b =
        G.botNeighborSet b ∩ ⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h := by
            ext a; simp [and_comm]
    rw [h_eq]; exact (isBotDCoJoined_iff _ _ _ _).mp (hbot i) b hb
  have hbwd : ∀ (l : ℕ) (a : A), a ∈ prefA l →
      (G.compl.swap.botNeighborSet a ∩ ⋃ (h : Fin z) (_ : l ≤ h.val), P.bagB h).ncard ≤ d :=
    fun l a ha ↦ by
      rcases Set.mem_iUnion₂.mp ha with ⟨h₀, hh₀, hah₀⟩
      refine (Set.ncard_le_ncard ?_).trans
        ((isTopDJoined_iff _ _ _ _).mp (P.top_dJoined_biUnion h₀) a hah₀)
      intro b ⟨hb_nadj, hb_union⟩
      rcases Set.mem_iUnion₂.mp hb_union with ⟨h, hle, hbh⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨h, hh₀.trans hle, hbh⟩, hb_nadj⟩
  have hG_cs : G.compl.swap.IsInducedSubgraphFree (nLambda n k) := by
    rw [← isInducedSubgraphFree_swap_iff, swap_swap, nLambda_swap,
      ← isInducedSubgraphFree_compl_iff, compl_compl]
    exact IsInducedSubgraphFree.compl_nUpsilon_mono hG hm' le_rfl
  have hN_eq : (⋃ i : Fin z,
      {b ∈ P.bagB i | d < (G.compl.swap.topNeighborSet b ∩ prefA i.val).ncard}) = P.markedBot := by
    ext b; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, mem_markedBot, prefA]
    refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
    have h_eq : G.compl.swap.topNeighborSet b ∩ (⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) =
        (⋃ (h : Fin z) (_ : h.val + 2 ≤ i.val), P.bagA h) \ G.botNeighborSet b := by
      ext a; simp [Set.mem_sdiff, and_comm]
    rw [h_eq]
  obtain ⟨partN, hN_disj, hN_union, hN_free⟩ :=
    exists_marked_partition_of_monotone_prefix hk hkd hG_cs P.bagB P.pairwise_disjoint_bagB
      prefA hpref_mono hfwd hbwd
  rw [hN_eq] at hN_union
  refine ⟨partN, hN_disj, hN_union, fun s ↦ ?_⟩
  have h1 : ((G.swap.induce (partN s) Set.univ).compl).IsInducedSubgraphFree
      (nLambda 2 (d₁ + d + 1)) := hN_free s
  rw [← isInducedSubgraphFree_compl_nLambda_two_iff,
    isInducedSubgraphFree_compl_iff, ← isInducedSubgraphFree_swap_iff, induce_swap, swap_swap,
    nLambda_swap] at h1
  exact h1

/-- Bottom marked-vertex partition ($2\varUpsilon_{2d}$-free form): when $G$ is finite and
$\overline{m'\varUpsilon_k}^{\mathrm{bip}}$-free ($1 \le k \le d + 1$, $1 \le d$, $m' \le n$) and
each `P.bagB i` satisfies the strict $(d - 1)$-co-joined forward bound, `P.markedBot` partitions
into $3 n k d^2$ bags $N_s$ such that each $G[A, N_s]$ is $2\varUpsilon_{2d}$-free. -/
theorem exists_markedBot_partition [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n m' k : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d) (hkd : k ≤ d + 1)
    (hm' : m' ≤ n) (hG : G.IsInducedSubgraphFree (nUpsilon m' k).compl)
    (hbot : ∀ i : Fin z,
      IsBotDCoJoined G (d - 1) (P.bagB i) (⋃ (h : Fin z) (_ : i.val < h.val), P.bagA h)) :
    ∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
      Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partN s) = P.markedBot ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (2 * d)) := by
  have h_eq : d - 1 + d + 1 = 2 * d := by omega
  rw [← h_eq]
  exact P.exists_markedBot_partition_of_bot_dCoJoined hk hkd hm' hG hbot

/-- Bottom marked-vertex partition from `ForwardJoinTemplate` alone ($d_1 = d$): `P.markedBot`
partitions into $3 n k d^2$ bags $N_s$ such that each $G[A, N_s]$ is $2\varUpsilon_{2d + 1}$-free.
-/
theorem exists_markedBot_partition_two_mul_add_one [Finite A] [Finite B]
    (P : ForwardJoinTemplate G z d) {n m' k : ℕ} (hk : 1 ≤ k) (hkd : k ≤ d + 1)
    (hm' : m' ≤ n) (hG : G.IsInducedSubgraphFree (nUpsilon m' k).compl) :
    ∃ partN : Fin (3 * (n * k * d ^ 2)) → Set B,
      Pairwise (fun s t ↦ Disjoint (partN s) (partN t)) ∧
      (⋃ s : Fin (3 * (n * k * d ^ 2)), partN s) = P.markedBot ∧
      ∀ s : Fin (3 * (n * k * d ^ 2)),
        (G.induce Set.univ (partN s)).IsInducedSubgraphFree (nUpsilon 2 (2 * d + 1)) := by
  obtain ⟨partN, h_disj, h_union, h_free⟩ :=
    P.exists_markedBot_partition_of_bot_dCoJoined hk hkd hm' hG P.bot_dCoJoined_biUnion
  exact ⟨partN, h_disj, h_union, fun s ↦ by rw [Nat.two_mul]; exact h_free s⟩

end ForwardJoinTemplate

end MarkedVerticesBoundsAndPartitions

section NonVacuityWitness

/-- Explicit bipartite graph on `Fin 3` and `Fin 4` witnessing a `ForwardJoinTemplate` of length
$z = 4$ and parameter $d = 1$ with simultaneously nonempty marked and unmarked vertex sets on both
sides. -/
private def markedWitnessGraph : BipartiteGraph (Fin 3) (Fin 4) :=
  ofAdj (fun a b ↦ a = 2 ∨ b = 2)

private lemma markedWitnessGraph_def :
    markedWitnessGraph = ofAdj (fun (a : Fin 3) (b : Fin 4) ↦ a = 2 ∨ b = 2) := by rfl

private lemma markedWitnessGraph_adj (a : Fin 3) (b : Fin 4) :
    markedWitnessGraph.Adj a b ↔ a = 2 ∨ b = 2 := Iff.rfl

/-- Forward $1$-join template of length $z = 4$ on `markedWitnessGraph`, placing `0, 1 : Fin 3` in
bag `0`, `2 : Fin 3` in bag `2`, and each `i : Fin 4` in bottom bag `i`. -/
private def markedWitnessForwardTemplate : ForwardJoinTemplate markedWitnessGraph 4 1 where
  bagA i := if i = 0 then {0, 1} else if i = 2 then {2} else ∅
  bagB i := {i}
  pairwise_disjoint_bagA i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  iUnion_bagA := by
    ext a; fin_cases a <;> simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
  pairwise_disjoint_bagB _ _ hij := Set.disjoint_singleton.mpr hij
  iUnion_bagB := by ext b; simp
  top_dJoined i := by
    rw [isTopDJoined_iff]
    intro a ha
    rw [iUnion_ite_eq_biUnion]
    fin_cases i <;> dsimp at ha ⊢
    · refine (Set.ncard_le_ncard (t := ({3} : Set (Fin 4))) ?_).trans (by simp)
      intro b ⟨hb_u, hb_nadj⟩
      rcases Set.mem_iUnion₂.mp hb_u with ⟨h, hh, hbh⟩
      rw [Set.mem_singleton_iff.mp hbh] at hb_nadj ⊢
      fin_cases h <;> simp [markedWitnessGraph, mem_topNeighborSet] at hh hb_nadj ⊢
    · exact False.elim ha
    · have h_empty : (⋃ (h : Fin 4) (_ : 4 ≤ h.val), ({h} : Set (Fin 4))) \
          markedWitnessGraph.topNeighborSet a = ∅ := by
        ext b; simp only [Set.mem_sdiff, Set.mem_iUnion, exists_prop, Set.mem_empty_iff_false,
          iff_false, not_and]; rintro ⟨h, hh, _⟩; omega
      rw [h_empty]; simp
    · exact False.elim ha
  bot_dCoJoined i := by
    rw [isBotDCoJoined_iff]
    intro b hb
    rw [Set.mem_singleton_iff.mp hb, iUnion_ite_eq_biUnion]
    refine (Set.ncard_le_ncard (t := ({2} : Set (Fin 3))) ?_).trans (by simp)
    intro a ⟨_, ha_u⟩
    rcases Set.mem_iUnion₂.mp ha_u with ⟨h, hh, hah⟩
    fin_cases h <;> dsimp at hh hah
    · omega
    · exact False.elim hah
    · exact hah
    · exact False.elim hah

/-- Non-vacuity and non-tautology witness: in `markedWitnessForwardTemplate`, `2 : Fin 3` is in
`markedTop`, `0 : Fin 3` is in `unmarkedTop`, `3 : Fin 4` is in `markedBot`, and `0 : Fin 4` is in
`unmarkedBot`. -/
private theorem mem_markedTop_and_markedBot_markedWitness :
    (2 : Fin 3) ∈ markedWitnessForwardTemplate.markedTop ∧
      (0 : Fin 3) ∈ markedWitnessForwardTemplate.unmarkedTop ∧
      (3 : Fin 4) ∈ markedWitnessForwardTemplate.markedBot ∧
      (0 : Fin 4) ∈ markedWitnessForwardTemplate.unmarkedBot := by
  have ha2 : (2 : Fin 3) ∈ markedWitnessForwardTemplate.bagA 2 := by
    simp [markedWitnessForwardTemplate]
  have ha0 : (0 : Fin 3) ∈ markedWitnessForwardTemplate.bagA 0 := by
    simp [markedWitnessForwardTemplate]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [markedWitnessForwardTemplate.mem_markedTop_iff_of_mem_bagA ha2]
    have h_eq : markedWitnessGraph.topNeighborSet 2 ∩
        (⋃ (h : Fin 4) (_ : h.val < (2 : Fin 4).val), markedWitnessForwardTemplate.bagB h) =
        ({0, 1} : Set (Fin 4)) := by
      ext b; fin_cases b <;>
        simp [markedWitnessGraph, markedWitnessForwardTemplate, mem_topNeighborSet]
    rw [h_eq, Set.ncard_pair (by decide)]; omega
  · rw [ForwardJoinTemplate.mem_unmarkedTop,
      markedWitnessForwardTemplate.mem_markedTop_iff_of_mem_bagA ha0]
    simp
  · rw [markedWitnessForwardTemplate.mem_markedBot_iff_of_mem_bagB (i := 3) rfl]
    have h_eq : (⋃ (h : Fin 4) (_ : h.val + 2 ≤ (3 : Fin 4).val),
        markedWitnessForwardTemplate.bagA h) \ markedWitnessGraph.botNeighborSet 3 =
        ({0, 1} : Set (Fin 3)) := by
      ext a; constructor
      · rintro ⟨ha_u, _⟩
        rcases Set.mem_iUnion₂.mp ha_u with ⟨h, hh, hah⟩
        fin_cases h <;> dsimp [markedWitnessForwardTemplate] at hh hah
        · exact hah
        · exact False.elim hah
        · omega
        · omega
      · intro ha_mem
        refine ⟨Set.mem_iUnion₂.mpr ⟨0, by decide, by simpa [markedWitnessForwardTemplate]⟩, ?_⟩
        fin_cases a <;> simp [markedWitnessGraph, mem_botNeighborSet] at ha_mem ⊢
    rw [h_eq, Set.ncard_pair (by decide)]; omega
  · rw [ForwardJoinTemplate.mem_unmarkedBot,
      markedWitnessForwardTemplate.mem_markedBot_iff_of_mem_bagB (i := 0) rfl]
    simp

end NonVacuityWitness

end PaperLib.BipartiteGraph
