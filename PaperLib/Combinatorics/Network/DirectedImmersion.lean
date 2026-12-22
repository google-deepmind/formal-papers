/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Combinatorics.Network.Excess
public import TauCeti.Combinatorics.Network.Walk

import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.CutSubmodular
import TauCeti.Combinatorics.Network.Menger.Edge

/-!
# Directed Immersions, Trails, Walk Splitting, Arrow Reversal, and Cut-Size Menger Duality

Reusable directed-network infrastructure on arrow families `Q : V → V → Type*`
(multidigraphs supporting parallel arcs, antiparallel arcs, and loops):

1. **Looplessness, trails, path incidence, arc order, and canonical splitting**: `IsLoopless`,
   `ArrowWalk.arrows_injective`, `ArrowWalk.IsTrail`, simple-path incidence lemmas, strict arc
   traversal order `ArrowWalk.ArcLt` (a strict total order on trail arcs with unique minima and
   maxima on nonempty finite subsets), and canonical walk splitting/trimming (`prefixBefore`,
   `prefixThrough`, `suffixAfter`, `suffixFrom`, `subwalkBetween`).
2. **Full arrow reversal (`ReverseHom`)**: `ReverseHom`, `reverseArrow`, `ArrowWalk.reverse`, and
   `arrowWalkReverseEquiv`.
3. **Directed immersions (`IsDirectedImmersion`, `HasDirectedImmersion`)**: walk substitution
   `ArrowWalk.subst`, trail/path/walk equivalences, reflexivity, transitivity, reversal duality,
   vertex-cardinality bounds, and out-degree and in-degree embeddings for loopless patterns.
4. **Arc-disjoint path connectivity and cut-size Menger duality**: `HasArcDisjointPaths`,
   `cutSize`, and `maxArcDisjointPaths`, with weak duality, cut-size Menger attainment,
   submodularity, reversal symmetry, immersion monotonicity, and nontrivial witnesses on `Fin 2`
   and `Fin 3`.

## Main declarations

* `TauCeti.IsLoopless`, `TauCeti.ArrowWalk.arrows_injective`, `TauCeti.ArrowWalk.IsTrail`,
  `TauCeti.ArrowWalk.ArcLt`, `TauCeti.ArrowWalk.prefixBefore`, `TauCeti.ArrowWalk.prefixThrough`,
  `TauCeti.ArrowWalk.suffixAfter`, `TauCeti.ArrowWalk.suffixFrom`,
  `TauCeti.ArrowWalk.subwalkBetween`, `TauCeti.ArrowWalk.IsTrail.existsUnique_min_arcLt`,
  `TauCeti.ArrowWalk.IsTrail.existsUnique_max_arcLt`.
* `TauCeti.ReverseHom`, `TauCeti.reverseArrow`, `TauCeti.ArrowWalk.reverse`,
  `TauCeti.arrowWalkReverseEquiv`, `TauCeti.isLoopless_reverseHom_iff`.
* `TauCeti.ArrowWalk.subst`, `TauCeti.IsDirectedImmersion`, `TauCeti.HasDirectedImmersion`,
  `TauCeti.isDirectedImmersion_iff_exists_isPath`,
  `TauCeti.isDirectedImmersion_iff_exists_arrowWalk`, `TauCeti.hasDirectedImmersion_refl`,
  `TauCeti.HasDirectedImmersion.trans`, `TauCeti.hasDirectedImmersion_reverse_iff`,
  `TauCeti.IsDirectedImmersion.outArrowEmbedding`, `TauCeti.IsDirectedImmersion.inArrowEmbedding`.
* `TauCeti.HasArcDisjointPaths`, `TauCeti.cutSize`, `TauCeti.maxArcDisjointPaths`,
  `TauCeti.le_maxArcDisjointPaths_iff`, `TauCeti.maxArcDisjointPaths_le_cutSize`,
  `TauCeti.exists_cut_cutSize_eq_maxArcDisjointPaths`,
  `TauCeti.le_maxArcDisjointPaths_iff_forall_cutSize`, `TauCeti.maxArcDisjointPaths_reverse`.

## References

* Łukasz Bożyk, Oscar Defrain, Karolina Okrasa, Michał Pilipczuk, *On digraphs without onion
  star immersions*, arXiv:2211.15477 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Finset

universe u v w z

/-! ### 1. Looplessness, Trails, Path Incidence, and Walk Splitting -/

section LooplessAndTrail

variable {V : Type u} {Q : V → V → Type v}

/-- An arrow family `Q` is *loopless* when no vertex has an arrow to itself. -/
def IsLoopless (Q : V → V → Type v) : Prop := ∀ v : V, IsEmpty (Q v v)

theorem isLoopless_def (Q : V → V → Type v) : IsLoopless Q = ∀ v : V, IsEmpty (Q v v) := (rfl)

theorem isLoopless_iff (Q : V → V → Type v) : IsLoopless Q ↔ ∀ v : V, IsEmpty (Q v v) := Iff.rfl

/-- Every arrow in a loopless arrow family has distinct endpoints. -/
theorem IsLoopless.ne_of_arrow (hQ : IsLoopless Q) {x y : V} (e : Q x y) : x ≠ y := by
  rintro rfl; exact (hQ x).false e

namespace ArrowWalk

variable {s t x y : V}

/-- A walk is uniquely determined by its endpoints and its list of traversed arrows. -/
theorem arrows_injective :
    Function.Injective (arrows : ArrowWalk Q s t → List (Σ u w, Q u w)) := by
  intro p q h
  induction p with
  | nil => cases q with | nil => rfl | cons _ _ => simp at h
  | @cons u _ p e ih =>
    cases q with
    | nil => simp at h
    | @cons u' _ q e' =>
      have hr := congrArg List.reverse h
      simp only [arrows_cons, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.singleton_append, List.cons.injEq] at hr
      obtain ⟨ha, hp⟩ := hr
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 ha
      obtain ⟨-, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he)
      obtain rfl := eq_of_heq he
      obtain rfl := ih (List.reverse_injective hp)
      rfl

@[simp]
theorem arrows_eq_iff {p q : ArrowWalk Q s t} : p.arrows = q.arrows ↔ p = q :=
  arrows_injective.eq_iff

/-- The sources of the arrows traversed by a walk are its vertices before the last. -/
theorem map_source_arrows (p : ArrowWalk Q s t) :
    p.arrows.map (fun a ↦ a.1) = p.vertices.dropLast := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [arrows_cons, List.map_append, List.map_singleton, ih, vertices_cons,
      List.concat_eq_append, List.dropLast_concat]
    exact @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ _ _ p

/-- The target of every arrow traversed by a walk is one of its vertices. -/
theorem target_mem_vertices_of_mem_arrows (p : ArrowWalk Q s t) {e : Q x y}
    (he : ⟨x, y, e⟩ ∈ p.arrows) : y ∈ p.vertices := by
  rw [vertices_eq_cons_map_target_arrows]
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) he)

/-! #### Trails and simple-path incidence -/

/-- A directed *trail*: a walk that traverses no arrow twice. -/
def IsTrail (p : ArrowWalk Q s t) : Prop := p.arrows.Nodup

theorem isTrail_def (p : ArrowWalk Q s t) : p.IsTrail = p.arrows.Nodup := (rfl)

@[grind =]
theorem isTrail_iff (p : ArrowWalk Q s t) : p.IsTrail ↔ p.arrows.Nodup := Iff.rfl

@[simp]
theorem isTrail_nil (s : V) : (nil s : ArrowWalk Q s s).IsTrail := by simp [isTrail_iff]

@[simp]
theorem isTrail_cons (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).IsTrail ↔ p.IsTrail ∧ ⟨t, x, e⟩ ∉ p.arrows := by
  rw [isTrail_iff, isTrail_iff, arrows_cons, List.nodup_append]
  exact ⟨fun ⟨h₁, _, h₃⟩ ↦ ⟨h₁, fun hm ↦ h₃ _ hm _ (List.mem_singleton_self _) rfl⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁, List.nodup_singleton _, fun _ hm _ hb heq ↦
      h₂ ((List.mem_singleton.1 hb) ▸ heq ▸ hm)⟩⟩

/-- Every simple path is a trail. -/
theorem IsPath.isTrail {p : ArrowWalk Q s t} (hp : p.IsPath) : p.IsTrail := hp.nodup_arrows

/-- Every directed cycle is a trail. -/
theorem IsCycle.isTrail {c : ArrowWalk Q s s} (hc : c.IsCycle) : c.IsTrail := hc.nodup_arrows

/-- An initial segment of a trail is a trail. -/
theorem IsTrail.of_comp_left {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : (p.comp p').IsTrail) : p.IsTrail := by
  rw [isTrail_iff, arrows_comp] at hp; exact hp.of_append_left

/-- A final segment of a trail is a trail. -/
theorem IsTrail.of_comp_right {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : (p.comp p').IsTrail) : p'.IsTrail := by
  rw [isTrail_iff, arrows_comp] at hp; exact hp.of_append_right

/-- Removing the last arrow of a trail leaves a trail. -/
theorem IsTrail.of_cons {p : ArrowWalk Q s t} {e : Q t x} (hp : (p.cons e).IsTrail) : p.IsTrail :=
  ((isTrail_cons p e).1 hp).1

/-- The two halves of a concatenated trail are arrow-disjoint. -/
theorem IsTrail.disjoint_of_comp {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : (p.comp p').IsTrail) : p.arrows.Disjoint p'.arrows := by
  rw [isTrail_iff, arrows_comp, List.nodup_append] at hp
  exact fun a ha₁ ha₂ ↦ hp.2.2 a ha₁ a ha₂ rfl

/-- Concatenating two arrow-disjoint trails yields a trail. -/
theorem IsTrail.comp_of_disjoint {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : p.IsTrail) (hp' : p'.IsTrail) (hdisj : p.arrows.Disjoint p'.arrows) :
    (p.comp p').IsTrail := by
  rw [isTrail_iff, arrows_comp, List.nodup_append]
  exact ⟨hp, hp', fun _ ha₁ _ ha₂ hab ↦ hdisj ha₁ (hab ▸ ha₂)⟩

/-- A concatenation of walks is a trail iff both factors are trails with disjoint arrow lists. -/
theorem isTrail_comp_iff {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x} :
    (p.comp p').IsTrail ↔ p.IsTrail ∧ p'.IsTrail ∧ p.arrows.Disjoint p'.arrows :=
  ⟨fun h ↦ ⟨h.of_comp_left, h.of_comp_right, h.disjoint_of_comp⟩,
    fun ⟨hp, hp', hdisj⟩ ↦ hp.comp_of_disjoint hp' hdisj⟩

/-- Every vertex is the source of at most one arrow on a simple path. -/
theorem IsPath.eq_of_mem_arrows_source_eq {p : ArrowWalk Q s t} (hp : p.IsPath)
    {a₁ a₂ : Σ u w, Q u w} (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (h : a₁.1 = a₂.1) :
    a₁ = a₂ := by
  have hnd : (p.arrows.map fun a ↦ a.1).Nodup := by
    rw [map_source_arrows]; exact ((isPath_def p).1 hp).sublist (List.dropLast_sublist _)
  exact (List.nodup_map_iff_inj_on hp.nodup_arrows).1 hnd a₁ ha₁ a₂ ha₂ h

/-- Every vertex is the target of at most one arrow on a simple path. -/
theorem IsPath.eq_of_mem_arrows_target_eq {p : ArrowWalk Q s t} (hp : p.IsPath)
    {a₁ a₂ : Σ u w, Q u w} (ha₁ : a₁ ∈ p.arrows) (ha₂ : a₂ ∈ p.arrows) (h : a₁.2.1 = a₂.2.1) :
    a₁ = a₂ := by
  have hnd : (p.arrows.map fun a ↦ a.2.1).Nodup := by
    rw [map_target_arrows]; exact ((isPath_def p).1 hp).tail
  exact (List.nodup_map_iff_inj_on hp.nodup_arrows).1 hnd a₁ ha₁ a₂ ha₂ h

/-- No arrow traversed by a simple path has the path's source as its target. -/
theorem IsPath.snd_ne_source_of_mem_arrows {p : ArrowWalk Q s t} (hp : p.IsPath)
    {a : Σ u w, Q u w} (ha : a ∈ p.arrows) : a.2.1 ≠ s := by
  rw [isPath_def, vertices_eq_cons_map_target_arrows, List.nodup_cons] at hp
  exact fun h ↦ hp.1 (List.mem_map.2 ⟨a, ha, h⟩)

/-- No arrow traversed by a simple path is a self-loop. -/
theorem IsPath.source_ne_target_of_mem_arrows_self {p : ArrowWalk Q s t} (hp : p.IsPath)
    {a : Σ u w, Q u w} (ha : a ∈ p.arrows) : a.1 ≠ a.2.1 := by
  obtain ⟨u, v, e⟩ := a
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_comp_cons_comp_of_mem_arrows ha
  clear ha; dsimp only; rintro rfl
  have h := hp.of_comp_right
  rw [isPath_def, vertices_nil_cons_comp, List.nodup_cons] at h
  exact h.1 (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p₂)

/-! #### Strict arc order and canonical splitting/trimming -/

private lemma list_append_cons_inj_of_nodup {α : Type*} {l₁ l₂ r₁ r₂ : List α} {a : α}
    (hnd : (l₁ ++ a :: r₁).Nodup) (heq : l₁ ++ a :: r₁ = l₂ ++ a :: r₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => simpa using heq
    | cons _ _ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, hr⟩ := heq
      rw [List.nil_append, List.nodup_cons] at hnd
      exact (hnd.1 (hr ▸ List.mem_append_right _ (List.mem_cons_self ..))).elim
  | cons b l₁ ih =>
    cases l₂ with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      obtain ⟨rfl, _⟩ := heq
      rw [List.cons_append, List.nodup_cons] at hnd
      exact (hnd.1 (List.mem_append_right _ (List.mem_cons_self ..))).elim
    | cons _ l₂ =>
      simp only [List.cons_append, List.cons.injEq] at heq
      obtain ⟨rfl, heq'⟩ := heq
      rw [List.cons_append, List.nodup_cons] at hnd
      obtain ⟨hl, hr⟩ := ih hnd.2 heq'
      exact ⟨congrArg (b :: ·) hl, hr⟩

section Splitting

variable {p : ArrowWalk Q s t} {a b c : Σ u w, Q u w}

/-- Splitting a trail at a traversed arrow is unique. -/
theorem IsTrail.split_unique (hp : p.IsTrail) {e : Q x y}
    {p₁ q₁ : ArrowWalk Q s x} {p₂ q₂ : ArrowWalk Q y t}
    (hp_eq : p = p₁.comp (((nil x).cons e).comp p₂))
    (hq_eq : p = q₁.comp (((nil x).cons e).comp q₂)) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have h₁ := congrArg arrows hp_eq
  have h₂ := congrArg arrows hq_eq
  simp only [arrows_comp, arrows_cons, arrows_nil, List.nil_append,
    List.singleton_append] at h₁ h₂
  obtain ⟨hl, hr⟩ := list_append_cons_inj_of_nodup (h₁ ▸ (isTrail_iff p).1 hp) (h₁.symm.trans h₂)
  exact ⟨arrows_injective hl, arrows_injective hr⟩

/-- Strict traversal order along a walk: `p.ArcLt a b` holds when `a` occurs at a strictly smaller
index than `b` in `p.arrows`. -/
def ArcLt (p : ArrowWalk Q s t) (a b : Σ u w, Q u w) : Prop :=
  ∃ (i j : ℕ) (hi : i < p.arrows.length) (hj : j < p.arrows.length),
    i < j ∧ p.arrows[i] = a ∧ p.arrows[j] = b

theorem arcLt_def (p : ArrowWalk Q s t) (a b : Σ u w, Q u w) :
    p.ArcLt a b = (∃ (i j : ℕ) (hi : i < p.arrows.length) (hj : j < p.arrows.length),
      i < j ∧ p.arrows[i] = a ∧ p.arrows[j] = b) := (rfl)

theorem arcLt_iff (p : ArrowWalk Q s t) (a b : Σ u w, Q u w) :
    p.ArcLt a b ↔ ∃ (i j : ℕ) (hi : i < p.arrows.length) (hj : j < p.arrows.length),
      i < j ∧ p.arrows[i] = a ∧ p.arrows[j] = b := Iff.rfl

theorem ArcLt.mem_left (h : p.ArcLt a b) : a ∈ p.arrows := by
  obtain ⟨_, _, hi, _, _, rfl, _⟩ := h; exact List.getElem_mem hi

theorem ArcLt.mem_right (h : p.ArcLt a b) : b ∈ p.arrows := by
  obtain ⟨_, _, _, hj, _, _, rfl⟩ := h; exact List.getElem_mem hj

/-- Along a trail, `ArcLt` is irreflexive. -/
theorem IsTrail.arcLt_irrefl (hp : p.IsTrail) (a : Σ u w, Q u w) : ¬ p.ArcLt a a := by
  rintro ⟨i, j, hi, hj, hij, ha₁, ha₂⟩
  exact hij.ne ((List.Nodup.getElem_inj_iff hp).1 (ha₁.trans ha₂.symm))

/-- Along a trail, `ArcLt` is transitive. -/
theorem IsTrail.arcLt_trans (hp : p.IsTrail) (hab : p.ArcLt a b) (hbc : p.ArcLt b c) :
    p.ArcLt a c := by
  obtain ⟨i, j, hi, hj, hij, ha, hb⟩ := hab
  obtain ⟨j', k, hj', hk, hjk, hb', hc⟩ := hbc
  have hjj' : j = j' := (List.Nodup.getElem_inj_iff hp).1 (hb.trans hb'.symm)
  exact ⟨i, k, hi, hk, hij.trans (hjj' ▸ hjk), ha, hc⟩

/-- Along a trail, `ArcLt` is asymmetric. -/
theorem IsTrail.arcLt_asymm (hp : p.IsTrail) (hab : p.ArcLt a b) : ¬ p.ArcLt b a :=
  fun hba ↦ hp.arcLt_irrefl a (hp.arcLt_trans hab hba)

/-- Along a trail, strictly ordered arcs are distinct. -/
theorem IsTrail.arcLt_ne (hp : p.IsTrail) (hab : p.ArcLt a b) : a ≠ b :=
  fun h ↦ hp.arcLt_irrefl a (h ▸ hab)

/-- Any two arcs traversed by a walk are either equal or comparable under `ArcLt`. -/
theorem arcLt_trichotomous (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) (hb : b ∈ p.arrows) :
    p.ArcLt a b ∨ a = b ∨ p.ArcLt b a := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Or.inl ⟨i, j, hi, hj, hij, rfl, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨j, i, hj, hi, hji, rfl, rfl⟩)

/-- Along a trail, `ArcLt` defines a strict total order on the traversed arcs. -/
theorem IsTrail.isStrictTotalOrder_arcLt (hp : p.IsTrail) :
    IsStrictTotalOrder {a // a ∈ p.arrows} (fun x y ↦ p.ArcLt x.val y.val) where
  trans _ _ _ := hp.arcLt_trans
  irrefl x := hp.arcLt_irrefl x.val
  trichotomous x y h₁ h₂ := by
    rcases arcLt_trichotomous p x.property y.property with h | h | h
    · exact (h₁ h).elim
    · exact Subtype.ext h
    · exact (h₂ h).elim

/-- Along a trail, `ArcLt a b` is equivalent to `a` and `b` lying on the trail with
`p.arrows.idxOf a < p.arrows.idxOf b`. -/
theorem IsTrail.arcLt_iff_idxOf_lt [BEq (Σ u w, Q u w)] [LawfulBEq (Σ u w, Q u w)]
    (hp : p.IsTrail) :
    p.ArcLt a b ↔ a ∈ p.arrows ∧ b ∈ p.arrows ∧ p.arrows.idxOf a < p.arrows.idxOf b := by
  constructor
  · rintro ⟨i, j, hi, hj, hij, rfl, rfl⟩
    refine ⟨List.getElem_mem hi, List.getElem_mem hj, ?_⟩
    rw [List.Nodup.idxOf_getElem hp i hi, List.Nodup.idxOf_getElem hp j hj]; exact hij
  · rintro ⟨ha, hb, hlt⟩
    exact ⟨p.arrows.idxOf a, p.arrows.idxOf b, List.idxOf_lt_length_of_mem ha,
      List.idxOf_lt_length_of_mem hb, hlt, List.getElem_idxOf _, List.getElem_idxOf _⟩

/-- The prefix of a walk strictly before a traversed arrow `a`. Canonical on trails. -/
noncomputable def prefixBefore (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) : ArrowWalk Q s a.1 :=
  (exists_eq_comp_cons_comp_of_mem_arrows (e := a.2.2) ha).choose

/-- The suffix of a walk strictly after a traversed arrow `a`. Canonical on trails. -/
noncomputable def suffixAfter (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) : ArrowWalk Q a.2.1 t :=
  (exists_eq_comp_cons_comp_of_mem_arrows (e := a.2.2) ha).choose_spec.choose

/-- The prefix of a walk up to and including a traversed arrow `a`. -/
noncomputable def prefixThrough (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) : ArrowWalk Q s a.2.1 :=
  (p.prefixBefore ha).cons a.2.2

/-- The suffix of a walk starting with a traversed arrow `a`. -/
noncomputable def suffixFrom (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) : ArrowWalk Q a.1 t :=
  ((nil a.1).cons a.2.2).comp (p.suffixAfter ha)

theorem prefixThrough_def (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    p.prefixThrough ha = (p.prefixBefore ha).cons a.2.2 := (rfl)

theorem suffixFrom_def (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    p.suffixFrom ha = ((nil a.1).cons a.2.2).comp (p.suffixAfter ha) := (rfl)

/-- Composing the prefix before `a` with the suffix from `a` recovers `p`. -/
theorem prefixBefore_comp_suffixFrom (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).comp (p.suffixFrom ha) = p :=
  (exists_eq_comp_cons_comp_of_mem_arrows (e := a.2.2) ha).choose_spec.choose_spec.symm

/-- Composing the prefix through `a` with the suffix after `a` recovers `p`. -/
theorem prefixThrough_comp_suffixAfter (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixThrough ha).comp (p.suffixAfter ha) = p := by
  apply arrows_injective
  conv_rhs => rw [← prefixBefore_comp_suffixFrom p ha]
  simp [prefixThrough_def, suffixFrom_def, List.append_assoc]

/-- The arrow list of `p` decomposes at `a` into `prefixBefore`, `a`, and `suffixAfter`. -/
theorem arrows_eq_prefixBefore_cons_suffixAfter (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    p.arrows = (p.prefixBefore ha).arrows ++ a :: (p.suffixAfter ha).arrows := by
  conv_lhs => rw [← prefixBefore_comp_suffixFrom p ha]
  simp [suffixFrom_def]

@[simp]
theorem arrows_prefixThrough (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixThrough ha).arrows = (p.prefixBefore ha).arrows ++ [a] := by
  rw [prefixThrough_def, arrows_cons]

@[simp]
theorem arrows_suffixFrom (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.suffixFrom ha).arrows = a :: (p.suffixAfter ha).arrows := by simp [suffixFrom_def]

theorem arrows_prefixBefore_subset (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).arrows ⊆ p.arrows :=
  arrows_eq_prefixBefore_cons_suffixAfter p ha ▸ List.subset_append_left _ _

theorem arrows_prefixThrough_subset (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixThrough ha).arrows ⊆ p.arrows := by
  conv_rhs => rw [← prefixThrough_comp_suffixAfter p ha]
  rw [arrows_comp]; exact List.subset_append_left _ _

theorem arrows_suffixFrom_subset (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.suffixFrom ha).arrows ⊆ p.arrows := by
  conv_rhs => rw [← prefixBefore_comp_suffixFrom p ha]
  rw [arrows_comp]; exact List.subset_append_right _ _

theorem arrows_suffixAfter_subset (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.suffixAfter ha).arrows ⊆ p.arrows := by
  conv_rhs => rw [← prefixThrough_comp_suffixAfter p ha]
  rw [arrows_comp]; exact List.subset_append_right _ _

theorem length_prefixBefore_lt (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).length < p.length := by
  rw [← length_arrows, ← length_arrows, arrows_eq_prefixBefore_cons_suffixAfter p ha]; simp

theorem length_suffixAfter_lt (p : ArrowWalk Q s t) (ha : a ∈ p.arrows) :
    (p.suffixAfter ha).length < p.length := by
  rw [← length_arrows, ← length_arrows, arrows_eq_prefixBefore_cons_suffixAfter p ha]; simp; omega

theorem IsTrail.prefixBefore (hp : p.IsTrail) (ha : a ∈ p.arrows) : (p.prefixBefore ha).IsTrail :=
  (prefixBefore_comp_suffixFrom p ha ▸ hp).of_comp_left

theorem IsTrail.prefixThrough (hp : p.IsTrail) (ha : a ∈ p.arrows) : (p.prefixThrough ha).IsTrail :=
  (prefixThrough_comp_suffixAfter p ha ▸ hp).of_comp_left

theorem IsTrail.suffixFrom (hp : p.IsTrail) (ha : a ∈ p.arrows) : (p.suffixFrom ha).IsTrail :=
  (prefixBefore_comp_suffixFrom p ha ▸ hp).of_comp_right

theorem IsTrail.suffixAfter (hp : p.IsTrail) (ha : a ∈ p.arrows) : (p.suffixAfter ha).IsTrail :=
  (prefixThrough_comp_suffixAfter p ha ▸ hp).of_comp_right

theorem IsPath.prefixBefore (hp : p.IsPath) (ha : a ∈ p.arrows) : (p.prefixBefore ha).IsPath :=
  (prefixBefore_comp_suffixFrom p ha ▸ hp).of_comp_left

theorem IsPath.prefixThrough (hp : p.IsPath) (ha : a ∈ p.arrows) : (p.prefixThrough ha).IsPath :=
  (prefixThrough_comp_suffixAfter p ha ▸ hp).of_comp_left

theorem IsPath.suffixFrom (hp : p.IsPath) (ha : a ∈ p.arrows) : (p.suffixFrom ha).IsPath :=
  (prefixBefore_comp_suffixFrom p ha ▸ hp).of_comp_right

theorem IsPath.suffixAfter (hp : p.IsPath) (ha : a ∈ p.arrows) : (p.suffixAfter ha).IsPath :=
  (prefixThrough_comp_suffixAfter p ha ▸ hp).of_comp_right

theorem IsTrail.disjoint_arrows_prefixBefore_suffixFrom (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).arrows.Disjoint (p.suffixFrom ha).arrows :=
  (prefixBefore_comp_suffixFrom p ha ▸ hp).disjoint_of_comp

theorem IsTrail.disjoint_arrows_prefixThrough_suffixAfter (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixThrough ha).arrows.Disjoint (p.suffixAfter ha).arrows :=
  (prefixThrough_comp_suffixAfter p ha ▸ hp).disjoint_of_comp

theorem IsTrail.disjoint_arrows_prefixBefore_suffixAfter (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).arrows.Disjoint (p.suffixAfter ha).arrows :=
  fun _ hx₁ hx₂ ↦ hp.disjoint_arrows_prefixBefore_suffixFrom ha hx₁
    (by rw [arrows_suffixFrom]; exact List.mem_cons_of_mem _ hx₂)

theorem IsTrail.notMem_arrows_prefixBefore (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    a ∉ (p.prefixBefore ha).arrows :=
  fun h ↦ hp.disjoint_arrows_prefixBefore_suffixFrom ha h (by simp)

theorem IsTrail.notMem_arrows_suffixAfter (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    a ∉ (p.suffixAfter ha).arrows :=
  fun h ↦ hp.disjoint_arrows_prefixThrough_suffixAfter ha (by simp) h

/-- Along a trail, an arrow lies in `prefixBefore ha` iff it strictly precedes `a` under `ArcLt`.
-/
theorem IsTrail.mem_arrows_prefixBefore_iff (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    b ∈ (p.prefixBefore ha).arrows ↔ p.ArcLt b a := by
  set l₁ := (p.prefixBefore ha).arrows
  have hsplit : p.arrows = l₁ ++ a :: (p.suffixAfter ha).arrows :=
    arrows_eq_prefixBefore_cons_suffixAfter p ha
  have hlen : l₁.length < p.arrows.length := by rw [hsplit]; simp
  have hget_a : p.arrows[l₁.length] = a := by simp [hsplit]
  refine ⟨fun hb ↦ ?_, fun ⟨i, j, hi, hj, hij, hb, ha'⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact ⟨i, l₁.length, lt_trans hi hlen, hlen, hi,
      by simp [hsplit, List.getElem_append_left hi], hget_a⟩
  · have hil₁ : i < l₁.length :=
      ((List.Nodup.getElem_inj_iff hp).1 (ha'.trans hget_a.symm)) ▸ hij
    rw [← hb]
    have : p.arrows[i] = l₁[i] := by simp [hsplit, List.getElem_append_left hil₁]
    exact this ▸ List.getElem_mem hil₁

/-- Along a trail, an arrow lies in `prefixThrough ha` iff it precedes or equals `a`. -/
theorem IsTrail.mem_arrows_prefixThrough_iff (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    b ∈ (p.prefixThrough ha).arrows ↔ p.ArcLt b a ∨ b = a := by
  simp [hp.mem_arrows_prefixBefore_iff ha]

/-- Along a trail, an arrow lies in `suffixAfter ha` iff it strictly follows `a` under `ArcLt`. -/
theorem IsTrail.mem_arrows_suffixAfter_iff (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    b ∈ (p.suffixAfter ha).arrows ↔ p.ArcLt a b := by
  set l₁ := (p.prefixBefore ha).arrows
  set l₂ := (p.suffixAfter ha).arrows
  have hsplit : p.arrows = l₁ ++ a :: l₂ := arrows_eq_prefixBefore_cons_suffixAfter p ha
  have hlen : l₁.length < p.arrows.length := by rw [hsplit]; simp
  have hget_a : p.arrows[l₁.length] = a := by simp [hsplit]
  refine ⟨fun hb ↦ ?_, fun ⟨i, j, hi, hj, hij, ha', hb⟩ ↦ ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hidx : l₁.length + 1 + k < p.arrows.length := by rw [hsplit]; simp; omega
    have hsub : l₁.length + 1 + k - l₁.length = k + 1 := by omega
    exact ⟨l₁.length, l₁.length + 1 + k, hlen, hidx, by omega, hget_a,
      by simp [hsplit, List.getElem_append_right (by omega : l₁.length ≤ l₁.length + 1 + k), hsub]⟩
  · have hjl₁ : l₁.length < j :=
      ((List.Nodup.getElem_inj_iff hp).1 (ha'.trans hget_a.symm)) ▸ hij
    have hk : j - (l₁.length + 1) < l₂.length := by
      have : p.arrows.length = l₁.length + 1 + l₂.length := by rw [hsplit]; simp; omega
      omega
    have hsub : j - l₁.length = (j - (l₁.length + 1)) + 1 := by omega
    rw [← hb]
    have : p.arrows[j] = l₂[j - (l₁.length + 1)] := by
      simp [hsplit, List.getElem_append_right (le_of_lt hjl₁), hsub]
    exact this ▸ List.getElem_mem hk

/-- Along a trail, an arrow lies in `suffixFrom ha` iff it equals or strictly follows `a`. -/
theorem IsTrail.mem_arrows_suffixFrom_iff (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    b ∈ (p.suffixFrom ha).arrows ↔ b = a ∨ p.ArcLt a b := by
  simp [hp.mem_arrows_suffixAfter_iff ha]

/-- The subwalk of a trail `p` strictly between two ordered arrows `a` and `b` (`p.ArcLt a b`). -/
noncomputable def subwalkBetween (p : ArrowWalk Q s t) (hp : p.IsTrail) (hab : p.ArcLt a b) :
    ArrowWalk Q a.2.1 b.1 :=
  (p.suffixAfter hab.mem_left).prefixBefore ((hp.mem_arrows_suffixAfter_iff hab.mem_left).2 hab)

/-- Splitting a trail at two strictly ordered arrows `a` and `b` decomposes it into the prefix
through `a`, the subwalk between `a` and `b`, and the suffix from `b`. -/
theorem IsTrail.prefixThrough_comp_subwalkBetween_comp_suffixFrom (hp : p.IsTrail)
    (hab : p.ArcLt a b) :
    ((p.prefixThrough hab.mem_left).comp (p.subwalkBetween hp hab)).comp
      (p.suffixFrom hab.mem_right) = p := by
  set ha := hab.mem_left
  set hb := hab.mem_right
  set hb' := (hp.mem_arrows_suffixAfter_iff ha).2 hab
  have hdecomp : p = ((p.prefixThrough ha).comp (p.subwalkBetween hp hab)).comp
      (((nil b.1).cons b.2.2).comp ((p.suffixAfter ha).suffixAfter hb')) := by
    apply arrows_injective
    have h₁ := congrArg arrows (prefixThrough_comp_suffixAfter p ha)
    have h₂ := congrArg arrows (prefixBefore_comp_suffixFrom (p.suffixAfter ha) hb')
    simp only [arrows_comp, suffixFrom_def, arrows_cons, arrows_nil, List.nil_append,
      List.singleton_append] at h₁ h₂ ⊢
    rw [← h₁, ← h₂, subwalkBetween, List.append_assoc]
  have huniq := hp.split_unique hdecomp (prefixBefore_comp_suffixFrom p hb).symm
  apply arrows_injective
  have h₁ := congrArg arrows hdecomp
  simp only [arrows_comp, arrows_suffixFrom, arrows_cons, arrows_nil, List.nil_append,
    List.singleton_append] at h₁ ⊢
  rw [huniq.2] at h₁; exact h₁.symm

/-- Along a trail, `prefixThrough` followed by `subwalkBetween` equals `prefixBefore`. -/
theorem IsTrail.prefixThrough_comp_subwalkBetween (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.prefixThrough hab.mem_left).comp (p.subwalkBetween hp hab) =
      p.prefixBefore hab.mem_right :=
  (hp.split_unique (hp.prefixThrough_comp_subwalkBetween_comp_suffixFrom hab).symm
    (prefixBefore_comp_suffixFrom p hab.mem_right).symm).1

/-- Along a trail, `subwalkBetween` followed by `suffixFrom` equals `suffixAfter`. -/
theorem IsTrail.subwalkBetween_comp_suffixFrom (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp hab).comp (p.suffixFrom hab.mem_right) = p.suffixAfter hab.mem_left := by
  have ha₁ := congrArg arrows (hp.prefixThrough_comp_subwalkBetween_comp_suffixFrom hab)
  have ha₂ := congrArg arrows (prefixThrough_comp_suffixAfter p hab.mem_left)
  apply arrows_injective
  simp only [arrows_comp, List.append_assoc] at ha₁ ha₂ ⊢
  exact List.append_cancel_left (ha₁.trans ha₂.symm)

theorem IsTrail.subwalkBetween (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp hab).IsTrail := (hp.suffixAfter hab.mem_left).prefixBefore _

theorem IsPath.subwalkBetween (hp : p.IsPath) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp.isTrail hab).IsPath := (hp.suffixAfter hab.mem_left).prefixBefore _

theorem arrows_subwalkBetween_subset (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp hab).arrows ⊆ p.arrows :=
  List.Subset.trans (arrows_prefixBefore_subset _ _) (arrows_suffixAfter_subset p hab.mem_left)

theorem IsTrail.disjoint_arrows_prefixThrough_subwalkBetween (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.prefixThrough hab.mem_left).arrows.Disjoint (p.subwalkBetween hp hab).arrows :=
  (hp.prefixThrough_comp_subwalkBetween hab ▸ hp.prefixBefore hab.mem_right).disjoint_of_comp

theorem IsTrail.disjoint_arrows_subwalkBetween_suffixFrom (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp hab).arrows.Disjoint (p.suffixFrom hab.mem_right).arrows :=
  (hp.subwalkBetween_comp_suffixFrom hab ▸ hp.suffixAfter hab.mem_left).disjoint_of_comp

/-- Along a trail, an arrow lies in `subwalkBetween hp hab` iff it lies strictly between `a` and
`b` under `ArcLt`. -/
theorem IsTrail.mem_arrows_subwalkBetween_iff (hp : p.IsTrail) (hab : p.ArcLt a b) :
    c ∈ (p.subwalkBetween hp hab).arrows ↔ p.ArcLt a c ∧ p.ArcLt c b := by
  have hpre := congrArg arrows (hp.prefixThrough_comp_subwalkBetween hab)
  have hsuf := congrArg arrows (hp.subwalkBetween_comp_suffixFrom hab)
  simp only [arrows_comp] at hpre hsuf
  refine ⟨fun hc ↦
    ⟨(hp.mem_arrows_suffixAfter_iff hab.mem_left).1 (hsuf ▸ List.mem_append_left _ hc),
      (hp.mem_arrows_prefixBefore_iff hab.mem_right).1 (hpre ▸ List.mem_append_right _ hc)⟩,
    fun ⟨hac, hcb⟩ ↦ ?_⟩
  have hc : c ∈ (p.prefixThrough hab.mem_left).arrows ++ (p.subwalkBetween hp hab).arrows :=
    hpre ▸ (hp.mem_arrows_prefixBefore_iff hab.mem_right).2 hcb
  refine (List.mem_append.1 hc).resolve_left fun hleft ↦ ?_
  rcases (hp.mem_arrows_prefixThrough_iff hab.mem_left).1 hleft with hca | rfl
  · exact hp.arcLt_asymm hac hca
  · exact hp.arcLt_irrefl _ hac

section TakeDrop

variable [BEq (Σ u w, Q u w)] [LawfulBEq (Σ u w, Q u w)]

/-- Along a trail, the length of `prefixBefore ha` equals `p.arrows.idxOf a`. -/
theorem IsTrail.length_prefixBefore_eq_idxOf (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).arrows.length = p.arrows.idxOf a := by
  have hsplit := arrows_eq_prefixBefore_cons_suffixAfter p ha
  have hlen : (p.prefixBefore ha).arrows.length < p.arrows.length := by rw [hsplit]; simp
  have hidx := List.Nodup.idxOf_getElem hp (p.prefixBefore ha).arrows.length hlen
  have hget : p.arrows[(p.prefixBefore ha).arrows.length] = a := by simp [hsplit]
  rw [hget] at hidx; exact hidx.symm

/-- Along a trail, `(p.prefixBefore ha).arrows` is `p.arrows.take (p.arrows.idxOf a)`. -/
theorem IsTrail.arrows_prefixBefore_eq_take (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixBefore ha).arrows = p.arrows.take (p.arrows.idxOf a) := by
  rw [← hp.length_prefixBefore_eq_idxOf ha]
  conv_rhs => rw [arrows_eq_prefixBefore_cons_suffixAfter p ha]
  simp

/-- Along a trail, `(p.prefixThrough ha).arrows` is `p.arrows.take (p.arrows.idxOf a + 1)`. -/
theorem IsTrail.arrows_prefixThrough_eq_take (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.prefixThrough ha).arrows = p.arrows.take (p.arrows.idxOf a + 1) := by
  rw [← hp.length_prefixBefore_eq_idxOf ha, arrows_prefixThrough]
  conv_rhs => rw [arrows_eq_prefixBefore_cons_suffixAfter p ha]
  rw [List.take_append, List.take_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl

/-- Along a trail, `(p.suffixFrom ha).arrows` is `p.arrows.drop (p.arrows.idxOf a)`. -/
theorem IsTrail.arrows_suffixFrom_eq_drop (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.suffixFrom ha).arrows = p.arrows.drop (p.arrows.idxOf a) := by
  rw [← hp.length_prefixBefore_eq_idxOf ha]
  conv_rhs => rw [arrows_eq_prefixBefore_cons_suffixAfter p ha]
  simp

/-- Along a trail, `(p.suffixAfter ha).arrows` is `p.arrows.drop (p.arrows.idxOf a + 1)`. -/
theorem IsTrail.arrows_suffixAfter_eq_drop (hp : p.IsTrail) (ha : a ∈ p.arrows) :
    (p.suffixAfter ha).arrows = p.arrows.drop (p.arrows.idxOf a + 1) := by
  rw [← hp.length_prefixBefore_eq_idxOf ha]
  conv_rhs => rw [arrows_eq_prefixBefore_cons_suffixAfter p ha]
  rw [List.drop_append, List.drop_of_length_le (Nat.le_succ _), Nat.add_sub_cancel_left]; rfl

/-- Along a trail, the arrow list of `subwalkBetween hp hab` is the corresponding slice of
`p.arrows`. -/
theorem IsTrail.arrows_subwalkBetween (hp : p.IsTrail) (hab : p.ArcLt a b) :
    (p.subwalkBetween hp hab).arrows =
      (p.arrows.drop (p.arrows.idxOf a + 1)).take (p.arrows.idxOf b - (p.arrows.idxOf a + 1)) := by
  have hpre := congrArg arrows (hp.prefixThrough_comp_subwalkBetween hab)
  have hsuf := congrArg arrows (hp.subwalkBetween_comp_suffixFrom hab)
  simp only [arrows_comp] at hpre hsuf
  have hlen : (p.subwalkBetween hp hab).arrows.length =
      p.arrows.idxOf b - (p.arrows.idxOf a + 1) := by
    have h₁ := congrArg List.length hpre
    simp only [List.length_append, arrows_prefixThrough, List.length_singleton,
      hp.length_prefixBefore_eq_idxOf hab.mem_left,
      hp.length_prefixBefore_eq_idxOf hab.mem_right] at h₁
    omega
  rw [← hp.arrows_suffixAfter_eq_drop hab.mem_left, ← hsuf, ← hlen]; simp

end TakeDrop

private lemma eq_of_idxOf_eq [BEq (Σ u w, Q u w)] [LawfulBEq (Σ u w, Q u w)]
    {l : List (Σ u w, Q u w)} (ha : a ∈ l) (hb : b ∈ l) (heq : l.idxOf a = l.idxOf b) :
    a = b := by
  have h₁ : l[l.idxOf a]? = some a := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem ha), List.getElem_idxOf]
  have h₂ : l[l.idxOf b]? = some b := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb), List.getElem_idxOf]
  rw [heq] at h₁; exact Option.some_inj.1 (h₁.symm.trans h₂)

/-- Every nonempty finite set of arrows traversed by a trail has a unique earliest arrow under
`ArcLt`. -/
theorem IsTrail.existsUnique_min_arcLt (hp : p.IsTrail) {S : Finset (Σ u w, Q u w)}
    (hSne : S.Nonempty) (hS : ∀ x ∈ S, x ∈ p.arrows) :
    ∃! m, m ∈ S ∧ ∀ y ∈ S, y ≠ m → p.ArcLt m y := by
  classical
  obtain ⟨m, hmS, hmin⟩ := S.exists_min_image (fun d ↦ p.arrows.idxOf d) hSne
  refine ⟨m, ⟨hmS, fun y hyS hym ↦ ?_⟩, fun m' ⟨hm'S, hm'min⟩ ↦ ?_⟩
  · have hne : p.arrows.idxOf m ≠ p.arrows.idxOf y :=
      fun heq ↦ hym (eq_of_idxOf_eq (hS y hyS) (hS m hmS) heq.symm)
    exact (hp.arcLt_iff_idxOf_lt).2 ⟨hS m hmS, hS y hyS, lt_of_le_of_ne (hmin y hyS) hne⟩
  · by_contra hne
    exact not_lt_of_ge (hmin m' hm'S)
      ((hp.arcLt_iff_idxOf_lt).1 (hm'min m hmS (Ne.symm hne))).2.2

/-- Every nonempty finite set of arrows traversed by a trail has a unique latest arrow under
`ArcLt`. -/
theorem IsTrail.existsUnique_max_arcLt (hp : p.IsTrail) {S : Finset (Σ u w, Q u w)}
    (hSne : S.Nonempty) (hS : ∀ x ∈ S, x ∈ p.arrows) :
    ∃! m, m ∈ S ∧ ∀ y ∈ S, y ≠ m → p.ArcLt y m := by
  classical
  obtain ⟨m, hmS, hmax⟩ := S.exists_max_image (fun d ↦ p.arrows.idxOf d) hSne
  refine ⟨m, ⟨hmS, fun y hyS hym ↦ ?_⟩, fun m' ⟨hm'S, hm'max⟩ ↦ ?_⟩
  · have hne : p.arrows.idxOf y ≠ p.arrows.idxOf m :=
      fun heq ↦ hym (eq_of_idxOf_eq (hS y hyS) (hS m hmS) heq)
    exact (hp.arcLt_iff_idxOf_lt).2 ⟨hS y hyS, hS m hmS, lt_of_le_of_ne (hmax y hyS) hne⟩
  · by_contra hne
    exact not_lt_of_ge (hmax m' hm'S)
      ((hp.arcLt_iff_idxOf_lt).1 (hm'max m hmS (Ne.symm hne))).2.2

end Splitting

end ArrowWalk

end LooplessAndTrail

/-! ### 2. Full Arrow Reversal (`ReverseHom`) -/

section ReverseHom

variable {V : Type u} {Q : V → V → Type v}

/-- Full reversal of an arrow family `Q`: arrows from `x` to `y` in `ReverseHom Q` are arrows from
`y` to `x` in `Q`. As an `abbrev`, `ReverseHom (ReverseHom Q)` is definitionally equal to `Q`. -/
abbrev ReverseHom (Q : V → V → Type v) (x y : V) : Type v := Q y x

/-- Canonical bijection between the total arrow types of `Q` and `ReverseHom Q`. -/
def reverseArrow : (Σ x y, Q x y) ≃ (Σ x y, ReverseHom Q x y) where
  toFun a := ⟨a.2.1, a.1, a.2.2⟩
  invFun a := ⟨a.2.1, a.1, a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem reverseArrow_apply (a : Σ x y, Q x y) :
    reverseArrow (Q := Q) a = ⟨a.2.1, a.1, a.2.2⟩ := (rfl)

@[simp]
theorem reverseArrow_symm_apply (a : Σ x y, ReverseHom Q x y) :
    (reverseArrow (Q := Q)).symm a = ⟨a.2.1, a.1, a.2.2⟩ := (rfl)

theorem reverseArrow_reverseArrow (a : Σ x y, Q x y) :
    reverseArrow (Q := ReverseHom Q) (reverseArrow (Q := Q) a) = a := (rfl)

@[simp]
theorem isLoopless_reverseHom_iff : IsLoopless (ReverseHom Q) ↔ IsLoopless Q := Iff.rfl

namespace ArrowWalk

/-- Reverse a directed walk along `Q` into a directed walk along `ReverseHom Q`. -/
def reverse {s : V} : ∀ {t : V}, ArrowWalk Q s t → ArrowWalk (ReverseHom Q) t s
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ u _ p e =>
      ((ArrowWalk.nil _ : ArrowWalk (ReverseHom Q) _ _).cons (e : ReverseHom Q _ u)).comp
        (ArrowWalk.reverse p)

@[simp]
theorem reverse_nil (s : V) : (nil s : ArrowWalk Q s s).reverse = nil s := (rfl)

@[simp]
theorem reverse_cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).reverse = ((nil x : ArrowWalk (ReverseHom Q) x x).cons e).comp p.reverse := (rfl)

@[simp]
theorem reverse_comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) :
    (p.comp p').reverse = p'.reverse.comp p.reverse := by
  induction p' with
  | nil => simp [comp]
  | cons q e ih =>
    change ((p.comp q).cons e).reverse = _
    rw [reverse_cons, ih, reverse_cons]
    exact (@Quiver.Path.comp_assoc V ⟨ReverseHom Q⟩ _ _ _ _ _ _ _).symm

@[simp]
theorem reverse_reverse {s t : V} (p : ArrowWalk Q s t) : p.reverse.reverse = p := by
  induction p with
  | nil => exact reverse_nil s
  | cons p e ih =>
    rw [reverse_cons, reverse_comp, ih, reverse_cons, reverse_nil]; simp [comp]

@[simp]
theorem length_reverse {s t : V} (p : ArrowWalk Q s t) : p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    rw [reverse_cons]
    have hcomp := @Quiver.Path.length_comp V ⟨ReverseHom Q⟩ _ _
      ((nil _ : ArrowWalk (ReverseHom Q) _ _).cons e) _ (ArrowWalk.reverse p)
    simp [hcomp, ih, Nat.add_comm]

@[simp]
theorem vertices_reverse {s t : V} (p : ArrowWalk Q s t) :
    p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [reverse_cons, vertices_nil_cons_comp, ih, vertices_cons, List.concat_eq_append,
      List.reverse_append, List.reverse_singleton, List.singleton_append]

@[simp]
theorem arrows_reverse {s t : V} (p : ArrowWalk Q s t) :
    p.reverse.arrows = (p.arrows.map (reverseArrow (Q := Q))).reverse := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [reverse_cons, arrows_comp, arrows_cons, arrows_nil, List.nil_append, ih, arrows_cons,
      List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton]; rfl

@[simp]
theorem isPath_reverse {s t : V} (p : ArrowWalk Q s t) : p.reverse.IsPath ↔ p.IsPath := by
  rw [isPath_def, isPath_def, vertices_reverse, List.nodup_reverse]

@[simp]
theorem isTrail_reverse {s t : V} (p : ArrowWalk Q s t) : p.reverse.IsTrail ↔ p.IsTrail := by
  rw [isTrail_iff, isTrail_iff, arrows_reverse, List.nodup_reverse,
    List.nodup_map_iff (reverseArrow (Q := Q)).injective]

theorem disjoint_arrows_reverse_iff {s₁ t₁ s₂ t₂ : V} (p₁ : ArrowWalk Q s₁ t₁)
    (p₂ : ArrowWalk Q s₂ t₂) :
    p₁.reverse.arrows.Disjoint p₂.reverse.arrows ↔ p₁.arrows.Disjoint p₂.arrows := by
  simp only [List.Disjoint, arrows_reverse, List.mem_reverse, List.mem_map]
  exact ⟨fun h a ha₁ ha₂ ↦ h ⟨a, ha₁, rfl⟩ ⟨a, ha₂, rfl⟩,
    fun h _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ ↦
      h ha₁ ((reverseArrow (Q := Q)).injective (h₁.trans h₂.symm) ▸ ha₂)⟩

end ArrowWalk

/-- Walk reversal gives a canonical bijection between walks in `Q` and reversed walks in
`ReverseHom Q`. -/
def arrowWalkReverseEquiv {s t : V} : ArrowWalk Q s t ≃ ArrowWalk (ReverseHom Q) t s where
  toFun := ArrowWalk.reverse
  invFun := ArrowWalk.reverse
  left_inv := ArrowWalk.reverse_reverse
  right_inv := ArrowWalk.reverse_reverse

@[simp]
theorem arrowWalkReverseEquiv_apply {s t : V} (p : ArrowWalk Q s t) :
    arrowWalkReverseEquiv p = p.reverse := (rfl)

@[simp]
theorem arrowWalkReverseEquiv_symm_apply {s t : V} (p : ArrowWalk (ReverseHom Q) t s) :
    arrowWalkReverseEquiv.symm p = p.reverse := (rfl)

end ReverseHom

/-! ### 3. Directed Immersions -/

section DirectedImmersion

variable {W : Type w} {V : Type u} {U : Type z}
variable {H : W → W → Type*} {Q : V → V → Type*} {R : U → U → Type*}

/-- Substitute each arrow of a walk along `H` by a walk in `Q` between the images of its
endpoints. -/
def ArrowWalk.subst {f : W → V} (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v)) {s : W} :
    ∀ {t : W}, ArrowWalk H s t → ArrowWalk Q (f s) (f t)
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil (f s)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (ArrowWalk.subst P p).comp (P e)

@[simp]
theorem ArrowWalk.subst_nil {f : W → V} (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v))
    (s : W) : ArrowWalk.subst P (ArrowWalk.nil s) = ArrowWalk.nil (f s) := (rfl)

@[simp]
theorem ArrowWalk.subst_cons {f : W → V} (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v))
    {s t x : W} (p : ArrowWalk H s t) (e : H t x) :
    ArrowWalk.subst P (p.cons e) = (ArrowWalk.subst P p).comp (P e) := (rfl)

@[simp]
theorem ArrowWalk.subst_comp {f : W → V} (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v))
    {s t x : W} (p : ArrowWalk H s t) (p' : ArrowWalk H t x) :
    ArrowWalk.subst P (p.comp p') = (ArrowWalk.subst P p).comp (ArrowWalk.subst P p') := by
  induction p' with
  | nil => simp [comp]
  | cons q e ih =>
    change ArrowWalk.subst P ((p.comp q).cons e) = _
    rw [subst_cons, ih, subst_cons]
    exact @Quiver.Path.comp_assoc V ⟨Q⟩ _ _ _ _ _ _ _

/-- The arrows of a substituted walk concatenate the arrow lists of the substituted walks. -/
theorem ArrowWalk.arrows_subst {f : W → V} (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v))
    {s t : W} (p : ArrowWalk H s t) :
    (ArrowWalk.subst P p).arrows = p.arrows.flatMap (fun a ↦ (P a.2.2).arrows) := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

@[simp]
theorem ArrowWalk.mem_arrows_subst_iff {f : W → V}
    (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v)) {s t : W} (p : ArrowWalk H s t)
    {b : Σ x y, Q x y} :
    b ∈ (ArrowWalk.subst P p).arrows ↔ ∃ a ∈ p.arrows, b ∈ (P a.2.2).arrows := by
  rw [arrows_subst, List.mem_flatMap]

/-- An injective vertex map `f : W → V` extends to a *directed immersion* of `H` in `Q` when each
arrow `e : H u v` is realized by a directed trail from `f u` to `f v` in `Q` such that distinct
arrows of `H` receive arrow-disjoint trails. -/
def IsDirectedImmersion (H : W → W → Type*) (Q : V → V → Type*) (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
      (∀ ⦃u v : W⦄ (e : H u v), (P e).IsTrail) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
        (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows

theorem isDirectedImmersion_def (H : W → W → Type*) (Q : V → V → Type*) (f : W → V) :
    IsDirectedImmersion H Q f = (Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
        (∀ ⦃u v : W⦄ (e : H u v), (P e).IsTrail) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
          (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows) :=
  (rfl)

theorem isDirectedImmersion_iff (H : W → W → Type*) (Q : V → V → Type*) (f : W → V) :
    IsDirectedImmersion H Q f ↔ Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
        (∀ ⦃u v : W⦄ (e : H u v), (P e).IsTrail) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
          (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows :=
  Iff.rfl

/-- Every directed immersion has an injective branch-vertex map. -/
theorem IsDirectedImmersion.injective {f : W → V} (hf : IsDirectedImmersion H Q f) :
    Function.Injective f := hf.1

/-- The arrow family `H` *immerses* into `Q` when some vertex map extends to a directed immersion
of `H` in `Q`. -/
def HasDirectedImmersion (H : W → W → Type*) (Q : V → V → Type*) : Prop :=
  ∃ f : W → V, IsDirectedImmersion H Q f

theorem hasDirectedImmersion_def (H : W → W → Type*) (Q : V → V → Type*) :
    HasDirectedImmersion H Q = ∃ f : W → V, IsDirectedImmersion H Q f := (rfl)

theorem hasDirectedImmersion_iff (H : W → W → Type*) (Q : V → V → Type*) :
    HasDirectedImmersion H Q ↔ ∃ f : W → V, IsDirectedImmersion H Q f := Iff.rfl

private lemma exists_isPath_family_of_disjoint {f : W → V}
    (P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v))
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
      (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows) :
    ∃ P' : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
      (∀ ⦃u v : W⦄ (e : H u v), (P' e).IsPath) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
        (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P' e₁).arrows.Disjoint (P' e₂).arrows :=
  have hpath : ∀ ⦃u v : W⦄ (e : H u v),
      ∃ p : ArrowWalk Q (f u) (f v), p.IsPath ∧ p.arrows ⊆ (P e).arrows :=
    fun _ _ e ↦ (P e).exists_isPath_arrows_subset
  ⟨fun _ _ e ↦ (hpath e).choose, fun _ _ e ↦ (hpath e).choose_spec.1,
    fun _ _ _ _ e₁ e₂ hne _ ha₁ ha₂ ↦
      hdisj e₁ e₂ hne ((hpath e₁).choose_spec.2 ha₁) ((hpath e₂).choose_spec.2 ha₂)⟩

/-- A map extends to a directed immersion iff it can be realized by pairwise arrow-disjoint simple
paths. -/
theorem isDirectedImmersion_iff_exists_isPath {f : W → V} :
    IsDirectedImmersion H Q f ↔
      Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
        (∀ ⦃u v : W⦄ (e : H u v), (P e).IsPath) ∧
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
          (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows :=
  ⟨fun ⟨hinj, P, _, hdisj⟩ ↦ ⟨hinj, exists_isPath_family_of_disjoint P hdisj⟩,
    fun ⟨hinj, P, hpath, hdisj⟩ ↦ ⟨hinj, P, fun _ _ e ↦ (hpath e).isTrail, hdisj⟩⟩

/-- A map extends to a directed immersion iff it can be realized by pairwise arrow-disjoint walks.
-/
theorem isDirectedImmersion_iff_exists_arrowWalk {f : W → V} :
    IsDirectedImmersion H Q f ↔
      Function.Injective f ∧
      ∃ P : ∀ ⦃u v : W⦄, H u v → ArrowWalk Q (f u) (f v),
        ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (e₁ : H u₁ v₁) (e₂ : H u₂ v₂),
          (⟨u₁, v₁, e₁⟩ : Σ x y, H x y) ≠ ⟨u₂, v₂, e₂⟩ → (P e₁).arrows.Disjoint (P e₂).arrows :=
  ⟨fun ⟨hinj, P, _, hdisj⟩ ↦ ⟨hinj, P, hdisj⟩, fun ⟨hinj, P, hdisj⟩ ↦
    isDirectedImmersion_iff_exists_isPath.2 ⟨hinj, exists_isPath_family_of_disjoint P hdisj⟩⟩

/-- The identity map is a directed immersion of any arrow family into itself. -/
theorem isDirectedImmersion_id (Q : V → V → Type v) : IsDirectedImmersion Q Q id := by
  refine ⟨Function.injective_id, fun u _ e ↦ (ArrowWalk.nil u).cons e, fun _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ hne _ ha₁ ha₂ ↦ ?_⟩
  simp only [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append, List.mem_singleton]
    at ha₁ ha₂
  exact hne (ha₁.symm.trans ha₂)

/-- Directed immersion is reflexive. -/
theorem hasDirectedImmersion_refl (Q : V → V → Type v) : HasDirectedImmersion Q Q :=
  ⟨id, isDirectedImmersion_id Q⟩

/-- Composing two directed immersions yields a directed immersion. -/
theorem IsDirectedImmersion.comp {f : W → V} {g : V → U}
    (hf : IsDirectedImmersion H Q f) (hg : IsDirectedImmersion Q R g) :
    IsDirectedImmersion H R (g ∘ f) := by
  rw [isDirectedImmersion_iff_exists_arrowWalk]
  obtain ⟨hfinj, P₁, -, hdisj₁⟩ := hf
  obtain ⟨hginj, P₂, -, hdisj₂⟩ := hg
  refine ⟨hginj.comp hfinj, fun _ _ e ↦ ArrowWalk.subst P₂ (P₁ e),
    fun _ _ _ _ e₁ e₂ hne b hb₁ hb₂ ↦ ?_⟩
  rw [ArrowWalk.mem_arrows_subst_iff] at hb₁ hb₂
  obtain ⟨⟨u₁, v₁, a₁⟩, ha₁, hba₁⟩ := hb₁
  obtain ⟨⟨u₂, v₂, a₂⟩, ha₂, hba₂⟩ := hb₂
  exact hdisj₂ a₁ a₂ (fun heq ↦ hdisj₁ e₁ e₂ hne ha₁ (heq ▸ ha₂)) hba₁ hba₂

/-- Directed immersion is transitive. -/
theorem HasDirectedImmersion.trans (h₁ : HasDirectedImmersion H Q)
    (h₂ : HasDirectedImmersion Q R) : HasDirectedImmersion H R :=
  let ⟨f, hf⟩ := h₁; let ⟨g, hg⟩ := h₂; ⟨g ∘ f, hf.comp hg⟩

/-- Reversing every arrow of both pattern and host preserves directed immersions. -/
theorem IsDirectedImmersion.reverse {f : W → V} (hf : IsDirectedImmersion H Q f) :
    IsDirectedImmersion (ReverseHom H) (ReverseHom Q) f := by
  obtain ⟨hinj, P, htrail, hdisj⟩ := hf
  refine ⟨hinj, fun _ _ e ↦ (P e).reverse, fun _ _ e ↦ (ArrowWalk.isTrail_reverse _).2 (htrail e),
    fun _ _ _ _ e₁ e₂ hne ↦ ?_⟩
  rw [ArrowWalk.disjoint_arrows_reverse_iff]
  exact hdisj e₁ e₂ fun heq ↦ hne (by simpa using congrArg (reverseArrow (Q := H)) heq)

/-- Directed immersion is self-dual under full arrow reversal. -/
@[simp]
theorem isDirectedImmersion_reverse_iff {f : W → V} :
    IsDirectedImmersion (ReverseHom H) (ReverseHom Q) f ↔ IsDirectedImmersion H Q f :=
  ⟨fun h ↦ h.reverse, fun h ↦ h.reverse⟩

/-- Existential directed immersion is self-dual under full arrow reversal. -/
@[simp]
theorem hasDirectedImmersion_reverse_iff :
    HasDirectedImmersion (ReverseHom H) (ReverseHom Q) ↔ HasDirectedImmersion H Q :=
  exists_congr fun _ ↦ isDirectedImmersion_reverse_iff

/-- A directed immersion between finite vertex types bounds the pattern vertex count by the host
vertex count. -/
theorem IsDirectedImmersion.card_le [Fintype W] [Fintype V] {f : W → V}
    (hf : IsDirectedImmersion H Q f) : Fintype.card W ≤ Fintype.card V :=
  Fintype.card_le_of_injective f hf.injective

/-- If `H` immerses in `Q`, then `H` has at most as many vertices as `Q`. -/
theorem HasDirectedImmersion.card_le [Fintype W] [Fintype V] (h : HasDirectedImmersion H Q) :
    Fintype.card W ≤ Fintype.card V :=
  let ⟨_, hf⟩ := h; hf.card_le

/-- For a loopless pattern `H`, a directed immersion `f` induces an injection from the outgoing
arrows at `w` in `H` to the outgoing arrows at `f w` in `Q`. -/
noncomputable def IsDirectedImmersion.outArrowEmbedding {f : W → V}
    (hf : IsDirectedImmersion H Q f) (hH : IsLoopless H) (w : W) :
    (Σ v, H w v) ↪ (Σ y, Q (f w) y) := by
  let P := hf.2.choose
  have hdisj := hf.2.choose_spec.2
  have hex : ∀ a : Σ v, H w v,
      ∃ b : Σ y, Q (f w) y, (⟨f w, b.1, b.2⟩ : Σ x y, Q x y) ∈ (P a.2).arrows := by
    intro ⟨v, e⟩
    obtain ⟨x, y, e', he', hx, -⟩ := (P e).exists_mem_arrows_source_mem_target_notMem
      (C := {f w}) rfl (hf.injective.ne (hH.ne_of_arrow e)).symm
    obtain rfl : x = f w := hx
    exact ⟨⟨y, e'⟩, he'⟩
  refine ⟨fun a ↦ (hex a).choose, fun a₁ a₂ heq ↦ ?_⟩
  dsimp only at heq
  by_contra hne
  have hsig : (⟨w, a₁.1, a₁.2⟩ : Σ x y, H x y) ≠ ⟨w, a₂.1, a₂.2⟩ := fun h ↦
    hne (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  exact hdisj a₁.2 a₂.2 hsig (hex a₁).choose_spec (heq ▸ (hex a₂).choose_spec)

/-- For a loopless pattern `H`, a directed immersion `f` induces an injection from the incoming
arrows at `w` in `H` to the incoming arrows at `f w` in `Q`. -/
noncomputable def IsDirectedImmersion.inArrowEmbedding {f : W → V}
    (hf : IsDirectedImmersion H Q f) (hH : IsLoopless H) (w : W) :
    (Σ u, H u w) ↪ (Σ x, Q x (f w)) :=
  hf.reverse.outArrowEmbedding (isLoopless_reverseHom_iff.2 hH) w

/-- Out-degree monotonicity at every branch vertex of a directed immersion of a loopless pattern.
-/
theorem IsDirectedImmersion.card_out_le {f : W → V} (hf : IsDirectedImmersion H Q f)
    (hH : IsLoopless H) (w : W) [Fintype (Σ v, H w v)] [Fintype (Σ y, Q (f w) y)] :
    Fintype.card (Σ v, H w v) ≤ Fintype.card (Σ y, Q (f w) y) :=
  Fintype.card_le_of_embedding (hf.outArrowEmbedding hH w)

/-- In-degree monotonicity at every branch vertex of a directed immersion of a loopless pattern. -/
theorem IsDirectedImmersion.card_in_le {f : W → V} (hf : IsDirectedImmersion H Q f)
    (hH : IsLoopless H) (w : W) [Fintype (Σ u, H u w)] [Fintype (Σ x, Q x (f w))] :
    Fintype.card (Σ u, H u w) ≤ Fintype.card (Σ x, Q x (f w)) :=
  Fintype.card_le_of_embedding (hf.inArrowEmbedding hH w)

end DirectedImmersion

/-! ### 4. Arc-Disjoint Path Connectivity and Cut-Size Menger Duality -/

section ArcDisjointAndCutMenger

variable {V : Type u} {Q : V → V → Type v}

/-- There exist `k` pairwise arrow-disjoint directed simple paths from `x` to `y` in `Q`. -/
def HasArcDisjointPaths (Q : V → V → Type v) (x y : V) (k : ℕ) : Prop :=
  ∃ P : Fin k → ArrowWalk Q x y,
    (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows

theorem hasArcDisjointPaths_def (Q : V → V → Type v) (x y : V) (k : ℕ) :
    HasArcDisjointPaths Q x y k = (∃ P : Fin k → ArrowWalk Q x y,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) := (rfl)

theorem hasArcDisjointPaths_iff (Q : V → V → Type v) (x y : V) (k : ℕ) :
    HasArcDisjointPaths Q x y k ↔ ∃ P : Fin k → ArrowWalk Q x y,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := Iff.rfl

@[simp]
theorem hasArcDisjointPaths_zero (Q : V → V → Type v) (x y : V) :
    HasArcDisjointPaths Q x y 0 := ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

@[simp]
theorem hasArcDisjointPaths_self (Q : V → V → Type v) (x : V) (k : ℕ) :
    HasArcDisjointPaths Q x x k :=
  ⟨fun _ ↦ .nil x, fun _ ↦ ArrowWalk.isPath_nil x, fun _ _ _ ↦ by simp⟩

/-- Fewer arc-disjoint paths always exist when more do. -/
theorem HasArcDisjointPaths.anti {x y : V} {k l : ℕ} (hkl : k ≤ l)
    (h : HasArcDisjointPaths Q x y l) : HasArcDisjointPaths Q x y k :=
  let ⟨P, hP, hdisj⟩ := h
  ⟨fun i ↦ P (Fin.castLE hkl i), fun _ ↦ hP _, hdisj.comp_of_injective (Fin.castLE_injective hkl)⟩

/-- `HasArcDisjointPaths` is equivalently witnessed by arbitrary pairwise arrow-disjoint walks. -/
theorem hasArcDisjointPaths_iff_exists_arrowWalk {x y : V} {k : ℕ} :
    HasArcDisjointPaths Q x y k ↔
      ∃ P : Fin k → ArrowWalk Q x y, Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  refine ⟨fun ⟨P, _, hdisj⟩ ↦ ⟨P, hdisj⟩, fun ⟨P, hdisj⟩ ↦ ?_⟩
  have hpath (i : Fin k) := (P i).exists_isPath_arrows_subset
  exact ⟨fun i ↦ (hpath i).choose, fun i ↦ (hpath i).choose_spec.1, fun i j hij _ ha₁ ha₂ ↦
    hdisj hij ((hpath i).choose_spec.2 ha₁) ((hpath j).choose_spec.2 ha₂)⟩

/-- `HasArcDisjointPaths` is equivalently witnessed by pairwise arrow-disjoint trails. -/
theorem hasArcDisjointPaths_iff_exists_isTrail {x y : V} {k : ℕ} :
    HasArcDisjointPaths Q x y k ↔
      ∃ P : Fin k → ArrowWalk Q x y,
        (∀ i, (P i).IsTrail) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows :=
  ⟨fun ⟨P, hP, hdisj⟩ ↦ ⟨P, fun i ↦ (hP i).isTrail, hdisj⟩,
    fun ⟨P, _, hdisj⟩ ↦ hasArcDisjointPaths_iff_exists_arrowWalk.2 ⟨P, hdisj⟩⟩

/-- Reversing all arrows exchanges the endpoints of arc-disjoint paths. -/
@[simp]
theorem hasArcDisjointPaths_reverse_iff {x y : V} {k : ℕ} :
    HasArcDisjointPaths (ReverseHom Q) x y k ↔ HasArcDisjointPaths Q y x k := by
  have hdir : ∀ {R : V → V → Type v} {a b : V},
      HasArcDisjointPaths R a b k → HasArcDisjointPaths (ReverseHom R) b a k :=
    fun ⟨P, hP, hdisj⟩ ↦ ⟨fun i ↦ (P i).reverse, fun i ↦ (ArrowWalk.isPath_reverse _).2 (hP i),
      fun i j hij ↦ (ArrowWalk.disjoint_arrows_reverse_iff _ _).2 (hdisj hij)⟩
  exact ⟨hdir, hdir⟩

/-- Directed immersions transport families of pairwise arrow-disjoint paths between branch
vertices. -/
theorem IsDirectedImmersion.hasArcDisjointPaths {W : Type w} {H : W → W → Type*} {f : W → V}
    (hf : IsDirectedImmersion H Q f) {u v : W} {k : ℕ} (h : HasArcDisjointPaths H u v k) :
    HasArcDisjointPaths Q (f u) (f v) k := by
  rw [hasArcDisjointPaths_iff_exists_arrowWalk]
  obtain ⟨-, P_imm, -, hdisj_imm⟩ := hf
  obtain ⟨P, -, hdisj⟩ := h
  refine ⟨fun i ↦ ArrowWalk.subst P_imm (P i), fun i j hij b hb₁ hb₂ ↦ ?_⟩
  rw [ArrowWalk.mem_arrows_subst_iff] at hb₁ hb₂
  obtain ⟨⟨u₁, v₁, a₁⟩, ha₁, hba₁⟩ := hb₁
  obtain ⟨⟨u₂, v₂, a₂⟩, ha₂, hba₂⟩ := hb₂
  exact hdisj_imm a₁ a₂ (fun heq ↦ hdisj hij ha₁ (heq ▸ ha₂)) hba₁ hba₂

section CutSizeAndMenger

variable [Finite V] [∀ u v, Finite (Q u v)]

variable (Q) in
/-- The outgoing cut size `|δ⁺(A)|` of a vertex subset `A` in a finite arrow family `Q`: the
number of arrows with source in `A` and target outside `A`. -/
noncomputable def cutSize (A : Finset V) : ℕ :=
  @Fintype.card {a : Σ u v, Q u v // a.1 ∈ A ∧ a.2.1 ∉ A}
    (by
      classical
      let _ := Fintype.ofFinite V
      let _ (u v : V) := Fintype.ofFinite (Q u v)
      infer_instance)

variable (Q) in
/-- `cutSize Q A` equals `Nat.card` of the subtype of arrows leaving `A`. -/
theorem cutSize_def (A : Finset V) :
    cutSize Q A = Nat.card {a : Σ u v, Q u v // a.1 ∈ A ∧ a.2.1 ∉ A} :=
  Fintype.card_eq_nat_card

variable (Q) in
@[simp]
theorem cutSize_empty : cutSize Q ∅ = 0 := by
  have : IsEmpty {a : Σ u v, Q u v // a.1 ∈ (∅ : Finset V) ∧ a.2.1 ∉ (∅ : Finset V)} :=
    ⟨fun ⟨_, h, _⟩ ↦ by simp at h⟩
  simp [cutSize_def]

variable (Q) in
/-- The maximum number `μ(x, y)` of pairwise arrow-disjoint directed paths from `x` to `y` in a
finite arrow family `Q`, defined as `0` when `x = y`. -/
noncomputable def maxArcDisjointPaths (x y : V) : ℕ := by
  classical
  exact if h : x = y then 0 else (exists_paths_arrowSeparator_card_eq (Q := Q) h).choose

variable (Q) in
@[simp]
theorem maxArcDisjointPaths_self (x : V) : maxArcDisjointPaths Q x x = 0 := by
  simp [maxArcDisjointPaths]

end CutSizeAndMenger

section CutSizeFintype

variable [Fintype V]

variable (Q) in
/-- With explicit `Fintype` and `DecidableEq` instances, `cutSize Q A` is the cardinality of the
filtered finset of arrows leaving `A`. -/
theorem cutSize_eq_card_filter [DecidableEq V] [∀ u v, Fintype (Q u v)] (A : Finset V) :
    cutSize Q A = #{a : Σ u v, Q u v | a.1 ∈ A ∧ a.2.1 ∉ A} := by
  rw [cutSize_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

variable (Q) in
/-- `cutSize Q A` matches the unit-capacity outgoing `arrowSum` in `ℤ`. -/
theorem cutSize_eq_arrowSum [DecidableEq V] [∀ u v, Fintype (Q u v)] (A : Finset V) :
    (cutSize Q A : ℤ) = arrowSum (1 : Assignment Q ℤ) A Aᶜ := by
  rw [cutSize_eq_card_filter, arrowSum_one]; simp only [mem_compl]

variable (Q) in
@[simp]
theorem cutSize_univ [∀ u v, Finite (Q u v)] : cutSize Q Finset.univ = 0 := by
  have : IsEmpty {a : Σ u v, Q u v // a.1 ∈ (univ : Finset V) ∧ a.2.1 ∉ (univ : Finset V)} :=
    ⟨fun ⟨_, _, h⟩ ↦ by simp at h⟩
  simp [cutSize_def]

variable (Q) in
/-- Reversing all arrows sends the outgoing cut of `A` to the outgoing cut of `Aᶜ`. -/
theorem cutSize_reverse_compl [DecidableEq V] [∀ u v, Finite (Q u v)] (A : Finset V) :
    cutSize (ReverseHom Q) Aᶜ = cutSize Q A := by
  rw [cutSize_def, cutSize_def]
  exact Nat.card_congr
    ⟨fun ⟨⟨u, v, e⟩, hu, hv⟩ ↦ ⟨⟨v, u, e⟩, by simpa using hv, by simpa using hu⟩,
      fun ⟨⟨u, v, e⟩, hu, hv⟩ ↦ ⟨⟨v, u, e⟩, by simpa using hv, by simpa using hu⟩,
      fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl⟩

end CutSizeFintype

section MengerTheorems

variable [Finite V] [∀ u v, Finite (Q u v)]

variable (Q) in
/-- Outgoing cut size is submodular on `Finset V`. -/
theorem cutSize_union_add_cutSize_inter_le [DecidableEq V] (A B : Finset V) :
    cutSize Q (A ∪ B) + cutSize Q (A ∩ B) ≤ cutSize Q A + cutSize Q B := by
  let _ := Fintype.ofFinite V
  let _ (u v : V) := Fintype.ofFinite (Q u v)
  have hsub := (isSubmodular_outgoingArrowSum (Q := Q) (cap := (1 : Assignment Q ℤ))
    (fun _ _ _ ↦ zero_le_one)).apply A B
  simp only [← cutSize_eq_arrowSum] at hsub
  exact_mod_cast hsub

/-- Weak duality for cut size: any `k` pairwise arrow-disjoint `x`–`y` paths satisfy
`k ≤ cutSize Q A` for every `x`–`y` cut `A`. -/
theorem hasArcDisjointPaths_le_cutSize {x y : V} {A : Finset V} (hx : x ∈ A) (hy : y ∉ A)
    {k : ℕ} (hk : HasArcDisjointPaths Q x y k) : k ≤ cutSize Q A := by
  classical
  let _ := Fintype.ofFinite V
  let _ (u v : V) := Fintype.ofFinite (Q u v)
  obtain ⟨P, -, hdisj⟩ := hk
  let F : Finset (Σ u v, Q u v) := {a : Σ u v, Q u v | a.1 ∈ A ∧ a.2.1 ∉ A}
  have hsep : ¬ ReachableWithout (F : Set (Σ u v, Q u v)) x y := fun h ↦ hy <|
    h.mem_of_mem (C := (A : Set V)) hx fun _ _ _ hu he ↦
      by_contra fun hv ↦ he (by simpa [F] using ⟨hu, hv⟩)
  simpa [F, cutSize_eq_card_filter] using natCard_le_card_of_not_reachableWithout hdisj hsep

variable (Q) in
/-- There exist `maxArcDisjointPaths Q x y` pairwise arrow-disjoint simple paths from `x` to `y`.
-/
theorem hasArcDisjointPaths_maxArcDisjointPaths (x y : V) :
    HasArcDisjointPaths Q x y (maxArcDisjointPaths Q x y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [maxArcDisjointPaths, dite_eq_right h]
    obtain ⟨P, _, hP, hdisj, -, -⟩ := (exists_paths_arrowSeparator_card_eq (Q := Q) h).choose_spec
    exact ⟨P, hP, hdisj⟩

/-- For distinct vertices `x ≠ y`, `k ≤ maxArcDisjointPaths Q x y` iff there exist `k` pairwise
arrow-disjoint directed paths from `x` to `y`. -/
theorem le_maxArcDisjointPaths_iff {x y : V} (hxy : x ≠ y) {k : ℕ} :
    k ≤ maxArcDisjointPaths Q x y ↔ HasArcDisjointPaths Q x y k := by
  refine ⟨fun hk ↦ (hasArcDisjointPaths_maxArcDisjointPaths Q x y).anti hk, fun ⟨P, _, hdisj⟩ ↦ ?_⟩
  rw [maxArcDisjointPaths, dite_eq_right hxy]
  obtain ⟨_, F, -, -, hsep, hcard⟩ :=
    (exists_paths_arrowSeparator_card_eq (Q := Q) hxy).choose_spec
  simpa [hcard] using natCard_le_card_of_not_reachableWithout hdisj hsep

variable (Q) in
/-- For distinct vertices `x ≠ y`, `maxArcDisjointPaths Q x y` is the supremum of all `k`
admitting `k` pairwise arrow-disjoint `x`–`y` paths. -/
theorem maxArcDisjointPaths_eq_sSup {x y : V} (hxy : x ≠ y) :
    maxArcDisjointPaths Q x y = sSup {k : ℕ | HasArcDisjointPaths Q x y k} := by
  classical
  have hbdd : BddAbove {k : ℕ | HasArcDisjointPaths Q x y k} :=
    ⟨cutSize Q {x}, fun _ hk ↦ hasArcDisjointPaths_le_cutSize (mem_singleton_self x)
      (by simpa [eq_comm] using hxy) hk⟩
  exact le_antisymm (le_csSup hbdd (hasArcDisjointPaths_maxArcDisjointPaths Q x y))
    (csSup_le ⟨0, hasArcDisjointPaths_zero Q x y⟩ fun _ hk ↦ (le_maxArcDisjointPaths_iff hxy).2 hk)

/-- Weak cut-size duality: `maxArcDisjointPaths Q x y` is at most the outgoing cut size of every
`x`–`y` cut `A`. -/
theorem maxArcDisjointPaths_le_cutSize {x y : V} {A : Finset V} (hx : x ∈ A) (hy : y ∉ A) :
    maxArcDisjointPaths Q x y ≤ cutSize Q A :=
  hasArcDisjointPaths_le_cutSize hx hy (hasArcDisjointPaths_maxArcDisjointPaths Q x y)

variable (Q) in
/-- **Menger's theorem in cut-size form.** For distinct vertices `x ≠ y` in a finite arrow family,
there exists a vertex set `A` with `x ∈ A`, `y ∉ A`, and `cutSize Q A = maxArcDisjointPaths Q x y`.
-/
theorem exists_cut_cutSize_eq_maxArcDisjointPaths {x y : V} (hxy : x ≠ y) :
    ∃ A : Finset V, x ∈ A ∧ y ∉ A ∧ cutSize Q A = maxArcDisjointPaths Q x y := by
  classical
  let _ := Fintype.ofFinite V
  let _ (u v : V) := Fintype.ofFinite (Q u v)
  obtain ⟨f, A, hx, hy, hval⟩ :=
    Flow.exists_val_eq_arrowSum hxy (cap := (1 : Assignment Q ℤ)) fun _ _ _ ↦ zero_le_one
  obtain ⟨k, P, hk, hP, -, hdisj⟩ := f.exists_paths_card_eq_val fun _ _ e ↦ f.le_upper e
  have hcut : cutSize Q A = k := by
    have : (cutSize Q A : ℤ) = (k : ℤ) := by rw [cutSize_eq_arrowSum, ← hval, hk]
    exact_mod_cast this
  exact ⟨A, hx, hy, hcut.trans (le_antisymm ((le_maxArcDisjointPaths_iff hxy).2 ⟨P, hP, hdisj⟩)
    (hcut ▸ maxArcDisjointPaths_le_cutSize hx hy))⟩

/-- Cut-size Menger characterization: for `x ≠ y`, `k ≤ maxArcDisjointPaths Q x y` iff every
`x`–`y` cut has outgoing size at least `k`. -/
theorem le_maxArcDisjointPaths_iff_forall_cutSize {x y : V} (hxy : x ≠ y) {k : ℕ} :
    k ≤ maxArcDisjointPaths Q x y ↔ ∀ A : Finset V, x ∈ A → y ∉ A → k ≤ cutSize Q A := by
  refine ⟨fun hk _ hx hy ↦ hk.trans (maxArcDisjointPaths_le_cutSize hx hy), fun hA ↦ ?_⟩
  obtain ⟨A, hx, hy, hcut⟩ := exists_cut_cutSize_eq_maxArcDisjointPaths Q hxy
  exact hcut ▸ hA A hx hy

variable (Q) in
/-- Full arrow reversal reverses the endpoints of `maxArcDisjointPaths`. -/
@[simp]
theorem maxArcDisjointPaths_reverse (x y : V) :
    maxArcDisjointPaths (ReverseHom Q) x y = maxArcDisjointPaths Q y x := by
  by_cases h : x = y
  · subst h; simp
  · refine le_antisymm ?_ ?_
    · rw [le_maxArcDisjointPaths_iff (Ne.symm h), ← hasArcDisjointPaths_reverse_iff]
      exact hasArcDisjointPaths_maxArcDisjointPaths (ReverseHom Q) x y
    · rw [le_maxArcDisjointPaths_iff h, hasArcDisjointPaths_reverse_iff]
      exact hasArcDisjointPaths_maxArcDisjointPaths Q y x

/-- Directed immersions cannot decrease the maximum number of arc-disjoint paths between distinct
branch vertices. -/
theorem IsDirectedImmersion.maxArcDisjointPaths_le {W : Type w} {H : W → W → Type*}
    [Finite W] [∀ u v, Finite (H u v)] {f : W → V} (hf : IsDirectedImmersion H Q f)
    {u v : W} (huv : u ≠ v) :
    maxArcDisjointPaths H u v ≤ maxArcDisjointPaths Q (f u) (f v) :=
  (le_maxArcDisjointPaths_iff (hf.injective.ne huv)).2
    (hf.hasArcDisjointPaths (hasArcDisjointPaths_maxArcDisjointPaths H u v))

end MengerTheorems

end ArcDisjointAndCutMenger

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section Witnesses

private abbrev SingleArcFin2 (x y : Fin 2) : Type := PLift (x = 0 ∧ y = 1)

private abbrev DigonFin2 (x y : Fin 2) : Type := PLift (x ≠ y)

private abbrev PathFin3 (x y : Fin 3) : Type := PLift ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2))

private abbrev DiamondFin3 (x y : Fin 3) : Type :=
  PLift ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 0 ∧ y = 2))

private def ParallelTwoFin2 : Fin 2 → Fin 2 → Type
  | ⟨0, _⟩, ⟨1, _⟩ => Fin 2
  | _, _ => Empty

private instance (x y : Fin 2) : Fintype (ParallelTwoFin2 x y) := by
  match x, y with
  | ⟨0, _⟩, ⟨1, _⟩ => exact inferInstanceAs (Fintype (Fin 2))
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => exact inferInstanceAs (Fintype Empty)

/-- Positive and negative witnesses for `IsLoopless` on the nontrivial vertex type `Fin 2`. -/
theorem exists_isLoopless_and_not_isLoopless :
    (∃ Q : Fin 2 → Fin 2 → Type, IsLoopless Q) ∧
      (∃ Q : Fin 2 → Fin 2 → Type, ¬ IsLoopless Q) := by
  refine ⟨⟨SingleArcFin2, fun v ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_⟩⟩, ⟨fun _ _ ↦ Unit, fun h ↦ (h 0).false ()⟩⟩
  fin_cases v <;> simp at h₁ h₂

/-- Separation witness: on the symmetric digon on `Fin 2`, `0 → 1 → 0` is a trail that is not a
simple path, whereas extending it by `0 → 1` is not a trail. -/
theorem exists_isTrail_not_isPath_and_not_isTrail :
    ∃ (Q : Fin 2 → Fin 2 → Type) (p : ArrowWalk Q 0 0) (q : ArrowWalk Q 0 1),
      p.IsTrail ∧ ¬ p.IsPath ∧ ¬ q.IsTrail := by
  let e01 : DigonFin2 0 1 := ⟨by decide⟩
  let e10 : DigonFin2 1 0 := ⟨by decide⟩
  let p : ArrowWalk DigonFin2 0 0 := ((ArrowWalk.nil 0).cons e01).cons e10
  refine ⟨DigonFin2, p, p.cons e01, by simp [p, ArrowWalk.isTrail_iff],
    by simp [p, ArrowWalk.isPath_def], by simp [p, ArrowWalk.isTrail_iff]⟩

/-- Positive and negative directed-immersion and Menger witnesses on `Fin 2` and `Fin 3`:
two parallel arcs `0 ⇒ 1` immerse into the 3-vertex directed diamond (where `μ(0, 2) = 2` and
`μ(2, 0) = 0`), but do not immerse into the directed 2-edge path `0 → 1 → 2`. -/
theorem exists_directedImmersion_and_menger_witnesses :
    ∃ (H : Fin 2 → Fin 2 → Type) (D P : Fin 3 → Fin 3 → Type)
      (_ : ∀ u v, Finite (D u v)),
      IsLoopless H ∧ HasDirectedImmersion H D ∧ ¬ HasDirectedImmersion H P ∧
      maxArcDisjointPaths D 0 2 = 2 ∧ maxArcDisjointPaths D 2 0 = 0 := by
  let e01 : DiamondFin3 0 1 := ⟨Or.inl ⟨rfl, rfl⟩⟩
  let e12 : DiamondFin3 1 2 := ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  let e02 : DiamondFin3 0 2 := ⟨Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  let p₁ : ArrowWalk DiamondFin3 0 2 := (ArrowWalk.nil 0).cons e02
  let p₂ : ArrowWalk DiamondFin3 0 2 := ((ArrowWalk.nil 0).cons e01).cons e12
  have hp₁ : p₁.IsPath := by simp [p₁, ArrowWalk.isPath_def]
  have hp₂ : p₂.IsPath := by simp [p₂, ArrowWalk.isPath_def]
  have hdisj : p₁.arrows.Disjoint p₂.arrows := by
    intro a ha₁ ha₂
    simp only [p₁, p₂, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at ha₁ ha₂
    rcases ha₂ with ha₂ | ha₂ <;> simp [ha₁] at ha₂
  have hL : IsLoopless ParallelTwoFin2 := fun v ↦
    ⟨match v with | ⟨0, _⟩ | ⟨1, _⟩ => Empty.elim⟩
  refine ⟨ParallelTwoFin2, DiamondFin3, PathFin3, inferInstance, hL, ?_, ?_, ?_, ?_⟩
  · let f : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
    have hf : Function.Injective f := fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
    let W : ∀ ⦃u v : Fin 2⦄, ParallelTwoFin2 u v → ArrowWalk DiamondFin3 (f u) (f v) :=
      fun {u v} e ↦ match u, v, e with
        | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => p₁
        | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => p₂
    refine ⟨f, isDirectedImmersion_iff_exists_arrowWalk.2 ⟨hf, W, ?_⟩⟩
    intro u₁ v₁ u₂ v₂ e₁ e₂ hne
    match u₁, v₁, e₁, u₂, v₂, e₂ with
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact (hne rfl).elim
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact hdisj
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => exact hdisj.symm
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => exact (hne rfl).elim
  · rintro ⟨f, hf⟩
    have hdeg := hf.card_out_le hL 0
    have hleft : Fintype.card (Σ v, ParallelTwoFin2 0 v) = 2 := by decide
    have hright : Fintype.card (Σ y, PathFin3 (f 0) y) ≤ 1 := by
      generalize f 0 = v; fin_cases v <;> decide
    omega
  · refine le_antisymm ?_ ((le_maxArcDisjointPaths_iff (by decide : (0 : Fin 3) ≠ 2)).2
      ⟨fun i ↦ if i = 0 then p₁ else p₂, fun i ↦ by fin_cases i <;> [exact hp₁; exact hp₂],
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | exact hdisj | exact hdisj.symm⟩)
    have hle := maxArcDisjointPaths_le_cutSize (Q := DiamondFin3) (x := 0) (y := 2)
      (A := {0}) (mem_singleton_self 0) (by decide)
    have hcut : cutSize DiamondFin3 ({0} : Finset (Fin 3)) = 2 := by
      rw [cutSize_eq_card_filter]; decide
    omega
  · refine Nat.eq_zero_of_le_zero ?_
    have hle := maxArcDisjointPaths_le_cutSize (Q := DiamondFin3) (x := 2) (y := 0)
      (A := {2}) (mem_singleton_self 2) (by decide)
    have hcut : cutSize DiamondFin3 ({2} : Finset (Fin 3)) = 0 := by
      rw [cutSize_eq_card_filter]; decide
    omega

end Witnesses

end TauCeti
