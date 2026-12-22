module

public import PaperLib.Combinatorics.GraphMinor.Bramble
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.GraphMinor.WellQuasiOrder
public import PaperLib.Meta.Megatheorem

import PaperLib.Combinatorics.GraphMinor.CarmesinTreeTangles
import PaperLib.Combinatorics.GraphMinor.ExcludedGrid
import PaperLib.Combinatorics.GraphMinor.ExcludedGrid.Basic
import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Combinatorics.GraphMinor.GridForcing.PlanarGridSnap
import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour
import PaperLib.Combinatorics.GraphMinor.SeymourThomasDuality
import PaperLib.Combinatorics.GraphMinor.Treewidth
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Tangles, Finite Tree of Tangles, Excluded-Grid Planarity, and Forbidden-Minor Corollaries

Develops finite graph tangles, tangle–treewidth–bramble duality, finite canonical trees of tangles,
the planar excluded-grid treewidth characterization, and forbidden-minor finiteness corollaries of
the Robertson–Seymour graph minor theorem on canonical `SimpleGraph` carriers:

1. **Finite Tangle Number & Basic Exact Values** (standard Lean axioms):
   `PaperLib.SimpleGraph.tangleNumber`, restriction and minor/isomorphism monotonicity, and exact
   tangle numbers of empty, edgeless, and complete graphs.
2. **Tangle–Treewidth–Bramble Duality & Finite Tree of Tangles** (standard Lean axioms):
   `tw + 1`, `bn`, and `3 * tangleNumber` bounds, plus finite canonical and general trees of
   tangles.
3. **Planar Grid-Minor Treewidth Characterization** (`@[megatheorem_corollary]` via Chuzhoy–Tan plus
   unmarked nonplanarity sharpness under standard Lean axioms).
4. **Forbidden-Minor Finiteness Corollaries** (standard Lean axioms, derived from
   `PaperLib.Combinatorics.GraphMinor.RobertsonSeymour`, plus sharpness witnesses).

## Main declarations

* `PaperLib.SimpleGraph.tangleNumber`, `PaperLib.SimpleGraph.tangleNumber_def`,
  `PaperLib.SimpleGraph.IsTangle.restrict`, `PaperLib.SimpleGraph.tangleNumber_le`,
  `PaperLib.SimpleGraph.le_tangleNumber_iff`,
  `PaperLib.SimpleGraph.exists_isTangle_of_le_tangleNumber`,
  `PaperLib.SimpleGraph.IsMinor.tangleNumber_le`, `PaperLib.SimpleGraph.Iso.tangleNumber_eq`,
  `PaperLib.SimpleGraph.tangleNumber_empty`, `PaperLib.SimpleGraph.tangleNumber_bot_eq_one`,
  `PaperLib.SimpleGraph.tangleNumber_completeGraph_fin`,
  `PaperLib.SimpleGraph.two_le_tangleNumber_iff_ne_bot`
* `PaperLib.SimpleGraph.tangleNumber_le_treewidth_add_one`,
  `PaperLib.SimpleGraph.tangleNumber_le_brambleNumber`,
  `PaperLib.SimpleGraph.brambleNumber_le_three_mul_tangleNumber`,
  `PaperLib.SimpleGraph.treewidth_add_one_le_three_mul_tangleNumber`,
  `PaperLib.SimpleGraph.exists_isCanonicalTreeOfTangles_finite`,
  `PaperLib.SimpleGraph.exists_treeOfTangles_finite`
* `PaperLib.SimpleGraph.exists_treewidth_bound_iff_isWagnerPlanar`,
  `PaperLib.SimpleGraph.not_exists_treewidth_bound_of_nonplanar`
* `PaperLib.SimpleGraph.minorObstructionSet_finite_and_mem_iff`,
  `PaperLib.SimpleGraph.IsMinorClosed.exists_finite_obstructions`,
  `PaperLib.SimpleGraph.exists_finset_forbidden_minors_of_minorClosed_pred`,
  `PaperLib.SimpleGraph.exists_nontrivial_tangle_and_not`,
  `PaperLib.SimpleGraph.not_countable_all_finGraph_sets`
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

open PaperLib.SimpleGraph.Bramble (IsBrambleCover brambleOrder brambleNumber isBrambleCover_iff
  brambleNumber_le_natCard exists_isBramble_brambleOrder_eq_brambleNumber
  isMinor_completeGraph_two_iff_exists_adj)

/-! ### Section 1: Finite Tangle Number & Basic Exact Values (standard Lean axioms) -/

section TangleNumberFoundations

universe u v w

/-- The *tangle number* `tangleNumber G` of a finite simple graph `G` is the maximum order `k` for
which `G` admits a `k`-tangle. -/
@[nolint unusedArguments]
noncomputable def tangleNumber {V : Type u} [Finite V] (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯}

/-- Definitional expansion of `PaperLib.SimpleGraph.tangleNumber`. -/
@[nolint unusedArguments]
lemma tangleNumber_def {V : Type u} [Finite V] (G : SimpleGraph V) :
    tangleNumber G = sSup {k : ℕ | ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯} := by rfl

/-- Restricting a `k`-tangle to separations of order strictly less than `m ≤ k` yields an
`m`-tangle. -/
theorem IsTangle.restrict {V : Type u} {G : SimpleGraph V} {k m : ℕ}
    {𝒯 : Set (Set V × Set V)} (hT : G.IsTangle k 𝒯) (hmk : m ≤ k) :
    G.IsTangle m {p ∈ 𝒯 | (p.1 ∩ p.2).encard < m} := by
  refine ⟨fun _ hp ↦ ⟨(hT.1 _ hp.1).1, hp.2⟩, fun A B hsep hord ↦ ?_, fun _ h₁ _ h₂ _ h₃ ↦
    hT.2.2 _ h₁.1 _ h₂.1 _ h₃.1⟩
  rcases hT.2.1 A B hsep (lt_of_lt_of_le hord (Nat.cast_le.mpr hmk)) with h | h
  exacts [Or.inl ⟨h, hord⟩, Or.inr ⟨h, by rwa [Set.inter_comm]⟩]

private lemma isTangle_zero_empty {V : Type u} (G : SimpleGraph V) : G.IsTangle 0 ∅ :=
  ⟨fun _ h ↦ h.elim, fun _ _ _ h ↦ (not_lt_zero h).elim, fun _ h ↦ h.elim⟩

private lemma bddAbove_tangleOrders {V : Type u} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯} :=
  ⟨Nat.card V, fun _ ⟨𝒯, hT⟩ ↦ not_lt.mp fun hlt ↦ not_isTangle_of_natCard_lt hlt 𝒯 hT⟩

/-- Upper bound for `PaperLib.SimpleGraph.tangleNumber`: if no `(k + 1)`-tangle exists in `G`, then
`tangleNumber G ≤ k`. -/
theorem tangleNumber_le {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : ∀ 𝒯 : Set (Set V × Set V), ¬ G.IsTangle (k + 1) 𝒯) : tangleNumber G ≤ k :=
  tangleNumber_def G ▸ csSup_le ⟨0, ∅, isTangle_zero_empty G⟩ fun _ ⟨_, hT⟩ ↦
    not_lt.mp fun hlt ↦ hk _ (IsTangle.restrict hT hlt)

/-- Characterization of `k ≤ tangleNumber G`: `G` has tangle number at least `k` iff it admits a
`k`-tangle. -/
theorem le_tangleNumber_iff {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ tangleNumber G ↔ ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯 := by
  refine ⟨fun hk ↦ ?_, fun ⟨𝒯, hT⟩ ↦ le_csSup (bddAbove_tangleOrders G) ⟨𝒯, hT⟩⟩
  have hmem : tangleNumber G ∈ {k : ℕ | ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯} := by
    rw [tangleNumber_def]
    exact Nat.sSup_mem ⟨0, ∅, isTangle_zero_empty G⟩ (bddAbove_tangleOrders G)
  obtain ⟨𝒯, hT⟩ := hmem
  exact ⟨_, IsTangle.restrict hT hk⟩

/-- Every order `k ≤ tangleNumber G` is witnessed by an explicit `k`-tangle in `G`. -/
theorem exists_isTangle_of_le_tangleNumber {V : Type u} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hk : k ≤ tangleNumber G) : ∃ 𝒯 : Set (Set V × Set V), G.IsTangle k 𝒯 :=
  le_tangleNumber_iff.mp hk

private def pullSep {W : Type w} {V : Type v} (M : W → Set V) (p : Set V × Set V) :
    Set W × Set W :=
  ({w : W | (M w ∩ p.1).Nonempty}, {w : W | (M w ∩ p.2).Nonempty})

private lemma isMinorModel_isSeparation_pullSep {W : Type w} {V : Type v}
    {H : SimpleGraph W} {G : SimpleGraph V} {M : W → Set V} (hM : IsMinorModel H G M)
    {A B : Set V} (hsep : G.IsSeparation A B) :
    H.IsSeparation (pullSep M (A, B)).1 (pullSep M (A, B)).2 := by
  refine ⟨Set.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩, fun u hu v hv hadj ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hM.nonempty w
    exact (hsep.mem_left_or_right x).elim (fun h ↦ Or.inl ⟨x, hx, h⟩) (fun h ↦ Or.inr ⟨x, hx, h⟩)
  · obtain ⟨x, hxM, y, hyM, hxy⟩ := hM.exists_adj hadj
    exact hsep.2 ⟨(hsep.mem_left_or_right x).resolve_right fun h ↦ hu.2 ⟨x, hxM, h⟩,
      fun h ↦ hu.2 ⟨x, hxM, h⟩⟩ ⟨(hsep.mem_left_or_right y).resolve_left fun h ↦
      hv.2 ⟨y, hyM, h⟩, fun h ↦ hv.2 ⟨y, hyM, h⟩⟩ hxy

private lemma isMinorModel_encard_pullSep_le {W : Type w} {V : Type v} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {M : W → Set V} (hM : IsMinorModel H G M)
    {A B : Set V} (hsep : G.IsSeparation A B) :
    ((pullSep M (A, B)).1 ∩ (pullSep M (A, B)).2).encard ≤ (A ∩ B).encard := by
  have hex : ∀ w ∈ (pullSep M (A, B)).1 ∩ (pullSep M (A, B)).2, ∃ z ∈ M w, z ∈ A ∩ B := by
    rintro w ⟨⟨x, hxM, hxA⟩, ⟨y, hyM, hyB⟩⟩
    obtain ⟨q⟩ := (hM.connected w).preconnected ⟨x, hxM⟩ ⟨y, hyM⟩
    obtain ⟨z, hz, hzAB⟩ := hsep.exists_mem_inter_of_walk
      (u := (Embedding.induce (M w)).toHom ⟨x, hxM⟩)
      (v := (Embedding.induce (M w)).toHom ⟨y, hyM⟩) hxA hyB (q.map (Embedding.induce _).toHom)
    rcases List.mem_map.mp (Walk.support_map _ _ ▸ hz) with ⟨⟨z', hz'⟩, -, rfl⟩
    exact ⟨z', hz', hzAB⟩
  choose f hf using fun w : ((pullSep M (A, B)).1 ∩ (pullSep M
      (A, B)).2 : Set W) ↦ hex w.val w.property
  have hinj : Function.Injective fun w ↦ (⟨f w, (hf w).2⟩ : ↥(A ∩ B)) := fun w₁ w₂ eq ↦
    Subtype.ext <| by_contra fun hne ↦ by
      have heqf : f w₁ = f w₂ := congrArg Subtype.val eq
      exact Set.disjoint_left.mp (hM.disjoint hne) (heqf ▸ (hf w₁).1) (hf w₂).1
  rw [← (Set.toFinite _).cast_ncard_eq, ← (Set.toFinite (A ∩ B)).cast_ncard_eq,
    Nat.cast_le, Set.ncard_def, Set.ncard_def]
  exact Nat.card_le_card_of_injective _ hinj

/-- Minor monotonicity of tangle number: if `IsMinor H G`, then
`tangleNumber H ≤ tangleNumber G`. -/
theorem IsMinor.tangleNumber_le {W : Type w} {V : Type v} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsMinor H G) :
    tangleNumber H ≤ tangleNumber G := by
  obtain ⟨𝒯, hT⟩ := exists_isTangle_of_le_tangleNumber (le_refl (tangleNumber H))
  obtain ⟨M, hM⟩ := (isMinor_iff H G).mp h
  refine le_tangleNumber_iff.mpr ⟨{p : Set V × Set V |
    G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < tangleNumber H ∧ pullSep M p ∈ 𝒯},
    fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, ?_⟩
  · rcases hT.2.1 _ _ (isMinorModel_isSeparation_pullSep hM hsep)
      (lt_of_le_of_lt (isMinorModel_encard_pullSep_le hM hsep) hord) with hp | hp
    exacts [Or.inl ⟨hsep, hord, hp⟩, Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], hp⟩]
  · rintro p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, hadj⟩
    refine hT.2.2 _ hp₁.2.2 _ hp₂.2.2 _ hp₃.2.2 ⟨Set.ext fun w ↦ ?_, fun u v huv ↦ ?_⟩
    · simp only [Set.mem_union, Set.mem_univ, iff_true]
      obtain ⟨v, hv⟩ := hM.nonempty w
      rcases (huniv.symm ▸ Set.mem_univ v : v ∈ p₁.1 ∪ p₂.1 ∪ p₃.1) with (h1 | h2) | h3
      exacts [Or.inl (Or.inl ⟨v, hv, h1⟩), Or.inl (Or.inr ⟨v, hv, h2⟩), Or.inr ⟨v, hv, h3⟩]
    · obtain ⟨x, hxM, y, hyM, hxy⟩ := hM.exists_adj huv
      rcases hadj hxy with h | h | h
      exacts [Or.inl ⟨⟨x, hxM, h.1⟩, ⟨y, hyM, h.2⟩⟩,
        Or.inr (Or.inl ⟨⟨x, hxM, h.1⟩, ⟨y, hyM, h.2⟩⟩),
        Or.inr (Or.inr ⟨⟨x, hxM, h.1⟩, ⟨y, hyM, h.2⟩⟩)]

/-- Graph isomorphism invariance of `PaperLib.SimpleGraph.tangleNumber`. -/
theorem Iso.tangleNumber_eq {W : Type w} {V : Type v} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) :
    tangleNumber H = tangleNumber G :=
  le_antisymm (IsMinor.tangleNumber_le e.toCopy.isMinor)
    (IsMinor.tangleNumber_le e.symm.toCopy.isMinor)

/-- Every simple graph on an empty vertex type has tangle number `0`. -/
@[simp]
theorem tangleNumber_empty {V : Type u} [IsEmpty V] (G : SimpleGraph V) : tangleNumber G = 0 :=
  Nat.eq_zero_of_le_zero <| tangleNumber_le fun 𝒯 hT ↦
    not_isTangle_of_natCard_lt (V := V) (G := G) (k := 1) (by simp) 𝒯 hT

private def principalTangle {V : Type*} (G : SimpleGraph V) (v₀ : V) : Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < 1 ∧ v₀ ∈ p.2}

private lemma isTangle_principalTangle {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    G.IsTangle 1 (principalTangle G v₀) := by
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, ?_⟩
  · rcases hsep.mem_left_or_right v₀ with hvA | hvB
    exacts [Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], hvA⟩, Or.inl ⟨hsep, hord, hvB⟩]
  · rintro p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, -⟩
    have hdisj (p : Set V × Set V) (ho : (p.1 ∩ p.2).encard < 1) (h2 : v₀ ∈ p.2) : v₀ ∉ p.1 :=
      fun h1 ↦ Set.notMem_empty v₀
        ((Set.encard_eq_zero.mp (Order.lt_one_iff.mp ho)) ▸ ⟨h1, h2⟩)
    rcases (huniv.symm ▸ Set.mem_univ v₀ : v₀ ∈ p₁.1 ∪ p₂.1 ∪ p₃.1) with (h1 | h2) | h3
    exacts [hdisj p₁ hp₁.2.1 hp₁.2.2 h1, hdisj p₂ hp₂.2.1 hp₂.2.2 h2,
      hdisj p₃ hp₃.2.1 hp₃.2.2 h3]

/-- Every edgeless nonempty finite simple graph has tangle number `1`. -/
@[simp]
theorem tangleNumber_bot_eq_one {V : Type u} [Finite V] [Nonempty V] :
    tangleNumber (⊥ : SimpleGraph V) = 1 := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine le_antisymm (tangleNumber_le fun 𝒯 hT ↦ ?_)
    (le_tangleNumber_iff.mpr ⟨principalTangle ⊥ v₀, isTangle_principalTangle ⊥ v₀⟩)
  have huniv : (∅, Set.univ) ∈ 𝒯 := hT.mem_of_sdiff_eq_empty
    ⟨Set.empty_union _, fun _ hx ↦ False.elim hx.1⟩ (by simp) (Set.empty_sdiff _)
  obtain ⟨B, ⟨hBmem, hBne⟩, hBmin⟩ := Set.Finite.exists_minimalFor (fun B : Set V ↦ B.ncard)
    {B : Set V | (Bᶜ, B) ∈ 𝒯 ∧ B.Nonempty} (Set.toFinite _)
    ⟨Set.univ, by simpa using huniv, Set.univ_nonempty⟩
  have hsep (S : Set V) : (⊥ : SimpleGraph V).IsSeparation S Sᶜ :=
    ⟨Set.union_compl_self _, fun _ _ _ _ h ↦ h⟩
  rcases lt_or_ge 1 B.ncard with hlt | hle
  · obtain ⟨b, hb⟩ := hBne
    have hsub1 : (B \ {b}).Nonempty := by_contra fun h ↦ by
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      have := (Set.ncard_le_ncard h (Set.toFinite {b})).trans (Set.ncard_singleton b).le; omega
    have hm1 : (B \ {b}, (B \ {b})ᶜ) ∈ 𝒯 := (hT.2.1 _ _ (hsep _) (by simp)).resolve_right fun h ↦
      have h' := Set.ncard_sdiff_singleton_lt_of_mem hb (Set.toFinite B)
      (h'.not_ge (hBmin ⟨h, hsub1⟩ h'.le)).elim
    have hm2 : ({b}, ({b}ᶜ : Set V)) ∈ 𝒯 := (hT.2.1 _ _ (hsep _) (by simp)).resolve_right fun h ↦
      by have hm := hBmin ⟨h, ⟨b, rfl⟩⟩ (by dsimp; rw [Set.ncard_singleton]; exact hlt.le)
         dsimp at hm; rw [Set.ncard_singleton] at hm; omega
    exact hT.2.2 (Bᶜ, B) hBmem (B \ {b}, (B \ {b})ᶜ) hm1 ({b}, {b}ᶜ) hm2
      ⟨by ext x; simp; tauto, fun _ _ h ↦ h.elim⟩
  · have hcB : B.ncard = 1 := le_antisymm hle ((Set.ncard_pos (Set.toFinite B)).mpr hBne)
    have hBm : (B, Set.univ) ∈ 𝒯 := hT.mem_of_sdiff_eq_empty
      ⟨Set.union_univ B, fun _ hx ↦ False.elim (hx.2 trivial)⟩
      (by rw [Set.inter_univ, ← (Set.toFinite B).cast_ncard_eq, hcB, Nat.cast_lt]; omega)
      (Set.sdiff_univ _)
    exact hT.2.2 (B, Set.univ) hBm (Bᶜ, B) hBmem (Bᶜ, B) hBmem ⟨by ext; simp, fun _ _ h ↦ h.elim⟩

private lemma isSeparation_completeGraph_sdiff_empty {V : Type*} {A B : Set V}
    (hsep : (completeGraph V).IsSeparation A B) : A \ B = ∅ ∨ B \ A = ∅ := by
  by_contra! h; obtain ⟨u, hu⟩ := h.1; obtain ⟨v, hv⟩ := h.2
  exact hsep.2 hu hv fun heq ↦ hu.2 (heq ▸ hv.1)

/-- Exact tangle number of a finite complete graph: `tangleNumber (completeGraph (Fin n)) =
(2 * n + 2) / 3`. -/
theorem tangleNumber_completeGraph_fin (n : ℕ) :
    tangleNumber (completeGraph (Fin n)) = (2 * n + 2) / 3 := by
  rcases eq_or_ne n 0 with rfl | _; · simp
  set k : ℕ := (2 * n + 2) / 3
  have hc (A : Set (Fin n)) : Aᶜ.ncard = n - A.ncard := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using Set.ncard_compl A (Set.toFinite A)
  have hlow : k ≤ tangleNumber (completeGraph (Fin n)) := by
    let 𝒯 : Set (Set (Fin n) × Set (Fin n)) := {p | (completeGraph (Fin n)).IsSeparation p.1 p.2 ∧
      (p.1 ∩ p.2).encard < k ∧ p.1.ncard < k ∧ p.2 = Set.univ}
    refine le_tangleNumber_iff.mpr ⟨𝒯, fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, ?_⟩
    · have hhalf {X Y : Set (Fin n)} (hs : (completeGraph (Fin n)).IsSeparation X Y)
          (ho : (X ∩ Y).encard < k) (hXY : X \ Y = ∅) :
          (completeGraph (Fin n)).IsSeparation X Y ∧ (X ∩ Y).encard < k ∧
            X.ncard < k ∧ Y = Set.univ := by
        have hY : Y = Set.univ := Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
          (hs.mem_left_or_right x).elim (fun h ↦ (Set.sdiff_eq_empty.mp hXY) h) id⟩
        have hX : X.ncard < k := by
          have : X.encard < (k : ℕ∞) := by simpa [hY] using ho
          rwa [← (Set.toFinite X).cast_ncard_eq, Nat.cast_lt] at this
        exact ⟨hs, ho, hX, hY⟩
      rcases isSeparation_completeGraph_sdiff_empty hsep with hA | hB
      exacts [Or.inl (hhalf hsep hord hA), Or.inr (hhalf hsep.symm (by rwa [Set.inter_comm]) hB)]
    · rintro p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, hadj⟩
      have hdisj {A₁ A₂ A₃ : Set (Fin n)} (hU : A₁ ∪ A₂ ∪ A₃ = Set.univ) (hA3 : A₃.ncard < k)
          (hed : ∀ ⦃u v : Fin n⦄, u ≠ v →
            (u ∈ A₁ ∧ v ∈ A₁) ∨ (u ∈ A₂ ∧ v ∈ A₂) ∨ (u ∈ A₃ ∧ v ∈ A₃)) :
          Disjoint A₁ᶜ A₂ᶜ := Set.disjoint_left.mpr fun u hu1 hu2 ↦ by
        obtain ⟨v, hv⟩ : A₃ᶜ.Nonempty := by_contra fun hne ↦ by
          rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
          have : A₃.ncard = n := by rw [hne, Set.ncard_univ]; simp
          omega
        have huv : u ≠ v := by rintro rfl; rcases (hU.symm ▸ Set.mem_univ u :
          u ∈ A₁ ∪ A₂ ∪ A₃) with (h | h) | h; exacts [hu1 h, hu2 h, hv h]
        rcases hed huv with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h3⟩; exacts [hu1 h1, hu2 h2, hv h3]
      have hd12 := hdisj huniv hp₃.2.2.1 hadj
      have hd13 := hdisj (by rw [Set.union_right_comm]; exact huniv) hp₂.2.2.1
        fun _ _ h ↦ by rcases hadj h with h | h | h <;> tauto
      have hd23 := hdisj (by ext x; have := Set.ext_iff.mp huniv x; simp at this ⊢; tauto)
        hp₁.2.2.1 fun _ _ h ↦ by rcases hadj h with h | h | h <;> tauto
      have h12 := Set.ncard_union_eq hd12 (Set.toFinite _) (Set.toFinite _)
      have h123 := Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨hd13, hd23⟩)
        (Set.toFinite _) (Set.toFinite _)
      have hle_u : (p₁.1ᶜ ∪ p₂.1ᶜ ∪ p₃.1ᶜ).ncard ≤ n := by
        simpa using Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite (Set.univ : Set (Fin n)))
      have := hc p₁.1; have := hc p₂.1; have := hc p₃.1
      have := hp₁.2.2.1; have := hp₂.2.2.1; have := hp₃.2.2.1; omega
  refine le_antisymm (tangleNumber_le fun 𝒯 hT ↦ ?_) hlow
  let m : ℕ := n - k
  let X₁ : Set (Fin n) := {i : Fin n | i.val < m}
  let X₂ : Set (Fin n) := {i : Fin n | m ≤ i.val ∧ i.val < 2 * m}
  let X₃ : Set (Fin n) := {i : Fin n | 2 * m ≤ i.val}
  have hcard_shift (k0 l : ℕ) (hle : k0 + l ≤ n) {X : Set (Fin n)}
      (hm : ∀ i : Fin l, (⟨k0 + i.val, by omega⟩ : Fin n) ∈ X) : l ≤ X.ncard := by
    have hle' := Set.ncard_le_ncard (Set.range_subset_iff.mpr hm) (Set.toFinite X)
    rwa [Set.ncard_range_of_injective (fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)),
      Nat.card_eq_fintype_card, Fintype.card_fin] at hle'
  have hX1 := hcard_shift 0 m (by omega) (X := X₁) fun i ↦ by dsimp [X₁]; omega
  have hX2 := hcard_shift m m (by omega) (X := X₂) fun i ↦ ⟨by dsimp; omega, by dsimp; omega⟩
  have hX3 := hcard_shift (2 * m) (n - 2 * m) (by omega) (X := X₃) fun i ↦ by dsimp [X₃]; omega
  have hmemA (A : Set (Fin n)) (hA : n - k ≤ A.ncard) : (Aᶜ, Set.univ) ∈ 𝒯 :=
    hT.mem_of_sdiff_eq_empty ⟨Set.union_univ _, fun _ hx ↦ False.elim (hx.2 trivial)⟩
      (by rw [Set.inter_univ, ← (Set.toFinite Aᶜ).cast_ncard_eq, Nat.cast_lt]
          have := hc A; omega) (Set.sdiff_univ _)
  refine hT.2.2 (X₁ᶜ, Set.univ) (hmemA X₁ (by omega)) (X₂ᶜ, Set.univ) (hmemA X₂ (by omega))
    (X₃ᶜ, Set.univ) (hmemA X₃ (by omega)) ⟨?_, ?_⟩
  · ext i; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, X₁, X₂, X₃,
      Set.mem_univ, iff_true]; omega
  · intro u v _; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, X₁, X₂, X₃]; omega

/-- Characterization of graphs of tangle number at least `2`: a finite simple graph has
`2 ≤ tangleNumber G` iff it has at least one edge (`G ≠ ⊥`). -/
theorem two_le_tangleNumber_iff_ne_bot {V : Type u} [Finite V] {G : SimpleGraph V} :
    2 ≤ tangleNumber G ↔ G ≠ ⊥ := by
  refine ⟨fun h hbot ↦ by subst hbot; rcases isEmpty_or_nonempty V with _ | _ <;> simp at h,
    fun hne ↦ ?_⟩
  have hex : ∃ u v : V, G.Adj u v := by_contra fun hall ↦ by
    push Not at hall
    exact hne (_root_.SimpleGraph.ext
      (funext fun u ↦ funext fun v ↦ propext ⟨hall u v, False.elim⟩))
  have hK2 : tangleNumber (completeGraph (Fin 2)) = 2 := by rw [tangleNumber_completeGraph_fin]
  exact hK2 ▸ IsMinor.tangleNumber_le (isMinor_completeGraph_two_iff_exists_adj.mpr hex)

end TangleNumberFoundations

/-! ### Section 2: Tangle–Treewidth–Bramble Duality & Finite Tree of Tangles (standard Lean
axioms) -/

section TangleDualityAndTreeOfTangles

universe u

private lemma exists_adj_mem_treeSide {I : Type*} {T : SimpleGraph I} (hT : T.IsTree)
    {t₀ s : I} (hne : s ≠ t₀) : ∃ c : I, T.Adj t₀ c ∧ s ∈ treeSide T c t₀ := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path t₀ s
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ c _ htc q =>
    exact ⟨c, htc, mem_treeSide_iff.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun h ↦
      (List.nodup_cons.mp hp.support_nodup).1
        (Walk.mem_support_of_mem_edges h (Sym2.mem_mk_right c t₀))⟩)⟩

private lemma exists_sink_of_asymm_adj {I : Type*} [Finite I] [Nonempty I] {T : SimpleGraph I}
    (hT : T.IsTree) (R : I → I → Prop) (hR_adj : ∀ a b, R a b → T.Adj a b)
    (hR_asymm : ∀ a b, R a b → ¬ R b a) : ∃ t₀ : I, ∀ c : I, ¬ R t₀ c := by
  classical
  by_contra! hno
  let next (t : I) : I := (hno t).choose
  let f (m : ℕ) : I := next^[m] (Classical.arbitrary I)
  have hnext (t : I) : R t (next t) := (hno t).choose_spec
  have hf_succ (k : ℕ) : f (k + 1) = next (f k) := Function.iterate_succ_apply' next k _
  obtain ⟨i, j, hfeq, hij_ne⟩ := Function.not_injective_iff.mp
    fun hinj ↦ @not_finite ℕ _ (Finite.of_injective f hinj)
  have hloop (i j : ℕ) (hij : i < j) (hfeq : f i = f j) : False := by
    obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image (Finset.Ico i j)
      (fun k ↦ T.dist (f i) (f k)) ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩⟩
    have hm_ge := Finset.mem_Ico.mp hm_mem
    have hadj_i : T.Adj (f i) (f (i + 1)) := hf_succ i ▸ hR_adj _ _ (hnext (f i))
    have hm_gt : i < m := by
      rcases eq_or_lt_of_le hm_ge.1 with rfl | hlt
      · have hle := hm_max (i + 1) (Finset.mem_Ico.mpr ⟨by omega,
          lt_of_le_of_ne (Nat.succ_le_of_lt hij) fun h ↦ hadj_i.ne (by rw [h, hfeq])⟩)
        rw [dist_self, dist_eq_one_iff_adj.mpr hadj_i] at hle; omega
      · exact hlt
    have hR1 : R (f (m - 1)) (f m) := by rw [show m = (m - 1) + 1 by omega, hf_succ]; exact hnext _
    have hR2 : R (f m) (f (m + 1)) := by rw [hf_succ]; exact hnext _
    have hp_dist := hm_max (m - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hv_dist : T.dist (f i) (f (m + 1)) ≤ T.dist (f i) (f m) := by
      rcases lt_or_eq_of_le (by omega : m + 1 ≤ j) with hlt | heq
      exacts [hm_max (m + 1) (Finset.mem_Ico.mpr ⟨by omega, hlt⟩),
        by rw [heq, ← hfeq]; exact hm_max i (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)]
    have hch {x y : I} (ha : T.Adj x y) (hd : T.dist (f i) x ≤ T.dist (f i) y) :
        hT.IsChild (f i) x y :=
      ((hT.adj_iff_isChild_or_isChild (o := f i)).mp ha).resolve_right fun h ↦ by
        have := h.vertexLength_eq; rw [vertexLength_def, vertexLength_def] at this; omega
    exact hR_asymm _ _ hR1
      ((hch (hR_adj _ _ hR1) hp_dist).unique_parent (hch (hR_adj _ _ hR2).symm hv_dist) ▸ hR2)
  rcases lt_or_gt_of_ne hij_ne with hij | hji
  exacts [hloop i j hij hfeq, hloop j i hji hfeq.symm]

/-- Every finite simple graph satisfies `tangleNumber G ≤ G.treewidth + 1`. -/
theorem tangleNumber_le_treewidth_add_one {V : Type u} [Finite V] (G : SimpleGraph V) :
    tangleNumber G ≤ G.treewidth + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE; · simp
  refine tangleNumber_le fun 𝒯 hT ↦ ?_
  obtain ⟨n, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  have : Nonempty (Fin n) := ⟨⟨0, by_contra fun hn0 ↦
    let ⟨v⟩ := hNE; let ⟨t, _⟩ := hTD.exists_mem_of_vertex v; absurd t.isLt (by omega)⟩⟩
  have hswap (x y : Fin n) : ((edgeSep T X x y).2, (edgeSep T X x y).1) = edgeSep T X y x :=
    (edgeSep_swap T X x y).symm
  have hcard_sub {S : Set V} {v : Fin n} (hS : S ⊆ X v) :
      S.encard < ((G.treewidth + 1 + 1 : ℕ) : ℕ∞) := by
    rw [← ((hbags v).1.subset hS).cast_ncard_eq, Nat.cast_lt]
    exact lt_of_le_of_lt ((Set.ncard_le_ncard hS (hbags v).1).trans (hbags v).2) (by omega)
  obtain ⟨t₀, ht₀⟩ := exists_sink_of_asymm_adj hTD.isTree
    (fun a c ↦ T.Adj a c ∧ edgeSep T X a c ∈ 𝒯) (fun _ _ h ↦ h.1)
    fun a b ⟨_, hab⟩ ⟨_, hba⟩ ↦ hT.not_swap_mem hab ((hswap a b).symm ▸ hba)
  have hsink_in (c : Fin n) (htc : T.Adj t₀ c) : edgeSep T X c t₀ ∈ 𝒯 :=
    (hT.2.1 _ _ (hTD.isSeparation_edgeSep htc)
      (hcard_sub ((hTD.edgeSep_inter_eq htc).symm ▸ Set.inter_subset_left))).elim
      (fun h ↦ (ht₀ c ⟨htc, h⟩).elim) fun h ↦ hswap t₀ c ▸ h
  have hXt₀_mem : (X t₀, Set.univ) ∈ 𝒯 := hT.mem_of_sdiff_eq_empty
    ⟨Set.union_univ _, fun _ hx ↦ False.elim (hx.2 trivial)⟩
    (by rw [Set.inter_univ]; exact hcard_sub Set.Subset.rfl) (Set.sdiff_univ _)
  have hfold : ∀ S : Finset (Fin n), (∀ c ∈ S, T.Adj t₀ c) →
      ∃ p : Set V × Set V, p ∈ 𝒯 ∧ p.1 ∩ p.2 ⊆ X t₀ ∧ X t₀ ⊆ p.1 ∧
        ∀ c ∈ S, (edgeSep T X c t₀).1 ⊆ p.1 := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      exact fun _ ↦ ⟨(X t₀, Set.univ), hXt₀_mem, Set.inter_subset_left, Set.Subset.rfl,
        fun _ h ↦ by simp at h⟩
    | @insert c S _ ih =>
      intro hS
      obtain ⟨p, hp_mem, hp_inter, hp_X, hp_S⟩ :=
        ih fun c' hc' ↦ hS c' (Finset.mem_insert_of_mem hc')
      have htc : T.Adj t₀ c := hS c (Finset.mem_insert_self _ _)
      let r := sepSup p (edgeSep T X c t₀)
      have hr_inter : r.1 ∩ r.2 ⊆ X t₀ := by
        rintro x ⟨hx1 | hx1, hx2p, hx2q⟩; · exact hp_inter ⟨hx1, hx2p⟩
        exact (hTD.edgeSep_inter_eq htc.symm ▸ ⟨hx1, hx2q⟩ : x ∈ X c ∩ X t₀).2
      refine ⟨r, hT.sepSup_mem hp_mem (hsink_in c htc) (hcard_sub hr_inter), hr_inter,
        hp_X.trans Set.subset_union_left, fun c' hc' ↦ ?_⟩
      rcases Finset.mem_insert.mp hc' with rfl | hc'S
      exacts [Set.subset_union_right, (hp_S c' hc'S).trans Set.subset_union_left]
  obtain ⟨p, hp_mem, _, hp_X, hp_N⟩ :=
    hfold (T.neighborFinset t₀) (fun c hc ↦ (mem_neighborFinset T t₀ c).mp hc)
  have hp_univ : p.1 = Set.univ := by
    ext v; simp only [Set.mem_univ, iff_true]; obtain ⟨s, hs⟩ := hTD.exists_mem_of_vertex v
    by_cases hst : s = t₀; · exact hp_X (hst ▸ hs)
    obtain ⟨c, htc, hs_side⟩ := exists_adj_mem_treeSide hTD.isTree hst
    exact hp_N c ((mem_neighborFinset T t₀ c).mpr htc) (Set.mem_iUnion₂.mpr ⟨s, hs_side, hs⟩)
  obtain ⟨x, hx⟩ := hT.right_nonempty hp_mem; rw [hp_univ] at hx; exact hx.2 (Set.mem_univ x)

/-- Every finite simple graph satisfies `tangleNumber G ≤ brambleNumber G`. -/
theorem tangleNumber_le_brambleNumber {V : Type u} [Finite V] (G : SimpleGraph V) :
    tangleNumber G ≤ brambleNumber G := by
  rcases isEmpty_or_nonempty V with hE | hNE; · simp
  rw [← G.treewidth_add_one_eq_brambleNumber]; exact tangleNumber_le_treewidth_add_one G

private lemma disjoint_of_connected_disjoint_inter {V : Type*} {G : SimpleGraph V}
    {A B S : Set V} (hsep : G.IsSeparation A B) (hS : (G.induce S).Connected)
    (hdisj : Disjoint (A ∩ B) S) {x : V} (hxS : x ∈ S) (hxB : x ∈ B) : Disjoint A S := by
  refine Set.disjoint_left.mpr fun y hyA hyS ↦ ?_
  obtain ⟨q⟩ := hS.preconnected ⟨y, hyS⟩ ⟨x, hxS⟩
  obtain ⟨z, hz, hzAB⟩ := hsep.exists_mem_inter_of_walk
    (u := (Embedding.induce S).toHom ⟨y, hyS⟩) (v := (Embedding.induce S).toHom ⟨x, hxS⟩)
    hyA hxB (q.map (Embedding.induce S).toHom)
  rcases List.mem_map.mp (Walk.support_map _ _ ▸ hz) with ⟨⟨z', hz'⟩, -, rfl⟩
  exact Set.disjoint_left.mp hdisj hzAB hz'

/-- Every finite simple graph satisfies `brambleNumber G ≤ 3 * tangleNumber G`. -/
theorem brambleNumber_le_three_mul_tangleNumber {V : Type u} [Finite V] (G : SimpleGraph V) :
    brambleNumber G ≤ 3 * tangleNumber G := by
  rcases isEmpty_or_nonempty V with hE | _
  · have := brambleNumber_le_natCard G; simp at this; omega
  obtain ⟨ℬ, hℬ, hord⟩ := exists_isBramble_brambleOrder_eq_brambleNumber G
  rw [← hord]; by_contra! hlt
  let k : ℕ := tangleNumber G + 1
  let 𝒯 : Set (Set V × Set V) :=
    {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < k ∧ ∃ B ∈ ℬ, Disjoint p.1 B}
  have hex_miss (S : Set V) (hS : S.ncard < brambleOrder ℬ) : ∃ B ∈ ℬ, Disjoint S B := by
    have hncov : ¬ IsBrambleCover ℬ S := fun h ↦ (lt_of_le_of_lt h.brambleOrder_le_ncard hS).false
    simp only [isBrambleCover_iff, not_forall, Set.not_nonempty_iff_eq_empty] at hncov
    obtain ⟨B₀, hB₀, h0⟩ := hncov; exact ⟨B₀, hB₀, Set.disjoint_iff_inter_eq_empty.mpr h0⟩
  have hT : G.IsTangle k 𝒯 := by
    refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hordAB ↦ ?_, ?_⟩
    · have hcard : (A ∩ B).ncard < brambleOrder ℬ := by
        rw [← (Set.toFinite (A ∩ B)).cast_ncard_eq, Nat.cast_lt] at hordAB; omega
      obtain ⟨B₀, hB₀, hdisj⟩ := hex_miss (A ∩ B) hcard
      obtain ⟨x₀, hx₀⟩ := hℬ.nonempty_of_mem hB₀
      rcases (hsep.1.symm ▸ Set.mem_univ x₀ : x₀ ∈ A ∪ B) with hxA | hxB
      · exact Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], B₀, hB₀,
          disjoint_of_connected_disjoint_inter hsep.symm (hℬ.connected_of_mem hB₀)
            (Set.inter_comm A B ▸ hdisj) hx₀ hxA⟩
      · exact Or.inl ⟨hsep, hordAB, B₀, hB₀,
          disjoint_of_connected_disjoint_inter hsep (hℬ.connected_of_mem hB₀) hdisj hx₀ hxB⟩
    · rintro p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, -⟩
      have hcl {p : Set V × Set V} (hp : p ∈ 𝒯) : (p.1 ∩ p.2).ncard ≤ tangleNumber G := by
        have h := hp.2.1; rw [← (Set.toFinite (p.1 ∩ p.2)).cast_ncard_eq, Nat.cast_lt] at h; omega
      let S : Set V := (p₁.1 ∩ p₁.2) ∪ (p₂.1 ∩ p₂.2) ∪ (p₃.1 ∩ p₃.2)
      have hS_card : S.ncard < brambleOrder ℬ := by
        have h12 := Set.ncard_union_le (p₁.1 ∩ p₁.2) (p₂.1 ∩ p₂.2)
        have h123 := Set.ncard_union_le ((p₁.1 ∩ p₁.2) ∪ (p₂.1 ∩ p₂.2)) (p₃.1 ∩ p₃.2)
        change S.ncard ≤ _ at h123; have := hcl hp₁; have := hcl hp₂; have := hcl hp₃; omega
      obtain ⟨B₀, hB₀, hdisjS⟩ := hex_miss S hS_card
      have hdisj_B0 {p : Set V × Set V} (hp : p ∈ 𝒯) (hds : Disjoint (p.1 ∩ p.2) B₀) :
          Disjoint p.1 B₀ := by
        obtain ⟨Bi, hBi, hdi⟩ := hp.2.2
        have hhit : ∃ x ∈ B₀, x ∈ p.2 \ p.1 := by
          rcases hℬ.touches hB₀ hBi with ⟨x, hx0, hxi⟩ | ⟨x, hx0, y, hyi, hadj⟩
          · have hx1 : x ∉ p.1 := fun h ↦ Set.disjoint_left.mp hdi h hxi
            exact ⟨x, hx0, (hp.1.mem_left_or_right x).resolve_left hx1, hx1⟩
          · have hy1 : y ∉ p.1 := fun h ↦ Set.disjoint_left.mp hdi h hyi
            have hx1 : x ∉ p.1 := fun hx1 ↦ hp.1.2 ⟨hx1, fun hx2 ↦ Set.disjoint_left.mp hds
              ⟨hx1, hx2⟩ hx0⟩ ⟨(hp.1.mem_left_or_right y).resolve_left hy1, hy1⟩ hadj
            exact ⟨x, hx0, (hp.1.mem_left_or_right x).resolve_left hx1, hx1⟩
        obtain ⟨x, hx0, hx2, _⟩ := hhit
        exact disjoint_of_connected_disjoint_inter hp.1 (hℬ.connected_of_mem hB₀) hds hx0 hx2
      have hd1 :=
        hdisj_B0 hp₁ (hdisjS.mono_left (Set.subset_union_left.trans Set.subset_union_left))
      have hd2 :=
        hdisj_B0 hp₂ (hdisjS.mono_left (Set.subset_union_right.trans Set.subset_union_left))
      have hd3 := hdisj_B0 hp₃ (hdisjS.mono_left Set.subset_union_right)
      obtain ⟨b, hb⟩ := hℬ.nonempty_of_mem hB₀
      rcases (huniv.symm ▸ Set.mem_univ b : b ∈ p₁.1 ∪ p₂.1 ∪ p₃.1) with (h | h) | h
      exacts [Set.disjoint_left.mp hd1 h hb, Set.disjoint_left.mp hd2 h hb,
        Set.disjoint_left.mp hd3 h hb]
  have hle := le_tangleNumber_iff.mpr ⟨𝒯, hT⟩; omega

/-- Every nonempty finite simple graph satisfies `G.treewidth + 1 ≤ 3 * tangleNumber G`. -/
theorem treewidth_add_one_le_three_mul_tangleNumber {V : Type u} [Finite V] [Nonempty V]
    (G : SimpleGraph V) : G.treewidth + 1 ≤ 3 * tangleNumber G :=
  G.treewidth_add_one_eq_brambleNumber.symm ▸ brambleNumber_le_three_mul_tangleNumber G

/-- Every finite connected simple graph admits a finite canonical tree of tangles of any order
`k : ℕ`. -/
theorem exists_isCanonicalTreeOfTangles_finite {V : Type u} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (k : ℕ) :
    ∃ (I : Type u) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧ G.IsCanonicalTreeOfTangles T X k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hcan := isCanonicalTreeOfTangles_trivial_of_subsingleton (V := V) (G := G) (k := 0)
      fun m hm _ _ hT₁ hT₂ ↦ eq_of_isTangle_zero (Nat.le_zero.mp hm ▸ hT₁)
        (Nat.le_zero.mp hm ▸ hT₂)
    exact ⟨ULift.{u} (Fin 1), inferInstance, ⊥, fun _ ↦ Set.univ, hcan.1.1, hcan⟩
  · classical
    let _ : Fintype V := Fintype.ofFinite V
    obtain ⟨I, T, X, hTD, hcan⟩ := G.carmesin_exists_isCanonicalTreeOfTangles_proof hconn hk
    obtain ⟨o, -⟩ := hTD.exists_mem_of_vertex hconn.nonempty.some
    let f (i : I) : Option (Set V × Set V) :=
      if i = o then none else some (edgeSep T X (hTD.isTree.treeParent o i) i)
    have hinj : Function.Injective f := fun i j hij ↦ by
      by_cases hi : i = o <;> by_cases hj : j = o <;> simp only [f, hi, hj, ↓reduceIte] at hij
      exacts [hi.trans hj.symm, by simp at hij, by simp at hij,
        (hcan.2.2.1 (hTD.isTree.adj_treeParent hi) (hTD.isTree.adj_treeParent hj)
          (Option.some.inj hij)).2]
    exact ⟨I, Finite.of_injective f hinj, T, X, hTD, hcan⟩

private def glueCompTree {C : Type*} (I : C → Type*) (T : ∀ c, SimpleGraph (I c))
    (r : ∀ c, I c) : SimpleGraph (Unit ⊕ Σ c : C, I c) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl _, .inr ⟨c, t⟩ => t = r c
    | .inr ⟨c, t⟩, .inl _ => t = r c
    | .inr ⟨c₁, t₁⟩, .inr ⟨c₂, t₂⟩ => ∃ h : c₁ = c₂, (T c₁).Adj t₁ (h.symm ▸ t₂)
  symm := ⟨by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) h
              exacts [h, h, h, by rcases h with ⟨rfl, h'⟩; exact ⟨rfl, h'.symm⟩]⟩
  loopless := ⟨by rintro (_ | ⟨_, _⟩) h; exacts [h, by rcases h with ⟨_, h'⟩; simp at h']⟩

private lemma glueCompTree_adj_inl {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} (c : C) :
    (glueCompTree I T r).Adj (.inl ()) (.inr ⟨c, r c⟩) := rfl

private lemma glueCompTree_adj_inr {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} (c : C) :
    (glueCompTree I T r).Adj (.inr ⟨c, r c⟩) (.inl ()) := rfl

private def glueInrHom {C : Type*} {I : C → Type*} {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c}
    (c : C) : T c →g glueCompTree I T r :=
  ⟨fun s ↦ .inr ⟨c, s⟩, fun h ↦ ⟨rfl, h⟩⟩

private lemma glueCompTree_adj_inr_iff {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} {c : C} {a b : I c} :
    (glueCompTree I T r).Adj (.inr ⟨c, a⟩) (.inr ⟨c, b⟩) ↔ (T c).Adj a b :=
  ⟨fun ⟨h, h'⟩ ↦ by simpa using h', fun h ↦ ⟨rfl, h⟩⟩

private lemma not_reachable_of_closed {α : Type*} {H : SimpleGraph α} (S : Set α)
    (hclosed : ∀ ⦃x y : α⦄, H.Adj x y → x ∈ S → y ∈ S) {u v : α} (hu : u ∈ S) (hv : v ∉ S) :
    ¬ H.Reachable u v := fun ⟨p⟩ ↦ hv (by
  suffices ∀ {a b : α}, H.Walk a b → a ∈ S → b ∈ S from this p hu
  intro a b q ha; induction q with | nil => exact ha | cons h _ ih => exact ih (hclosed h ha))

private lemma glueCompTree_reachable_inr_of_ne {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} (hT : ∀ c, (T c).IsTree) (r : ∀ c, I c)
    {d : C} {s : Sym2 (Unit ⊕ Σ c : C, I c)} (hs : ∀ t u : I d, s ≠ s(.inr ⟨d, t⟩, .inr ⟨d, u⟩))
    {a b : I d} :
    ((glueCompTree I T r).deleteEdges {s}).Reachable (.inr ⟨d, a⟩) (.inr ⟨d, b⟩) :=
  let ⟨p⟩ := (hT d).connected.preconnected a b
  ⟨p.map (⟨fun t ↦ .inr ⟨d, t⟩, fun h ↦ deleteEdges_adj.mpr ⟨⟨rfl, h⟩, fun e ↦ hs _ _ e.symm⟩⟩ :
    T d →g (glueCompTree I T r).deleteEdges {s})⟩

private lemma glueCompTree_closed_comp {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} (c : C) :
    ∀ ⦃x y : Unit ⊕ Σ c' : C, I c'⦄,
      ((glueCompTree I T r).deleteEdges {s(.inr ⟨c, r c⟩, .inl ())}).Adj x y →
      x ∈ {z | ∃ t, z = .inr ⟨c, t⟩} → y ∈ {z | ∃ t, z = .inr ⟨c, t⟩} := by
  rintro x y hxy ⟨t, rfl⟩; rcases deleteEdges_adj.mp hxy with ⟨hxy, hne⟩
  rcases y with _ | ⟨c', t'⟩
  · obtain rfl : t = r c := hxy; exact (hne rfl).elim
  · rcases hxy with ⟨rfl, _⟩; exact ⟨t', rfl⟩

private lemma glueCompTree_closed_internal {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} {r : ∀ c, I c} (c : C) {a b : I c} :
    ∀ ⦃x y : Unit ⊕ Σ c' : C, I c'⦄,
      ((glueCompTree I T r).deleteEdges {s(.inr ⟨c, a⟩, .inr ⟨c, b⟩)}).Adj x y →
      x ∈ {z | (∃ t, z = .inr ⟨c, t⟩ ∧ t ∈ treeSide (T c) a b) ∨
        (r c ∈ treeSide (T c) a b ∧ ∀ t, z ≠ .inr ⟨c, t⟩)} →
      y ∈ {z | (∃ t, z = .inr ⟨c, t⟩ ∧ t ∈ treeSide (T c) a b) ∨
        (r c ∈ treeSide (T c) a b ∧ ∀ t, z ≠ .inr ⟨c, t⟩)} := by
  rintro x y hxy (⟨t, rfl, ht⟩ | ⟨hrc, hnot⟩) <;> rcases deleteEdges_adj.mp hxy with ⟨hadj, hne⟩
  · rcases y with _ | ⟨c', t'⟩
    · exact Or.inr ⟨(show t = r c from hadj) ▸ ht, fun _ h ↦ by cases h⟩
    · rcases hadj with ⟨rfl, htt'⟩
      have hne' : s(t, t') ≠ s(a, b) := fun hs ↦ hne (by
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap])
      exact Or.inl ⟨t', rfl,
        (mem_treeSide_iff.mp ht).trans (deleteEdges_adj.mpr ⟨htt', hne'⟩).reachable⟩
  · rcases x with _ | ⟨c₁, t₁⟩ <;> rcases y with _ | ⟨c₂, t₂⟩
    · exact hadj.elim
    · by_cases hc : c₂ = c
      · subst hc; exact Or.inl ⟨t₂, rfl, (show t₂ = r c₂ from hadj) ▸ hrc⟩
      · exact Or.inr ⟨hrc, fun _ h ↦ hc (congrArg Sigma.fst (Sum.inr.inj h))⟩
    · exact Or.inr ⟨hrc, fun _ h ↦ by cases h⟩
    · rcases hadj with ⟨rfl, -⟩
      exact Or.inr ⟨hrc, fun _ h ↦ by cases congrArg Sigma.fst (Sum.inr.inj h); exact hnot t₁ rfl⟩

private lemma glueCompTree_isTree {C : Type*} {I : C → Type*} {T : ∀ c, SimpleGraph (I c)}
    (hT : ∀ c, (T c).IsTree) (r : ∀ c, I c) : (glueCompTree I T r).IsTree := by
  rw [isTree_iff, connected_iff]
  refine ⟨⟨?_, ⟨.inl ()⟩⟩, isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  · suffices hreach : ∀ x, (glueCompTree I T r).Reachable (.inl ()) x from
        fun x y ↦ (hreach x).symm.trans (hreach y)
    rintro (_ | ⟨c, t⟩); · exact Reachable.refl _
    obtain ⟨p⟩ := (hT c).connected.preconnected (r c) t
    exact ⟨Walk.cons (glueCompTree_adj_inl c) (p.map (glueInrHom c))⟩
  · intro u v huv; rw [isBridge_iff]
    rcases u with _ | ⟨c, a⟩ <;> rcases v with _ | ⟨d, b⟩
    · exact huv.elim
    · obtain rfl : b = r d := huv; rw [Sym2.eq_swap]
      exact fun hr ↦ not_reachable_of_closed _ (glueCompTree_closed_comp d)
        ⟨r d, rfl⟩ (fun ⟨_, h⟩ ↦ by cases h) hr.symm
    · obtain rfl : a = r c := huv
      exact not_reachable_of_closed _ (glueCompTree_closed_comp c) ⟨r c, rfl⟩
        (fun ⟨_, h⟩ ↦ by cases h)
    · rcases huv with ⟨rfl, hab⟩
      refine not_reachable_of_closed _ (glueCompTree_closed_internal c)
        (Or.inl ⟨a, rfl, self_mem_treeSide _ _ _⟩) ?_
      rintro (⟨t, ht, hmem⟩ | ⟨_, hnot⟩); · cases ht; exact (hT c).notMem_treeSide hab hmem
      · exact hnot b rfl

private lemma glueCompTree_treeSide_bridge {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} (hT : ∀ c, (T c).IsTree) (r : ∀ c, I c) (c : C) :
    treeSide (glueCompTree I T r) (.inr ⟨c, r c⟩) (.inl ()) = {x | ∃ t, x = .inr ⟨c, t⟩} := by
  ext x; rw [mem_treeSide_iff]
  refine ⟨fun hr ↦ by_contra fun hx ↦
      not_reachable_of_closed _ (glueCompTree_closed_comp c) ⟨r c, rfl⟩ hx hr, ?_⟩
  rintro ⟨t, rfl⟩; exact glueCompTree_reachable_inr_of_ne hT r fun u v hs ↦ by simp at hs

private lemma glueCompTree_treeSide_internal {C : Type*} {I : C → Type*}
    {T : ∀ c, SimpleGraph (I c)} (hT : ∀ c, (T c).IsTree) (r : ∀ c, I c)
    (c : C) {a b : I c} (hab : (T c).Adj a b) :
    treeSide (glueCompTree I T r) (.inr ⟨c, a⟩) (.inr ⟨c, b⟩) =
      {x | (∃ t, x = .inr ⟨c, t⟩ ∧ t ∈ treeSide (T c) a b) ∨
        (r c ∈ treeSide (T c) a b ∧ ∀ t, x ≠ .inr ⟨c, t⟩)} := by
  ext x; rw [mem_treeSide_iff]
  refine ⟨fun hr ↦ by_contra fun hx ↦ not_reachable_of_closed _ (glueCompTree_closed_internal c)
      (Or.inl ⟨a, rfl, self_mem_treeSide _ _ _⟩) hx hr, ?_⟩
  have hin {t : I c} (ht : t ∈ treeSide (T c) a b) :
      ((glueCompTree I T r).deleteEdges {s(.inr ⟨c, a⟩, .inr ⟨c, b⟩)}).Reachable
        (.inr ⟨c, a⟩) (.inr ⟨c, t⟩) :=
    let ⟨p⟩ := mem_treeSide_iff.mp ht
    ⟨p.map (⟨fun u ↦ .inr ⟨c, u⟩, fun h ↦ by
      rcases deleteEdges_adj.mp h with ⟨hadj, hne⟩
      refine deleteEdges_adj.mpr ⟨⟨rfl, hadj⟩, fun hs ↦ hne ?_⟩
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> cases h1 <;> cases h2
      exacts [rfl, Sym2.eq_swap]⟩ :
      (T c).deleteEdges {s(a, b)} →g
        (glueCompTree I T r).deleteEdges {s(.inr ⟨c, a⟩, .inr ⟨c, b⟩)})⟩
  rintro (⟨t, rfl, ht⟩ | ⟨hrc, hnot⟩); · exact hin ht
  have h1 : ((glueCompTree I T r).deleteEdges {s(.inr ⟨c, a⟩, .inr ⟨c, b⟩)}).Reachable
      (.inr ⟨c, a⟩) (.inl ()) :=
    (hin hrc).trans (deleteEdges_adj.mpr ⟨glueCompTree_adj_inr c, by simp⟩).reachable
  rcases x with _ | ⟨d, t⟩; · exact h1
  have hdc : d ≠ c := fun h ↦ by subst h; exact hnot t rfl
  have hstep : ((glueCompTree I T r).deleteEdges {s(.inr ⟨c, a⟩, .inr ⟨c, b⟩)}).Adj
      (.inl ()) (.inr ⟨d, r d⟩) :=
    deleteEdges_adj.mpr ⟨glueCompTree_adj_inl d, by simp⟩
  exact h1.trans (hstep.reachable.trans (glueCompTree_reachable_inr_of_ne hT r fun u v hs ↦ by
    simp only [Sym2.eq_iff, Sum.inr.injEq, Sigma.mk.injEq] at hs
    rcases hs with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact hdc h.symm))

private lemma inter_comp_union_eq {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent)
    (A B : Set c.supp) :
    (c.suppᶜ ∪ Subtype.val '' A) ∩ Subtype.val '' B = Subtype.val '' (A ∩ B) := by
  ext z; constructor
  · rintro ⟨hz | ⟨⟨_, _⟩, huA, rfl⟩, ⟨⟨v, hv⟩, hvB, rfl⟩⟩
    exacts [(hz hv).elim, ⟨⟨v, hv⟩, ⟨huA, hvB⟩, rfl⟩]
  · rintro ⟨⟨z, hz⟩, ⟨hzA, hzB⟩, rfl⟩; exact ⟨Or.inr ⟨⟨z, hz⟩, hzA, rfl⟩, ⟨⟨z, hz⟩, hzB, rfl⟩⟩

private lemma encard_preimage_inter_le {V : Type*} (S : Set V) (A B : Set V) :
    ((Subtype.val : S → V) ⁻¹' A ∩ Subtype.val ⁻¹' B).encard ≤ (A ∩ B).encard := by
  rw [← Subtype.val_injective.encard_image]
  exact Set.encard_le_encard fun _ ⟨⟨_, _⟩, hx, heq⟩ ↦ heq ▸ hx

private lemma isSeparation_compSupp {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    G.IsSeparation c.suppᶜ c.supp :=
  ⟨Set.compl_union_self _, fun _ hu _ hv hadj ↦ hu.2 (by
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq.mpr hadj.reachable]
    exact (ConnectedComponent.mem_supp_iff c _).mp hv.1)⟩

private lemma existsUnique_comp_of_isTangle {V : Type*} [Finite V] {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) {𝒯 : Set (Set V × Set V)} (hT : G.IsTangle m 𝒯) :
    ∃! c : G.ConnectedComponent, (c.suppᶜ, c.supp) ∈ 𝒯 := by
  classical
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have hm_lt : (0 : ℕ∞) < m := by exact_mod_cast hm
  have hunique (c₁ c₂ : G.ConnectedComponent) (h1 : (c₁.suppᶜ, c₁.supp) ∈ 𝒯)
      (h2 : (c₂.suppᶜ, c₂.supp) ∈ 𝒯) : c₁ = c₂ := by_contra fun hne ↦
    have hdisj : Disjoint c₁.supp c₂.supp := Set.disjoint_left.mpr fun x hx1 hx2 ↦
      hne (((ConnectedComponent.mem_supp_iff c₁ x).mp hx1).symm.trans
        ((ConnectedComponent.mem_supp_iff c₂ x).mp hx2))
    hT.not_swap_mem h1 (hT.mem_of_sepLe h2 (isSeparation_compSupp G c₁).symm
      (by simpa using hm_lt) ⟨hdisj.subset_compl_right, hdisj.subset_compl_left⟩)
  suffices hex : ∃ c : G.ConnectedComponent, (c.suppᶜ, c.supp) ∈ 𝒯 from
    let ⟨c, hc⟩ := hex; ⟨c, hc, fun c' hc' ↦ hunique c' c hc' hc⟩
  by_contra! hnone
  have hmem_all (c : G.ConnectedComponent) : (c.supp, c.suppᶜ) ∈ 𝒯 :=
    (hT.2.1 _ _ (isSeparation_compSupp G c) (by simpa using hm_lt)).resolve_left (hnone c)
  have hfold (S : Finset G.ConnectedComponent) : (⋃ c ∈ S, c.supp, (⋃ c ∈ S, c.supp)ᶜ) ∈ 𝒯 := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_false, Set.iUnion_empty, Set.compl_empty]
      exact hT.mem_of_sdiff_eq_empty ⟨Set.empty_union _, fun _ hx ↦ False.elim hx.1⟩
        (by simpa using hm_lt) (Set.empty_sdiff _)
    | @insert c S _ ih =>
      have hsup : sepSup (c.supp, c.suppᶜ) (⋃ d ∈ S, d.supp, (⋃ d ∈ S, d.supp)ᶜ) =
          (⋃ d ∈ insert c S, d.supp, (⋃ d ∈ insert c S, d.supp)ᶜ) := by
        ext x <;> simp [sepSup_fst, sepSup_snd, Set.mem_iUnion]
      rw [← hsup]; exact hT.sepSup_mem (hmem_all c) ih (by rw [hsup, Set.inter_compl_self]; simpa)
  have hall := hfold Finset.univ
  have huniv : (⋃ c ∈ (Finset.univ : Finset G.ConnectedComponent), c.supp) = Set.univ := by
    ext v; simp [ConnectedComponent.mem_supp_iff]
  rw [huniv, Set.compl_univ] at hall; exact (hT.right_nonempty hall).ne_empty (Set.sdiff_univ ∅)

private lemma isSeparation_preimage_comp {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {A B : Set V} (hsep : G.IsSeparation A B) :
    (G.induce c.supp).IsSeparation (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) :=
  ⟨Set.ext fun ⟨x, _⟩ ↦ ⟨fun _ ↦ trivial, fun _ ↦ hsep.mem_left_or_right x⟩,
    fun _ hu _ hv hadj ↦ hsep.2 hu hv hadj⟩

private lemma isSeparation_comp_union {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {A B : Set c.supp} (hsep : (G.induce c.supp).IsSeparation A B) :
    G.IsSeparation (c.suppᶜ ∪ Subtype.val '' A) (Subtype.val '' B) := by
  refine ⟨Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩, fun u hu v hv hadj ↦ ?_⟩
  · by_cases hxc : x ∈ c.supp
    · exact (hsep.mem_left_or_right ⟨x, hxc⟩).elim
        (fun h ↦ Or.inl (Or.inr ⟨⟨x, hxc⟩, h, rfl⟩)) (fun h ↦ Or.inr ⟨⟨x, hxc⟩, h, rfl⟩)
    · exact Or.inl (Or.inl hxc)
  · rcases hv.1 with ⟨⟨v', hv'⟩, hvB, rfl⟩
    have hu_supp : u ∈ c.supp := (ConnectedComponent.mem_supp_iff c u).mpr
      ((ConnectedComponent.eq.mpr hadj.reachable).trans
        ((ConnectedComponent.mem_supp_iff c v').mp hv'))
    rcases hu.1 with hu_c | ⟨⟨u', hu'⟩, huA, rfl⟩; · exact (hu_c hu_supp).elim
    exact hsep.2 ⟨huA, fun h ↦ hu.2 ⟨⟨u', hu'⟩, h, rfl⟩⟩
      ⟨hvB, fun h ↦ hv.2 (Or.inr ⟨⟨v', hv'⟩, h, rfl⟩)⟩ hadj

private def liftCompTangle {V : Type*} (G : SimpleGraph V) (c : G.ConnectedComponent)
    (m : ℕ) (𝒯c : Set (Set c.supp × Set c.supp)) : Set (Set V × Set V) :=
  {p | G.IsSeparation p.1 p.2 ∧ (p.1 ∩ p.2).encard < m ∧
    (Subtype.val ⁻¹' p.1, Subtype.val ⁻¹' p.2) ∈ 𝒯c}

private lemma isTangle_liftCompTangle {V : Type*} {G : SimpleGraph V}
    (c : G.ConnectedComponent) {m : ℕ} {𝒯c : Set (Set c.supp × Set c.supp)}
    (hTc : (G.induce c.supp).IsTangle m 𝒯c) : G.IsTangle m (liftCompTangle G c m 𝒯c) := by
  refine ⟨fun _ hp ↦ ⟨hp.1, hp.2.1⟩, fun A B hsep hord ↦ ?_, ?_⟩
  · rcases hTc.2.1 _ _ (isSeparation_preimage_comp hsep)
      ((encard_preimage_inter_le c.supp A B).trans_lt hord) with h | h
    exacts [Or.inl ⟨hsep, hord, h⟩, Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], h⟩]
  · rintro p₁ hp₁ p₂ hp₂ p₃ hp₃ ⟨huniv, hadj⟩
    refine hTc.2.2 _ hp₁.2.2 _ hp₂.2.2 _ hp₃.2.2 ⟨?_, fun ⟨_, _⟩ ⟨_, _⟩ huv ↦ hadj huv⟩
    ext ⟨x, _⟩; simpa using (huniv.symm ▸ Set.mem_univ x : x ∈ p₁.1 ∪ p₂.1 ∪ p₃.1)

private lemma liftCompSep_mem {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {m : ℕ} {𝒯c : Set (Set c.supp × Set c.supp)} (hTc : (G.induce c.supp).IsTangle m 𝒯c)
    {A B : Set c.supp} (hAB : (A, B) ∈ 𝒯c) :
    (c.suppᶜ ∪ Subtype.val '' A, Subtype.val '' B) ∈ liftCompTangle G c m 𝒯c ∧
    (Subtype.val '' A, c.suppᶜ ∪ Subtype.val '' B) ∈ liftCompTangle G c m 𝒯c := by
  obtain ⟨hsep, hord⟩ := hTc.1 (A, B) hAB
  refine ⟨⟨isSeparation_comp_union hsep, ?_, by simpa using hAB⟩,
    ⟨(isSeparation_comp_union hsep.symm).symm, ?_, by simpa using hAB⟩⟩
  · rwa [inter_comp_union_eq, Subtype.val_injective.encard_image]
  · rwa [Set.inter_comm, inter_comp_union_eq, Subtype.val_injective.encard_image, Set.inter_comm]

private def projCompTangle {V : Type*} {G : SimpleGraph V} (c : G.ConnectedComponent)
    (m : ℕ) (𝒯 : Set (Set V × Set V)) : Set (Set c.supp × Set c.supp) :=
  {q | (G.induce c.supp).IsSeparation q.1 q.2 ∧ (q.1 ∩ q.2).encard < m ∧
    (c.suppᶜ ∪ Subtype.val '' q.1, Subtype.val '' q.2) ∈ 𝒯}

private lemma isTangle_projCompTangle {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {m : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle m 𝒯) (hc : (c.suppᶜ, c.supp) ∈ 𝒯) :
    (G.induce c.supp).IsTangle m (projCompTangle c m 𝒯) := by
  refine ⟨fun _ hq ↦ ⟨hq.1, hq.2.1⟩, fun A B hsep hord ↦ ?_, ?_⟩
  · have hord' : ((c.suppᶜ ∪ Subtype.val '' A) ∩ Subtype.val '' B).encard < (m : ℕ∞) := by
      rw [inter_comp_union_eq, Subtype.val_injective.encard_image]; exact hord
    rcases hT.2.1 _ _ (isSeparation_comp_union hsep) hord' with h | h
    · exact Or.inl ⟨hsep, hord, h⟩
    · refine Or.inr ⟨hsep.symm, by rwa [Set.inter_comm], ?_⟩
      have hsup : sepSup (Subtype.val '' B, c.suppᶜ ∪ Subtype.val '' A) (c.suppᶜ, c.supp) =
          (c.suppᶜ ∪ Subtype.val '' B, Subtype.val '' A) := by
        ext x <;> simp [sepSup_fst, sepSup_snd] <;> tauto
      rw [← hsup]; refine hT.sepSup_mem h hc ?_
      rw [hsup, inter_comp_union_eq, Subtype.val_injective.encard_image, Set.inter_comm]; exact hord
  · rintro q₁ hq₁ q₂ hq₂ q₃ hq₃ ⟨huniv, hadj⟩
    refine hT.2.2 _ hq₁.2.2 _ hq₂.2.2 _ hq₃.2.2 ⟨?_, fun u v huv ↦ ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_image, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_univ, iff_true]
      by_cases hxc : x ∈ c.supp
      · rcases (huniv.symm ▸ Set.mem_univ (⟨x, hxc⟩ : c.supp) :
            (⟨x, hxc⟩ : c.supp) ∈ q₁.1 ∪ q₂.1 ∪ q₃.1) with (h | h) | h
        exacts [Or.inl (Or.inl (Or.inr ⟨hxc, h⟩)), Or.inl (Or.inr (Or.inr ⟨hxc, h⟩)),
          Or.inr (Or.inr ⟨hxc, h⟩)]
      · exact Or.inl (Or.inl (Or.inl hxc))
    · by_cases huc : u ∈ c.supp
      · have hvc : v ∈ c.supp := (ConnectedComponent.mem_supp_iff c v).mpr
          ((ConnectedComponent.eq.mpr huv.symm.reachable).trans
            ((ConnectedComponent.mem_supp_iff c u).mp huc))
        rcases hadj (u := ⟨u, huc⟩) (v := ⟨v, hvc⟩) huv with h | h | h
        exacts [Or.inl ⟨Or.inr ⟨⟨u, huc⟩, h.1, rfl⟩, Or.inr ⟨⟨v, hvc⟩, h.2, rfl⟩⟩,
          Or.inr (Or.inl ⟨Or.inr ⟨⟨u, huc⟩, h.1, rfl⟩, Or.inr ⟨⟨v, hvc⟩, h.2, rfl⟩⟩),
          Or.inr (Or.inr ⟨Or.inr ⟨⟨u, huc⟩, h.1, rfl⟩, Or.inr ⟨⟨v, hvc⟩, h.2, rfl⟩⟩)]
      · have hvc : v ∉ c.supp := fun hvc ↦ huc ((ConnectedComponent.mem_supp_iff c u).mpr
          ((ConnectedComponent.eq.mpr huv.reachable).trans
            ((ConnectedComponent.mem_supp_iff c v).mp hvc)))
        exact Or.inl ⟨Or.inl huc, Or.inl hvc⟩

private lemma preimage_mem_projCompTangle {V : Type*} {G : SimpleGraph V}
    {c : G.ConnectedComponent} {m : ℕ} {𝒯 : Set (Set V × Set V)}
    (hT : G.IsTangle m 𝒯) (hc : (c.suppᶜ, c.supp) ∈ 𝒯) {A B : Set V} (hAB : (A, B) ∈ 𝒯) :
    ((Subtype.val : c.supp → V) ⁻¹' A, (Subtype.val : c.supp → V) ⁻¹' B) ∈
      projCompTangle c m 𝒯 := by
  obtain ⟨hsep, hord⟩ := hT.1 (A, B) hAB
  refine ⟨isSeparation_preimage_comp hsep, (encard_preimage_inter_le c.supp A B).trans_lt hord, ?_⟩
  have hsup : sepSup (A, B) (c.suppᶜ, c.supp) =
      (c.suppᶜ ∪ Subtype.val '' ((Subtype.val : c.supp → V) ⁻¹' A),
        Subtype.val '' ((Subtype.val : c.supp → V) ⁻¹' B)) := by
    ext x <;> simp [sepSup_fst, sepSup_snd] <;> tauto
  rw [← hsup]; refine hT.sepSup_mem hAB hc (lt_of_le_of_lt (Set.encard_le_encard ?_) hord)
  rw [hsup]; rintro x ⟨hx1 | ⟨⟨a, _⟩, haA, rfl⟩, ⟨⟨b, hb⟩, hbB, rfl⟩⟩
  exacts [(hx1 hb).elim, ⟨haA, hbB⟩]

private lemma projCompSep_mem {V : Type*} {G : SimpleGraph V} {c : G.ConnectedComponent}
    {m : ℕ} {𝒯 : Set (Set V × Set V)} (hT : G.IsTangle m 𝒯) {A B : Set c.supp}
    (hAB : (A, B) ∈ projCompTangle c m 𝒯) :
    (c.suppᶜ ∪ Subtype.val '' A, Subtype.val '' B) ∈ 𝒯 ∧
    (Subtype.val '' A, c.suppᶜ ∪ Subtype.val '' B) ∈ 𝒯 :=
  ⟨hAB.2.2, hT.mem_of_sepLe hAB.2.2 (isSeparation_comp_union hAB.1.symm).symm
    (by rw [Set.inter_comm, inter_comp_union_eq, Subtype.val_injective.encard_image, Set.inter_comm]
        exact hAB.2.1) ⟨Set.subset_union_right, Set.subset_union_right⟩⟩

private lemma distinguishesTangles_comp {V : Type*} {c_supp : Set V}
    {𝒯c₁ 𝒯c₂ : Set (Set c_supp × Set c_supp)} {𝒯₁ 𝒯₂ : Set (Set V × Set V)}
    (h1 : ∀ {A B}, (A, B) ∈ 𝒯c₁ →
      (c_suppᶜ ∪ Subtype.val '' A, Subtype.val '' B) ∈ 𝒯₁ ∧
      (Subtype.val '' A, c_suppᶜ ∪ Subtype.val '' B) ∈ 𝒯₁)
    (h2 : ∀ {A B}, (A, B) ∈ 𝒯c₂ →
      (c_suppᶜ ∪ Subtype.val '' A, Subtype.val '' B) ∈ 𝒯₂ ∧
      (Subtype.val '' A, c_suppᶜ ∪ Subtype.val '' B) ∈ 𝒯₂)
    {s₀ : Set c_supp × Set c_supp} {P : Prop} {s : Set V × Set V}
    (hP : (P → s = (c_suppᶜ ∪ Subtype.val '' s₀.1, Subtype.val '' s₀.2)) ∧
      (¬ P → s = (Subtype.val '' s₀.1, c_suppᶜ ∪ Subtype.val '' s₀.2)))
    (hdist : DistinguishesTangles s₀.1 s₀.2 𝒯c₁ 𝒯c₂) :
    DistinguishesTangles s.1 s.2 𝒯₁ 𝒯₂ := by
  by_cases hp : P
  · rw [hP.1 hp]; exact hdist.elim (fun h ↦ Or.inl ⟨(h1 h.1).1, (h2 h.2).2⟩)
      fun h ↦ Or.inr ⟨(h1 h.1).2, (h2 h.2).1⟩
  · rw [hP.2 hp]; exact hdist.elim (fun h ↦ Or.inl ⟨(h1 h.1).2, (h2 h.2).1⟩)
      fun h ↦ Or.inr ⟨(h1 h.1).1, (h2 h.2).2⟩

/-- Every finite simple graph `G` and tangle order `k : ℕ` admits a finite tree decomposition
`(T, X)` of adhesion at most `k - 1` (for `1 ≤ k`) that efficiently distinguishes all `m`-tangles
for `m ≤ k` and is nice for order `k`. -/
theorem exists_treeOfTangles_finite {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ) :
    ∃ (I : Type u) (_ : Finite I) (T : SimpleGraph I) (X : I → Set V),
      G.IsTreeDecomposition T X ∧
        (1 ≤ k → HasAdhesionLe T X (k - 1)) ∧
        (∀ m ≤ k, G.EfficientlyDistinguishesTangles T X m) ∧
        G.IsNiceForOrder T X k := by
  by_cases htriv : k = 0 ∨ IsEmpty V
  · have hcan := isCanonicalTreeOfTangles_trivial_of_subsingleton (V := V) (G := G) (k := k)
      fun m hm 𝒯₁ _ hT₁ hT₂ ↦ htriv.elim
        (fun hk0 ↦ eq_of_isTangle_zero (Nat.le_zero.mp (hk0 ▸ hm) ▸ hT₁)
          (Nat.le_zero.mp (hk0 ▸ hm) ▸ hT₂))
        fun _ ↦ (Nat.eq_zero_or_pos m).elim (fun h0 ↦ eq_of_isTangle_zero (h0 ▸ hT₁) (h0 ▸ hT₂))
          fun hpos ↦ (not_isTangle_of_natCard_lt (by simpa using hpos) 𝒯₁ hT₁).elim
    exact ⟨ULift.{u} (Fin 1), inferInstance, ⊥, fun _ ↦ Set.univ, hcan.1.1,
      fun h ↦ hcan.hasAdhesionLe h, hcan.2.2.2.1, hcan.2.2.2.2⟩
  push Not at htriv; obtain ⟨hk0, hNE⟩ := htriv
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  by_cases hconn : G.Connected
  · obtain ⟨I, hIfin, T, X, hTD, hcan⟩ := exists_isCanonicalTreeOfTangles_finite G hconn k
    exact ⟨I, hIfin, T, X, hTD, fun h ↦ hcan.hasAdhesionLe h, hcan.2.2.2.1, hcan.2.2.2.2⟩
  classical
  have hcomp (c : G.ConnectedComponent) : ∃ (Ic : Type u) (_ : Finite Ic) (Tc : SimpleGraph Ic)
      (Xc : Ic → Set c.supp), (G.induce c.supp).IsTreeDecomposition Tc Xc ∧
      (G.induce c.supp).IsCanonicalTreeOfTangles Tc Xc k :=
    exists_isCanonicalTreeOfTangles_finite (G.induce c.supp) (c.maximal_connected_induce_supp).1 k
  choose Ic hIc_fin Tc Xc hTDc hcanc using hcomp
  choose rc _ using fun c : G.ConnectedComponent ↦
    (hTDc c).exists_mem_of_vertex ⟨c.nonempty_supp.choose, c.nonempty_supp.choose_spec⟩
  let I : Type u := Unit ⊕ Σ c : G.ConnectedComponent, Ic c
  let T : SimpleGraph I := glueCompTree Ic Tc rc
  let X : I → Set V := Sum.elim (fun _ ↦ (∅ : Set V)) (fun p ↦ Subtype.val '' Xc p.1 p.2)
  have hT_tree : T.IsTree := glueCompTree_isTree (fun c ↦ (hTDc c).isTree) rc
  have hIfin : Finite I := have := hIc_fin; inferInstance
  have hv_supp (v : V) : v ∈ (G.connectedComponentMk v).supp :=
    (ConnectedComponent.mem_supp_iff _ v).mpr rfl
  have hTD : G.IsTreeDecomposition T X := by
    refine ⟨hT_tree, Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩, fun u v huv ↦ ?_, fun v ↦ ?_⟩
    · obtain ⟨t, ht⟩ := (hTDc _).exists_mem_of_vertex ⟨v, hv_supp v⟩
      exact Set.mem_iUnion.mpr ⟨.inr ⟨G.connectedComponentMk v, t⟩, ⟨_, ht, rfl⟩⟩
    · let c := G.connectedComponentMk u
      obtain ⟨t, hut, hvt⟩ := (hTDc c).exists_bag_of_adj (u := ⟨u, hv_supp u⟩)
        (v := ⟨v, (ConnectedComponent.mem_supp_iff c v).mpr
          (ConnectedComponent.eq.mpr huv.symm.reachable)⟩) huv
      exact ⟨.inr ⟨c, t⟩, ⟨_, hut, rfl⟩, ⟨_, hvt, rfl⟩⟩
    · intro ⟨x, hx⟩ ⟨y, hy⟩; let c := G.connectedComponentMk v
      have hmem_X {z : I} (hz : v ∈ X z) : ∃ t, z = .inr ⟨c, t⟩ ∧ ⟨v, hv_supp v⟩ ∈ Xc c t := by
        rcases z with _ | ⟨c', t⟩; · exact hz.elim
        rcases hz with ⟨⟨v', hv'⟩, hvX, heq⟩
        have hc' : c' = c := ((ConnectedComponent.mem_supp_iff c' v').mp hv').symm.trans
          (congrArg G.connectedComponentMk heq)
        subst hc'; exact ⟨t, rfl, (show (⟨v, hv_supp v⟩ : c.supp) = ⟨v', hv'⟩ from
          Subtype.ext heq.symm) ▸ hvX⟩
      obtain ⟨t, rfl, ht⟩ := hmem_X hx; obtain ⟨t', rfl, ht'⟩ := hmem_X hy
      obtain ⟨p⟩ := ((hTDc c).preconnected_fiber ⟨v, hv_supp v⟩) ⟨t, ht⟩ ⟨t', ht'⟩
      exact ⟨p.map (⟨fun s ↦ ⟨Sum.inr ⟨c, s.val⟩, ⟨_, s.property, rfl⟩⟩, fun h ↦ ⟨rfl, h⟩⟩ :
        (Tc c).induce {t | ⟨v, hv_supp v⟩ ∈ Xc c t} →g T.induce {t | v ∈ X t})⟩
  have hex_other (c : G.ConnectedComponent) {v : V} (hvc : v ∉ c.supp) :
      ∃ d t, d ≠ c ∧ v ∈ Subtype.val '' Xc d t :=
    let d := G.connectedComponentMk v; let ⟨t, ht⟩ := (hTDc d).exists_mem_of_vertex ⟨v, hv_supp v⟩
    ⟨d, t, fun h ↦ hvc ((ConnectedComponent.mem_supp_iff c v).mpr h), _, ht, rfl⟩
  have hbridge_sep (c : G.ConnectedComponent) :
      edgeSep T X (.inl ()) (.inr ⟨c, rc c⟩) = (c.suppᶜ, c.supp) := by
    have hR := glueCompTree_treeSide_bridge (fun d ↦ (hTDc d).isTree) rc c
    have hR' (y : I) : y ∈ treeSide T (.inr ⟨c, rc c⟩) (.inl ()) ↔ ∃ t, y = .inr ⟨c, t⟩ := by
      change y ∈ (glueCompTree Ic Tc rc).treeSide _ _ ↔ y ∈ {x | ∃ t, x = .inr ⟨c, t⟩}; rw [hR]
    have hL (x : I) : x ∈ treeSide T (.inl ()) (.inr ⟨c, rc c⟩) ↔ ¬ ∃ t, x = .inr ⟨c, t⟩ :=
      ⟨fun hx ht ↦ Set.disjoint_left.mp (hT_tree.disjoint_treeSide (glueCompTree_adj_inl c))
        hx ((hR' x).mpr ht), fun hxR ↦ ((Set.ext_iff.mp (hT_tree.treeSide_union_eq_univ
        (glueCompTree_adj_inl c)) x).mpr trivial).resolve_right fun h ↦ hxR ((hR' x).mp h)⟩
    refine Prod.ext (Set.ext fun v ↦ ?_) (Set.ext fun v ↦ ?_)
    · rw [edgeSep_fst, Set.mem_iUnion₂]; refine ⟨fun ⟨x, hx, hvx⟩ hvc ↦ ?_, fun hvc ↦ ?_⟩
      · rcases x with _ | ⟨d, t⟩; · exact hvx.elim
        rcases hvx with ⟨⟨v', hv'⟩, _, rfl⟩
        obtain rfl : d = c := ((ConnectedComponent.mem_supp_iff d v').mp hv').symm.trans
          ((ConnectedComponent.mem_supp_iff c v').mp hvc)
        exact (hL _).mp hx ⟨t, rfl⟩
      · obtain ⟨d, t, hdc, hvt⟩ := hex_other c hvc
        exact ⟨.inr ⟨d, t⟩, (hL _).mpr fun ⟨_, hs⟩ ↦ hdc (congrArg Sigma.fst (Sum.inr.inj hs)), hvt⟩
    · rw [edgeSep_snd, hR, Set.mem_iUnion₂]
      refine ⟨fun ⟨_, ⟨_, rfl⟩, ⟨⟨_, hv'⟩, _, rfl⟩⟩ ↦ hv', fun hvc ↦ ?_⟩
      obtain ⟨t, ht⟩ := (hTDc c).exists_mem_of_vertex ⟨v, hvc⟩
      exact ⟨.inr ⟨c, t⟩, ⟨t, rfl⟩, ⟨⟨v, hvc⟩, ht, rfl⟩⟩
  have hinter_sep (c : G.ConnectedComponent) {a b : Ic c} (hab : (Tc c).Adj a b) :
      (rc c ∈ treeSide (Tc c) a b → edgeSep T X (.inr ⟨c, a⟩) (.inr ⟨c, b⟩) =
        (c.suppᶜ ∪ Subtype.val '' (edgeSep (Tc c) (Xc c) a b).1,
          Subtype.val '' (edgeSep (Tc c) (Xc c) a b).2)) ∧
      (rc c ∉ treeSide (Tc c) a b → edgeSep T X (.inr ⟨c, a⟩) (.inr ⟨c, b⟩) =
        (Subtype.val '' (edgeSep (Tc c) (Xc c) a b).1,
          c.suppᶜ ∪ Subtype.val '' (edgeSep (Tc c) (Xc c) a b).2)) := by
    have hone {a b : Ic c} (hab : (Tc c).Adj a b) :
        (edgeSep T X (.inr ⟨c, a⟩) (.inr ⟨c, b⟩)).1 =
          (if rc c ∈ treeSide (Tc c) a b then c.suppᶜ else ∅) ∪
            Subtype.val '' (edgeSep (Tc c) (Xc c) a b).1 := by
      rw [edgeSep_fst, glueCompTree_treeSide_internal (fun d ↦ (hTDc d).isTree) rc c hab]
      ext v; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image,
        Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨x, ⟨t, rfl, ht⟩ | ⟨hrc, hnot⟩, hvx⟩
        · rcases hvx with ⟨⟨v', hv'⟩, hvX, rfl⟩
          exact Or.inr ⟨hv', Set.mem_iUnion₂.mpr ⟨t, ht, hvX⟩⟩
        · rcases x with _ | ⟨d, t⟩; · exact hvx.elim
          rcases hvx with ⟨⟨v', hv'⟩, _, rfl⟩
          refine Or.inl ?_; rw [ite_eq_left_iff.mpr fun h ↦ (h hrc).elim]; intro hvc
          have hdc : d = c := ((ConnectedComponent.mem_supp_iff d v').mp hv').symm.trans
            ((ConnectedComponent.mem_supp_iff c v').mp hvc)
          subst hdc; exact hnot t rfl
      · rintro (hv | ⟨hvc, hv1⟩)
        · split_ifs at hv with hrc
          · obtain ⟨d, t, hdc, hvt⟩ := hex_other c hv
            exact ⟨.inr ⟨d, t⟩,
              Or.inr ⟨hrc, fun _ h ↦ hdc (congrArg Sigma.fst (Sum.inr.inj h))⟩, hvt⟩
          · exact hv.elim
        · obtain ⟨t, ht, hvX⟩ := Set.mem_iUnion₂.mp hv1
          exact ⟨.inr ⟨c, t⟩, Or.inl ⟨t, rfl, ht⟩, ⟨⟨v, hvc⟩, hvX, rfl⟩⟩
    have hnot_iff : rc c ∈ treeSide (Tc c) b a ↔ rc c ∉ treeSide (Tc c) a b :=
      ⟨fun hba haa ↦ Set.disjoint_left.mp ((hTDc c).isTree.disjoint_treeSide hab) haa hba,
        fun haa ↦ ((Set.ext_iff.mp ((hTDc c).isTree.treeSide_union_eq_univ hab) (rc c)).mpr
          trivial).resolve_left haa⟩
    have h1 := hone hab; have h2' := hone hab.symm
    have h2 : (edgeSep T X (.inr ⟨c, a⟩) (.inr ⟨c, b⟩)).2 =
        (edgeSep T X (.inr ⟨c, b⟩) (.inr ⟨c, a⟩)).1 :=
      (congrArg Prod.fst (edgeSep_swap _ _ _ _)).symm
    rw [hnot_iff] at h2'
    rw [show (edgeSep (Tc c) (Xc c) a b).2 = (edgeSep (Tc c) (Xc c) b a).1 from
      (congrArg Prod.fst (edgeSep_swap _ _ _ _)).symm]
    by_cases hrc : rc c ∈ treeSide (Tc c) a b
    · split_ifs at h1 h2'
      rw [Set.empty_union] at h2'
      exact ⟨fun _ ↦ Prod.ext h1 (h2.trans h2'), fun h ↦ (h hrc).elim⟩
    · split_ifs at h1 h2'
      rw [Set.empty_union] at h1
      exact ⟨fun h ↦ (hrc h).elim, fun _ ↦ Prod.ext h1 (h2.trans h2')⟩
  have hnice : G.IsNiceForOrder T X k := by
    intro x y hxy
    have hbridge_nice (c : G.ConnectedComponent) : ∃ m 𝒯₁ 𝒯₂, m ≤ k ∧ G.IsTangle m 𝒯₁ ∧
        G.IsTangle m 𝒯₂ ∧
        DistinguishesTangles (c.suppᶜ, c.supp).1 (c.suppᶜ, c.supp).2 𝒯₁ 𝒯₂ := by
      obtain ⟨v₁, hv₁⟩ := c.nonempty_supp
      have hnp : ¬ G.Preconnected := by
        rw [SimpleGraph.connected_iff, not_and_or] at hconn
        exact hconn.resolve_right (not_not.mpr hNE)
      obtain ⟨u, v, huv⟩ := by simpa [SimpleGraph.Preconnected] using hnp
      have hnontriv : Nontrivial G.ConnectedComponent := ⟨⟨G.connectedComponentMk u,
        G.connectedComponentMk v, fun h ↦ huv (ConnectedComponent.eq.mp h)⟩⟩
      obtain ⟨c', hc'⟩ := exists_ne c; obtain ⟨v₂, hv₂⟩ := c'.nonempty_supp
      have hv₂_not : v₂ ∉ c.supp := fun h ↦ hc' (((ConnectedComponent.mem_supp_iff c' v₂).mp
        hv₂).symm.trans ((ConnectedComponent.mem_supp_iff c v₂).mp h))
      exact ⟨1, principalTangle G v₁, principalTangle G v₂, hk, isTangle_principalTangle G v₁,
        isTangle_principalTangle G v₂, Or.inl ⟨⟨isSeparation_compSupp G c, by simp, hv₁⟩,
          ⟨(isSeparation_compSupp G c).symm, by simp, hv₂_not⟩⟩⟩
    rcases x with _ | ⟨c, a⟩ <;> rcases y with _ | ⟨d, b⟩
    · exact hxy.elim
    · obtain rfl : b = rc d := hxy; rw [hbridge_sep d]; exact hbridge_nice d
    · obtain rfl : a = rc c := hxy
      obtain ⟨m, 𝒯₁, 𝒯₂, hm, hT₁, hT₂, hdist⟩ := hbridge_nice c; rw [edgeSep_swap, hbridge_sep c]
      exact ⟨m, 𝒯₂, 𝒯₁, hm, hT₂, hT₁,
        hdist.elim (fun h ↦ Or.inl ⟨h.2, h.1⟩) fun h ↦ Or.inr ⟨h.2, h.1⟩⟩
    · rcases hxy with ⟨rfl, hab⟩
      obtain ⟨m, 𝒯₁, 𝒯₂, hm, hT₁, hT₂, hdist⟩ := (hcanc c).2.2.2.2 hab
      exact ⟨m, liftCompTangle G c m 𝒯₁, liftCompTangle G c m 𝒯₂, hm,
        isTangle_liftCompTangle c hT₁, isTangle_liftCompTangle c hT₂,
        distinguishesTangles_comp (fun h ↦ liftCompSep_mem hT₁ h)
          (fun h ↦ liftCompSep_mem hT₂ h) (hinter_sep c hab) hdist⟩
  have heff : ∀ m ≤ k, G.EfficientlyDistinguishesTangles T X m := fun m hm 𝒯₁ 𝒯₂ hT₁ hT₂ hne ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm1; · exact (hne (eq_of_isTangle_zero hT₁ hT₂)).elim
    obtain ⟨c₁, hc₁, _⟩ := existsUnique_comp_of_isTangle hm1 hT₁
    obtain ⟨c₂, hc₂, hunique₂⟩ := existsUnique_comp_of_isTangle hm1 hT₂
    by_cases hceq : c₁ = c₂
    · subst hceq
      let q₁ := projCompTangle c₁ m 𝒯₁; let q₂ := projCompTangle c₁ m 𝒯₂
      have hq₁ := isTangle_projCompTangle hT₁ hc₁; have hq₂ := isTangle_projCompTangle hT₂ hc₂
      have hqne : q₁ ≠ q₂ := fun heq ↦ by
        have hstep {𝒯a 𝒯b : Set (Set V × Set V)} (hTa : G.IsTangle m 𝒯a) (hTb : G.IsTangle m 𝒯b)
            (hca : (c₁.suppᶜ, c₁.supp) ∈ 𝒯a) (hcb : (c₁.suppᶜ, c₁.supp) ∈ 𝒯b)
            (heq' : projCompTangle c₁ m 𝒯a = projCompTangle c₁ m 𝒯b)
            (p : Set V × Set V) (hAB : p ∈ 𝒯a) : p ∈ 𝒯b := by_contra fun hnot ↦
          have hBA := (hTb.2.1 p.1 p.2 (hTa.1 _ hAB).1 (hTa.1 _ hAB).2).resolve_left hnot
          hTb.not_swap_mem ((projCompSep_mem hTb
            (heq' ▸ preimage_mem_projCompTangle hTa hca hAB)).1)
            ((projCompSep_mem hTb (preimage_mem_projCompTangle hTb hcb hBA)).2)
        exact hne (Set.Subset.antisymm (hstep hT₁ hT₂ hc₁ hc₂ heq) (hstep hT₂ hT₁ hc₂ hc₁ heq.symm))
      obtain ⟨a, b, hab, hdist, hmin⟩ := (hcanc c₁).2.2.2.1 m hm hq₁ hq₂ hqne
      refine ⟨.inr ⟨c₁, a⟩, .inr ⟨c₁, b⟩, glueCompTree_adj_inr_iff.mpr hab,
        distinguishesTangles_comp (projCompSep_mem hT₁) (projCompSep_mem hT₂)
          (hinter_sep c₁ hab) hdist, fun A' B' hsep' hdist' ↦ ?_⟩
      have hmin_q := hmin (isSeparation_preimage_comp hsep') (hdist'.elim
        (fun h ↦ Or.inl ⟨preimage_mem_projCompTangle hT₁ hc₁ h.1,
          preimage_mem_projCompTangle hT₂ hc₂ h.2⟩)
        fun h ↦ Or.inr ⟨preimage_mem_projCompTangle hT₁ hc₁ h.1,
          preimage_mem_projCompTangle hT₂ hc₂ h.2⟩)
      have hinter_eq :
          ((edgeSep T X (.inr ⟨c₁, a⟩) (.inr ⟨c₁, b⟩)).1 ∩
            (edgeSep T X (.inr ⟨c₁, a⟩) (.inr ⟨c₁, b⟩)).2).encard =
          ((edgeSep (Tc c₁) (Xc c₁) a b).1 ∩ (edgeSep (Tc c₁) (Xc c₁) a b).2).encard := by
        by_cases hrc : rc c₁ ∈ treeSide (Tc c₁) a b
        · rw [(hinter_sep c₁ hab).1 hrc, inter_comp_union_eq, Subtype.val_injective.encard_image]
        · rw [(hinter_sep c₁ hab).2 hrc, Set.inter_comm, inter_comp_union_eq,
            Subtype.val_injective.encard_image, Set.inter_comm]
      rw [hinter_eq]; exact hmin_q.trans (encard_preimage_inter_le c₁.supp A' B')
    · refine ⟨.inl (), .inr ⟨c₁, rc c₁⟩, glueCompTree_adj_inl c₁, ?_, fun _ _ _ _ ↦ ?_⟩
      · rw [hbridge_sep c₁]; exact Or.inl ⟨hc₁, (hT₂.2.1 _ _ (isSeparation_compSupp G c₁)
          (by simpa using (by exact_mod_cast hm1 : (0 : ℕ∞) < m))).resolve_left
          fun h ↦ hceq (hunique₂ c₁ h)⟩
      · rw [hbridge_sep c₁, Set.compl_inter_self, Set.encard_empty]; exact bot_le
  exact ⟨I, hIfin, T, X, hTD, fun h ↦ hnice.hasAdhesionLe hTD h, heff, hnice⟩

end TangleDualityAndTreeOfTangles

/-! ### Section 3: Planar Grid-Minor Treewidth Characterization -/

section PlanarExcludedGrid

universe u v

/-- **Sharpness witness (standard Lean axioms)**: for any non-planar graph `H` and any `w : ℕ`,
there exists a finite simple graph `G` excluding `H` as a minor with `w < G.treewidth`. -/
theorem not_exists_treewidth_bound_of_nonplanar {W : Type v} {H : SimpleGraph W}
    (hH : ¬ H.IsWagnerPlanar) (w : ℕ) :
    ∃ (V : Type u) (_ : Finite V) (G : SimpleGraph V), ¬ IsMinor H G ∧ w < G.treewidth := by
  let G : SimpleGraph (ULift.{u} (Fin (w + 2) × Fin (w + 2))) :=
    (Combinatorics.Grid.rectGridGraph (w + 2) (w + 2)).comap Equiv.ulift
  let iso : G ≃g Combinatorics.Grid.rectGridGraph (w + 2) (w + 2) := Iso.comap Equiv.ulift _
  refine ⟨_, inferInstance, G, fun hm ↦ hH ((isWagnerPlanar_rectGridGraph (w + 2)
    (w + 2)).of_isMinor (iso.isMinor_congr_right.mp hm)), ?_⟩
  rw [iso.treewidth_eq]; exact lt_treewidth_rectGridGraph_add_two w

/-- **Robertson–Seymour Planar Excluded-Grid Theorem (Treewidth Dichotomy)**: a finite simple graph
`H` has the property that excluding `H` as a minor forces a uniform finite treewidth bound iff `H`
is Wagner-planar. -/
@[megatheorem_corollary]
theorem exists_treewidth_bound_iff_isWagnerPlanar {W : Type v} [Finite W]
    (H : SimpleGraph W) :
    (∃ w : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
      ¬ IsMinor H G → G.treewidth ≤ w) ↔ H.IsWagnerPlanar := by
  refine ⟨fun ⟨w, hw⟩ ↦ by_contra fun hnp ↦ ?_, fun hW ↦ ?_⟩
  · obtain ⟨_, _, G, hnot, hlt⟩ := not_exists_treewidth_bound_of_nonplanar.{u} hnp w
    exact (lt_of_le_of_lt (hw hnot) hlt).false
  · obtain ⟨R, hR⟩ :=
      ((isTopologicallyPlanar_iff_isWagnerPlanar H).mpr hW).exists_isMinor_rectGridGraph
    exact exists_treewidth_bound_of_not_isMinor_of_isMinor_rectGridGraph.{u} hR

end PlanarExcludedGrid

/-! ### Section 4: Forbidden-Minor Finiteness Corollaries & Sharpness -/

section RobertsonSeymourCorollaries

universe u

/-- Finiteness and membership equivalence for `SimpleGraph.minorObstructionSet P`. -/
theorem minorObstructionSet_finite_and_mem_iff (P : ∀ {X : Type u}, SimpleGraph X → Prop)
    (hP : IsMinorClosedPred P) :
    (minorObstructionSet P).Finite ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
        P G ↔ ∀ F ∈ minorObstructionSet P, ¬ IsMinor F.2 G :=
  ⟨PaperLib.SimpleGraph.finite_minorObstructionSet P hP,
    fun {_} _ {_} ↦ mem_iff_forall_minorObstructionSet_not_isMinor hP⟩

/-- Every minor-closed class `ℱ` of finite simple graphs is characterized by finitely many forbidden
minors. -/
theorem IsMinorClosed.exists_finite_obstructions {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))}
    (hℱ : IsMinorClosed ℱ) :
    ∃ F : Set (Σ n : ℕ, SimpleGraph (Fin n)), F.Finite ∧
      ∀ G : Σ n : ℕ, SimpleGraph (Fin n), G ∈ ℱ ↔ ∀ H ∈ F, ¬ IsMinor H.2 G.2 := by
  let P : ∀ {X : Type}, SimpleGraph X → Prop := fun {_} G ↦ ∃ F ∈ ℱ, Nonempty (G ≃g F.2)
  have hP : IsMinorClosedPred P := fun Y _ _ _ H _ ⟨F, hF, ⟨e⟩⟩ hHG ↦
    let H' : Σ n : ℕ, SimpleGraph (Fin n) := ⟨Nat.card Y, H.comap (Finite.equivFin Y).symm⟩
    have eH := Iso.comap (Finite.equivFin Y).symm H
    ⟨H', hℱ hF ((eH.isMinor_congr_left.mpr hHG).trans e.toCopy.isMinor), ⟨eH.symm⟩⟩
  obtain ⟨hfin, hmem⟩ := minorObstructionSet_finite_and_mem_iff P hP
  refine ⟨minorObstructionSet P, hfin, fun G ↦ ?_⟩
  rw [← hmem]; exact ⟨fun hG ↦ ⟨G, hG, ⟨Iso.refl⟩⟩, fun ⟨F, hF, ⟨e⟩⟩ ↦ hℱ hF e.toCopy.isMinor⟩

/-- Every minor-closed predicate admits a `Finset` of forbidden minors characterizing
membership. -/
theorem exists_finset_forbidden_minors_of_minorClosed_pred
    (P : ∀ {X : Type u}, SimpleGraph X → Prop) (hP : IsMinorClosedPred P) :
    ∃ S : Finset (Σ n : ℕ, SimpleGraph (Fin n)),
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V}, P G ↔ ∀ F ∈ S, ¬ IsMinor F.2 G := by
  obtain ⟨S, -, -, h⟩ := PaperLib.SimpleGraph.exists_finset_minimal_forbidden_minors hP
  exact ⟨S, fun {_} _ {G} ↦ h G⟩

/-- Unmarked sharpness witness (standard Lean axioms): `K₄` has tangle number `3` and admits no
`4`-tangle. -/
theorem exists_nontrivial_tangle_and_not :
    tangleNumber (completeGraph (Fin 4)) = 3 ∧ ¬ ∃ 𝒯, (completeGraph (Fin 4)).IsTangle 4 𝒯 :=
  ⟨tangleNumber_completeGraph_fin 4, fun h ↦ by
    have := le_tangleNumber_iff.mpr h; rw [tangleNumber_completeGraph_fin] at this; omega⟩

/-- Unmarked sharpness witness (standard Lean axioms): the collection of all sets of finite simple
graphs is uncountable, showing countability requires minor-closure. -/
theorem not_countable_all_finGraph_sets :
    ¬ (Set.univ : Set (Set (Σ n : ℕ, SimpleGraph (Fin n)))).Countable := by
  intro hc; have : Countable (Set (Σ n : ℕ, SimpleGraph (Fin n))) := Set.countable_univ_iff.mp hc
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set (Σ n : ℕ, SimpleGraph (Fin n)))
  let target : Set (Σ m : ℕ, SimpleGraph (Fin m)) :=
    (fun m ↦ (⟨m, (⊥ : SimpleGraph (Fin m))⟩ : Σ k : ℕ, SimpleGraph (Fin k))) ''
      {n : ℕ | (⟨n, (⊥ : SimpleGraph (Fin n))⟩ : Σ m : ℕ, SimpleGraph (Fin m)) ∉ f n}
  obtain ⟨n, hn⟩ := hf target
  let x : Σ m : ℕ, SimpleGraph (Fin m) := ⟨n, ⊥⟩
  refine iff_not_self (a := x ∈ target) ⟨fun hmem ↦ ?_, fun hnot ↦ ?_⟩
  · rcases hmem with ⟨m, hm, heq⟩; cases (Sigma.mk.inj heq).1; exact hn ▸ hm
  · exact ⟨n, fun h ↦ hnot (hn ▸ h), rfl⟩

end RobertsonSeymourCorollaries

end PaperLib.SimpleGraph
