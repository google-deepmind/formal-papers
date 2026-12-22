module

public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart

import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# Bipartite Matchings and the Bipartite Cantor–Bernstein Theorem

Foundational theory of matchings, one-sided and two-sided vertex covering, and perfect
matchings in bipartite graphs $G = (S, T, \mathcal{E})$ with distinguished top part $S$ and bottom
part $T$ (`BipartiteGraph S T`), together with functional equivalences via injective/bijective
neighbor selections and the bipartite Cantor–Bernstein theorem carving a perfect matching
$M \subseteq M_1 \cup M_2$ out of a top-covering matching $M_1$ and a bottom-covering matching
$M_2$.

## Main declarations

- `BipartiteGraph.IsMatching`, `BipartiteGraph.CoversSet`, `BipartiteGraph.CoversTop`,
  `BipartiteGraph.CoversBot`, `BipartiteGraph.IsPerfectMatching`: matchings and vertex covering.
- `BipartiteGraph.exists_isMatching_coversTop_univ_iff`,
  `BipartiteGraph.exists_isMatching_coversBot_univ_iff`,
  `BipartiteGraph.exists_isPerfectMatching_iff_exists_bijective`,
  `BipartiteGraph.exists_isPerfectMatching_iff_exists_bijective_bot`,
  `BipartiteGraph.exists_isPerfectMatching_iff_nonempty_equiv`: functional characterizations via
  injective/bijective neighbor selections.
- `BipartiteGraph.exists_isPerfectMatching_of_coversTop_coversBot`,
  `BipartiteGraph.exists_isPerfectMatching_of_covers`,
  `BipartiteGraph.exists_bijective_adj_of_injective`: bipartite Cantor–Bernstein theorem and
  bijective corollary, with infinite shift witness `BipartiteGraph.natShiftBipartiteGraph`.

## References

* J. Pascal Gollin, Attila Joó, *Matching variables to equations in infinite linear equation
  systems*, arXiv:2211.12917 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BipartiteGraph

section Matchings

variable {S T : Type*}

/-- A set of pairs `M : Set (S × T)` is a *matching* in a bipartite graph `G : BipartiteGraph S T`
if `M ⊆ G.edgeSet` and each vertex of `S` and `T` is incident to at most one edge in `M`. -/
def IsMatching (G : BipartiteGraph S T) (M : Set (S × T)) : Prop :=
  M ⊆ G.edgeSet ∧
    (∀ ⦃s : S⦄ ⦃t₁ t₂ : T⦄, (s, t₁) ∈ M → (s, t₂) ∈ M → t₁ = t₂) ∧
    (∀ ⦃s₁ s₂ : S⦄ ⦃t : T⦄, (s₁, t) ∈ M → (s₂, t) ∈ M → s₁ = s₂)

@[grind =] theorem isMatching_def (G : BipartiteGraph S T) (M : Set (S × T)) :
    G.IsMatching M ↔
      M ⊆ G.edgeSet ∧
        (∀ ⦃s : S⦄ ⦃t₁ t₂ : T⦄, (s, t₁) ∈ M → (s, t₂) ∈ M → t₁ = t₂) ∧
        (∀ ⦃s₁ s₂ : S⦄ ⦃t : T⦄, (s₁, t) ∈ M → (s₂, t) ∈ M → s₁ = s₂) := Iff.rfl

/-- Every matching in `G` is a subset of `G.edgeSet`. -/
theorem IsMatching.subset_edgeSet {G : BipartiteGraph S T} {M : Set (S × T)}
    (hM : G.IsMatching M) : M ⊆ G.edgeSet := hM.1

/-- Every edge in a matching of `G` connects adjacent vertices in `G`. -/
theorem IsMatching.adj {G : BipartiteGraph S T} {M : Set (S × T)} (hM : G.IsMatching M)
    {s : S} {t : T} (h : (s, t) ∈ M) : G.Adj s t := (mem_edgeSet_iff G s t).mp (hM.1 h)

/-- Left-uniqueness of mates in a matching: a top vertex `s : S` has at most one mate in `M`. -/
theorem IsMatching.eq_of_left {G : BipartiteGraph S T} {M : Set (S × T)} (hM : G.IsMatching M)
    {s : S} {t₁ t₂ : T} (h₁ : (s, t₁) ∈ M) (h₂ : (s, t₂) ∈ M) : t₁ = t₂ := hM.2.1 h₁ h₂

/-- Right-uniqueness of mates in a matching: a bottom vertex `t : T` has at most one mate in `M`. -/
theorem IsMatching.eq_of_right {G : BipartiteGraph S T} {M : Set (S × T)} (hM : G.IsMatching M)
    {s₁ s₂ : S} {t : T} (h₁ : (s₁, t) ∈ M) (h₂ : (s₂, t) ∈ M) : s₁ = s₂ := hM.2.2 h₁ h₂

/-- The empty edge set is a matching in every bipartite graph. -/
@[simp] theorem isMatching_empty (G : BipartiteGraph S T) : G.IsMatching ∅ :=
  ⟨Set.empty_subset _, fun _ _ _ h ↦ False.elim h, fun _ _ _ h ↦ False.elim h⟩

/-- Any subset of a matching in `G` is a matching in `G`. -/
theorem IsMatching.mono {G : BipartiteGraph S T} {M₁ M₂ : Set (S × T)}
    (hM₂ : G.IsMatching M₂) (hsub : M₁ ⊆ M₂) : G.IsMatching M₁ :=
  ⟨hsub.trans hM₂.1, fun _ _ _ h₁ h₂ ↦ hM₂.eq_of_left (hsub h₁) (hsub h₂),
    fun _ _ _ h₁ h₂ ↦ hM₂.eq_of_right (hsub h₁) (hsub h₂)⟩

private lemma isMatching_range_of_injective {G : BipartiteGraph S T} {φ : S → T}
    (hinj : Function.Injective φ) (hadj : ∀ s : S, G.Adj s (φ s)) :
    G.IsMatching (Set.range fun s : S ↦ (s, φ s)) := by
  refine ⟨fun _ ⟨s, h⟩ ↦ h ▸ (mem_edgeSet_iff G s (φ s)).mpr (hadj s), ?_, ?_⟩
  · rintro s t₁ t₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    exact h₁.2.symm.trans (congrArg φ (h₁.1.trans h₂.1.symm) |>.trans h₂.2)
  · rintro s₁ s₂ t ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    exact h₁.1.symm.trans (hinj (h₁.2.trans h₂.2.symm) |>.trans h₂.1)

/-- Swapping coordinates turns matchings in `G` into matchings in `G.swap` and vice versa. -/
@[simp] theorem isMatching_swap_iff (G : BipartiteGraph S T) (M : Set (S × T)) :
    G.swap.IsMatching (Prod.swap '' M) ↔ G.IsMatching M := by
  constructor
  · intro hM
    refine ⟨fun ⟨s, t⟩ hst ↦ (mem_edgeSet_iff G s t).mpr
      ((swap_adj G t s).mp (hM.adj ⟨(s, t), hst, rfl⟩)),
      fun s t₁ t₂ h₁ h₂ ↦ hM.eq_of_right ⟨(s, t₁), h₁, rfl⟩ ⟨(s, t₂), h₂, rfl⟩,
      fun s₁ s₂ t h₁ h₂ ↦ hM.eq_of_left ⟨(s₁, t), h₁, rfl⟩ ⟨(s₂, t), h₂, rfl⟩⟩
  · intro hM
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨t, s⟩ ⟨⟨s', t'⟩, hst, hEq⟩
      cases hEq
      exact (mem_edgeSet_iff G.swap t' s').mpr ((swap_adj G t' s').mpr (hM.adj hst))
    · rintro t s₁ s₂ ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩ ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hEq₁ hEq₂
      exact hEq₁.2.symm.trans (hM.eq_of_right (hEq₁.1 ▸ h₁) (hEq₂.1 ▸ h₂) |>.trans hEq₂.2)
    · rintro t₁ t₂ s ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩ ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
      simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hEq₁ hEq₂
      exact hEq₁.1.symm.trans (hM.eq_of_left (hEq₁.2 ▸ h₁) (hEq₂.2 ▸ h₂) |>.trans hEq₂.1)

/-- Pushing a matching in an induced bipartite subgraph `G.induce S' T'` forward along subtype
inclusions yields a matching in `G`. -/
theorem IsMatching.induce_image {G : BipartiteGraph S T} {S' : Set S} {T' : Set T}
    {M' : Set (S' × T')} (hM' : (G.induce S' T').IsMatching M') :
    G.IsMatching (Prod.map Subtype.val Subtype.val '' M') := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨s, t⟩ ⟨⟨s', t'⟩, hst, hEq⟩
    cases hEq
    exact (mem_edgeSet_iff G s'.val t'.val).mpr ((induce_adj G S' T' s' t').mp (hM'.adj hst))
  · rintro s t₁ t₂ ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩ ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq₁ hEq₂
    have ha : a₁ = a₂ := Subtype.ext (hEq₁.1.trans hEq₂.1.symm)
    subst ha
    exact hEq₁.2.symm.trans (congrArg Subtype.val (hM'.eq_of_left h₁ h₂) |>.trans hEq₂.2)
  · rintro s₁ s₂ t ⟨⟨a₁, b₁⟩, h₁, hEq₁⟩ ⟨⟨a₂, b₂⟩, h₂, hEq₂⟩
    simp only [Prod.map_apply, Prod.mk.injEq] at hEq₁ hEq₂
    have hb : b₁ = b₂ := Subtype.ext (hEq₁.2.trans hEq₂.2.symm)
    subst hb
    exact hEq₁.1.symm.trans (congrArg Subtype.val (hM'.eq_of_right h₁ h₂) |>.trans hEq₂.1)

/-- A set of pairs `M : Set (S × T)` *covers* a vertex subset `X : Set (S ⊕ T)` if every top vertex
`Sum.inl s ∈ X` has a right mate in `M` and every bottom vertex `Sum.inr t ∈ X` has a left mate
in `M`. -/
def CoversSet (M : Set (S × T)) (X : Set (S ⊕ T)) : Prop :=
  ∀ v ∈ X, match v with
    | Sum.inl s => ∃ t : T, (s, t) ∈ M
    | Sum.inr t => ∃ s : S, (s, t) ∈ M

@[grind =] theorem coversSet_def (M : Set (S × T)) (X : Set (S ⊕ T)) :
    CoversSet M X ↔
      ∀ v ∈ X, match v with
        | Sum.inl s => ∃ t : T, (s, t) ∈ M
        | Sum.inr t => ∃ s : S, (s, t) ∈ M := Iff.rfl

@[simp] theorem coversSet_empty (M : Set (S × T)) : CoversSet M ∅ := fun _ hv ↦ False.elim hv

theorem CoversSet.mono {M₁ M₂ : Set (S × T)} {X₁ X₂ : Set (S ⊕ T)}
    (h : CoversSet M₁ X₂) (hM : M₁ ⊆ M₂) (hX : X₁ ⊆ X₂) : CoversSet M₂ X₁ := by
  rintro (s | t) hv
  · exact let ⟨t, ht⟩ := h (Sum.inl s) (hX hv); ⟨t, hM ht⟩
  · exact let ⟨s, hs⟩ := h (Sum.inr t) (hX hv); ⟨s, hM hs⟩

/-- A set of pairs `M : Set (S × T)` *covers `X : Set S` on the top* if every `s ∈ X` belongs to
at least one pair `(s, t) ∈ M`. -/
def CoversTop (M : Set (S × T)) (X : Set S) : Prop := ∀ s ∈ X, ∃ t : T, (s, t) ∈ M

@[grind =] theorem coversTop_def (M : Set (S × T)) (X : Set S) :
    CoversTop M X ↔ ∀ s ∈ X, ∃ t : T, (s, t) ∈ M := Iff.rfl

@[simp] theorem coversTop_empty (M : Set (S × T)) : CoversTop M ∅ := fun _ hs ↦ False.elim hs

theorem CoversTop.mono {M₁ M₂ : Set (S × T)} {X₁ X₂ : Set S}
    (h : CoversTop M₁ X₂) (hM : M₁ ⊆ M₂) (hX : X₁ ⊆ X₂) : CoversTop M₂ X₁ :=
  fun s hs ↦ let ⟨t, ht⟩ := h s (hX hs); ⟨t, hM ht⟩

/-- A set of pairs `M : Set (S × T)` *covers `Y : Set T` on the bottom* if every `t ∈ Y` belongs
to at least one pair `(s, t) ∈ M`. -/
def CoversBot (M : Set (S × T)) (Y : Set T) : Prop := ∀ t ∈ Y, ∃ s : S, (s, t) ∈ M

@[grind =] theorem coversBot_def (M : Set (S × T)) (Y : Set T) :
    CoversBot M Y ↔ ∀ t ∈ Y, ∃ s : S, (s, t) ∈ M := Iff.rfl

@[simp] theorem coversBot_empty (M : Set (S × T)) : CoversBot M ∅ := fun _ ht ↦ False.elim ht

theorem CoversBot.mono {M₁ M₂ : Set (S × T)} {Y₁ Y₂ : Set T}
    (h : CoversBot M₁ Y₂) (hM : M₁ ⊆ M₂) (hY : Y₁ ⊆ Y₂) : CoversBot M₂ Y₁ :=
  fun t ht ↦ let ⟨s, hs⟩ := h t (hY ht); ⟨s, hM hs⟩

@[simp] theorem coversTop_swap_iff (M : Set (S × T)) (Y : Set T) :
    CoversTop (Prod.swap '' M) Y ↔ CoversBot M Y := by
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ let ⟨s, hs⟩ := h t ht; ⟨s, ⟨(s, t), hs, rfl⟩⟩⟩
  obtain ⟨s, ⟨⟨s', t'⟩, hm, hEq⟩⟩ := h t ht
  cases hEq
  exact ⟨s', hm⟩

@[simp] theorem coversBot_swap_iff (M : Set (S × T)) (X : Set S) :
    CoversBot (Prod.swap '' M) X ↔ CoversTop M X := by
  refine ⟨fun h s hs ↦ ?_, fun h s hs ↦ let ⟨t, ht⟩ := h s hs; ⟨t, ⟨(s, t), ht, rfl⟩⟩⟩
  obtain ⟨t, ⟨⟨s', t'⟩, hm, hEq⟩⟩ := h s hs
  cases hEq
  exact ⟨t', hm⟩

/-- Covering `Set.range Sum.inl` in `S ⊕ T` is equivalent to covering `Set.univ : Set S` on the
top part. -/
@[simp] theorem coversSet_range_inl_iff (M : Set (S × T)) :
    CoversSet M (Set.range Sum.inl) ↔ CoversTop M Set.univ :=
  ⟨fun h s _ ↦ h (Sum.inl s) ⟨s, rfl⟩, by rintro h _ ⟨s, rfl⟩; exact h s trivial⟩

/-- Covering `Set.range Sum.inr` in `S ⊕ T` is equivalent to covering `Set.univ : Set T` on the
bottom part. -/
@[simp] theorem coversSet_range_inr_iff (M : Set (S × T)) :
    CoversSet M (Set.range Sum.inr) ↔ CoversBot M Set.univ :=
  ⟨fun h t _ ↦ h (Sum.inr t) ⟨t, rfl⟩, by rintro h _ ⟨t, rfl⟩; exact h t trivial⟩

/-- A *perfect matching* in `G : BipartiteGraph S T` is a matching in `G` that covers every vertex
in `S ⊕ T`. -/
def IsPerfectMatching (G : BipartiteGraph S T) (M : Set (S × T)) : Prop :=
  G.IsMatching M ∧ CoversSet M Set.univ

@[grind =] theorem isPerfectMatching_def (G : BipartiteGraph S T) (M : Set (S × T)) :
    G.IsPerfectMatching M ↔ G.IsMatching M ∧ CoversSet M Set.univ := Iff.rfl

theorem IsPerfectMatching.isMatching {G : BipartiteGraph S T} {M : Set (S × T)}
    (hM : G.IsPerfectMatching M) : G.IsMatching M := hM.1

theorem IsPerfectMatching.coversSet_univ {G : BipartiteGraph S T} {M : Set (S × T)}
    (hM : G.IsPerfectMatching M) : CoversSet M Set.univ := hM.2

/-- A set of pairs `M` is a perfect matching of `G` if and only if `M` is a matching in `G` that
covers both `Set.univ : Set S` on the top and `Set.univ : Set T` on the bottom. -/
theorem isPerfectMatching_iff (G : BipartiteGraph S T) (M : Set (S × T)) :
    G.IsPerfectMatching M ↔ G.IsMatching M ∧ CoversTop M Set.univ ∧ CoversBot M Set.univ := by
  refine ⟨fun ⟨hM, hC⟩ ↦ ⟨hM, fun s _ ↦ hC (Sum.inl s) trivial,
    fun t _ ↦ hC (Sum.inr t) trivial⟩, fun ⟨hM, hT, hB⟩ ↦ ⟨hM, ?_⟩⟩
  rintro (s | t) _
  · exact hT s trivial
  · exact hB t trivial

theorem IsPerfectMatching.coversTop_univ {G : BipartiteGraph S T} {M : Set (S × T)}
    (hM : G.IsPerfectMatching M) : CoversTop M Set.univ := ((isPerfectMatching_iff G M).mp hM).2.1

theorem IsPerfectMatching.coversBot_univ {G : BipartiteGraph S T} {M : Set (S × T)}
    (hM : G.IsPerfectMatching M) : CoversBot M Set.univ := ((isPerfectMatching_iff G M).mp hM).2.2

/-- Swapping coordinates preserves perfect matchings between `G` and `G.swap`. -/
@[simp] theorem isPerfectMatching_swap_iff (G : BipartiteGraph S T) (M : Set (S × T)) :
    G.swap.IsPerfectMatching (Prod.swap '' M) ↔ G.IsPerfectMatching M := by
  rw [isPerfectMatching_iff, isPerfectMatching_iff, isMatching_swap_iff, coversTop_swap_iff,
    coversBot_swap_iff, and_left_comm]; tauto

/-- A bipartite graph `G : BipartiteGraph S T` admits a matching covering `S` if and only if there
exists an injective neighbor selection `φ : S → T` with `G.Adj s (φ s)` for all `s : S`. -/
theorem exists_isMatching_coversTop_univ_iff (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M Set.univ) ↔
      ∃ φ : S → T, Function.Injective φ ∧ ∀ s : S, G.Adj s (φ s) := by
  constructor
  · rintro ⟨M, hM, hC⟩
    choose φ hφ using fun s : S ↦ hC s trivial
    exact ⟨φ, fun s₁ s₂ hEq ↦ hM.eq_of_right (hEq ▸ hφ s₁) (hφ s₂), fun s ↦ hM.adj (hφ s)⟩
  · rintro ⟨φ, hinj, hadj⟩
    exact ⟨Set.range fun s : S ↦ (s, φ s), isMatching_range_of_injective hinj hadj,
      fun s _ ↦ ⟨φ s, s, rfl⟩⟩

/-- A bipartite graph `G : BipartiteGraph S T` admits a matching covering `T` if and only if there
exists an injective neighbor selection `ψ : T → S` with `G.Adj (ψ t) t` for all `t : T`. -/
theorem exists_isMatching_coversBot_univ_iff (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversBot M Set.univ) ↔
      ∃ ψ : T → S, Function.Injective ψ ∧ ∀ t : T, G.Adj (ψ t) t := by
  constructor
  · rintro ⟨M, hM, hC⟩
    obtain ⟨ψ, hψ_inj, hψ_adj⟩ := (exists_isMatching_coversTop_univ_iff G.swap).mp
      ⟨Prod.swap '' M, (isMatching_swap_iff G M).mpr hM, (coversTop_swap_iff M Set.univ).mpr hC⟩
    exact ⟨ψ, hψ_inj, fun t ↦ (swap_adj G t (ψ t)).mp (hψ_adj t)⟩
  · rintro ⟨ψ, hψ_inj, hψ_adj⟩
    obtain ⟨M', hM', hC'⟩ := (exists_isMatching_coversTop_univ_iff G.swap).mpr
      ⟨ψ, hψ_inj, fun t ↦ (swap_adj G t (ψ t)).mpr (hψ_adj t)⟩
    exact ⟨Prod.swap '' M', by simpa using (isMatching_swap_iff G.swap M').mpr hM',
      (coversBot_swap_iff M' Set.univ).mpr hC'⟩

/-- A bipartite graph `G : BipartiteGraph S T` admits a perfect matching if and only if there
exists a bijective neighbor selection `φ : S → T` with `G.Adj s (φ s)` for all `s : S`. -/
theorem exists_isPerfectMatching_iff_exists_bijective (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsPerfectMatching M) ↔
      ∃ φ : S → T, Function.Bijective φ ∧ ∀ s : S, G.Adj s (φ s) := by
  constructor
  · rintro ⟨M, hPM⟩
    obtain ⟨hM, hT, hB⟩ := (isPerfectMatching_iff G M).mp hPM
    choose φ hφ using fun s : S ↦ hT s trivial
    refine ⟨φ, ⟨fun s₁ s₂ hEq ↦ hM.eq_of_right (hEq ▸ hφ s₁) (hφ s₂), fun t ↦ ?_⟩,
      fun s ↦ hM.adj (hφ s)⟩
    obtain ⟨s, hs⟩ := hB t trivial
    exact ⟨s, hM.eq_of_left (hφ s) hs⟩
  · rintro ⟨φ, ⟨hinj, hsurj⟩, hadj⟩
    refine ⟨Set.range fun s : S ↦ (s, φ s), (isPerfectMatching_iff G _).mpr
      ⟨isMatching_range_of_injective hinj hadj, fun s _ ↦ ⟨φ s, s, rfl⟩, fun t _ ↦ ?_⟩⟩
    obtain ⟨s, rfl⟩ := hsurj t
    exact ⟨s, s, rfl⟩

/-- A bipartite graph `G : BipartiteGraph S T` admits a perfect matching if and only if there
exists a bijective neighbor selection `ψ : T → S` with `G.Adj (ψ t) t` for all `t : T`. -/
theorem exists_isPerfectMatching_iff_exists_bijective_bot (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsPerfectMatching M) ↔
      ∃ ψ : T → S, Function.Bijective ψ ∧ ∀ t : T, G.Adj (ψ t) t := by
  constructor
  · rintro ⟨M, hPM⟩
    obtain ⟨ψ, hbij, hadj⟩ := (exists_isPerfectMatching_iff_exists_bijective G.swap).mp
      ⟨Prod.swap '' M, (isPerfectMatching_swap_iff G M).mpr hPM⟩
    exact ⟨ψ, hbij, fun t ↦ (swap_adj G t (ψ t)).mp (hadj t)⟩
  · rintro ⟨ψ, hbij, hadj⟩
    obtain ⟨M', hPM'⟩ := (exists_isPerfectMatching_iff_exists_bijective G.swap).mpr
      ⟨ψ, hbij, fun t ↦ (swap_adj G t (ψ t)).mpr (hadj t)⟩
    exact ⟨Prod.swap '' M', by simpa using (isPerfectMatching_swap_iff G.swap M').mpr hPM'⟩

/-- A bipartite graph `G : BipartiteGraph S T` admits a perfect matching if and only if there
exists an equivalence `e : S ≃ T` satisfying `G.Adj s (e s)` for all `s : S`. -/
theorem exists_isPerfectMatching_iff_nonempty_equiv (G : BipartiteGraph S T) :
    (∃ M : Set (S × T), G.IsPerfectMatching M) ↔
      ∃ e : S ≃ T, ∀ s : S, G.Adj s (e s) := by
  rw [exists_isPerfectMatching_iff_exists_bijective]
  exact ⟨fun ⟨φ, hbij, hadj⟩ ↦ ⟨Equiv.ofBijective φ hbij, hadj⟩,
    fun ⟨e, hadj⟩ ↦ ⟨e, e.bijective, hadj⟩⟩

/-- **Bipartite Cantor–Bernstein Theorem** (`CoversTop`/`CoversBot` form): if `M₁` is a matching
in `G` covering `Set.univ : Set S` on the top and `M₂` is a matching in `G` covering
`Set.univ : Set T` on the bottom, then `G` admits a perfect matching `M ⊆ M₁ ∪ M₂`. -/
theorem exists_isPerfectMatching_of_coversTop_coversBot {G : BipartiteGraph S T}
    {M₁ M₂ : Set (S × T)} (hM₁ : G.IsMatching M₁) (hC₁ : CoversTop M₁ Set.univ)
    (hM₂ : G.IsMatching M₂) (hC₂ : CoversBot M₂ Set.univ) :
    ∃ M ⊆ M₁ ∪ M₂, G.IsPerfectMatching M := by
  choose f hf using fun s : S ↦ hC₁ s trivial
  choose g hg using fun t : T ↦ hC₂ t trivial
  have hf_inj : Function.Injective f := fun s₁ s₂ hEq ↦ hM₁.eq_of_right (hEq ▸ hf s₁) (hf s₂)
  have hg_inj : Function.Injective g := fun t₁ t₂ hEq ↦ hM₂.eq_of_left (hEq ▸ hg t₁) (hg t₂)
  obtain ⟨χ, ⟨hχ_inj, hχ_surj⟩, hχ_mem⟩ :=
    Function.Embedding.schroeder_bernstein_of_rel hf_inj hg_inj
      (fun s t ↦ (s, t) ∈ M₁ ∪ M₂) (fun s ↦ Or.inl (hf s)) (fun t ↦ Or.inr (hg t))
  have hadj : ∀ s : S, G.Adj s (χ s) := fun s ↦ by
    rcases hχ_mem s with h₁ | h₂
    · exact hM₁.adj h₁
    · exact hM₂.adj h₂
  refine ⟨Set.range fun s : S ↦ (s, χ s), ?_, (isPerfectMatching_iff G _).mpr
    ⟨isMatching_range_of_injective hχ_inj hadj, fun s _ ↦ ⟨χ s, s, rfl⟩, fun t _ ↦ ?_⟩⟩
  · rintro _ ⟨s, rfl⟩
    exact hχ_mem s
  · obtain ⟨s, rfl⟩ := hχ_surj t
    exact ⟨s, s, rfl⟩

/-- **Bipartite Cantor–Bernstein Theorem** (`CoversSet` form): if `M₁` is a matching in `G`
covering `Set.range Sum.inl` and `M₂` is a matching in `G` covering `Set.range Sum.inr`, then `G`
admits a perfect matching `M ⊆ M₁ ∪ M₂`. -/
theorem exists_isPerfectMatching_of_covers {G : BipartiteGraph S T}
    {M₁ M₂ : Set (S × T)} (hM₁ : G.IsMatching M₁) (hC₁ : CoversSet M₁ (Set.range Sum.inl))
    (hM₂ : G.IsMatching M₂) (hC₂ : CoversSet M₂ (Set.range Sum.inr)) :
    ∃ M ⊆ M₁ ∪ M₂, G.IsPerfectMatching M :=
  exists_isPerfectMatching_of_coversTop_coversBot hM₁
    ((coversSet_range_inl_iff M₁).mp hC₁) hM₂ ((coversSet_range_inr_iff M₂).mp hC₂)

/-- Functional corollary of the bipartite Cantor–Bernstein theorem: injective neighbor selections
`S → T` and `T → S` imply the existence of a bijective neighbor selection `S → T`. -/
theorem exists_bijective_adj_of_injective {G : BipartiteGraph S T}
    (h₁ : ∃ φ : S → T, Function.Injective φ ∧ ∀ s : S, G.Adj s (φ s))
    (h₂ : ∃ ψ : T → S, Function.Injective ψ ∧ ∀ t : T, G.Adj (ψ t) t) :
    ∃ χ : S → T, Function.Bijective χ ∧ ∀ s : S, G.Adj s (χ s) := by
  obtain ⟨M₁, hM₁, hC₁⟩ := (exists_isMatching_coversTop_univ_iff G).mpr h₁
  obtain ⟨M₂, hM₂, hC₂⟩ := (exists_isMatching_coversBot_univ_iff G).mpr h₂
  obtain ⟨M, _, hPM⟩ := exists_isPerfectMatching_of_coversTop_coversBot hM₁ hC₁ hM₂ hC₂
  exact (exists_isPerfectMatching_iff_exists_bijective G).mp ⟨M, hPM⟩

end Matchings

/-! ### Infinite Shift-Graph Witness on `ℕ` -/

section NatShiftWitness

/-- The infinite shift bipartite graph on parts `ℕ` and `ℕ`, with edges `(m, m + 1)` and
`(n + 1, n)`. -/
def natShiftBipartiteGraph : BipartiteGraph ℕ ℕ := ofAdj fun m n ↦ n = m + 1 ∨ m = n + 1

@[simp, grind =] theorem natShiftBipartiteGraph_adj (m n : ℕ) :
    natShiftBipartiteGraph.Adj m n ↔ n = m + 1 ∨ m = n + 1 := Iff.rfl

/-- The forward shift edge set `{(m, m + 1) | m : ℕ}` in `natShiftBipartiteGraph`. -/
def natShiftForwardMatching : Set (ℕ × ℕ) := Set.range fun m : ℕ ↦ (m, m + 1)

/-- The backward shift edge set `{(n + 1, n) | n : ℕ}` in `natShiftBipartiteGraph`. -/
def natShiftBackwardMatching : Set (ℕ × ℕ) := Set.range fun n : ℕ ↦ (n + 1, n)

/-- `natShiftForwardMatching` is a matching in `natShiftBipartiteGraph`. -/
theorem isMatching_natShiftForwardMatching :
    natShiftBipartiteGraph.IsMatching natShiftForwardMatching :=
  isMatching_range_of_injective (fun _ _ h ↦ Nat.add_right_cancel h) (fun _ ↦ Or.inl rfl)

/-- `natShiftForwardMatching` covers the entire top part `ℕ`. -/
theorem coversTop_natShiftForwardMatching : CoversTop natShiftForwardMatching Set.univ :=
  fun m _ ↦ ⟨m + 1, m, rfl⟩

/-- `natShiftForwardMatching` is not a perfect matching because bottom vertex `0` is uncovered. -/
theorem not_isPerfectMatching_natShiftForwardMatching :
    ¬ natShiftBipartiteGraph.IsPerfectMatching natShiftForwardMatching := fun h ↦ by
  obtain ⟨_, m, hm⟩ := h.coversBot_univ 0 trivial
  simp only [Prod.mk.injEq] at hm; omega

/-- `natShiftBackwardMatching` is a matching in `natShiftBipartiteGraph`. -/
theorem isMatching_natShiftBackwardMatching :
    natShiftBipartiteGraph.IsMatching natShiftBackwardMatching := by
  have hswap : Prod.swap '' natShiftForwardMatching = natShiftBackwardMatching := by
    ext ⟨a, b⟩; simp [natShiftForwardMatching, natShiftBackwardMatching]
  have heq : natShiftBipartiteGraph.swap = natShiftBipartiteGraph := ext_adj fun _ _ ↦ Or.comm
  rw [← hswap, ← heq, isMatching_swap_iff]
  exact isMatching_natShiftForwardMatching

/-- `natShiftBackwardMatching` covers the entire bottom part `ℕ`. -/
theorem coversBot_natShiftBackwardMatching : CoversBot natShiftBackwardMatching Set.univ :=
  fun n _ ↦ ⟨n + 1, n, rfl⟩

/-- `natShiftBackwardMatching` is not a perfect matching because top vertex `0` is uncovered. -/
theorem not_isPerfectMatching_natShiftBackwardMatching :
    ¬ natShiftBipartiteGraph.IsPerfectMatching natShiftBackwardMatching := fun h ↦ by
  obtain ⟨_, n, hn⟩ := h.coversTop_univ 0 trivial
  simp only [Prod.mk.injEq] at hn; omega

/-- Non-vacuity witness for `exists_isPerfectMatching_of_coversTop_coversBot` on the infinite
shift bipartite graph `natShiftBipartiteGraph`: although neither `natShiftForwardMatching` nor
`natShiftBackwardMatching` is perfect, their union contains a perfect matching. -/
theorem exists_isPerfectMatching_natShiftBipartiteGraph :
    ∃ M ⊆ natShiftForwardMatching ∪ natShiftBackwardMatching,
      natShiftBipartiteGraph.IsPerfectMatching M :=
  exists_isPerfectMatching_of_coversTop_coversBot
    isMatching_natShiftForwardMatching coversTop_natShiftForwardMatching
    isMatching_natShiftBackwardMatching coversBot_natShiftBackwardMatching

end NatShiftWitness

end BipartiteGraph
