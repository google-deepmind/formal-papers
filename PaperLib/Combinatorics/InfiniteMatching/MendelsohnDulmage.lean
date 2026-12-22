module

public import PaperLib.Combinatorics.InfiniteMatching.CantorBernstein

/-!
# The Mendelsohn–Dulmage Theorem for Arbitrary Bipartite Graphs

Formalization of the Mendelsohn–Dulmage subset-matching theorem (Mendelsohn and Dulmage, 1958)
for arbitrary (possibly infinite) bipartite graphs $G = (S, T, \mathcal{E})$: whenever a matching
$M_1$ covers a prescribed top subset $S' \subseteq S$ and a matching $M_2$ covers a prescribed
bottom subset $T' \subseteq T$, there exists a matching $M \subseteq M_1 \cup M_2$ simultaneously
covering $S'$ on the top and $T'$ on the bottom.

Setting $S' = S$ and $T' = T$ recovers the bipartite Cantor–Bernstein theorem, while the proof
proceeds directly via an inductive alternating-reachability set `MDReach` from $S'$-vertices
uncovered by $M_2 \upharpoonright T'$ without finiteness, countability, or cardinality assumptions.

## Main declarations

- `BipartiteGraph.coversSet_image_inl_iff`, `BipartiteGraph.coversSet_image_inr_iff`,
  `BipartiteGraph.coversSet_union_iff`,
  `BipartiteGraph.coversSet_image_inl_union_image_inr_iff`: subset covering equivalences on
  $S \oplus T$.
- `BipartiteGraph.exists_isMatching_coversTop_iff`,
  `BipartiteGraph.exists_isMatching_coversBot_iff`: functional characterizations of subset covering
  via injective neighbor selections on $S'$ and $T'$.
- `BipartiteGraph.exists_isMatching_coversTop_coversBot`,
  `BipartiteGraph.exists_isMatching_coversSet_union`,
  `BipartiteGraph.exists_isMatching_coversTop_coversBot_iff`,
  `BipartiteGraph.exists_isMatching_coversTop_coversBot_of_injective`,
  `BipartiteGraph.exists_isMatching_coversTop_coversBot_iff_exists_injective`: the
  Mendelsohn–Dulmage theorem in `CoversTop`/`CoversBot`, `CoversSet`, equivalence, and functional
  neighbor-selection forms.
- `BipartiteGraph.exists_isMatching_coversTop_coversBot_natShift_singleton_zero`,
  `BipartiteGraph.exists_isMatching_coversTop_coversBot_natShift_even`: proper-subset non-vacuity
  witnesses on `BipartiteGraph.natShiftBipartiteGraph`.

## References

* Łukasz Kamiński, *Definable sets in Skolem arithmetic*, arXiv:2510.02062 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace BipartiteGraph

section MendelsohnDulmage

variable {S T : Type*}

/-- Covering the top-injected image `Sum.inl '' S'` is equivalent to covering `S'` on the top
part. -/
@[simp] theorem coversSet_image_inl_iff (M : Set (S × T)) (S' : Set S) :
    CoversSet M (Sum.inl '' S') ↔ CoversTop M S' := by
  refine ⟨fun h s hs ↦ h (Sum.inl s) ⟨s, hs, rfl⟩, ?_⟩
  rintro h _ ⟨s, hs, rfl⟩
  exact h s hs

/-- Covering the bottom-injected image `Sum.inr '' T'` is equivalent to covering `T'` on the bottom
part. -/
@[simp] theorem coversSet_image_inr_iff (M : Set (S × T)) (T' : Set T) :
    CoversSet M (Sum.inr '' T') ↔ CoversBot M T' := by
  refine ⟨fun h t ht ↦ h (Sum.inr t) ⟨t, ht, rfl⟩, ?_⟩
  rintro h _ ⟨t, ht, rfl⟩
  exact h t ht

/-- Covering a union `X ∪ Y` of vertex sets in `S ⊕ T` is equivalent to covering both `X` and
`Y`. -/
@[simp] theorem coversSet_union_iff (M : Set (S × T)) (X Y : Set (S ⊕ T)) :
    CoversSet M (X ∪ Y) ↔ CoversSet M X ∧ CoversSet M Y :=
  ⟨fun h ↦ ⟨fun v hv ↦ h v (Or.inl hv), fun v hv ↦ h v (Or.inr hv)⟩,
   fun ⟨hX, hY⟩ v hv ↦ hv.elim (hX v) (hY v)⟩

/-- Covering `(Sum.inl '' S') ∪ (Sum.inr '' T')` in `S ⊕ T` is equivalent to covering `S'` on the
top part and `T'` on the bottom part. -/
theorem coversSet_image_inl_union_image_inr_iff (M : Set (S × T)) (S' : Set S) (T' : Set T) :
    CoversSet M ((Sum.inl '' S') ∪ (Sum.inr '' T')) ↔ CoversTop M S' ∧ CoversBot M T' := by
  simp

private lemma isMatching_range_subtype_of_injective {G : BipartiteGraph S T} {S' : Set S}
    {φ : S' → T} (hinj : Function.Injective φ) (hadj : ∀ s : S', G.Adj s.val (φ s)) :
    G.IsMatching (Set.range fun s : S' ↦ (s.val, φ s)) := by
  refine ⟨fun _ ⟨s, h⟩ ↦ h ▸ (mem_edgeSet_iff G s.val (φ s)).mpr (hadj s), ?_, ?_⟩
  · rintro s t₁ t₂ ⟨s₁, h₁⟩ ⟨s₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    have hs : s₁ = s₂ := Subtype.ext (h₁.1.trans h₂.1.symm)
    exact h₁.2.symm.trans (congrArg φ hs |>.trans h₂.2)
  · rintro s₁ s₂ t ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    simp only [Prod.mk.injEq] at h₁ h₂
    have ha : a₁ = a₂ := hinj (h₁.2.trans h₂.2.symm)
    exact h₁.1.symm.trans (congrArg Subtype.val ha |>.trans h₂.1)

/-- A bipartite graph `G : BipartiteGraph S T` admits a matching covering `S' : Set S` on the top
if and only if there exists an injective neighbor selection `φ : S' → T` with `G.Adj s.1 (φ s)`
for all `s : S'`. -/
theorem exists_isMatching_coversTop_iff (G : BipartiteGraph S T) (S' : Set S) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M S') ↔
      ∃ φ : S' → T, Function.Injective φ ∧ ∀ s : S', G.Adj s.val (φ s) := by
  constructor
  · rintro ⟨M, hM, hC⟩
    choose φ hφ using fun s : S' ↦ hC s.val s.property
    exact ⟨φ, fun s₁ s₂ hEq ↦ Subtype.ext (hM.eq_of_right (hEq ▸ hφ s₁) (hφ s₂)),
      fun s ↦ hM.adj (hφ s)⟩
  · rintro ⟨φ, hinj, hadj⟩
    exact ⟨Set.range fun s : S' ↦ (s.val, φ s), isMatching_range_subtype_of_injective hinj hadj,
      fun s hs ↦ ⟨φ ⟨s, hs⟩, ⟨s, hs⟩, rfl⟩⟩

/-- A bipartite graph `G : BipartiteGraph S T` admits a matching covering `T' : Set T` on the
bottom if and only if there exists an injective neighbor selection `ψ : T' → S` with
`G.Adj (ψ t) t.1` for all `t : T'`. -/
theorem exists_isMatching_coversBot_iff (G : BipartiteGraph S T) (T' : Set T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversBot M T') ↔
      ∃ ψ : T' → S, Function.Injective ψ ∧ ∀ t : T', G.Adj (ψ t) t.val := by
  constructor
  · rintro ⟨M, hM, hC⟩
    obtain ⟨ψ, hψ_inj, hψ_adj⟩ := (exists_isMatching_coversTop_iff G.swap T').mp
      ⟨Prod.swap '' M, (isMatching_swap_iff G M).mpr hM, (coversTop_swap_iff M T').mpr hC⟩
    exact ⟨ψ, hψ_inj, fun t ↦ (swap_adj G t.val (ψ t)).mp (hψ_adj t)⟩
  · rintro ⟨ψ, hψ_inj, hψ_adj⟩
    obtain ⟨M', hM', hC'⟩ := (exists_isMatching_coversTop_iff G.swap T').mpr
      ⟨ψ, hψ_inj, fun t ↦ (swap_adj G t.val (ψ t)).mpr (hψ_adj t)⟩
    exact ⟨Prod.swap '' M', by simpa using (isMatching_swap_iff G.swap M').mpr hM',
      (coversBot_swap_iff M' T').mpr hC'⟩

private inductive MDReach (M₁' M₂' : Set (S × T)) (S' : Set S) : S → Prop
  | base {s : S} : s ∈ S' → (∀ t : T, (s, t) ∉ M₂') → MDReach M₁' M₂' S' s
  | step {s₁ s₂ : S} {t : T} :
      MDReach M₁' M₂' S' s₁ → (s₁, t) ∈ M₁' → (s₂, t) ∈ M₂' → MDReach M₁' M₂' S' s₂

private lemma exists_mem_of_mdReach_of_mem {G : BipartiteGraph S T}
    {M₁' M₂' : Set (S × T)} {S' : Set S} (hM₂' : G.IsMatching M₂')
    {s : S} {t : T} (hR : MDReach M₁' M₂' S' s) (hs : (s, t) ∈ M₂') :
    ∃ s₁ : S, MDReach M₁' M₂' S' s₁ ∧ (s₁, t) ∈ M₁' := by
  cases hR with
  | base _ hnot => exact False.elim (hnot t hs)
  | step hR₁ h₁ h₂ =>
    obtain rfl : t = _ := hM₂'.eq_of_left hs h₂
    exact ⟨_, hR₁, h₁⟩

/-- **Mendelsohn–Dulmage Theorem** (`CoversTop`/`CoversBot` form): in an arbitrary bipartite graph
`G : BipartiteGraph S T`, if `M₁` is a matching covering `S' : Set S` on the top and `M₂` is a
matching covering `T' : Set T` on the bottom, then there exists a matching `M ⊆ M₁ ∪ M₂` in `G`
that simultaneously covers `S'` on the top and `T'` on the bottom. -/
theorem exists_isMatching_coversTop_coversBot {G : BipartiteGraph S T}
    {S' : Set S} {T' : Set T} {M₁ M₂ : Set (S × T)}
    (hM₁ : G.IsMatching M₁) (hC₁ : CoversTop M₁ S')
    (hM₂ : G.IsMatching M₂) (hC₂ : CoversBot M₂ T') :
    ∃ M ⊆ M₁ ∪ M₂, G.IsMatching M ∧ CoversTop M S' ∧ CoversBot M T' := by
  classical
  let M₁' : Set (S × T) := {e ∈ M₁ | e.1 ∈ S'}
  let M₂' : Set (S × T) := {e ∈ M₂ | e.2 ∈ T'}
  have hM₁' : G.IsMatching M₁' := hM₁.mono fun _ h ↦ h.1
  have hM₂' : G.IsMatching M₂' := hM₂.mono fun _ h ↦ h.1
  let B : Set T := {t : T | ∃ s₁ : S, MDReach M₁' M₂' S' s₁ ∧ (s₁, t) ∈ M₁'}
  let M : Set (S × T) :=
    {e ∈ M₁' | MDReach M₁' M₂' S' e.1} ∪ {e ∈ M₂' | e.2 ∉ B}
  refine ⟨M, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro e (⟨⟨he₁, _⟩, _⟩ | ⟨⟨he₂, _⟩, _⟩)
    · exact Or.inl he₁
    · exact Or.inr he₂
  · rintro e (⟨⟨he₁, _⟩, _⟩ | ⟨⟨he₂, _⟩, _⟩)
    · exact hM₁.1 he₁
    · exact hM₂.1 he₂
  · rintro s t₁ t₂ (⟨h₁, hR₁⟩ | ⟨h₁, ht₁⟩) (⟨h₂, hR₂⟩ | ⟨h₂, ht₂⟩)
    · exact hM₁'.eq_of_left h₁ h₂
    · exact False.elim (ht₂ (exists_mem_of_mdReach_of_mem hM₂' hR₁ h₂))
    · exact False.elim (ht₁ (exists_mem_of_mdReach_of_mem hM₂' hR₂ h₁))
    · exact hM₂'.eq_of_left h₁ h₂
  · rintro s₁ s₂ t (⟨h₁, hR₁⟩ | ⟨h₁, ht₁⟩) (⟨h₂, hR₂⟩ | ⟨h₂, ht₂⟩)
    · exact hM₁'.eq_of_right h₁ h₂
    · exact False.elim (ht₂ ⟨s₁, hR₁, h₁⟩)
    · exact False.elim (ht₁ ⟨s₂, hR₂, h₂⟩)
    · exact hM₂'.eq_of_right h₁ h₂
  · intro s hs
    by_cases hR : MDReach M₁' M₂' S' s
    · obtain ⟨t, ht⟩ := hC₁ s hs
      exact ⟨t, Or.inl ⟨⟨ht, hs⟩, hR⟩⟩
    · have hex : ∃ t : T, (s, t) ∈ M₂' := by
        by_contra hnot
        push Not at hnot
        exact hR (MDReach.base hs hnot)
      obtain ⟨t, ht⟩ := hex
      refine ⟨t, Or.inr ⟨ht, ?_⟩⟩
      rintro ⟨s₁, hR₁, h₁⟩
      exact hR (MDReach.step hR₁ h₁ ht)
  · intro t ht
    by_cases hB : t ∈ B
    · obtain ⟨s₁, hR₁, h₁⟩ := hB
      exact ⟨s₁, Or.inl ⟨h₁, hR₁⟩⟩
    · obtain ⟨s, hs⟩ := hC₂ t ht
      exact ⟨s, Or.inr ⟨⟨hs, ht⟩, hB⟩⟩

/-- **Mendelsohn–Dulmage Theorem** (`CoversSet` form): if `M₁` is a matching in `G` covering
`Sum.inl '' S'` and `M₂` is a matching in `G` covering `Sum.inr '' T'`, then there exists a
matching `M ⊆ M₁ ∪ M₂` in `G` covering `(Sum.inl '' S') ∪ (Sum.inr '' T')`. -/
theorem exists_isMatching_coversSet_union {G : BipartiteGraph S T}
    {S' : Set S} {T' : Set T} {M₁ M₂ : Set (S × T)}
    (hM₁ : G.IsMatching M₁) (hC₁ : CoversSet M₁ (Sum.inl '' S'))
    (hM₂ : G.IsMatching M₂) (hC₂ : CoversSet M₂ (Sum.inr '' T')) :
    ∃ M ⊆ M₁ ∪ M₂, G.IsMatching M ∧ CoversSet M ((Sum.inl '' S') ∪ (Sum.inr '' T')) := by
  simpa using exists_isMatching_coversTop_coversBot hM₁ ((coversSet_image_inl_iff M₁ S').mp hC₁)
    hM₂ ((coversSet_image_inr_iff M₂ T').mp hC₂)

/-- Simultaneous-covering criterion (Mendelsohn–Dulmage): `G` admits a matching covering both `S'`
on the top and `T'` on the bottom if and only if `G` admits a matching covering `S'` on the top
and a matching covering `T'` on the bottom. -/
theorem exists_isMatching_coversTop_coversBot_iff (G : BipartiteGraph S T)
    (S' : Set S) (T' : Set T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M S' ∧ CoversBot M T') ↔
      (∃ M₁ : Set (S × T), G.IsMatching M₁ ∧ CoversTop M₁ S') ∧
        (∃ M₂ : Set (S × T), G.IsMatching M₂ ∧ CoversBot M₂ T') := by
  refine ⟨fun ⟨M, hM, hT, hB⟩ ↦ ⟨⟨M, hM, hT⟩, ⟨M, hM, hB⟩⟩, ?_⟩
  rintro ⟨⟨M₁, hM₁, hT⟩, ⟨M₂, hM₂, hB⟩⟩
  obtain ⟨M, _, hM⟩ := exists_isMatching_coversTop_coversBot hM₁ hT hM₂ hB
  exact ⟨M, hM⟩

/-- Functional corollary of the Mendelsohn–Dulmage theorem: injective neighbor selections
`φ : S' → T` and `ψ : T' → S` imply the existence of a matching in `G` covering `S'` on the top
and `T'` on the bottom. -/
theorem exists_isMatching_coversTop_coversBot_of_injective {G : BipartiteGraph S T}
    {S' : Set S} {T' : Set T} {φ : S' → T} (hφ_inj : Function.Injective φ)
    (hφ_adj : ∀ s : S', G.Adj s.val (φ s)) {ψ : T' → S} (hψ_inj : Function.Injective ψ)
    (hψ_adj : ∀ t : T', G.Adj (ψ t) t.val) :
    ∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M S' ∧ CoversBot M T' := by
  obtain ⟨M₁, hM₁, hC₁⟩ := (exists_isMatching_coversTop_iff G S').mpr ⟨φ, hφ_inj, hφ_adj⟩
  obtain ⟨M₂, hM₂, hC₂⟩ := (exists_isMatching_coversBot_iff G T').mpr ⟨ψ, hψ_inj, hψ_adj⟩
  obtain ⟨M, _, hM⟩ := exists_isMatching_coversTop_coversBot hM₁ hC₁ hM₂ hC₂
  exact ⟨M, hM⟩

/-- Functional equivalence for Mendelsohn–Dulmage subset covering: `G` admits a matching covering
`S'` on the top and `T'` on the bottom if and only if there exist injective neighbor selections
`φ : S' → T` and `ψ : T' → S`. -/
theorem exists_isMatching_coversTop_coversBot_iff_exists_injective (G : BipartiteGraph S T)
    (S' : Set S) (T' : Set T) :
    (∃ M : Set (S × T), G.IsMatching M ∧ CoversTop M S' ∧ CoversBot M T') ↔
      (∃ φ : S' → T, Function.Injective φ ∧ ∀ s : S', G.Adj s.val (φ s)) ∧
        (∃ ψ : T' → S, Function.Injective ψ ∧ ∀ t : T', G.Adj (ψ t) t.val) := by
  rw [exists_isMatching_coversTop_coversBot_iff, exists_isMatching_coversTop_iff,
    exists_isMatching_coversBot_iff]

end MendelsohnDulmage

/-! ### Proper-Subset Non-Vacuity Witnesses on `natShiftBipartiteGraph` -/

section NatShiftWitness

private lemma not_mem_natShiftForwardMatching_zero (m : ℕ) :
    (m, 0) ∉ natShiftForwardMatching := by
  rintro ⟨k, hk⟩
  simp only [Prod.mk.injEq] at hk
  omega

private lemma not_mem_natShiftBackwardMatching_zero (n : ℕ) :
    (0, n) ∉ natShiftBackwardMatching := by
  rintro ⟨k, hk⟩
  simp only [Prod.mk.injEq] at hk
  omega

/-- Proper-subset non-vacuity witness for `exists_isMatching_coversTop_coversBot` on
`natShiftBipartiteGraph` at `S' = {0}` and `T' = {0}`: neither `natShiftForwardMatching` nor
`natShiftBackwardMatching` covers both subsets, yet their union contains a matching covering
`{0}` on the top and `{0}` on the bottom. -/
theorem exists_isMatching_coversTop_coversBot_natShift_singleton_zero :
    ({0} : Set ℕ) ≠ Set.univ ∧
      ¬ CoversBot natShiftForwardMatching ({0} : Set ℕ) ∧
      ¬ CoversTop natShiftBackwardMatching ({0} : Set ℕ) ∧
      ∃ M ⊆ natShiftForwardMatching ∪ natShiftBackwardMatching,
        natShiftBipartiteGraph.IsMatching M ∧ CoversTop M ({0} : Set ℕ) ∧
          CoversBot M ({0} : Set ℕ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h ▸ trivial
    simp at h1
  · intro h
    obtain ⟨m, hm⟩ := h 0 rfl
    exact not_mem_natShiftForwardMatching_zero m hm
  · intro h
    obtain ⟨n, hn⟩ := h 0 rfl
    exact not_mem_natShiftBackwardMatching_zero n hn
  · exact exists_isMatching_coversTop_coversBot
      isMatching_natShiftForwardMatching
      (coversTop_natShiftForwardMatching.mono Set.Subset.rfl (Set.subset_univ _))
      isMatching_natShiftBackwardMatching
      (coversBot_natShiftBackwardMatching.mono Set.Subset.rfl (Set.subset_univ _))

/-- Infinite proper-subset non-vacuity witness for `exists_isMatching_coversTop_coversBot` on
`natShiftBipartiteGraph` with `S' = T' = {n : ℕ | Even n}`: both subsets are infinite proper
subsets of `ℕ`, neither `natShiftForwardMatching` nor `natShiftBackwardMatching` covers both,
yet their union contains a matching covering `{n : ℕ | Even n}` on both sides. -/
theorem exists_isMatching_coversTop_coversBot_natShift_even :
    ({n : ℕ | Even n} : Set ℕ) ≠ Set.univ ∧
      ({n : ℕ | Even n} : Set ℕ).Infinite ∧
      ¬ CoversBot natShiftForwardMatching {n : ℕ | Even n} ∧
      ¬ CoversTop natShiftBackwardMatching {n : ℕ | Even n} ∧
      ∃ M ⊆ natShiftForwardMatching ∪ natShiftBackwardMatching,
        natShiftBipartiteGraph.IsMatching M ∧ CoversTop M {n : ℕ | Even n} ∧
          CoversBot M {n : ℕ | Even n} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) := h ▸ trivial
    exact Nat.not_even_one h1
  · refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k)
      (fun a b (h : 2 * a = 2 * b) ↦ by omega) (fun k ↦ ⟨k, Nat.two_mul k⟩)
  · intro h
    obtain ⟨m, hm⟩ := h 0 Even.zero
    exact not_mem_natShiftForwardMatching_zero m hm
  · intro h
    obtain ⟨n, hn⟩ := h 0 Even.zero
    exact not_mem_natShiftBackwardMatching_zero n hn
  · exact exists_isMatching_coversTop_coversBot
      isMatching_natShiftForwardMatching
      (coversTop_natShiftForwardMatching.mono Set.Subset.rfl (Set.subset_univ _))
      isMatching_natShiftBackwardMatching
      (coversBot_natShiftBackwardMatching.mono Set.Subset.rfl (Set.subset_univ _))

end NatShiftWitness

end BipartiteGraph
