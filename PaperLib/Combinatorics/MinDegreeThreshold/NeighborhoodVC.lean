module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.SetFamily.Trace
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs

/-!
# Neighborhood VC-Dimension, Maximal `H`-Free Graphs, and Decomposition Families

This module develops the combinatorial building blocks underlying minimum-degree thresholds of
`H`-free graphs:
1. Neighborhood set systems `SimpleGraph.neighborFamily` and graph VC-dimension `SimpleGraph.vcDim`
   on finite simple graphs, including isomorphism invariance, blow-up cardinality and VC-dimension
   bounds (`IsBlowup.card_neighborFamily_le`, `IsBlowup.vcDim_le_card`), and Andrásfai-graph
   neighborhood counts (`card_neighborFamily_andrasfaiGraph`).
2. Spanning-maximal `H`-free graphs `SimpleGraph.IsMaximalFree`, edge completion counts
   `SimpleGraph.completionCount` (with the exact `6`-fold common-neighbor formula for `K_3` and
   maximal `K_3`-freeness of Andrásfai graphs), forbidden graph families `SimpleGraph.FamilyFree`,
   odd-cycle families `SimpleGraph.oddCycleFamily`, complete tripartite graphs
   `SimpleGraph.completeTripartiteGraph`, and bipartite decomposition families
   `SimpleGraph.IsInDecompositionFamily` / `SimpleGraph.HasForestInDecompositionFamily`.

## Main declarations

- `SimpleGraph.neighborFamily`, `SimpleGraph.vcDim`: neighborhood set system and VC-dimension of a
  finite simple graph, together with `vcDim_le_iff`, `vcDim_eq_of_iso`,
  `IsBlowup.card_neighborFamily_le`, `IsBlowup.vcDim_le_card`, `vcDim_bot_fin`, and
  `vcDim_top_fin_two`.
- `SimpleGraph.IsMaximalFree`, `SimpleGraph.exists_le_isMaximalFree`,
  `SimpleGraph.completionCount`, `SimpleGraph.completionCount_top_fin_three_eq`,
  `SimpleGraph.isMaximalFree_top_fin_three_andrasfaiGraph`,
  `SimpleGraph.card_neighborFamily_andrasfaiGraph`.
- `SimpleGraph.FamilyFree`, `SimpleGraph.oddCycleFamily`, `SimpleGraph.completeTripartiteGraph`,
  `SimpleGraph.completeTripartiteGraphEmb`, `SimpleGraph.IsInDecompositionFamily`,
  `SimpleGraph.HasForestInDecompositionFamily`.

## References

* Édouard Bonnet, Florent Foucaud, Tuomo Lehtilä, Aline Parreau, *Neighbourhood complexity of
  graphs of bounded twin-width*, arXiv:2301.04217 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Graph Neighborhood Set System and VC-Dimension -/

section NeighborFamily

variable {V W : Type*}

/-- The neighborhood set system `𝒩(G) = {G.neighborFinset v | v : V}` of a finite simple graph `G`
on `V`. -/
def neighborFamily [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset V) :=
  Finset.univ.image fun v ↦ G.neighborFinset v

/-- Definitional unfolding of `SimpleGraph.neighborFamily`. -/
theorem neighborFamily_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.neighborFamily = Finset.univ.image fun v ↦ G.neighborFinset v :=
  rfl

@[simp, grind =]
theorem mem_neighborFamily [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} :
    S ∈ G.neighborFamily ↔ ∃ v : V, G.neighborFinset v = S := by
  simp [neighborFamily]

/-- The neighborhood set system of `G` has at most `Fintype.card V` sets. -/
theorem card_neighborFamily_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : #G.neighborFamily ≤ Fintype.card V :=
  Finset.card_image_le.trans_eq Finset.card_univ

/-- On a nonempty vertex set, `G.neighborFamily` is nonempty. -/
theorem neighborFamily_nonempty [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.neighborFamily.Nonempty :=
  Finset.univ_nonempty.image _

@[simp]
theorem neighborFamily_eq_empty_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.neighborFamily = ∅ ↔ IsEmpty V := by
  simp [neighborFamily, Finset.univ_eq_empty_iff]

/-- The Vapnik–Chervonenkis dimension `VC(G)` of a finite simple graph `G`, defined as the
VC-dimension of its neighborhood set system `G.neighborFamily` (independent of decidability
instances). -/
noncomputable def vcDim [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  G.neighborFamily.vcDim

/-- Definitional unfolding of `SimpleGraph.vcDim`. -/
theorem vcDim_def [Fintype V] (G : SimpleGraph V) :
    G.vcDim =
      (let _ : DecidableEq V := Classical.decEq V
       let _ : DecidableRel G.Adj := Classical.decRel G.Adj
       G.neighborFamily.vcDim) :=
  rfl

/-- For any `[DecidableEq V]` and `[DecidableRel G.Adj]` instances, `G.vcDim` coincides with
`G.neighborFamily.vcDim`. -/
theorem vcDim_eq_neighborFamily_vcDim [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.vcDim = G.neighborFamily.vcDim := by
  rw [vcDim_def]
  have hfam :
      @neighborFamily V _ (Classical.decEq V) G (Classical.decRel G.Adj) =
        @neighborFamily V _ _ G _ := by
    ext S
    simp only [@mem_neighborFamily V _ (Classical.decEq V) G (Classical.decRel G.Adj),
      @mem_neighborFamily V _ _ G _]
    exact exists_congr fun v ↦ by simp only [Finset.ext_iff, mem_neighborFinset]
  have hshat :
      ∀ s : Finset V,
        @Finset.Shatters V (Classical.decEq V) G.neighborFamily s ↔ G.neighborFamily.Shatters s :=
    fun s ↦ ⟨fun h t ht ↦ by
      obtain ⟨u, hu, hsu⟩ := h ht
      exact ⟨u, hu, by ext x; simpa using Finset.ext_iff.mp hsu x⟩, fun h t ht ↦ by
      obtain ⟨u, hu, hsu⟩ := h ht
      exact ⟨u, hu, by ext x; simpa using Finset.ext_iff.mp hsu x⟩⟩
  have hshatterer :
      @Finset.shatterer V (Classical.decEq V) G.neighborFamily = G.neighborFamily.shatterer := by
    ext s
    rw [@Finset.mem_shatterer V (Classical.decEq V), Finset.mem_shatterer, hshat]
  change @Finset.vcDim V (Classical.decEq V)
    (@neighborFamily V _ (Classical.decEq V) G (Classical.decRel G.Adj)) = G.neighborFamily.vcDim
  rw [hfam]
  change (@Finset.shatterer V (Classical.decEq V) G.neighborFamily).sup Finset.card =
    G.neighborFamily.shatterer.sup Finset.card
  rw [hshatterer]

/-- The VC-dimension of a graph on an empty vertex type is `0`. -/
@[simp]
theorem vcDim_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) : G.vcDim = 0 := by
  classical
  rw [vcDim_eq_neighborFamily_vcDim, (neighborFamily_eq_empty_iff G).mpr ‹IsEmpty V›,
    Finset.vcDim_empty]

/-- The VC-dimension of the empty graph `⊥` is `0`. -/
@[simp]
theorem vcDim_bot [Fintype V] : (⊥ : SimpleGraph V).vcDim = 0 := by
  classical
  cases isEmpty_or_nonempty V
  · exact vcDim_of_isEmpty ⊥
  · rw [vcDim_eq_neighborFamily_vcDim]
    have hfam : (⊥ : SimpleGraph V).neighborFamily = {∅} := by ext S; simp [eq_comm]
    rw [hfam, Finset.vcDim_singleton]

/-- The VC-dimension of any finite graph `G` on `V` is at most `Fintype.card V`. -/
theorem vcDim_le_card [Fintype V] (G : SimpleGraph V) : G.vcDim ≤ Fintype.card V := by
  classical
  rw [vcDim_eq_neighborFamily_vcDim, ← Finset.trace_univ G.neighborFamily]
  simpa using Finset.vcDim_trace_le_card G.neighborFamily Finset.univ

private lemma vcDim_finset_le_iff {α : Type*} [DecidableEq α] {𝒜 : Finset (Finset α)} {d : ℕ} :
    𝒜.vcDim ≤ d ↔ ∀ S, 𝒜.Shatters S → #S ≤ d := by
  refine ⟨fun h S hS ↦ hS.card_le_vcDim.trans h, fun h ↦ ?_⟩
  rcases 𝒜.eq_empty_or_nonempty with rfl | hne
  · simp
  · obtain ⟨S, hScard, hS⟩ := Finset.exists_shatters_card_eq_vcDim hne
    exact hScard ▸ h S hS

/-- Upper-bound characterization of `G.vcDim`: `G.vcDim ≤ d` iff every shattered vertex subset of
`G.neighborFamily` has cardinality at most `d`. -/
theorem vcDim_le_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} :
    G.vcDim ≤ d ↔ ∀ S, G.neighborFamily.Shatters S → #S ≤ d := by
  rw [vcDim_eq_neighborFamily_vcDim, vcDim_finset_le_iff]

/-- The VC-dimension of a complete graph `⊤` is at most `1`. -/
theorem vcDim_top_le_one [Fintype V] : (⊤ : SimpleGraph V).vcDim ≤ 1 := by
  classical
  rw [vcDim_le_iff]
  intro S hS
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
  obtain ⟨A, hA, hTA⟩ := (hS.mono_right hTS) (Finset.empty_subset T)
  obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hA
  have hsub : T ⊆ {v} := fun x hx ↦ by
    rw [Finset.mem_singleton]
    by_contra hxv
    have hxmem : x ∈ T ∩ (⊤ : SimpleGraph V).neighborFinset v :=
      Finset.mem_inter.mpr ⟨hx, (mem_neighborFinset _ v x).mpr (Ne.symm hxv)⟩
    exact Finset.notMem_empty x (hTA ▸ hxmem)
  have hle : #T ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

private lemma vcDim_neighborFamily_le_of_iso {U₁ U₂ : Type*} [Fintype U₁] [DecidableEq U₁]
    [Fintype U₂] [DecidableEq U₂] {K₁ : SimpleGraph U₁} [DecidableRel K₁.Adj]
    {K₂ : SimpleGraph U₂} [DecidableRel K₂.Adj] (f : K₁ ≃g K₂) :
    K₁.neighborFamily.vcDim ≤ K₂.neighborFamily.vcDim := by
  rw [vcDim_finset_le_iff]
  intro S hS
  let φ : U₁ ↪ U₂ := f.toEquiv.toEmbedding
  let ψ : U₂ ↪ U₁ := f.symm.toEquiv.toEmbedding
  have hshat : K₂.neighborFamily.Shatters (S.map φ) := fun T hT ↦ by
    have hpre : T.map ψ ⊆ S := fun x hx ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp (hT hy)
      change f.symm (f z) ∈ S
      rwa [f.symm_apply_apply]
    obtain ⟨A, hA, hSA⟩ := hS hpre
    obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hA
    refine ⟨K₂.neighborFinset (f v), mem_neighborFamily.mpr ⟨f v, rfl⟩, ?_⟩
    ext w
    simp only [Finset.mem_inter, Finset.mem_map, mem_neighborFinset]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hadj⟩
      have huT : u ∈ T.map ψ := by
        rw [← hSA]
        exact Finset.mem_inter.mpr ⟨hu, (K₁.mem_neighborFinset v u).mpr (f.map_rel_iff.mp hadj)⟩
      obtain ⟨w', hw', hw'eq⟩ := Finset.mem_map.mp huT
      have hfw : f u = w' := by change f.symm w' = u at hw'eq; rw [← hw'eq, f.apply_symm_apply]
      exact hfw ▸ hw'
    · intro hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (hT hw)
      refine ⟨⟨u, hu, rfl⟩, f.map_rel_iff.mpr ?_⟩
      have hu_mem : u ∈ S ∩ K₁.neighborFinset v :=
        hSA ▸ Finset.mem_map.mpr ⟨f u, hw, f.symm_apply_apply u⟩
      exact (K₁.mem_neighborFinset v u).mp (Finset.mem_inter.mp hu_mem).2
  exact (Finset.card_map φ) ▸ hshat.card_le_vcDim

/-- Isomorphic finite graphs have equal VC-dimension. -/
theorem vcDim_eq_of_iso [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.vcDim = H.vcDim := by
  classical
  rw [vcDim_eq_neighborFamily_vcDim, vcDim_eq_neighborFamily_vcDim]
  exact le_antisymm (vcDim_neighborFamily_le_of_iso e) (vcDim_neighborFamily_le_of_iso e.symm)

/-- If `G` is a blow-up of a finite graph `F` on `W`, then `#G.neighborFamily ≤ Fintype.card W`. -/
theorem IsBlowup.card_neighborFamily_le [Fintype V] [DecidableEq V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {F : SimpleGraph W}
    (h : PaperLib.SimpleGraph.IsBlowup G F) :
    #G.neighborFamily ≤ Fintype.card W := by
  classical
  obtain ⟨f, hf⟩ := PaperLib.SimpleGraph.isBlowup_iff.mp h
  have hsub : G.neighborFamily ⊆ Finset.univ.image
      (fun w : W ↦ Finset.univ.filter fun u : V ↦ F.Adj w (f u)) := by
    intro S hS
    obtain ⟨v, rfl⟩ := mem_neighborFamily.mp hS
    exact Finset.mem_image.mpr ⟨f v, Finset.mem_univ _, by ext u; simp [hf.adj_iff v u]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)

/-- If `G` is a blow-up of a finite graph `F` on `W`, then `G.vcDim ≤ Fintype.card W`
(in fact `2 ^ G.vcDim ≤ Fintype.card W` whenever `V` is nonempty). -/
theorem IsBlowup.vcDim_le_card [Fintype V] [Fintype W] {G : SimpleGraph V} {F : SimpleGraph W}
    (h : PaperLib.SimpleGraph.IsBlowup G F) : G.vcDim ≤ Fintype.card W := by
  classical
  cases isEmpty_or_nonempty V
  · simp
  · rw [vcDim_eq_neighborFamily_vcDim]
    obtain ⟨S, hScard, hSshat⟩ :=
      Finset.exists_shatters_card_eq_vcDim (neighborFamily_nonempty G)
    have h2 : 2 ^ #S ≤ #G.neighborFamily :=
      (Finset.shatters_iff_card_trace_eq.mp hSshat) ▸ Finset.card_trace_le_card G.neighborFamily S
    calc
      G.neighborFamily.vcDim = #S := hScard.symm
      _ ≤ 2 ^ #S := Nat.lt_two_pow_self.le
      _ ≤ #G.neighborFamily := h2
      _ ≤ Fintype.card W := IsBlowup.card_neighborFamily_le h

/-- Non-vacuity witness: the empty graph on `Fin n` has VC-dimension `0`. -/
theorem vcDim_bot_fin (n : ℕ) : (⊥ : SimpleGraph (Fin n)).vcDim = 0 :=
  vcDim_bot

/-- Positive non-vacuity witness: `K_2` (`⊤` on `Fin 2`) has VC-dimension `1`. -/
theorem vcDim_top_fin_two : (⊤ : SimpleGraph (Fin 2)).vcDim = 1 := by
  apply le_antisymm vcDim_top_le_one
  rw [vcDim_eq_neighborFamily_vcDim]
  have hshat : (⊤ : SimpleGraph (Fin 2)).neighborFamily.Shatters {(0 : Fin 2)} := fun T hT ↦ by
    rcases Finset.subset_singleton_iff.mp hT with rfl | rfl
    · exact ⟨(⊤ : SimpleGraph (Fin 2)).neighborFinset 0, mem_neighborFamily.mpr ⟨0, rfl⟩, by decide⟩
    · exact ⟨(⊤ : SimpleGraph (Fin 2)).neighborFinset 1, mem_neighborFamily.mpr ⟨1, rfl⟩, by decide⟩
  simpa using hshat.card_le_vcDim

end NeighborFamily

/-! ### 2. Maximal `H`-Free Graphs, Completion Count, Families, Tripartite Graphs, and
Decomposition Family -/

section MaximalFreeAndFamilies

variable {U V W : Type*}

/-- A simple graph `G` on `V` is *maximal `H`-free* if `G` is `H`-free and maximal with respect
to the spanning-subgraph order among `H`-free graphs on `V`. -/
def IsMaximalFree (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  Maximal (fun K : SimpleGraph V ↦ H.Free K) G

/-- Definitional unfolding of `SimpleGraph.IsMaximalFree`. -/
theorem isMaximalFree_def (H : SimpleGraph W) (G : SimpleGraph V) :
    H.IsMaximalFree G = Maximal (fun K : SimpleGraph V ↦ H.Free K) G :=
  rfl

@[simp, grind =]
theorem isMaximalFree_iff {H : SimpleGraph W} {G : SimpleGraph V} :
    H.IsMaximalFree G ↔ Maximal (fun K : SimpleGraph V ↦ H.Free K) G :=
  Iff.rfl

/-- `G` is maximal `H`-free if and only if `G` is `H`-free and adding any missing edge between
distinct non-adjacent vertices destroys `H`-freeness. -/
theorem isMaximalFree_iff_forall_not_adj {H : SimpleGraph W} {G : SimpleGraph V} :
    H.IsMaximalFree G ↔
      H.Free G ∧
        ∀ u v : V, u ≠ v → ¬ G.Adj u v → ¬ H.Free (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  rw [isMaximalFree_iff, maximal_iff_forall_gt]
  refine and_congr_right fun _ ↦ ⟨fun hmax u v hne hnadj ↦ ?_, fun h K hlt hKfree ↦ ?_⟩
  · refine hmax (lt_of_le_of_ne le_sup_left fun heq ↦ hnadj ?_)
    exact heq ▸ (Or.inr (by simp [hne]) : (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}).Adj u v)
  · obtain ⟨u, v, hKuv, hGuv⟩ : ∃ u v : V, K.Adj u v ∧ ¬ G.Adj u v := by
      by_contra hall; push Not at hall; exact hlt.not_ge fun u v huv ↦ hall u v huv
    have hle : G ⊔ SimpleGraph.fromEdgeSet {s(u, v)} ≤ K :=
      sup_le hlt.le fun x y hxy ↦ by
        rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hxy
        rcases hxy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hKuv
        · exact hKuv.symm
    exact hKfree ((not_free.mp (h u v hKuv.ne hGuv)).mono_right hle)

/-- Every finite `H`-free graph on `V` extends to a spanning maximal `H`-free graph on `V`. -/
theorem exists_le_isMaximalFree [Finite V] {H : SimpleGraph W} {G : SimpleGraph V}
    (hG : H.Free G) : ∃ G' : SimpleGraph V, G ≤ G' ∧ H.IsMaximalFree G' :=
  Finite.exists_le_maximal hG

private lemma isMaximalFree_imp {A A' B B' : Type*} {F : SimpleGraph A} {F' : SimpleGraph A'}
    {K : SimpleGraph B} {K' : SimpleGraph B'} (fF : F ≃g F') (fK : K ≃g K')
    (hmax : F.IsMaximalFree K) : F'.IsMaximalFree K' := by
  rw [isMaximalFree_iff_forall_not_adj] at hmax ⊢
  refine ⟨(free_congr fF fK).mp hmax.1, fun u v hne hnadj hfree' ↦ ?_⟩
  have hnadjK : ¬ K.Adj (fK.symm u) (fK.symm v) := by simpa [fK.symm.map_rel_iff] using hnadj
  have hiso :
      K ⊔ SimpleGraph.fromEdgeSet {s(fK.symm u, fK.symm v)} ≃g
        K' ⊔ SimpleGraph.fromEdgeSet {s(u, v)} :=
    { toEquiv := fK.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        simp only [RelIso.coe_fn_toEquiv, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff, ne_eq, fK.map_rel_iff, fK.injective.eq_iff]
        refine or_congr_right (and_congr_left fun _ ↦ ⟨?_, ?_⟩)
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact Or.inl ⟨(fK.symm_apply_eq.mpr h1.symm).symm, (fK.symm_apply_eq.mpr h2.symm).symm⟩
          · exact Or.inr ⟨(fK.symm_apply_eq.mpr h1.symm).symm, (fK.symm_apply_eq.mpr h2.symm).symm⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl ⟨fK.apply_symm_apply u, fK.apply_symm_apply v⟩
          · exact Or.inr ⟨fK.apply_symm_apply v, fK.apply_symm_apply u⟩ }
  exact hmax.2 (fK.symm u) (fK.symm v) (fK.symm.injective.ne hne) hnadjK
    ((free_congr fF hiso).mpr hfree')

/-- Isomorphism invariance of `IsMaximalFree` in both the forbidden graph `H` and host graph `G`. -/
theorem isMaximalFree_congr {V' W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    {G : SimpleGraph V} {G' : SimpleGraph V'} (eH : H ≃g H') (eG : G ≃g G') :
    H.IsMaximalFree G ↔ H'.IsMaximalFree G' :=
  ⟨isMaximalFree_imp eH eG, isMaximalFree_imp eH.symm eG.symm⟩

/-- Positive non-vacuity witness: `K_2` (`⊤` on `Fin 2`) is maximal `K_3`-free. -/
theorem isMaximalFree_top_fin_three_top_fin_two :
    (⊤ : SimpleGraph (Fin 3)).IsMaximalFree (⊤ : SimpleGraph (Fin 2)) := by
  rw [isMaximalFree_iff_forall_not_adj]
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun _ _ hne hnadj ↦ (hnadj hne).elim⟩
  have hcard := Fintype.card_le_of_injective φ φ.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- Negative non-vacuity witness: the empty graph `⊥` on `Fin 2` is not maximal `K_3`-free. -/
theorem not_isMaximalFree_top_fin_three_bot_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsMaximalFree (⊥ : SimpleGraph (Fin 2)) := by
  rw [isMaximalFree_iff_forall_not_adj]
  rintro ⟨_, hmax⟩
  refine hmax 0 1 (by decide) (by simp) fun ⟨φ⟩ ↦ ?_
  have hcard := Fintype.card_le_of_injective φ φ.injective
  simp only [Fintype.card_fin] at hcard; omega

/-- The labeled completion count `comp_H^G(u, v)`: the number of labeled copies `φ` of `H` in
`G ⊔ fromEdgeSet {s(u, v)}` that are not copies of `H` in `G` itself (i.e., that genuinely use
the added edge `{u, v}`). -/
noncomputable def completionCount (H : SimpleGraph W) (G : SimpleGraph V) (u v : V) : ℕ :=
  Nat.card {φ : H.Copy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) //
    ¬ ∀ x y, H.Adj x y → G.Adj (φ x) (φ y)}

/-- Definitional unfolding of `SimpleGraph.completionCount`. -/
theorem completionCount_def (H : SimpleGraph W) (G : SimpleGraph V) (u v : V) :
    completionCount H G u v =
      Nat.card {φ : H.Copy (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) //
        ¬ ∀ x y, H.Adj x y → G.Adj (φ x) (φ y)} :=
  rfl

/-- When `G` is `H`-free, `0 < completionCount H G u v` holds if and only if adding the edge
`{u, v}` creates at least one copy of `H`. -/
theorem completionCount_pos_iff_isContained [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} (hfree : H.Free G) {u v : V} :
    0 < completionCount H G u v ↔ H ⊑ (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Fintype V := Fintype.ofFinite V
  let K := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  have hfin : Finite {φ : H.Copy K // ¬ ∀ x y, H.Adj x y → G.Adj (φ x) (φ y)} := by
    have : Fintype {f : H →g K // Function.Injective f} := Subtype.fintype _
    have : Fintype (H.Copy K) := inferInstance
    exact Subtype.finite
  rw [completionCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨φ, _⟩, _⟩ ↦ ⟨φ⟩,
    fun ⟨φ⟩ ↦ ⟨⟨φ, fun hall ↦ hfree ⟨⟨⟨φ, fun {x y} hxy ↦ hall x y hxy⟩, φ.injective⟩⟩⟩, hfin⟩⟩

/-- On finite graphs, `G` is maximal `H`-free if and only if `G` is `H`-free and every non-edge
between distinct vertices has positive completion count `0 < completionCount H G u v`. -/
theorem isMaximalFree_iff_forall_completionCount_pos [Finite W] [Finite V] {H : SimpleGraph W}
    {G : SimpleGraph V} :
    H.IsMaximalFree G ↔
      H.Free G ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v → 0 < completionCount H G u v := by
  rw [isMaximalFree_iff_forall_not_adj]
  refine and_congr_right fun hfree ↦ forall₂_congr fun u v ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  rw [not_free, completionCount_pos_iff_isContained hfree]

private lemma card_valid_triples :
    Fintype.card {t : Fin 3 × Fin 3 × Fin 3 //
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2} = 6 := by
  decide

/-- Exact formula for triangle completions: for distinct non-adjacent vertices `u, v` in `G`,
the labeled completion count of `K_3` (`⊤ : SimpleGraph (Fin 3)`) upon adding `{u, v}` equals
`6 * #(G.neighborFinset u ∩ G.neighborFinset v)`. -/
theorem completionCount_top_fin_three_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    completionCount (⊤ : SimpleGraph (Fin 3)) G u v =
      6 * #(G.neighborFinset u ∩ G.neighborFinset v) := by
  classical
  let K := G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}
  let S := {φ : (⊤ : SimpleGraph (Fin 3)).Copy K //
    ¬ ∀ x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj x y → G.Adj (φ x) (φ y)}
  let C := G.neighborFinset u ∩ G.neighborFinset v
  let T := {t : Fin 3 × Fin 3 × Fin 3 // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}
  let mkFun : T × C → (Fin 3 → V) := fun ⟨⟨(a₀, a₁, _), _⟩, w⟩ i ↦
    if i = a₀ then u else if i = a₁ then v else w.val
  have hmk_val : ∀ (t : T) (w : C),
      mkFun (t, w) t.val.1 = u ∧ mkFun (t, w) t.val.2.1 = v ∧ mkFun (t, w) t.val.2.2 = w.val := by
    rintro ⟨⟨a₀, a₁, a₂⟩, ha01, ha02, ha12⟩ ⟨w, _⟩
    exact ⟨by simp [mkFun], by simp [mkFun, ha01.symm], by simp [mkFun, ha02.symm, ha12.symm]⟩
  have hcover : ∀ (t : T) (i : Fin 3), i = t.val.1 ∨ i = t.val.2.1 ∨ i = t.val.2.2 := by
    rintro ⟨⟨a₀, a₁, a₂⟩, ha01, ha02, ha12⟩ i
    revert ha01 ha02 ha12; fin_cases a₀ <;> fin_cases a₁ <;> fin_cases a₂ <;> fin_cases i <;> decide
  have hne_uv : ∀ w : C, w.val ≠ u ∧ w.val ≠ v := fun ⟨w, hw⟩ ↦
    ⟨fun h ↦ G.loopless.irrefl u (h ▸ (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1),
     fun h ↦ G.loopless.irrefl v (h ▸ (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).2)⟩
  have hmk_inj : ∀ p : T × C, Function.Injective (mkFun p) := by
    rintro ⟨t, w⟩ i j hij
    obtain ⟨hwu, hwv⟩ := hne_uv w
    obtain ⟨hv0, hv1, hv2⟩ := hmk_val t w
    rcases hcover t i with rfl | rfl | rfl <;> rcases hcover t j with rfl | rfl | rfl
    all_goals first | rfl | (rw [hv0, hv1] at hij; exact (hne hij).elim) |
      (rw [hv0, hv2] at hij; exact (hwu hij.symm).elim) |
      (rw [hv1, hv0] at hij; exact (hne hij.symm).elim) |
      (rw [hv1, hv2] at hij; exact (hwv hij.symm).elim) |
      (rw [hv2, hv0] at hij; exact (hwu hij).elim) |
      (rw [hv2, hv1] at hij; exact (hwv hij).elim)
  have hmk_hom : ∀ p : T × C,
      ∀ {x y : Fin 3}, (⊤ : SimpleGraph (Fin 3)).Adj x y → K.Adj (mkFun p x) (mkFun p y) := by
    rintro ⟨t, ⟨w, hw⟩⟩ x y hxy
    have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp hw).1
    have hwv : G.Adj v w := (G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).2
    have huvK : K.Adj u v := Or.inr (by simp [hne])
    obtain ⟨hv0, hv1, hv2⟩ := hmk_val t ⟨w, hw⟩
    rcases hcover t x with rfl | rfl | rfl <;> rcases hcover t y with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | (rw [hv0, hv1]; exact huvK) |
      (rw [hv0, hv2]; exact Or.inl hwu) | (rw [hv1, hv0]; exact huvK.symm) |
      (rw [hv1, hv2]; exact Or.inl hwv) | (rw [hv2, hv0]; exact Or.inl hwu.symm) |
      (rw [hv2, hv1]; exact Or.inl hwv.symm)
  have hmk_notG : ∀ p : T × C,
      ¬ ∀ x y : Fin 3, (⊤ : SimpleGraph (Fin 3)).Adj x y → G.Adj (mkFun p x) (mkFun p y) := by
    rintro ⟨t, w⟩ hall
    obtain ⟨hv0, hv1, _⟩ := hmk_val t w
    have hG := hall t.val.1 t.val.2.1 t.property.1
    rw [hv0, hv1] at hG; exact hnadj hG
  let fwd : T × C → S := fun p ↦ ⟨⟨⟨mkFun p, fun hxy ↦ hmk_hom p hxy⟩, hmk_inj p⟩, hmk_notG p⟩
  have hfwd_bij : Function.Bijective fwd := by
    refine ⟨?_, ?_⟩
    · rintro ⟨t₁, w₁⟩ ⟨t₂, w₂⟩ heq
      have hfun : ∀ i : Fin 3, mkFun (t₁, w₁) i = mkFun (t₂, w₂) i :=
        fun i ↦ congrArg (fun s : S ↦ (s.val : Fin 3 → V) i) heq
      obtain ⟨hwu₂, hwv₂⟩ := hne_uv w₂
      obtain ⟨h10, h11, h12⟩ := hmk_val t₁ w₁
      obtain ⟨h20, h21, h22⟩ := hmk_val t₂ w₂
      have ha0 : t₁.val.1 = t₂.val.1 := by
        have hi := hfun t₁.val.1; rw [h10] at hi
        rcases hcover t₂ t₁.val.1 with h | h | h
        · exact h
        · rw [h, h21] at hi; exact (hne hi).elim
        · rw [h, h22] at hi; exact (hwu₂ hi.symm).elim
      have ha1 : t₁.val.2.1 = t₂.val.2.1 := by
        have hi := hfun t₁.val.2.1; rw [h11] at hi
        rcases hcover t₂ t₁.val.2.1 with h | h | h
        · rw [h, h20] at hi; exact (hne hi.symm).elim
        · exact h
        · rw [h, h22] at hi; exact (hwv₂ hi.symm).elim
      have ha2 : t₁.val.2.2 = t₂.val.2.2 := by
        rcases hcover t₂ t₁.val.2.2 with h | h | h
        · exact (t₁.property.2.1 (ha0.trans h.symm)).elim
        · exact (t₁.property.2.2 (ha1.trans h.symm)).elim
        · exact h
      have ht : t₁ = t₂ := Subtype.ext (Prod.ext ha0 (Prod.ext ha1 ha2))
      subst ht
      exact Prod.ext rfl (Subtype.ext (by have hi := hfun t₁.val.2.2; rwa [h12, h22] at hi))
    · rintro ⟨φ, hφ⟩
      push Not at hφ
      obtain ⟨i₀, i₁, hi01, hnG⟩ := hφ
      have huv_eq : (φ i₀ = u ∧ φ i₁ = v) ∨ (φ i₀ = v ∧ φ i₁ = u) := by
        rcases φ.toHom.map_rel hi01 with hG | hedge
        · exact (hnG hG).elim
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge; exact hedge.1
      obtain ⟨a₀, a₁, ha01, hφ0, hφ1⟩ : ∃ a₀ a₁ : Fin 3, a₀ ≠ a₁ ∧ φ a₀ = u ∧ φ a₁ = v := by
        rcases huv_eq with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · exact ⟨i₀, i₁, hi01, h0, h1⟩
        · exact ⟨i₁, i₀, hi01.symm, h1, h0⟩
      obtain ⟨a₂, ha02, ha12⟩ : ∃ a₂ : Fin 3, a₀ ≠ a₂ ∧ a₁ ≠ a₂ := by
        revert ha01; fin_cases a₀ <;> fin_cases a₁ <;> decide
      have hadj0 : G.Adj u (φ a₂) := by
        have hK : K.Adj (φ a₀) (φ a₂) := φ.toHom.map_rel ha02; rw [hφ0] at hK
        rcases hK with hG | hedge
        · exact hG
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
          rcases hedge.1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact ((hφ1 ▸ φ.injective.ne ha12.symm) h).elim
          · exact (hne h).elim
      have hadj1 : G.Adj v (φ a₂) := by
        have hK : K.Adj (φ a₁) (φ a₂) := φ.toHom.map_rel ha12; rw [hφ1] at hK
        rcases hK with hG | hedge
        · exact hG
        · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
          rcases hedge.1 with ⟨h, _⟩ | ⟨_, h⟩
          · exact (hne h.symm).elim
          · exact ((hφ0 ▸ φ.injective.ne ha02.symm) h).elim
      have hwC : φ a₂ ∈ C := Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u _).mpr hadj0, (G.mem_neighborFinset v _).mpr hadj1⟩
      let t : T := ⟨(a₀, a₁, a₂), ha01, ha02, ha12⟩
      refine ⟨(t, ⟨φ a₂, hwC⟩), ?_⟩
      ext j
      obtain ⟨hv0, hv1, hv2⟩ := hmk_val t ⟨φ a₂, hwC⟩
      change mkFun (t, ⟨φ a₂, hwC⟩) j = φ j
      rcases hcover t j with rfl | rfl | rfl
      · exact hv0.trans hφ0.symm
      · exact hv1.trans hφ1.symm
      · exact hv2
  rw [completionCount_def, Nat.card_congr (Equiv.ofBijective fwd hfwd_bij).symm, Nat.card_prod,
    Nat.card_eq_fintype_card, card_valid_triples, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For distinct non-adjacent vertices `u, v` in `G`, the triangle completion count
`completionCount (⊤ : SimpleGraph (Fin 3)) G u v` is positive if and only if `u` and `v` share at
least one common neighbor in `G`. -/
theorem completionCount_top_fin_three_pos_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    0 < completionCount (⊤ : SimpleGraph (Fin 3)) G u v ↔
      (G.neighborFinset u ∩ G.neighborFinset v).Nonempty := by
  rw [completionCount_top_fin_three_eq G hne hnadj, ← Finset.card_pos]; omega

/-- Every Andrásfai graph `Γ_d` (`d ≥ 1`) is maximal `K_3`-free: any two distinct non-adjacent
vertices share a common neighbor. -/
theorem isMaximalFree_top_fin_three_andrasfaiGraph {d : ℕ} (hd : 1 ≤ d) :
    (⊤ : SimpleGraph (Fin 3)).IsMaximalFree (PaperLib.SimpleGraph.andrasfaiGraph d) := by
  rw [isMaximalFree_iff_forall_completionCount_pos]
  refine ⟨cliqueFree_iff_free_top_fin.mp (PaperLib.SimpleGraph.cliqueFree_three_andrasfaiGraph d),
    fun u v hne hnadj ↦ ?_⟩
  rw [completionCount_top_fin_three_pos_iff (PaperLib.SimpleGraph.andrasfaiGraph d) hne hnadj]
  have hn : 0 < 3 * d - 1 := by omega
  have hmod_uv : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) < d ∨
      2 * d ≤ (v.val + (3 * d - 1) - u.val) % (3 * d - 1) := by
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj_iff_mod] at hnadj; omega
  have hcommon : ∀ a b : Fin (3 * d - 1),
      1 ≤ (b.val + (3 * d - 1) - a.val) % (3 * d - 1) →
      (b.val + (3 * d - 1) - a.val) % (3 * d - 1) ≤ d - 1 →
      ∃ w : Fin (3 * d - 1),
        (PaperLib.SimpleGraph.andrasfaiGraph d).Adj a w ∧
          (PaperLib.SimpleGraph.andrasfaiGraph d).Adj b w := by
    intro a b hr1 hr2
    let w : Fin (3 * d - 1) := ⟨(b.val + d) % (3 * d - 1), Nat.mod_lt _ hn⟩
    refine ⟨w, ?_, ?_⟩
    · rw [PaperLib.SimpleGraph.andrasfaiGraph_adj_iff_mod]
      have ha := a.isLt; have hb := b.isLt
      have hbw : (w.val + (3 * d - 1) - a.val) % (3 * d - 1) =
          (b.val + (3 * d - 1) - a.val) % (3 * d - 1) + d := by
        have h1 : (w.val + (3 * d - 1) - a.val) % (3 * d - 1) =
            ((b.val + (3 * d - 1) - a.val) % (3 * d - 1) + d) % (3 * d - 1) := by
          have hsub1 : (b.val + d) % (3 * d - 1) + (3 * d - 1) - a.val =
              (b.val + d) % (3 * d - 1) + ((3 * d - 1) - a.val) := by omega
          have hsub2 : b.val + (3 * d - 1) - a.val + d =
              (b.val + d) + ((3 * d - 1) - a.val) := by omega
          rw [show w.val = (b.val + d) % (3 * d - 1) from rfl, hsub1,
            Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hsub2, Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : d < 3 * d - 1)]
        rw [h1, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [PaperLib.SimpleGraph.andrasfaiGraph_adj_iff_mod]
      have hb := b.isLt
      have hbw : (w.val + (3 * d - 1) - b.val) % (3 * d - 1) = d := by
        have hsub1 : (b.val + d) % (3 * d - 1) + (3 * d - 1) - b.val =
            (b.val + d) % (3 * d - 1) + ((3 * d - 1) - b.val) := by omega
        have hsub2 : b.val + d + ((3 * d - 1) - b.val) = d + (3 * d - 1) := by omega
        rw [show w.val = (b.val + d) % (3 * d - 1) from rfl, hsub1,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub2, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
  have hu := u.isLt; have hv := v.isLt; have hval : u.val ≠ v.val := Fin.val_ne_of_ne hne
  have hrmod : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) ≠ 0 := by
    intro h0
    by_cases huv : u.val ≤ v.val
    · rw [show v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
    · rw [show v.val + (3 * d - 1) - u.val = 3 * d - 1 - (u.val - v.val) by omega,
        Nat.mod_eq_of_lt (by omega)] at h0; omega
  rcases hmod_uv with hlt | hge
  · obtain ⟨w, huw, hvw⟩ := hcommon u v (by omega) (by omega)
    exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huw,
      (mem_neighborFinset _ _ _).mpr hvw⟩⟩
  · have hvu_mod : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) =
        (3 * d - 1) - (v.val + (3 * d - 1) - u.val) % (3 * d - 1) := by
      by_cases huv : u.val ≤ v.val
      · have h1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = v.val - u.val := by
          rw [show v.val + (3 * d - 1) - u.val = (v.val - u.val) + (3 * d - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = 3 * d - 1 - (v.val - u.val) := by
          rw [show u.val + (3 * d - 1) - v.val = 3 * d - 1 - (v.val - u.val) by omega,
            Nat.mod_eq_of_lt (by omega)]
        omega
      · have h1 : (v.val + (3 * d - 1) - u.val) % (3 * d - 1) = 3 * d - 1 - (u.val - v.val) := by
          rw [show v.val + (3 * d - 1) - u.val = 3 * d - 1 - (u.val - v.val) by omega,
            Nat.mod_eq_of_lt (by omega)]
        have h2 : (u.val + (3 * d - 1) - v.val) % (3 * d - 1) = u.val - v.val := by
          rw [show u.val + (3 * d - 1) - v.val = (u.val - v.val) + (3 * d - 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hlt_n := Nat.mod_lt (v.val + (3 * d - 1) - u.val) hn
    obtain ⟨w, hvw, huw⟩ := hcommon v u (by omega) (by omega)
    exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr huw,
      (mem_neighborFinset _ _ _).mpr hvw⟩⟩

/-- For every `d ≥ 2`, all `3 * d - 1` vertices of `andrasfaiGraph d` have pairwise distinct
neighborhoods, so `#(andrasfaiGraph d).neighborFamily = 3 * d - 1`. -/
theorem card_neighborFamily_andrasfaiGraph {d : ℕ} (hd : 2 ≤ d) :
    #(PaperLib.SimpleGraph.andrasfaiGraph d).neighborFamily = 3 * d - 1 := by
  rw [neighborFamily_def, Finset.card_image_of_injective _ fun u v heq ↦ ?_, Finset.card_univ,
    Fintype.card_fin]
  have hn : 0 < 3 * d - 1 := by omega
  have hu := u.isLt; have hv := v.isLt
  have hshift : ∀ (k : ℕ) (hk1 : d ≤ k) (hk2 : k ≤ 2 * d - 1),
      d ≤ ((u.val + (3 * d - 1) - v.val) % (3 * d - 1) + k) % (3 * d - 1) ∧
      ((u.val + (3 * d - 1) - v.val) % (3 * d - 1) + k) % (3 * d - 1) ≤ 2 * d - 1 := by
    intro k hk1 hk2
    let w : Fin (3 * d - 1) := ⟨(u.val + k) % (3 * d - 1), Nat.mod_lt _ hn⟩
    have huw : (PaperLib.SimpleGraph.andrasfaiGraph d).Adj u w := by
      rw [PaperLib.SimpleGraph.andrasfaiGraph_adj_iff_mod]
      have hsub1 : (u.val + k) % (3 * d - 1) + (3 * d - 1) - u.val =
          (u.val + k) % (3 * d - 1) + ((3 * d - 1) - u.val) := by omega
      have hsub2 : u.val + k + ((3 * d - 1) - u.val) = k + (3 * d - 1) := by omega
      have hmod : (w.val + (3 * d - 1) - u.val) % (3 * d - 1) = k := by
        rw [show w.val = (u.val + k) % (3 * d - 1) from rfl, hsub1,
          Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsub2, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      omega
    have hvw : (PaperLib.SimpleGraph.andrasfaiGraph d).Adj v w :=
      (mem_neighborFinset _ v w).mp (heq ▸ (mem_neighborFinset _ u w).mpr huw)
    rw [PaperLib.SimpleGraph.andrasfaiGraph_adj_iff_mod] at hvw
    have hsub1 : (u.val + k) % (3 * d - 1) + (3 * d - 1) - v.val =
        (u.val + k) % (3 * d - 1) + ((3 * d - 1) - v.val) := by omega
    have hsub2 : u.val + (3 * d - 1) - v.val + k = (u.val + k) + ((3 * d - 1) - v.val) := by omega
    have hmod : (w.val + (3 * d - 1) - v.val) % (3 * d - 1) =
        ((u.val + (3 * d - 1) - v.val) % (3 * d - 1) + k) % (3 * d - 1) := by
      rw [show w.val = (u.val + k) % (3 * d - 1) from rfl, hsub1,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← hsub2, Nat.add_mod,
        Nat.mod_eq_of_lt (by omega : k < 3 * d - 1)]
    rwa [← hmod]
  let s := (u.val + (3 * d - 1) - v.val) % (3 * d - 1)
  have hs_lt : s < 3 * d - 1 := Nat.mod_lt _ hn
  have h1 := hshift d le_rfl (by omega)
  have h2 := hshift (2 * d - 1) (by omega) le_rfl
  change d ≤ (s + d) % (3 * d - 1) ∧ (s + d) % (3 * d - 1) ≤ 2 * d - 1 at h1
  change d ≤ (s + (2 * d - 1)) % (3 * d - 1) ∧ (s + (2 * d - 1)) % (3 * d - 1) ≤ 2 * d - 1 at h2
  have hs0 : s = 0 := by
    by_contra hne
    by_cases h1lt : s < d
    · rw [Nat.mod_eq_of_lt (by omega : s + (2 * d - 1) < 3 * d - 1)] at h2; omega
    · by_cases h2lt : s + d < 3 * d - 1
      · rw [Nat.mod_eq_of_lt h2lt] at h1; omega
      · let r := s + d - (3 * d - 1)
        have hsd : s + d = r + (3 * d - 1) := by omega
        have hr_lt : r < d := by omega
        have hmod : (s + d) % (3 * d - 1) = r := by
          rw [hsd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; omega
  ext
  by_cases hvu : v.val ≤ u.val
  · have hmod : s = u.val - v.val := by
      dsimp only [s]
      rw [show u.val + (3 * d - 1) - v.val = (u.val - v.val) + (3 * d - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hmod : s = 3 * d - 1 - (v.val - u.val) := by
      dsimp only [s]
      rw [show u.val + (3 * d - 1) - v.val = 3 * d - 1 - (v.val - u.val) by omega,
        Nat.mod_eq_of_lt (by omega)]
    omega

/-- A simple graph `G` is `ℱ`-free for a family `ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))` of
finite graphs if `G` contains no member of `ℱ` as a subgraph. -/
def FamilyFree (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) (G : SimpleGraph V) : Prop :=
  ∀ H ∈ ℱ, H.2.Free G

/-- Definitional unfolding of `SimpleGraph.FamilyFree`. -/
theorem familyFree_def (ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))) (G : SimpleGraph V) :
    FamilyFree ℱ G = ∀ H ∈ ℱ, H.2.Free G :=
  rfl

@[simp, grind =]
theorem familyFree_iff {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))} {G : SimpleGraph V} :
    FamilyFree ℱ G ↔ ∀ H ∈ ℱ, H.2.Free G :=
  Iff.rfl

/-- `FamilyFree` on a singleton `{⟨n, H⟩}` is equivalent to `H.Free G`. -/
theorem familyFree_singleton {n : ℕ} {H : SimpleGraph (Fin n)} {G : SimpleGraph V} :
    FamilyFree {⟨n, H⟩} G ↔ H.Free G := by
  simp [FamilyFree]

/-- Antitonicity of `FamilyFree` in the forbidden family `ℱ`. -/
theorem familyFree_anti {ℱ₁ ℱ₂ : Set (Σ n : ℕ, SimpleGraph (Fin n))} (hsub : ℱ₁ ⊆ ℱ₂)
    {G : SimpleGraph V} (hG : FamilyFree ℱ₂ G) : FamilyFree ℱ₁ G :=
  fun H hH ↦ hG H (hsub hH)

/-- Pullback of `FamilyFree` along an injective graph homomorphism `φ : G →g F` (or copy). -/
theorem FamilyFree.of_hom {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))} {G : SimpleGraph V}
    {F : SimpleGraph W} (hF : FamilyFree ℱ F) (φ : G →g F) (hinj : Function.Injective φ) :
    FamilyFree ℱ G :=
  fun H hH ⟨ψ⟩ ↦ hF H hH ⟨Copy.comp ⟨φ, hinj⟩ ψ⟩

/-- Isomorphism invariance of `FamilyFree` in the host graph. -/
theorem familyFree_congr {ℱ : Set (Σ n : ℕ, SimpleGraph (Fin n))} {G : SimpleGraph V}
    {G' : SimpleGraph W} (e : G ≃g G') : FamilyFree ℱ G ↔ FamilyFree ℱ G' :=
  ⟨fun h ↦ h.of_hom e.symm.toHom e.symm.injective, fun h ↦ h.of_hom e.toHom e.injective⟩

/-- The family `𝒞_m = {C_3, C_5, ..., C_{2j+1} | 1 ≤ j ∧ 2j + 1 ≤ m}` of odd cycles of length at
most `m`. -/
def oddCycleFamily (m : ℕ) : Set (Σ n : ℕ, SimpleGraph (Fin n)) :=
  {P | ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ P = ⟨2 * j + 1, cycleGraph (2 * j + 1)⟩}

/-- Definitional unfolding of `SimpleGraph.oddCycleFamily`. -/
theorem oddCycleFamily_def (m : ℕ) :
    oddCycleFamily m =
      {P | ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ P = ⟨2 * j + 1, cycleGraph (2 * j + 1)⟩} :=
  rfl

@[simp, grind =]
theorem mem_oddCycleFamily_iff {m : ℕ} {P : Σ n : ℕ, SimpleGraph (Fin n)} :
    P ∈ oddCycleFamily m ↔
      ∃ j : ℕ, 1 ≤ j ∧ 2 * j + 1 ≤ m ∧ P = ⟨2 * j + 1, cycleGraph (2 * j + 1)⟩ :=
  Iff.rfl

/-- Monotonicity of `oddCycleFamily` in the length bound `m`. -/
theorem oddCycleFamily_mono {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) :
    oddCycleFamily m₁ ⊆ oddCycleFamily m₂ := by
  rintro _ ⟨j, hj1, hjm, rfl⟩
  exact ⟨j, hj1, hjm.trans hle, rfl⟩

/-- At `m = 3`, `oddCycleFamily 3` consists solely of `C_3`. -/
theorem oddCycleFamily_three : oddCycleFamily 3 = {⟨3, cycleGraph 3⟩} := by
  ext P
  simp only [mem_oddCycleFamily_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj1, hjm, rfl⟩
    obtain rfl : j = 1 := by omega
    rfl
  · rintro rfl; exact ⟨1, le_rfl, le_rfl, rfl⟩

/-- At `m = 5`, `oddCycleFamily 5` consists of `C_3` and `C_5`. -/
theorem oddCycleFamily_five : oddCycleFamily 5 = {⟨3, cycleGraph 3⟩, ⟨5, cycleGraph 5⟩} := by
  ext P
  simp only [mem_oddCycleFamily_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, hj1, hjm, rfl⟩
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, le_rfl, by omega, rfl⟩
    · exact ⟨2, by omega, le_rfl, rfl⟩

/-- The complete tripartite graph `K_{a, b, c}` on `Σ i : Fin 3, Fin (![a, b, c] i)`, realized
via `completeMultipartiteGraphFin ![a, b, c]`. -/
def completeTripartiteGraph (a b c : ℕ) :
    SimpleGraph (Σ i : Fin 3, Fin (![a, b, c] i)) :=
  completeMultipartiteGraphFin ![a, b, c]

/-- Adjacency in `completeTripartiteGraph a b c` is decidable. -/
instance instDecidableRelCompleteTripartiteGraphAdj (a b c : ℕ) :
    DecidableRel (completeTripartiteGraph a b c).Adj :=
  inferInstanceAs (DecidableRel (completeMultipartiteGraphFin ![a, b, c]).Adj)

/-- Definitional unfolding of `SimpleGraph.completeTripartiteGraph`. -/
theorem completeTripartiteGraph_def (a b c : ℕ) :
    completeTripartiteGraph a b c = completeMultipartiteGraphFin ![a, b, c] :=
  rfl

@[simp, grind =]
theorem completeTripartiteGraph_adj {a b c : ℕ}
    {u v : Σ i : Fin 3, Fin (![a, b, c] i)} :
    (completeTripartiteGraph a b c).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- Canonical induced subgraph embedding `K_{a₁, b₁, c₁} ↪g K_{a₂, b₂, c₂}` when `a₁ ≤ a₂`,
`b₁ ≤ b₂`, and `c₁ ≤ c₂`. -/
def completeTripartiteGraphEmb {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hc : c₁ ≤ c₂) :
    completeTripartiteGraph a₁ b₁ c₁ ↪g completeTripartiteGraph a₂ b₂ c₂ where
  toFun u :=
    ⟨u.1, Fin.castLE
      (by rcases u with ⟨i, _⟩; dsimp only; fin_cases i; exacts [ha, hb, hc]) u.2⟩
  inj' := by
    rintro ⟨i, x⟩ ⟨j, y⟩ huv
    have hij : i = j := congrArg Sigma.fst huv
    subst hij
    have hxy := eq_of_heq (Sigma.ext_iff.mp huv).2
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simpa using congrArg Fin.val hxy)))
  map_rel_iff' := Iff.rfl

/-- Induced-subgraph monotonicity of complete tripartite graphs: if `a₁ ≤ a₂`, `b₁ ≤ b₂`, and
`c₁ ≤ c₂`, then `completeTripartiteGraph a₁ b₁ c₁ ⊴ completeTripartiteGraph a₂ b₂ c₂`. -/
theorem completeTripartiteGraph_mono_emb {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂)
    (hc : c₁ ≤ c₂) :
    completeTripartiteGraph a₁ b₁ c₁ ⊴ completeTripartiteGraph a₂ b₂ c₂ :=
  ⟨completeTripartiteGraphEmb ha hb hc⟩

/-- When `1 ≤ a`, `1 ≤ b`, and `1 ≤ c`, `completeTripartiteGraph a b c` has chromatic number `3`. -/
theorem chromaticNumber_completeTripartiteGraph {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) :
    (completeTripartiteGraph a b c).chromaticNumber = 3 := by
  apply le_antisymm
  · rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, chromaticNumber_le_iff_colorable]
    exact ⟨Coloring.mk Sigma.fst fun huv ↦ huv⟩
  · let f : Fin 3 → Σ i : Fin 3, Fin (![a, b, c] i) := fun i ↦
      match i with | 0 => ⟨0, ⟨0, ha⟩⟩ | 1 => ⟨1, ⟨0, hb⟩⟩ | 2 => ⟨2, ⟨0, hc⟩⟩
    have hf : Pairwise fun i j ↦ (completeTripartiteGraph a b c).Adj (f i) (f j) := by
      intro i j hij
      change (f i).1 ≠ (f j).1
      have hfst : ∀ k : Fin 3, (f k).1 = k := fun k ↦ by fin_cases k <;> rfl
      rw [hfst, hfst]; exact hij
    simpa using le_chromaticNumber_of_pairwise_adj (n := 3) (by simp) f hf

/-- A graph `B` belongs to the `r`-coloring *decomposition family* `ℳ_r(H)` of `H` if there
exist a proper `r`-coloring `c : H.Coloring (Fin r)` and two distinct colors `i ≠ j` such that
`B` is isomorphic to the induced subgraph `H.induce (c ⁻¹' {i, j})`. -/
def IsInDecompositionFamily (H : SimpleGraph W) (r : ℕ) (B : SimpleGraph U) : Prop :=
  ∃ (c : H.Coloring (Fin r)) (i j : Fin r), i ≠ j ∧ Nonempty (B ≃g H.induce (c ⁻¹' {i, j}))

/-- Definitional unfolding of `SimpleGraph.IsInDecompositionFamily`. -/
theorem isInDecompositionFamily_def (H : SimpleGraph W) (r : ℕ) (B : SimpleGraph U) :
    IsInDecompositionFamily H r B =
      (∃ (c : H.Coloring (Fin r)) (i j : Fin r),
        i ≠ j ∧ Nonempty (B ≃g H.induce (c ⁻¹' {i, j}))) :=
  rfl

@[simp, grind =]
theorem isInDecompositionFamily_iff {H : SimpleGraph W} {r : ℕ} {B : SimpleGraph U} :
    IsInDecompositionFamily H r B ↔
      ∃ (c : H.Coloring (Fin r)) (i j : Fin r),
        i ≠ j ∧ Nonempty (B ≃g H.induce (c ⁻¹' {i, j})) :=
  Iff.rfl

/-- Every graph `B` in the decomposition family `IsInDecompositionFamily H r B` is bipartite
(`2`-colorable). -/
theorem IsInDecompositionFamily.colorable_two {H : SimpleGraph W} {r : ℕ} {B : SimpleGraph U}
    (h : IsInDecompositionFamily H r B) : B.Colorable 2 := by
  obtain ⟨c, i, j, _, ⟨e⟩⟩ := h
  refine ⟨Coloring.mk (fun u ↦ if c (e u).val = i then 0 else 1) fun {u v} huv hcol ↦ ?_⟩
  have hne : c (e u).val ≠ c (e v).val := c.valid (e.map_rel_iff.mpr huv)
  have hu : c (e u).val = i ∨ c (e u).val = j := by
    have hmem : (e u).val ∈ c ⁻¹' {i, j} := (e u).property
    rwa [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hv : c (e v).val = i ∨ c (e v).val = j := by
    have hmem : (e v).val ∈ c ⁻¹' {i, j} := (e v).property
    rwa [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  by_cases hui : c (e u).val = i <;> by_cases hvi : c (e v).val = i
  · exact hne (hui.trans hvi.symm)
  · simp [hui, hvi] at hcol
  · simp [hui, hvi] at hcol
  · rcases hu with hui' | huj
    · exact hui hui'
    · rcases hv with hvi' | hvj
      · exact hvi hvi'
      · exact hne (huj.trans hvj.symm)

/-- The `r`-coloring decomposition family of `H` *contains a forest* if there exist a proper
`r`-coloring `c : H.Coloring (Fin r)` and two distinct colors `i ≠ j` whose union induces an
acyclic subgraph of `H`. -/
def HasForestInDecompositionFamily (H : SimpleGraph W) (r : ℕ) : Prop :=
  ∃ (c : H.Coloring (Fin r)) (i j : Fin r), i ≠ j ∧ (H.induce (c ⁻¹' {i, j})).IsAcyclic

/-- Definitional unfolding of `SimpleGraph.HasForestInDecompositionFamily`. -/
theorem hasForestInDecompositionFamily_def (H : SimpleGraph W) (r : ℕ) :
    HasForestInDecompositionFamily H r =
      (∃ (c : H.Coloring (Fin r)) (i j : Fin r), i ≠ j ∧ (H.induce (c ⁻¹' {i, j})).IsAcyclic) :=
  rfl

@[simp, grind =]
theorem hasForestInDecompositionFamily_iff {H : SimpleGraph W} {r : ℕ} :
    HasForestInDecompositionFamily H r ↔
      ∃ (c : H.Coloring (Fin r)) (i j : Fin r), i ≠ j ∧ (H.induce (c ⁻¹' {i, j})).IsAcyclic :=
  Iff.rfl

/-- `HasForestInDecompositionFamily H r` holds if and only if there exists an acyclic graph `B`
on a subset of `W` in the `r`-coloring decomposition family of `H`. -/
theorem hasForestInDecompositionFamily_iff_exists_isInDecompositionFamily_isAcyclic
    {H : SimpleGraph W} {r : ℕ} :
    HasForestInDecompositionFamily H r ↔
      ∃ (S : Set W) (B : SimpleGraph S), IsInDecompositionFamily H r B ∧ B.IsAcyclic :=
  ⟨fun ⟨c, i, j, hij, hacyc⟩ ↦ ⟨c ⁻¹' {i, j}, H.induce (c ⁻¹' {i, j}),
      ⟨c, i, j, hij, ⟨Iso.refl⟩⟩, hacyc⟩,
   fun ⟨_, _, ⟨c, i, j, hij, ⟨e⟩⟩, hacyc⟩ ↦ ⟨c, i, j, hij, e.isAcyclic_iff.mp hacyc⟩⟩

/-- Positive non-vacuity witness: the `3`-coloring decomposition family of `K_3` contains a
forest (any two color classes induce `K_2`, which has `2` vertices and is acyclic). -/
theorem hasForestInDecompositionFamily_top_fin_three :
    HasForestInDecompositionFamily (⊤ : SimpleGraph (Fin 3)) 3 := by
  let c : (⊤ : SimpleGraph (Fin 3)).Coloring (Fin 3) := Coloring.mk id fun huv ↦ huv
  refine ⟨c, 0, 1, by decide, IsAcyclic.of_card_le_two ?_⟩
  have hsub : (c ⁻¹' ({0, 1} : Set (Fin 3))) = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext x; simp [c]; rfl
  rw [hsub, ENat.card_eq_coe_natCard, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact Nat.cast_le.mpr ((Finset.card_insert_le _ _).trans (by simp))

private lemma fin_three_eq_of_ne_pair {a b c x : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxb : x ≠ b) (hxc : x ≠ c) : x = a := by
  revert hab hac hbc hxb hxc; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> decide

private lemma tripartite_two_pos (t : Fin 3) : 0 < ![2, 2, 2] t := by fin_cases t <;> decide

private lemma tripartite_two_one_lt (t : Fin 3) : 1 < ![2, 2, 2] t := by fin_cases t <;> decide

/-- Negative non-vacuity witness: the `3`-coloring decomposition family of the octahedron
`completeTripartiteGraph 2 2 2` (`K_{2, 2, 2}`) contains no forest, because in every proper
`3`-coloring its three parts are monochromatic and any two color classes induce `K_{2, 2} ≅ C_4`. -/
theorem not_hasForestInDecompositionFamily_completeTripartiteGraph_two :
    ¬ HasForestInDecompositionFamily (completeTripartiteGraph 2 2 2) 3 := by
  rintro ⟨c, col₁, col₂, hcol_ne, hacyc⟩
  let rep : Fin 3 → Σ i : Fin 3, Fin (![2, 2, 2] i) := fun t ↦ ⟨t, ⟨0, tripartite_two_pos t⟩⟩
  let repColor : Fin 3 → Fin 3 := fun t ↦ c (rep t)
  have hadj_diff : ∀ {t s : Fin 3} (ht : t ≠ s) (x : Fin (![2, 2, 2] t)),
      (completeTripartiteGraph 2 2 2).Adj ⟨t, x⟩ (rep s) := fun ht _ ↦ ht
  have h01 : repColor 0 ≠ repColor 1 := c.valid (by decide)
  have h02 : repColor 0 ≠ repColor 2 := c.valid (by decide)
  have h12 : repColor 1 ≠ repColor 2 := c.valid (by decide)
  have hrep_inj : Function.Injective repColor := fun x y hxy ↦ by
    fin_cases x <;> fin_cases y
    all_goals first | rfl | exact (h01 hxy).elim | exact (h01 hxy.symm).elim |
      exact (h02 hxy).elim | exact (h02 hxy.symm).elim |
      exact (h12 hxy).elim | exact (h12 hxy.symm).elim
  have hrep_surj : Function.Surjective repColor := Finite.injective_iff_surjective.mp hrep_inj
  have hmono : ∀ (t : Fin 3) (x : Fin (![2, 2, 2] t)), c ⟨t, x⟩ = repColor t := fun t x ↦ by
    fin_cases t
    · exact fin_three_eq_of_ne_pair h01 h02 h12
        (c.valid (hadj_diff (by decide) x)) (c.valid (hadj_diff (by decide) x))
    · exact fin_three_eq_of_ne_pair h01.symm h12 h02
        (c.valid (hadj_diff (by decide) x)) (c.valid (hadj_diff (by decide) x))
    · exact fin_three_eq_of_ne_pair h02.symm h12.symm h01
        (c.valid (hadj_diff (by decide) x)) (c.valid (hadj_diff (by decide) x))
  obtain ⟨t₁, ht₁⟩ := hrep_surj col₁
  obtain ⟨t₂, ht₂⟩ := hrep_surj col₂
  have ht_ne : t₁ ≠ t₂ := fun h ↦ hcol_ne (ht₁ ▸ ht₂ ▸ congrArg repColor h)
  let u0 : c ⁻¹' {col₁, col₂} := ⟨⟨t₁, ⟨0, tripartite_two_pos t₁⟩⟩, by simp [hmono, ht₁]⟩
  let u1 : c ⁻¹' {col₁, col₂} := ⟨⟨t₂, ⟨0, tripartite_two_pos t₂⟩⟩, by simp [hmono, ht₂]⟩
  let u2 : c ⁻¹' {col₁, col₂} := ⟨⟨t₁, ⟨1, tripartite_two_one_lt t₁⟩⟩, by simp [hmono, ht₁]⟩
  let u3 : c ⁻¹' {col₁, col₂} := ⟨⟨t₂, ⟨1, tripartite_two_one_lt t₂⟩⟩, by simp [hmono, ht₂]⟩
  let φ : Fin 4 → c ⁻¹' {col₁, col₂} := fun i ↦
    match i with | 0 => u0 | 1 => u1 | 2 => u2 | 3 => u3
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    have hval : (φ i).val = (φ j).val := congrArg Subtype.val hij
    have h02_ne : u0.val ≠ u2.val := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2); omega
    have h13_ne : u1.val ≠ u3.val := fun h ↦ by
      have hv : (0 : ℕ) = 1 := congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp h).2); omega
    fin_cases i <;> fin_cases j <;> dsimp only [φ] at hval
    all_goals first | rfl | exact (h02_ne hval).elim | exact (h02_ne hval.symm).elim |
      exact (h13_ne hval).elim | exact (h13_ne hval.symm).elim |
      (have hf := congrArg Sigma.fst hval; dsimp only [u0, u1, u2, u3] at hf;
       first | exact (ht_ne hf).elim | exact (ht_ne hf.symm).elim)
  have hadj_u01 : ((completeTripartiteGraph 2 2 2).induce (c ⁻¹' {col₁, col₂})).Adj u0 u1 := ht_ne
  let hφ_hom : (cycleGraph 4) →g (completeTripartiteGraph 2 2 2).induce (c ⁻¹' {col₁, col₂}) :=
    { toFun := φ
      map_rel' := fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j
        all_goals first | exact absurd hij (by decide) | exact hadj_u01 | exact hadj_u01.symm }
  exact (hacyc.comap hφ_hom hφ_inj) (cycleGraph.cycle 1) cycleGraph.isCycle_cycle

end MaximalFreeAndFamilies

end SimpleGraph
