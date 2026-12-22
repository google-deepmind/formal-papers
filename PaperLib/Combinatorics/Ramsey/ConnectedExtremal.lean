module

public import PaperLib.Combinatorics.Ramsey.CliqueUnion
public import PaperLib.Combinatorics.Ramsey.DiagonalBounds

/-!
# Connected-Extension Ramsey Numbers and Burr–Roberts Disconnected Clique-Union Lower Bounds

This module develops the connected-extension Ramsey framework `c(H)` (Burr–Roberts) on
`SimpleGraph`, together with structural multi-part clique-union assembly helpers and the
Burr–Roberts lower bound for two-color connected Ramsey numbers of uniform disjoint clique unions:

1. **Connected extension family and containment**: `SimpleGraph.IsConnectedExtension`
   (`F.Connected ∧ H ⊑ F`) and `SimpleGraph.HasConnectedExtension` (existence of an induced
   connected subgraph of `G` containing `H`), component characterization, reduction to `H ⊑ G` for
   connected host graphs, monotonicity, and isomorphism invariance.
2. **Connected edge-Ramsey arrows and numbers**: `SimpleGraph.IsConnectedEdgeRamsey`,
   `SimpleGraph.connectedEdgeRamseyNumber`, `SimpleGraph.connectedMulticolorRamsey`,
   `SimpleGraph.IsConnectedEdgeRamsey₂`, and `SimpleGraph.connectedEdgeRamseyNumber₂`, finiteness
   via complete-graph extensions, threshold equivalences, graph-complement characterization,
   symmetry, and comparison with classical `SimpleGraph.edgeRamseyNumber₂`.
3. **Structural and multi-part assembly helpers**: `SimpleGraph.connected_or_compl_connected`,
   monochromatic clique-union extraction `SimpleGraph.exists_monochromatic_cliqueUnion_of_card_ge`,
   prefix-bounded sum splitting `SimpleGraph.exists_le_sum_eq_fin`, and uniform and matching-aided
   multi-part clique-union embeddings `SimpleGraph.cliqueUnion_const_isContained_of_all_card_ge`
   and `SimpleGraph.cliqueUnion_const_isContained_of_matching_parts`.
4. **Burr–Roberts lower bound and `[Nontrivial]` witnesses**:
   `SimpleGraph.le_connectedEdgeRamseyNumber₂_cliqueUnion` proving
   `(r ^ 2 - r + 1) * n - r + 1 ≤ connectedEdgeRamseyNumber₂ (n K_r) (n K_r)` for `2 ≤ r` and
   `1 ≤ n`, and `SimpleGraph.exists_nontrivial_connectedExtremal_witness`.

## Main declarations

- `SimpleGraph.IsConnectedExtension`, `SimpleGraph.isConnectedExtension_def`,
  `SimpleGraph.isConnectedExtension_iff`,
  `SimpleGraph.HasConnectedExtension`, `SimpleGraph.hasConnectedExtension_def`,
  `SimpleGraph.hasConnectedExtension_iff`,
  `SimpleGraph.hasConnectedExtension_iff_exists_connectedComponent`,
  `SimpleGraph.hasConnectedExtension_iff_isContained_of_connected`,
  `SimpleGraph.HasConnectedExtension.of_isConnectedExtension`,
  `SimpleGraph.HasConnectedExtension.mono_host`,
  `SimpleGraph.HasConnectedExtension.mono_target`,
  `SimpleGraph.HasConnectedExtension.isContained`,
  `SimpleGraph.Iso.hasConnectedExtension_iff`.
- `SimpleGraph.IsConnectedEdgeRamsey`, `SimpleGraph.connectedEdgeRamseyNumber`,
  `SimpleGraph.connectedMulticolorRamsey`, `SimpleGraph.IsConnectedEdgeRamsey₂`,
  `SimpleGraph.connectedEdgeRamseyNumber₂`, `SimpleGraph.exists_top_isConnectedEdgeRamsey`,
  `SimpleGraph.connectedEdgeRamseyNumber_le_iff`, `SimpleGraph.lt_connectedEdgeRamseyNumber_iff`,
  `SimpleGraph.connectedEdgeRamseyNumber₂_le_iff`, `SimpleGraph.lt_connectedEdgeRamseyNumber₂_iff`,
  `SimpleGraph.connectedMulticolorRamsey_two`, `SimpleGraph.isConnectedEdgeRamsey₂_top_iff`,
  `SimpleGraph.connectedEdgeRamseyNumber₂_le_iff_forall_or_compl`,
  `SimpleGraph.isConnectedExtension_or_compl_of_connectedEdgeRamseyNumber₂_le`,
  `SimpleGraph.lt_connectedEdgeRamseyNumber₂_of_avoid`,
  `SimpleGraph.connectedEdgeRamseyNumber₂_comm`,
  `SimpleGraph.edgeRamseyNumber₂_le_connectedEdgeRamseyNumber₂`.
- `SimpleGraph.connected_or_compl_connected`,
  `SimpleGraph.exists_monochromatic_cliqueUnion_of_card_ge`,
  `SimpleGraph.exists_le_sum_eq_fin`,
  `SimpleGraph.cliqueUnion_const_isContained_of_all_card_ge`,
  `SimpleGraph.cliqueUnion_const_isContained_of_matching_parts`,
  `SimpleGraph.exists_cliqueUnion_const_induce_covering_of_matching_parts`.
- `SimpleGraph.le_connectedEdgeRamseyNumber₂_cliqueUnion`,
  `SimpleGraph.exists_nontrivial_connectedExtremal_witness`.

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Connected Extension Family `c(H)` and Containment -/

section ConnectedExtensions

/-- A graph `F` is a connected extension of `H` (written `F ∈ c(H)`) if `F` is connected and
contains a copy of `H`. -/
def IsConnectedExtension {W W' : Type*} (H : SimpleGraph W) (F : SimpleGraph W') : Prop :=
  F.Connected ∧ H ⊑ F

/-- Definitional unfolding of `SimpleGraph.IsConnectedExtension`. -/
lemma isConnectedExtension_def {W W' : Type*} (H : SimpleGraph W) (F : SimpleGraph W') :
    IsConnectedExtension H F = (F.Connected ∧ H ⊑ F) := by
  unfold IsConnectedExtension
  rfl

/-- Characterization of `SimpleGraph.IsConnectedExtension`. -/
@[simp, grind =]
lemma isConnectedExtension_iff {W W' : Type*} {H : SimpleGraph W} {F : SimpleGraph W'} :
    IsConnectedExtension H F ↔ F.Connected ∧ H ⊑ F := by
  rw [isConnectedExtension_def]

/-- A connected extension `F` of `H` is connected. -/
theorem IsConnectedExtension.connected {W W' : Type*} {H : SimpleGraph W} {F : SimpleGraph W'}
    (h : IsConnectedExtension H F) : F.Connected := h.1

/-- A connected extension `F` of `H` contains a copy of `H`. -/
theorem IsConnectedExtension.isContained {W W' : Type*} {H : SimpleGraph W} {F : SimpleGraph W'}
    (h : IsConnectedExtension H F) : H ⊑ F := h.2

/-- Downward target monotonicity for `SimpleGraph.IsConnectedExtension`. -/
theorem IsConnectedExtension.mono_target {W W₀ W' : Type*} {H : SimpleGraph W}
    {H₀ : SimpleGraph W₀} {F : SimpleGraph W'} (h : IsConnectedExtension H F) (hH : H₀ ⊑ H) :
    IsConnectedExtension H₀ F := ⟨h.1, hH.trans h.2⟩

/-- A host graph `G` has a connected extension of `H` if some induced subgraph `G.induce S` is
connected and contains a copy of `H`. -/
def HasConnectedExtension {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ S : Set V, (G.induce S).Connected ∧ H ⊑ G.induce S

/-- Definitional unfolding of `SimpleGraph.HasConnectedExtension`. -/
lemma hasConnectedExtension_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasConnectedExtension H = (∃ S : Set V, (G.induce S).Connected ∧ H ⊑ G.induce S) := by
  unfold HasConnectedExtension
  rfl

/-- Characterization of `SimpleGraph.HasConnectedExtension`. -/
@[simp, grind =]
lemma hasConnectedExtension_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    G.HasConnectedExtension H ↔ ∃ S : Set V, (G.induce S).Connected ∧ H ⊑ G.induce S := by
  rw [hasConnectedExtension_def]

/-- If `G` has a connected extension of `H`, then `G` contains a copy of `H`. -/
theorem HasConnectedExtension.isContained {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (h : G.HasConnectedExtension H) : H ⊑ G := by
  rcases h with ⟨S, _, hHS⟩
  exact hHS.trans (Copy.induce G S).isContained

/-- Any copy in `G` of a connected extension `F ∈ c(H)` yields a connected extension of `H`
inside `G`. -/
theorem HasConnectedExtension.of_isConnectedExtension {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {W' : Type*} {F : SimpleGraph W'}
    (hHF : IsConnectedExtension H F) (hFG : F ⊑ G) :
    G.HasConnectedExtension H := by
  rcases hFG with ⟨c⟩
  let S : Set V := Set.range c
  let f : F →g G.induce S :=
    ⟨fun w ↦ ⟨c w, Set.mem_range_self w⟩, fun {u v} huv ↦ c.toHom.map_adj huv⟩
  have hf_surj : Function.Surjective f := fun ⟨_, w, rfl⟩ ↦ ⟨w, rfl⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦ c.injective (congrArg Subtype.val h)
  have hS_conn : (G.induce S).Connected := hHF.connected.map f hf_surj
  have hFS : F ⊑ G.induce S := ⟨⟨f, hf_inj⟩⟩
  exact ⟨S, hS_conn, hHF.isContained.trans hFS⟩

/-- Upward host monotonicity for `SimpleGraph.HasConnectedExtension`. -/
theorem HasConnectedExtension.mono_host {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (h : G.HasConnectedExtension H) (hGG' : G ⊑ G') :
    G'.HasConnectedExtension H := by
  rcases h with ⟨S, hconn, hHS⟩
  exact HasConnectedExtension.of_isConnectedExtension ⟨hconn, hHS⟩
    ((Copy.induce G S).isContained.trans hGG')

/-- Downward target monotonicity for `SimpleGraph.HasConnectedExtension`. -/
theorem HasConnectedExtension.mono_target {V W W' : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (h : G.HasConnectedExtension H) (hH'H : H' ⊑ H) :
    G.HasConnectedExtension H' :=
  let ⟨S, hconn, hHS⟩ := h; ⟨S, hconn, hH'H.trans hHS⟩

/-- A graph `G` has a connected extension of `H` if and only if some connected component of `G`
contains a copy of `H`. -/
theorem hasConnectedExtension_iff_exists_connectedComponent {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.HasConnectedExtension H ↔ ∃ C : G.ConnectedComponent, H ⊑ G.induce C.supp := by
  constructor
  · rintro ⟨S, hS_conn, hHS⟩
    obtain ⟨⟨v, hv⟩⟩ := hS_conn.nonempty
    let C := G.connectedComponentMk v
    have hSC : S ⊆ C.supp := fun u hu ↦ by
      have hreach : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hS_conn ⟨u, hu⟩ ⟨v, hv⟩
      exact ConnectedComponent.sound (hreach.map (Embedding.induce S).toHom)
    exact ⟨C, hHS.trans (G.induceHomOfLE hSC).isContained⟩
  · rintro ⟨C, hHC⟩
    exact ⟨C.supp, C.connected_toSimpleGraph, hHC⟩

/-- For a connected host graph `G`, `G.HasConnectedExtension H` is equivalent to `H ⊑ G`. -/
theorem hasConnectedExtension_iff_isContained_of_connected {V W : Type*}
    {G : SimpleGraph V} (hG : G.Connected) (H : SimpleGraph W) :
    G.HasConnectedExtension H ↔ H ⊑ G := by
  refine ⟨HasConnectedExtension.isContained, fun hHG ↦ ?_⟩
  exact ⟨Set.univ, (G.induceUnivIso.connected_iff).mpr hG,
    hHG.trans G.induceUnivIso.symm.isContained⟩

/-- Invariance of `SimpleGraph.HasConnectedExtension` under host graph isomorphisms. -/
theorem Iso.hasConnectedExtension_iff {V V' W : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} (e : G ≃g G') :
    G.HasConnectedExtension H ↔ G'.HasConnectedExtension H :=
  ⟨fun h ↦ h.mono_host e.isContained, fun h ↦ h.mono_host e.isContained'⟩

/-- Invariance of `SimpleGraph.HasConnectedExtension` under target graph isomorphisms. -/
theorem hasConnectedExtension_iff_of_target_iso {V W W' : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (e : H ≃g H') :
    G.HasConnectedExtension H ↔ G.HasConnectedExtension H' :=
  ⟨fun h ↦ h.mono_target e.isContained', fun h ↦ h.mono_target e.isContained⟩

end ConnectedExtensions

/-! ### 2. Connected Ramsey Arrows and Connected Ramsey Numbers -/

section ConnectedRamseyNumbers

/-- A graph `G` is connected-edge-Ramsey for a `κ`-indexed family of target graphs `H` if every
`κ`-edge-labeling `C` of `G` admits a color `i : κ` whose monochromatic subgraph `C.labelGraph i`
has a connected extension of `H i`. -/
def IsConnectedEdgeRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ C : G.EdgeLabeling κ, ∃ i : κ, (C.labelGraph i).HasConnectedExtension (H i)

/-- Definitional unfolding of `SimpleGraph.IsConnectedEdgeRamsey`. -/
lemma isConnectedEdgeRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    G.IsConnectedEdgeRamsey H =
      (∀ C : G.EdgeLabeling κ, ∃ i : κ, (C.labelGraph i).HasConnectedExtension (H i)) := by
  unfold IsConnectedEdgeRamsey
  rfl

/-- Characterization of `SimpleGraph.IsConnectedEdgeRamsey`. -/
@[simp, grind =]
lemma isConnectedEdgeRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    G.IsConnectedEdgeRamsey H ↔
      ∀ C : G.EdgeLabeling κ, ∃ i : κ, (C.labelGraph i).HasConnectedExtension (H i) := by
  rw [isConnectedEdgeRamsey_def]

/-- The multicolor connected graph Ramsey number of a `κ`-indexed family of target graphs `H`,
defined as the least `N : ℕ` for which `⊤ : SimpleGraph (Fin N)` is connected-edge-Ramsey for
`H`. -/
noncomputable def connectedEdgeRamseyNumber {κ : Type*} {W : κ → Type*}
    (H : ∀ i, SimpleGraph (W i)) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H}

/-- Definitional unfolding of `SimpleGraph.connectedEdgeRamseyNumber`. -/
lemma connectedEdgeRamseyNumber_def {κ : Type*} {W : κ → Type*} (H : ∀ i, SimpleGraph (W i)) :
    connectedEdgeRamseyNumber H =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H} := by
  unfold connectedEdgeRamseyNumber
  rfl

/-- The `k`-color diagonal connected Ramsey number of a target graph `H`, i.e.,
`connectedEdgeRamseyNumber (fun _ : Fin k ↦ H)`. -/
noncomputable def connectedMulticolorRamsey (k : ℕ) {W : Type*} (H : SimpleGraph W) : ℕ :=
  connectedEdgeRamseyNumber (fun _ : Fin k ↦ H)

/-- Definitional unfolding of `SimpleGraph.connectedMulticolorRamsey`. -/
lemma connectedMulticolorRamsey_def (k : ℕ) {W : Type*} (H : SimpleGraph W) :
    connectedMulticolorRamsey k H = connectedEdgeRamseyNumber (fun _ : Fin k ↦ H) := by
  unfold connectedMulticolorRamsey
  rfl

/-- Two-color connected edge-Ramsey arrow predicate: every `Fin 2`-edge-labeling `C` of `G` yields
a connected extension of `H₀` in `C.labelGraph 0` or a connected extension of `H₁` in
`C.labelGraph 1`. -/
def IsConnectedEdgeRamsey₂ {V W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : Prop :=
  ∀ C : G.EdgeLabeling (Fin 2),
    (C.labelGraph 0).HasConnectedExtension H₀ ∨ (C.labelGraph 1).HasConnectedExtension H₁

/-- Definitional unfolding of `SimpleGraph.IsConnectedEdgeRamsey₂`. -/
lemma isConnectedEdgeRamsey₂_def {V W₀ W₁ : Type*} (G : SimpleGraph V)
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    G.IsConnectedEdgeRamsey₂ H₀ H₁ =
      (∀ C : G.EdgeLabeling (Fin 2),
        (C.labelGraph 0).HasConnectedExtension H₀ ∨
          (C.labelGraph 1).HasConnectedExtension H₁) := by
  unfold IsConnectedEdgeRamsey₂
  rfl

/-- Characterization of `SimpleGraph.IsConnectedEdgeRamsey₂`. -/
@[simp, grind =]
lemma isConnectedEdgeRamsey₂_iff {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} :
    G.IsConnectedEdgeRamsey₂ H₀ H₁ ↔
      ∀ C : G.EdgeLabeling (Fin 2),
        (C.labelGraph 0).HasConnectedExtension H₀ ∨
          (C.labelGraph 1).HasConnectedExtension H₁ := by
  rw [isConnectedEdgeRamsey₂_def]

/-- The two-color connected graph Ramsey number of target graphs `H₀` and `H₁`, defined as the
least `N : ℕ` for which `⊤ : SimpleGraph (Fin N)` satisfies `IsConnectedEdgeRamsey₂ H₀ H₁`. -/
noncomputable def connectedEdgeRamseyNumber₂ {W₀ W₁ : Type*}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁}

/-- Definitional unfolding of `SimpleGraph.connectedEdgeRamseyNumber₂`. -/
lemma connectedEdgeRamseyNumber₂_def {W₀ W₁ : Type*}
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    connectedEdgeRamseyNumber₂ H₀ H₁ =
      sInf {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁} := by
  unfold connectedEdgeRamseyNumber₂
  rfl

/-- Upward host monotonicity of `SimpleGraph.IsConnectedEdgeRamsey` under `G ⊑ G'`. -/
theorem IsContained.isConnectedEdgeRamsey {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (h : G ⊑ G')
    (hR : G.IsConnectedEdgeRamsey H) : G'.IsConnectedEdgeRamsey H := by
  obtain ⟨g⟩ := h
  rw [isConnectedEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨i, hi⟩ := hR (C.pullback g.toHom)
  exact ⟨i, hi.mono_host (g.isContained_labelGraph_pullback C i)⟩

/-- Downward target monotonicity of `SimpleGraph.IsConnectedEdgeRamsey`. -/
theorem IsConnectedEdgeRamsey.mono_target {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)}
    (hR : G.IsConnectedEdgeRamsey H) (hH : ∀ i, H' i ⊑ H i) :
    G.IsConnectedEdgeRamsey H' := by
  rw [isConnectedEdgeRamsey_iff] at hR ⊢
  intro C
  obtain ⟨i, hi⟩ := hR C
  exact ⟨i, hi.mono_target (hH i)⟩

/-- Upward host monotonicity of `SimpleGraph.IsConnectedEdgeRamsey₂` under `G ⊑ G'`. -/
theorem IsContained.isConnectedEdgeRamsey₂ {V V' W₀ W₁ : Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h : G ⊑ G')
    (hR : G.IsConnectedEdgeRamsey₂ H₀ H₁) : G'.IsConnectedEdgeRamsey₂ H₀ H₁ := by
  obtain ⟨g⟩ := h
  rw [isConnectedEdgeRamsey₂_iff] at hR ⊢
  intro C
  rcases hR (C.pullback g.toHom) with h0 | h1
  exacts [Or.inl (h0.mono_host (g.isContained_labelGraph_pullback C 0)),
    Or.inr (h1.mono_host (g.isContained_labelGraph_pullback C 1))]

/-- Downward target monotonicity of `SimpleGraph.IsConnectedEdgeRamsey₂`. -/
theorem IsConnectedEdgeRamsey₂.mono_target {V W₀ W₀' W₁ W₁' : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (hR : G.IsConnectedEdgeRamsey₂ H₀ H₁) (h₀ : H₀' ⊑ H₀) (h₁ : H₁' ⊑ H₁) :
    G.IsConnectedEdgeRamsey₂ H₀' H₁' := by
  rw [isConnectedEdgeRamsey₂_iff] at hR ⊢
  intro C
  rcases hR C with hC₀ | hC₁
  exacts [Or.inl (hC₀.mono_target h₀), Or.inr (hC₁.mono_target h₁)]

/-- Symmetry of `SimpleGraph.IsConnectedEdgeRamsey₂` under swapping the two target graphs. -/
theorem IsConnectedEdgeRamsey₂.symm {V W₀ W₁ : Type*} {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} (h : G.IsConnectedEdgeRamsey₂ H₀ H₁) :
    G.IsConnectedEdgeRamsey₂ H₁ H₀ := by
  rw [isConnectedEdgeRamsey₂_iff] at h ⊢
  intro C
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  have he0 : (C.compRight e).labelGraph 0 = C.labelGraph 1 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 1
  have he1 : (C.compRight e).labelGraph 1 = C.labelGraph 0 := by
    simpa [e] using C.labelGraph_compRight_of_injective e.injective 0
  rcases h (C.compRight e) with h0 | h1
  exacts [Or.inr (he0 ▸ h0), Or.inl (he1 ▸ h1)]

private lemma isConnectedExtension_top_max_one {W : Type*} [Finite W] (H : SimpleGraph W) :
    IsConnectedExtension H (⊤ : SimpleGraph (Fin (max 1 (Nat.card W)))) := by
  have : Nonempty (Fin (max 1 (Nat.card W))) := ⟨⟨0, by omega⟩⟩
  cases nonempty_fintype W
  refine ⟨connected_top, isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le ?_)⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
  exact le_max_right 1 (Nat.card W)

/-- Multicolor connected graph Ramsey theorem: for any finite color type `κ` and any `κ`-indexed
family `H` of finite simple graphs, there exists `N : ℕ` such that `⊤ : SimpleGraph (Fin N)` is
connected-edge-Ramsey for `H`. -/
theorem exists_top_isConnectedEdgeRamsey {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H := by
  let F : ∀ i : κ, SimpleGraph (Fin (max 1 (Nat.card (W i)))) := fun _ ↦ ⊤
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey F
  refine ⟨N, isConnectedEdgeRamsey_iff.mpr fun C ↦ ?_⟩
  obtain ⟨i, hi⟩ := isEdgeRamsey_iff.mp hN C
  exact ⟨i, HasConnectedExtension.of_isConnectedExtension
    (isConnectedExtension_top_max_one (H i)) hi⟩

/-- Two-color connected graph Ramsey theorem: for any finite simple graphs `H₀` and `H₁`, there
exists `N : ℕ` such that `⊤ : SimpleGraph (Fin N)` satisfies `IsConnectedEdgeRamsey₂ H₀ H₁`. -/
theorem exists_top_isConnectedEdgeRamsey₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ N : ℕ, (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁ := by
  let F₀ : SimpleGraph (Fin (max 1 (Nat.card W₀))) := ⊤
  let F₁ : SimpleGraph (Fin (max 1 (Nat.card W₁))) := ⊤
  obtain ⟨N, hN⟩ := exists_top_isEdgeRamsey₂ F₀ F₁
  refine ⟨N, isConnectedEdgeRamsey₂_iff.mpr fun C ↦ ?_⟩
  rcases isEdgeRamsey₂_iff.mp hN C with h0 | h1
  · exact Or.inl (HasConnectedExtension.of_isConnectedExtension
      (isConnectedExtension_top_max_one H₀) h0)
  · exact Or.inr (HasConnectedExtension.of_isConnectedExtension
      (isConnectedExtension_top_max_one H₁) h1)

/-- Attainment of `SimpleGraph.connectedEdgeRamseyNumber` on the complete graph of order
`connectedEdgeRamseyNumber H`. -/
theorem isConnectedEdgeRamsey_top_connectedEdgeRamseyNumber {κ : Type*} [Finite κ]
    {W : κ → Type*} [∀ i, Finite (W i)] (H : ∀ i, SimpleGraph (W i)) :
    (⊤ : SimpleGraph (Fin (connectedEdgeRamseyNumber H))).IsConnectedEdgeRamsey H :=
  Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H})
    (exists_top_isConnectedEdgeRamsey H)

/-- Threshold characterization of `SimpleGraph.connectedEdgeRamseyNumber`. -/
@[simp, grind =]
theorem connectedEdgeRamseyNumber_le_iff {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {N : ℕ} :
    connectedEdgeRamseyNumber H ≤ N ↔ (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isConnectedEdgeRamsey
    (isConnectedEdgeRamsey_top_connectedEdgeRamseyNumber H), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.connectedEdgeRamseyNumber`. -/
theorem lt_connectedEdgeRamseyNumber_iff {κ : Type*} [Finite κ] {W : κ → Type*}
    [∀ i, Finite (W i)] {H : ∀ i, SimpleGraph (W i)} {N : ℕ} :
    N < connectedEdgeRamseyNumber H ↔ ¬ (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey H := by
  rw [← not_le, connectedEdgeRamseyNumber_le_iff]

/-- Attainment of `SimpleGraph.connectedEdgeRamseyNumber₂` on the complete graph of order
`connectedEdgeRamseyNumber₂ H₀ H₁`. -/
theorem isConnectedEdgeRamsey₂_top_connectedEdgeRamseyNumber₂ {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (⊤ : SimpleGraph (Fin (connectedEdgeRamseyNumber₂ H₀ H₁))).IsConnectedEdgeRamsey₂ H₀ H₁ :=
  Nat.sInf_mem (s := {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁})
    (exists_top_isConnectedEdgeRamsey₂ H₀ H₁)

/-- Threshold characterization of `SimpleGraph.connectedEdgeRamseyNumber₂`. -/
@[simp, grind =]
theorem connectedEdgeRamseyNumber₂_le_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    connectedEdgeRamseyNumber₂ H₀ H₁ ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁ :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isConnectedEdgeRamsey₂
    (isConnectedEdgeRamsey₂_top_connectedEdgeRamseyNumber₂ H₀ H₁), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.connectedEdgeRamseyNumber₂`. -/
theorem lt_connectedEdgeRamseyNumber₂_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    N < connectedEdgeRamseyNumber₂ H₀ H₁ ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsConnectedEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, connectedEdgeRamseyNumber₂_le_iff]

/-- Consistency between `SimpleGraph.connectedMulticolorRamsey 2 H` and
`SimpleGraph.connectedEdgeRamseyNumber₂ H H`. -/
theorem connectedMulticolorRamsey_two {W : Type*} [Finite W] (H : SimpleGraph W) :
    connectedMulticolorRamsey 2 H = connectedEdgeRamseyNumber₂ H H := by
  apply le_antisymm
  · rw [connectedMulticolorRamsey_def, connectedEdgeRamseyNumber_le_iff,
      isConnectedEdgeRamsey_iff]
    intro C
    rcases isConnectedEdgeRamsey₂_iff.mp
        (isConnectedEdgeRamsey₂_top_connectedEdgeRamseyNumber₂ H H) C with h0 | h1
    exacts [⟨0, h0⟩, ⟨1, h1⟩]
  · rw [connectedEdgeRamseyNumber₂_le_iff, isConnectedEdgeRamsey₂_iff]
    intro C
    obtain ⟨i, hi⟩ := isConnectedEdgeRamsey_iff.mp
      (isConnectedEdgeRamsey_top_connectedEdgeRamseyNumber (fun _ : Fin 2 ↦ H)) C
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]

/-- Two-color connected edge-Ramsey arrow characterization on any complete graph via graph
complements. -/
theorem isConnectedEdgeRamsey₂_top_iff {V W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} :
    (⊤ : SimpleGraph V).IsConnectedEdgeRamsey₂ H₀ H₁ ↔
      ∀ G : SimpleGraph V, G.HasConnectedExtension H₀ ∨ Gᶜ.HasConnectedExtension H₁ := by
  rw [isConnectedEdgeRamsey₂_iff]
  constructor
  · intro h G
    classical
    have hG := h Gᶜ.toTopEdgeLabeling
    rwa [toTopEdgeLabeling_labelGraph_compl, compl_compl, toTopEdgeLabeling_labelGraph] at hG
  · intro h C
    have hG := h (C.labelGraph 0)
    rwa [← TopEdgeLabeling.labelGraph_one_eq_compl] at hG

/-- Threshold characterization of `SimpleGraph.connectedEdgeRamseyNumber₂` via graph complements:
`connectedEdgeRamseyNumber₂ H₀ H₁ ≤ N` if and only if every graph `G` on `Fin N` has a connected
extension of `H₀` or its complement `Gᶜ` has a connected extension of `H₁`. -/
theorem connectedEdgeRamseyNumber₂_le_iff_forall_or_compl {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {N : ℕ} :
    connectedEdgeRamseyNumber₂ H₀ H₁ ≤ N ↔
      ∀ G : SimpleGraph (Fin N), G.HasConnectedExtension H₀ ∨ Gᶜ.HasConnectedExtension H₁ :=
  connectedEdgeRamseyNumber₂_le_iff.trans isConnectedEdgeRamsey₂_top_iff

/-- Any simple graph `G` on a finite vertex type `V` with
`connectedEdgeRamseyNumber₂ H₀ H₁ ≤ Nat.card V` either has a connected extension of `H₀` or its
complement `Gᶜ` has a connected extension of `H₁`. -/
theorem isConnectedExtension_or_compl_of_connectedEdgeRamseyNumber₂_le {V W₀ W₁ : Type*}
    [Finite V] [Finite W₀] [Finite W₁] {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (hN : connectedEdgeRamseyNumber₂ H₀ H₁ ≤ Nat.card V) :
    G.HasConnectedExtension H₀ ∨ Gᶜ.HasConnectedExtension H₁ := by
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hN
  have htop : (⊤ : SimpleGraph (Fin (Fintype.card V))).IsConnectedEdgeRamsey₂ H₀ H₁ :=
    connectedEdgeRamseyNumber₂_le_iff.mp hN
  have htopV : (⊤ : SimpleGraph V).IsConnectedEdgeRamsey₂ H₀ H₁ :=
    (Iso.completeGraph (Fintype.equivFin V)).isContained'.isConnectedEdgeRamsey₂ htop
  exact isConnectedEdgeRamsey₂_top_iff.mp htopV G

/-- Lower-bound principle for `SimpleGraph.connectedEdgeRamseyNumber₂`: if a finite graph `G`
avoids connected extensions of `H₀` and `Gᶜ` avoids connected extensions of `H₁`, then
`Nat.card V < connectedEdgeRamseyNumber₂ H₀ H₁`. -/
theorem lt_connectedEdgeRamseyNumber₂_of_avoid {V W₀ W₁ : Type*}
    [Finite V] [Finite W₀] [Finite W₁] {G : SimpleGraph V}
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : ¬ G.HasConnectedExtension H₀) (h₁ : ¬ Gᶜ.HasConnectedExtension H₁) :
    Nat.card V < connectedEdgeRamseyNumber₂ H₀ H₁ := by
  by_contra! hle
  exact (isConnectedExtension_or_compl_of_connectedEdgeRamseyNumber₂_le hle).elim h₀ h₁

/-- Symmetry of `SimpleGraph.connectedEdgeRamseyNumber₂`. -/
theorem connectedEdgeRamseyNumber₂_comm {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    connectedEdgeRamseyNumber₂ H₀ H₁ = connectedEdgeRamseyNumber₂ H₁ H₀ := by
  apply le_antisymm
  · exact connectedEdgeRamseyNumber₂_le_iff.mpr
      (isConnectedEdgeRamsey₂_top_connectedEdgeRamseyNumber₂ H₁ H₀).symm
  · exact connectedEdgeRamseyNumber₂_le_iff.mpr
      (isConnectedEdgeRamsey₂_top_connectedEdgeRamseyNumber₂ H₀ H₁).symm

/-- Every connected-extension Ramsey number bounds the ordinary edge-Ramsey number from above:
`edgeRamseyNumber₂ H₀ H₁ ≤ connectedEdgeRamseyNumber₂ H₀ H₁`. -/
theorem edgeRamseyNumber₂_le_connectedEdgeRamseyNumber₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber₂ H₀ H₁ ≤ connectedEdgeRamseyNumber₂ H₀ H₁ := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  rcases connectedEdgeRamseyNumber₂_le_iff_forall_or_compl.mp le_rfl G with h₀ | h₁
  exacts [Or.inl h₀.isContained, Or.inr h₁.isContained]

end ConnectedRamseyNumbers

/-! ### 3. Structural and Multi-Part Assembly Helpers -/

section StructuralHelpers

/-- Every nonempty graph `G` or its complement `Gᶜ` is connected. -/
theorem connected_or_compl_connected {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    G.Connected ∨ Gᶜ.Connected :=
  G.connected_or_connected_compl

private lemma compl_induce_eq {V : Type*} (G : SimpleGraph V) (s : Set V) :
    (G.induce s)ᶜ = Gᶜ.induce s := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp [compl_adj]

/-- For `1 ≤ M`, any finite graph `G` on at least `(M - 1) * r + cliqueRamsey r r` vertices
contains `a` disjoint `r`-cliques in `G` and `b` disjoint `r`-cliques in `Gᶜ` with `a + b = M`. -/
theorem exists_monochromatic_cliqueUnion_of_card_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    {r M : ℕ} (hM : 1 ≤ M)
    (hcard : (M - 1) * r + cliqueRamsey r r ≤ Nat.card V) :
    ∃ a b : ℕ, a + b = M ∧
      cliqueUnion (fun _ : Fin a ↦ r) ⊑ G ∧ cliqueUnion (fun _ : Fin b ↦ r) ⊑ Gᶜ := by
  induction M, hM using Nat.le_induction generalizing V G with
  | base =>
    simp only [Nat.sub_self, zero_mul, zero_add] at hcard
    rw [cliqueRamsey_def] at hcard
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G) hcard with hG | hGc
    · exact ⟨1, 0, rfl, cliqueUnion_const_isContained_one_iff.mpr hG,
        cliqueUnion_const_isContained_zero Gᶜ r⟩
    · exact ⟨0, 1, rfl, cliqueUnion_const_isContained_zero G r,
        cliqueUnion_const_isContained_one_iff.mpr hGc⟩
  | succ M hM ih =>
    have step : ∀ (H : SimpleGraph V),
        (M + 1 - 1) * r + cliqueRamsey r r ≤ Nat.card V →
        (⊤ : SimpleGraph (Fin r)) ⊑ H →
        ∃ a b : ℕ, a + b = M + 1 ∧
          cliqueUnion (fun _ : Fin a ↦ r) ⊑ H ∧ cliqueUnion (fun _ : Fin b ↦ r) ⊑ Hᶜ := by
      intro H hHcard ⟨c⟩
      let T : Finset V := Finset.univ.map c.toEmbedding
      have hT : H.IsNClique r T := by simpa [T] using isNClique_map_copy_top c
      classical
      cases nonempty_fintype V
      have hrem : (M - 1) * r + cliqueRamsey r r ≤ Nat.card ↑((T : Set V)ᶜ) := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
          Finset.card_compl, Finset.toFinset_coe, hT.card_eq]
        rw [Nat.card_eq_fintype_card, Nat.add_sub_cancel] at hHcard
        have hTr : r ≤ Fintype.card V := hT.card_eq ▸ Finset.card_le_univ T
        have hmul : M * r = (M - 1) * r + r := by cases M <;> [omega; simp [Nat.add_mul]]
        omega
      obtain ⟨a, b, hab, ha, hb⟩ := ih (H.induce ((T : Set V)ᶜ)) hrem
      refine ⟨a + 1, b, by omega, cliqueUnion_const_isContained_of_isNClique_induce hT ha, ?_⟩
      rw [compl_induce_eq] at hb; exact hb.trans (Copy.induce Hᶜ _).isContained
    have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin r)) (⊤ : SimpleGraph (Fin r)) ≤
        Nat.card V := by
      rw [← cliqueRamsey_def]
      exact le_trans (Nat.le_add_left _ _) hcard
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G) hR with hG | hGc
    · exact step G hcard hG
    · obtain ⟨a, b, hab, ha, hb⟩ := step Gᶜ hcard hGc
      rw [compl_compl] at hb
      exact ⟨b, a, by omega, hb, ha⟩

/-- Splitting a target sum `n ≤ ∑ i, a i` over `Fin k` into bounded parts `m i ≤ a i` summing
to `n`. -/
theorem exists_le_sum_eq_fin {k : ℕ} {a : Fin k → ℕ} {n : ℕ} (h : n ≤ ∑ i, a i) :
    ∃ m : Fin k → ℕ, (∀ i, m i ≤ a i) ∧ ∑ i, m i = n := by
  induction k generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.le_zero] at h
    subst h; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    rw [Fin.sum_univ_castSucc] at h
    let last := min n (a (Fin.last k))
    obtain ⟨m', hm'_le, hm'_sum⟩ := ih (a := fun i ↦ a i.castSucc) (n := n - last)
      (by dsimp [last]; omega)
    refine ⟨Fin.snoc m' last, Fin.lastCases (by simp [last]) (fun i ↦ by simpa using hm'_le i),
      ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hm'_sum, last]; omega

/-- Multi-part uniform clique-union assembly: if `U : Fin r → Finset V` are pairwise disjoint,
completely cross-adjacent in `G`, and each has cardinality at least `n`, then `G` contains
`cliqueUnion (fun _ : Fin n ↦ r)`. -/
theorem cliqueUnion_const_isContained_of_all_card_ge {V : Type*} {G : SimpleGraph V} {r n : ℕ}
    {U : Fin r → Finset V} (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (hcard : ∀ i, n ≤ (U i).card) :
    cliqueUnion (fun _ : Fin n ↦ r) ⊑ G := by
  have hemb : ∀ i : Fin r, Fin n ↪ U i := fun i ↦
    (Function.Embedding.nonempty_of_card_le (by simpa using hcard i)).some
  let φ : (Σ _ : Fin n, Fin r) → V := fun p ↦ (hemb p.2 p.1).val
  have hφ_inj : Function.Injective φ := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hEq
    by_cases hi : i₁ = i₂
    · subst hi; obtain rfl := (hemb i₁).injective (Subtype.ext hEq); rfl
    · change (hemb i₁ k₁).val = (hemb i₂ k₂).val at hEq
      exact absurd (hEq ▸ (hemb i₂ k₂).property) (Finset.disjoint_left.mp (hdisj hi)
          (hemb i₁ k₁).property)
  refine ⟨⟨⟨φ, fun {u v} huv ↦ ?_⟩, hφ_inj⟩⟩
  rcases u with ⟨k₁, i₁⟩; rcases v with ⟨k₂, i₂⟩
  rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
  exact hadj i₁ i₂ (fun h ↦ hne (congrArg (Sigma.mk k₁) h)) _ (hemb i₁ k₁).property _
      (hemb i₂ k₁).property

private lemma exists_disjoint_matching_and_remainder {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s : Finset V} {l : ℕ}
    (h : cliqueUnion (fun _ : Fin l ↦ 2) ⊑ G.induce (s : Set V)) :
    ∃ M R : Finset V, M ⊆ s ∧ R = s \ M ∧ R.card = s.card - 2 * l ∧
      ∃ f g : Fin l → M, Function.Injective f ∧ Function.Injective g ∧
        (∀ j₁ j₂, f j₁ ≠ g j₂) ∧ (∀ j, G.Adj (f j).val (g j).val) := by
  obtain ⟨M, R, hMs, hRs, -, hRcard, hM⟩ :=
    exists_matching_and_remainder_of_cliqueUnion_two_isContained h
  obtain ⟨f, g, hf, hg, hfg, hadj⟩ := cliqueUnion_two_isContained_iff.mp hM
  exact ⟨M, R, hMs, hRs, hRcard, f, g, hf, hg, hfg, hadj⟩

private def needPred {r' c : ℕ} (m : Fin r' → ℕ) (k : Fin r') :
    (Σ i : Fin r', Fin (m i)) ⊕ Fin c → Prop
  | .inl ⟨i, _⟩ => i ≠ k
  | .inr _ => True

private instance instDecidablePredNeedPred {r' c : ℕ} (m : Fin r' → ℕ) (k : Fin r') :
    DecidablePred (needPred (c := c) m k)
  | .inl ⟨i, _⟩ => inferInstanceAs (Decidable (i ≠ k))
  | .inr _ => inferInstanceAs (Decidable True)

private lemma card_filter_ne_inl {r' c : ℕ} (m : Fin r' → ℕ) (k : Fin r') :
    (Finset.univ.filter (needPred (c := c) m k)).card =
      Fintype.card ((Σ i : Fin r', Fin (m i)) ⊕ Fin c) - m k := by
  let I := (Σ i : Fin r', Fin (m i)) ⊕ Fin c
  let Need : Finset I := Finset.univ.filter (needPred (c := c) m k)
  let hit : Finset I := Finset.univ.image (fun j : Fin (m k) ↦ (Sum.inl ⟨k, j⟩ : I))
  have hhit_inj : Function.Injective (fun j : Fin (m k) ↦ (Sum.inl ⟨k, j⟩ : I)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj h)).2
  have hhit_card : hit.card = m k := by
    rw [Finset.card_image_of_injective _ hhit_inj, Finset.card_univ, Fintype.card_fin]
  have hpart : Need ∪ hit = Finset.univ := by
    ext x
    simp only [Need, hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, iff_true]
    rcases x with ⟨i, j⟩ | t
    · by_cases hik : i = k
      · subst hik; exact Or.inr ⟨j, rfl⟩
      · exact Or.inl hik
    · exact Or.inl trivial
  have hdisjNH : Disjoint Need hit := Finset.disjoint_left.mpr fun x hxN hxH ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hxH; exact (Finset.mem_filter.mp hxN).2 rfl
  have hsumNH := Finset.card_union_of_disjoint hdisjNH
  rw [hpart, Finset.card_univ, hhit_card] at hsumNH
  change Need.card = Fintype.card I - m k; omega

private def mpVal {V : Type*} {r' c : ℕ} (m : Fin r' → ℕ) (eLast : Fin c → V)
    (f g : ∀ i : Fin r', Fin (m i) → V)
    (φ : ∀ k : Fin r', Finset.univ.filter (needPred (c := c) m k) → V) :
    ((Σ i : Fin r', Fin (m i)) ⊕ Fin c) → Fin (r' + 1) → V
  | .inr t, a =>
    Fin.lastCases (eLast t)
      (fun k ↦ φ k ⟨.inr t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩) a
  | .inl ⟨i, j⟩, a =>
    Fin.lastCases (g i j)
      (fun k ↦ if hik : i = k then f i j
        else φ k ⟨.inl ⟨i, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩) a

private def mpPart {r' c : ℕ} (m : Fin r' → ℕ) :
    ((Σ i : Fin r', Fin (m i)) ⊕ Fin c) → Fin (r' + 1) → Fin (r' + 1)
  | .inr _, a => a
  | .inl ⟨i, _⟩, a => Fin.lastCases i.castSucc Fin.castSucc a

private lemma mpPart_eq_last {r' c : ℕ} {m : Fin r' → ℕ}
    {x : (Σ i : Fin r', Fin (m i)) ⊕ Fin c} {a : Fin (r' + 1)}
    (hp : mpPart m x a = Fin.last r') : ∃ t : Fin c, x = .inr t ∧ a = Fin.last r' := by
  rcases x with ⟨i, j⟩ | t
  · refine Fin.lastCases (fun hp' ↦ ?_) (fun k hp' ↦ ?_) a hp
    · simp only [mpPart, Fin.lastCases_last] at hp'; exact absurd hp' (Fin.castSucc_ne_last i)
    · simp only [mpPart, Fin.lastCases_castSucc] at hp'; exact absurd hp' (Fin.castSucc_ne_last k)
  · exact ⟨t, rfl, hp⟩

private lemma mpPart_eq_castSucc {r' c : ℕ} {m : Fin r' → ℕ}
    {k : Fin r'} {x : (Σ i : Fin r', Fin (m i)) ⊕ Fin c} {a : Fin (r' + 1)}
    (hp : mpPart m x a = k.castSucc) :
    (∃ j : Fin (m k), x = .inl ⟨k, j⟩ ∧ a = k.castSucc) ∨
    (∃ j : Fin (m k), x = .inl ⟨k, j⟩ ∧ a = Fin.last r') ∨
    (a = k.castSucc ∧ x ∈ Finset.univ.filter (needPred (c := c) m k)) := by
  rcases x with ⟨i, j⟩ | t
  · refine Fin.lastCases (fun hp' ↦ ?_) (fun l hp' ↦ ?_) a hp
    · simp only [mpPart, Fin.lastCases_last] at hp'
      obtain rfl := Fin.castSucc_injective r' hp'
      exact Or.inr (Or.inl ⟨j, rfl, rfl⟩)
    · simp only [mpPart, Fin.lastCases_castSucc] at hp'
      obtain rfl := Fin.castSucc_injective r' hp'
      by_cases hik : i = l
      · subst hik; exact Or.inl ⟨j, rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩)
  · exact Or.inr (Or.inr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩)

private lemma mpVal_castSucc_of_mem {V : Type*} {r' c : ℕ} {m : Fin r' → ℕ}
    {eLast : Fin c → V} {f g : ∀ i : Fin r', Fin (m i) → V}
    {φ : ∀ k : Fin r', Finset.univ.filter (needPred (c := c) m k) → V}
    {k : Fin r'} {x : (Σ i : Fin r', Fin (m i)) ⊕ Fin c}
    (hx : x ∈ Finset.univ.filter (needPred (c := c) m k)) :
    mpVal m eLast f g φ x k.castSucc = φ k ⟨x, hx⟩ := by
  rcases x with ⟨i, j⟩ | t
  · have hik : i ≠ k := (Finset.mem_filter.mp hx).2
    simp [mpVal, hik]
  · simp [mpVal]

private lemma mpVal_inj {V : Type*} {r' c : ℕ} {m : Fin r' → ℕ}
    {U : Fin (r' + 1) → Finset V} {M R : Fin r' → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hMR : ∀ k : Fin r', Disjoint (M k) (R k))
    {eLast : Fin c → V} (heLast : Function.Injective eLast)
    {f g : ∀ i : Fin r', Fin (m i) → V}
    (hf : ∀ k, Function.Injective (f k)) (hg : ∀ k, Function.Injective (g k))
    (hfg : ∀ k j₁ j₂, f k j₁ ≠ g k j₂)
    {φ : ∀ k : Fin r', Finset.univ.filter (needPred (c := c) m k) → V}
    (hφ : ∀ k, Function.Injective (φ k))
    (hfM : ∀ k j, f k j ∈ M k) (hgM : ∀ k j, g k j ∈ M k) (hφR : ∀ k y, φ k y ∈ R k)
    (hmem : ∀ x a, mpVal m eLast f g φ x a ∈ U (mpPart m x a))
    {x₁ x₂ : (Σ i : Fin r', Fin (m i)) ⊕ Fin c} {a₁ a₂ : Fin (r' + 1)}
    (hEq : mpVal m eLast f g φ x₁ a₁ = mpVal m eLast f g φ x₂ a₂) :
    x₁ = x₂ ∧ a₁ = a₂ := by
  have hpart_eq : mpPart m x₁ a₁ = mpPart m x₂ a₂ := by
    by_contra hne
    exact absurd (hEq ▸ hmem x₂ a₂) (Finset.disjoint_left.mp (hdisj hne) (hmem x₁ a₁))
  refine Fin.lastCases (motive := fun p ↦ mpPart m x₁ a₁ = p → x₁ = x₂ ∧ a₁ = a₂)
    (fun hp ↦ ?_) (fun k hp ↦ ?_) (mpPart m x₁ a₁) rfl
  · obtain ⟨t₁, rfl, rfl⟩ := mpPart_eq_last hp
    obtain ⟨t₂, rfl, rfl⟩ := mpPart_eq_last (hpart_eq.symm.trans hp)
    have ht := heLast (by simpa [mpVal] using hEq)
    subst ht; exact ⟨rfl, rfl⟩
  · have hMR_ne : ∀ (z₁ z₂ : V), z₁ ∈ M k → z₂ ∈ R k → z₁ ≠ z₂ := fun _ _ hz₁ hz₂ h ↦
      Finset.disjoint_left.mp (hMR k) hz₁ (h ▸ hz₂)
    rcases mpPart_eq_castSucc hp with ⟨j₁, rfl, rfl⟩ | ⟨j₁, rfl, rfl⟩ | ⟨rfl, hx₁⟩ <;>
      rcases mpPart_eq_castSucc (hpart_eq.symm.trans hp) with
        ⟨j₂, rfl, rfl⟩ | ⟨j₂, rfl, rfl⟩ | ⟨rfl, hx₂⟩ <;>
      first
      | (have hj := hf k (by simpa [mpVal] using hEq); subst hj; exact ⟨rfl, rfl⟩)
      | (have hj := hg k (by simpa [mpVal] using hEq); subst hj; exact ⟨rfl, rfl⟩)
      | exact absurd (by simpa [mpVal] using hEq) (hfg k j₁ j₂)
      | exact absurd (by simpa [mpVal] using hEq.symm) (hfg k j₂ j₁)
      | (rw [mpVal_castSucc_of_mem hx₂] at hEq
         first
         | exact absurd (by simpa [mpVal] using hEq) (hMR_ne _ _ (hfM k j₁) (hφR k ⟨_, hx₂⟩))
         | exact absurd (by simpa [mpVal] using hEq) (hMR_ne _ _ (hgM k j₁) (hφR k ⟨_, hx₂⟩)))
      | (rw [mpVal_castSucc_of_mem hx₁] at hEq
         first
         | exact absurd (by simpa [mpVal] using hEq.symm)
             (hMR_ne _ _ (hfM k j₂) (hφR k ⟨_, hx₁⟩))
         | exact absurd (by simpa [mpVal] using hEq.symm)
             (hMR_ne _ _ (hgM k j₂) (hφR k ⟨_, hx₁⟩)))
      | (rw [mpVal_castSucc_of_mem hx₁, mpVal_castSucc_of_mem hx₂] at hEq
         exact ⟨congrArg Subtype.val (hφ k hEq), rfl⟩)

private lemma exists_copy_of_matching_parts {V : Type*} {G : SimpleGraph V}
    {r n : ℕ} (hr : 2 ≤ r) {U : Fin r → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (m : Fin (r - 1) → ℕ)
    (hsum : ∑ i, m i + (U ⟨r - 1, by omega⟩).card = n)
    (hmatch : ∀ i : Fin (r - 1),
      cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑ G.induce (U (Fin.castLE (by omega) i) : Set V))
    (hcard : ∀ i : Fin (r - 1), n + m i ≤ (U (Fin.castLE (by omega) i)).card) :
    ∃ φ : (cliqueUnion (fun _ : Fin n ↦ r)).Copy G,
      ((U ⟨r - 1, by omega⟩).card = 0 → ∀ k : Fin (r - 1), m k = 0 →
        ∀ q : Fin n, φ ⟨q, Fin.castLE (by omega) k⟩ ∈ U (Fin.castLE (by omega) k)) := by
  classical
  let r' := r - 1
  have hr_eq : r' + 1 = r := Nat.sub_add_cancel (by omega)
  let c := (U ⟨r - 1, by omega⟩).card
  let eLast : Fin c ≃ U ⟨r - 1, by omega⟩ := (Finset.equivFin _).symm
  choose M R hMs hRs hRcard f g hf hg hfg hfg_adj using
    fun k : Fin r' ↦ exists_disjoint_matching_and_remainder (hmatch k)
  let I := (Σ i : Fin r', Fin (m i)) ⊕ Fin c
  have hcardI : Fintype.card I = n := by
    rw [Fintype.card_sum, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hsum
  let eI : Fin n ≃ I := (Fintype.equivFinOfCardEq hcardI).symm
  let Need (k : Fin r') : Finset I := Finset.univ.filter (needPred (c := c) m k)
  have hNeed_le_R : ∀ k : Fin r', (Need k).card ≤ (R k).card := fun k ↦ by
    have hc : (Need k).card = Fintype.card I - m k := card_filter_ne_inl m k
    rw [hc, hcardI, hRcard k]; have hk := hcard k; omega
  let φ : ∀ k : Fin r', Need k ↪ R k := fun k ↦
    (Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_coe] using hNeed_le_R k)).some
  let U' : Fin (r' + 1) → Finset V := fun a ↦ U (a.cast hr_eq)
  have hmem_U' : ∀ x a, mpVal m (fun t ↦ (eLast t).val) (fun i j ↦ (f i j).val)
      (fun i j ↦ (g i j).val) (fun k y ↦ (φ k y).val) x a ∈ U' (mpPart m x a) := fun x a ↦ by
    rcases x with ⟨i, j⟩ | t <;> refine Fin.lastCases ?_ (fun k ↦ ?_) a
    · dsimp only [mpVal, mpPart, U']; rw [Fin.lastCases_last, Fin.lastCases_last]
      exact hMs i (g i j).property
    · dsimp only [mpVal, mpPart, U']; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      split_ifs with hik
      · subst hik; exact hMs i (f i j).property
      · exact (hRs k ▸ Finset.sdiff_subset) (φ k ⟨.inl ⟨i, j⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩⟩).property
    · dsimp only [mpVal, mpPart, U']; rw [Fin.lastCases_last]
      convert (eLast t).property using 2; exact Fin.ext (by simp [r'])
    · dsimp only [mpVal, mpPart, U']; rw [Fin.lastCases_castSucc]
      exact (hRs k ▸ Finset.sdiff_subset) (φ k ⟨.inr t,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial⟩⟩).property
  have hval_inj : ∀ {x₁ x₂ : I} {a₁ a₂ : Fin (r' + 1)},
      mpVal m (fun t ↦ (eLast t).val) (fun i j ↦ (f i j).val) (fun i j ↦ (g i j).val)
        (fun k y ↦ (φ k y).val) x₁ a₁ =
      mpVal m (fun t ↦ (eLast t).val) (fun i j ↦ (f i j).val) (fun i j ↦ (g i j).val)
        (fun k y ↦ (φ k y).val) x₂ a₂ → x₁ = x₂ ∧ a₁ = a₂ :=
    mpVal_inj (U := U') (M := M) (R := R)
      (fun i j hij ↦ hdisj (fun h ↦ hij (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))))
      (fun k ↦ hRs k ▸ Finset.disjoint_sdiff) (fun t₁ t₂ h ↦ eLast.injective (Subtype.ext h))
      (fun k j₁ j₂ h ↦ hf k (Subtype.ext h)) (fun k j₁ j₂ h ↦ hg k (Subtype.ext h))
      (fun k j₁ j₂ h ↦ hfg k j₁ j₂ (Subtype.ext h))
      (fun k y₁ y₂ h ↦ (φ k).injective (Subtype.ext h))
      (fun k j ↦ (f k j).property) (fun k j ↦ (g k j).property) (fun k y ↦ (φ k y).property) hmem_U'
  let ψ : (Σ _ : Fin n, Fin r) → V := fun ⟨q, b⟩ ↦
    mpVal m (fun t ↦ (eLast t).val) (fun i j ↦ (f i j).val) (fun i j ↦ (g i j).val)
      (fun k y ↦ (φ k y).val) (eI q) (b.cast hr_eq.symm)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨q₁, b₁⟩ ⟨q₂, b₂⟩ hEq
    obtain ⟨hx, ha⟩ := hval_inj hEq
    obtain rfl := eI.injective hx
    obtain rfl : b₁ = b₂ := Fin.ext (congrArg (Fin.val : Fin (r' + 1) → ℕ) ha)
    rfl
  refine ⟨⟨⟨ψ, fun {u v} huv ↦ ?_⟩, hψ_inj⟩, ?_⟩
  · rcases u with ⟨q₁, b₁⟩; rcases v with ⟨q₂, b₂⟩
    rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
    have ha_ne : b₁.cast hr_eq.symm ≠ b₂.cast hr_eq.symm := fun h ↦
      hne (congrArg (Sigma.mk q₁) (Fin.ext (congrArg (Fin.val : Fin (r' + 1) → ℕ) h)))
    by_cases hpart :
        mpPart m (eI q₁) (b₁.cast hr_eq.symm) = mpPart m (eI q₁) (b₂.cast hr_eq.symm)
    · refine Fin.lastCases (motive := fun p ↦
          mpPart m (eI q₁) (b₁.cast hr_eq.symm) = p → G.Adj (ψ ⟨q₁, b₁⟩) (ψ ⟨q₁, b₂⟩))
        (fun hp ↦ ?_) (fun k hp ↦ ?_) (mpPart m (eI q₁) (b₁.cast hr_eq.symm)) rfl
      · obtain ⟨_, _, ha1⟩ := mpPart_eq_last hp
        obtain ⟨_, _, ha2⟩ := mpPart_eq_last (hpart.symm.trans hp)
        exact absurd (ha1.trans ha2.symm) ha_ne
      · rcases mpPart_eq_castSucc hp with ⟨j₁, hx1, ha1⟩ | ⟨j₁, hx1, ha1⟩ | ⟨ha1, hx₁⟩ <;>
          rcases mpPart_eq_castSucc (hpart.symm.trans hp) with
            ⟨j₂, hx2, ha2⟩ | ⟨j₂, hx2, ha2⟩ | ⟨ha2, hx₂⟩ <;>
          first
          | exact absurd (ha1.trans ha2.symm) ha_ne
          | (have hj : j₁ = j₂ :=
                eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl.inj (hx1.symm.trans hx2))).2
             first
             | simpa [ψ, mpVal, hx1, ha1, ha2, hj] using hfg_adj k j₂
             | simpa [ψ, mpVal, hx1, ha1, ha2, hj] using (hfg_adj k j₂).symm)
          | (rw [hx1] at hx₂; exact absurd rfl (Finset.mem_filter.mp hx₂).2)
          | (rw [hx2] at hx₁; exact absurd rfl (Finset.mem_filter.mp hx₁).2)
    · exact hadj _ _ (fun h ↦ hpart (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))) _
        (hmem_U' (eI q₁) (b₁.cast hr_eq.symm)) _ (hmem_U' (eI q₁) (b₂.cast hr_eq.symm))
  · intro hc0 k hmk q
    have hmem := hmem_U' (eI q) ((Fin.castLE (by omega) k).cast hr_eq.symm)
    rcases heq : eI q with ⟨i, j⟩ | t
    · have hik : i ≠ k := fun h ↦ by
        subst h; exact Fin.elim0 (j.cast hmk)
      have hcast : ((Fin.castLE (by omega) k : Fin r).cast hr_eq.symm : Fin (r' + 1)) =
          k.castSucc := Fin.ext rfl
      have hU_idx : Fin.cast hr_eq k.castSucc = Fin.castLE (by omega) k := Fin.ext rfl
      rw [heq, hcast] at hmem
      simp only [mpPart, Fin.lastCases_castSucc] at hmem
      dsimp only [U'] at hmem
      rw [hU_idx] at hmem
      simpa [ψ, heq, hcast] using hmem
    · exact Fin.elim0 (t.cast hc0)

/-- Matching-aided multi-part clique-union assembly: given `2 ≤ r` pairwise disjoint, completely
cross-adjacent finsets `U : Fin r → Finset V` and matching sizes `m : Fin (r - 1) → ℕ` with
`∑ i, m i + (U ⟨r - 1, by omega⟩).card = n`, if each `G.induce (U (Fin.castLE _ i))` contains an
`m i`-edge matching and each `U (Fin.castLE _ i)` has cardinality at least `n + m i`, then `G`
contains `cliqueUnion (fun _ : Fin n ↦ r)`. -/
theorem cliqueUnion_const_isContained_of_matching_parts {V : Type*} {G : SimpleGraph V}
    {r n : ℕ} (hr : 2 ≤ r) {U : Fin r → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (m : Fin (r - 1) → ℕ)
    (hsum : ∑ i, m i + (U ⟨r - 1, by omega⟩).card = n)
    (hmatch : ∀ i : Fin (r - 1),
      cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑ G.induce (U (Fin.castLE (by omega) i) : Set V))
    (hcard : ∀ i : Fin (r - 1), n + m i ≤ (U (Fin.castLE (by omega) i)).card) :
    cliqueUnion (fun _ : Fin n ↦ r) ⊑ G :=
  ⟨(exists_copy_of_matching_parts hr hdisj hadj m hsum hmatch hcard).choose⟩

/-- Covering induced-subgraph refinement of
`SimpleGraph.cliqueUnion_const_isContained_of_matching_parts`: when `U ⟨r - 1, _⟩ = ∅`,
`m k = 0`, and `(U (Fin.castLE _ k)).card = n`, there exists a `r * n`-element finset `T`
containing `U (Fin.castLE _ k)` such that `G.induce (T : Set V)` contains `n` disjoint copies of
`K_r`. -/
theorem exists_cliqueUnion_const_induce_covering_of_matching_parts {V : Type*} {G : SimpleGraph V}
    {r n : ℕ} (hr : 2 ≤ r) {U : Fin r → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (U i) (U j)))
    (hadj : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ v ∈ U j, G.Adj u v)
    (m : Fin (r - 1) → ℕ)
    (hsum : ∑ i, m i + (U ⟨r - 1, by omega⟩).card = n)
    (hmatch : ∀ i : Fin (r - 1),
      cliqueUnion (fun _ : Fin (m i) ↦ 2) ⊑ G.induce (U (Fin.castLE (by omega) i) : Set V))
    (hcard : ∀ i : Fin (r - 1), n + m i ≤ (U (Fin.castLE (by omega) i)).card)
    (hlast0 : (U ⟨r - 1, by omega⟩).card = 0)
    (k : Fin (r - 1)) (hmk : m k = 0) (hkcard : (U (Fin.castLE (by omega) k)).card = n) :
    ∃ T : Finset V, T.card = r * n ∧ U (Fin.castLE (by omega) k) ⊆ T ∧
      cliqueUnion (fun _ : Fin n ↦ r) ⊑ G.induce (T : Set V) := by
  classical
  have hcopy := exists_copy_of_matching_parts hr hdisj hadj m hsum hmatch hcard
  let φ := hcopy.choose
  have hφ_cov := hcopy.choose_spec hlast0 k hmk
  let T : Finset V := Finset.univ.map ⟨φ, fun _ _ h ↦ φ.injective h⟩
  have hT_card : T.card = r * n := by
    simp [T, mul_comm]
  let S₀ : Finset V := Finset.univ.image (fun q : Fin n ↦ φ ⟨q, Fin.castLE (by omega) k⟩)
  have hS₀_inj : Function.Injective (fun q : Fin n ↦ φ ⟨q, Fin.castLE (by omega) k⟩) :=
    fun q₁ q₂ h ↦ (Sigma.mk.inj_iff.mp (φ.injective h)).1
  have hS₀_sub_U : S₀ ⊆ U (Fin.castLE (by omega) k) := fun v hv ↦ by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    exact hφ_cov q
  have hS₀_card : (U (Fin.castLE (by omega) k)).card ≤ S₀.card := by
    rw [Finset.card_image_of_injective _ hS₀_inj, Finset.card_univ, Fintype.card_fin, hkcard]
  have hU_eq_S₀ : U (Fin.castLE (by omega) k) = S₀ :=
    (Finset.eq_of_subset_of_card_le hS₀_sub_U hS₀_card).symm
  have hU_sub_T : U (Fin.castLE (by omega) k) ⊆ T := by
    rw [hU_eq_S₀]
    intro v hv
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  refine ⟨T, hT_card, hU_sub_T, ⟨⟨⟨fun x ↦ ⟨φ x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩,
    fun {u v} huv ↦ φ.toHom.map_adj huv⟩, fun _ _ h ↦ φ.injective (Subtype.ext_iff.mp h)⟩⟩⟩

end StructuralHelpers

/-! ### 4. Burr–Roberts Lower Bound and `[Nontrivial]` Witnesses -/

section BurrRobertsLowerBound

private lemma not_hasConnectedExtension_cliqueUnion_of_forall_lt {ι : Type*} {ns : ι → ℕ}
    {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hlt : ∀ i : ι, ns i < Fintype.card W) :
    ¬ (cliqueUnion ns).HasConnectedExtension H := by
  rw [hasConnectedExtension_iff_exists_connectedComponent]
  rintro ⟨C, ⟨c⟩⟩
  obtain ⟨⟨i₀, x₀⟩, hv₀⟩ := C.nonempty_supp
  have hcomp : ∀ u ∈ C.supp, u.1 = i₀ := fun u hu ↦ by
    obtain ⟨p⟩ := C.reachable_of_mem_supp hv₀ hu
    have hwalk : ∀ {a b : Σ i, Fin (ns i)}, (cliqueUnion ns).Walk a b → a.1 = b.1 := by
      intro a b q
      induction q with | nil => rfl | cons hab _ ih => exact (cliqueUnion_adj.mp hab).2.trans ih
    exact (hwalk p).symm
  let ψ : C.supp → Fin (ns i₀) := fun ⟨u, hu⟩ ↦ u.2.cast (congrArg ns (hcomp u hu))
  have hψ_inj : Function.Injective ψ := fun ⟨⟨i₁, y₁⟩, h₁⟩ ⟨⟨i₂, y₂⟩, h₂⟩ hEq ↦ by
    have hi₁ : i₁ = i₀ := hcomp _ h₁; have hi₂ : i₂ = i₀ := hcomp _ h₂
    rcases hi₁ with rfl; rcases hi₂ with rfl
    obtain rfl : y₁ = y₂ := Fin.ext (congrArg Fin.val hEq); rfl
  have hcard := Fintype.card_le_of_injective (ψ ∘ c) (hψ_inj.comp c.injective)
  rw [Fintype.card_fin] at hcard; exact absurd (lt_of_le_of_lt hcard (hlt i₀)) (lt_irrefl _)

/-- Burr–Roberts lower bound for two-color connected Ramsey numbers of uniform disjoint clique
unions: for `2 ≤ r` and `1 ≤ n`,
`(r ^ 2 - r + 1) * n - r + 1 ≤ connectedEdgeRamseyNumber₂ (n K_r) (n K_r)`,
witnessed by `cliqueUnion (Fin.cases (n - 1) (fun _ : Fin (r - 1) ↦ r * n - 1))`. -/
theorem le_connectedEdgeRamseyNumber₂_cliqueUnion {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    (r ^ 2 - r + 1) * n - r + 1 ≤
      connectedEdgeRamseyNumber₂
        (cliqueUnion (fun _ : Fin n ↦ r)) (cliqueUnion (fun _ : Fin n ↦ r)) := by
  let r' := r - 1; have hr_eq : r' + 1 = r := Nat.sub_add_cancel (by omega)
  let ns : Fin (r' + 1) → ℕ := Fin.cases (n - 1) (fun _ : Fin r' ↦ r * n - 1)
  let G := cliqueUnion ns
  have hno_G : ¬ G.HasConnectedExtension (cliqueUnion (fun _ : Fin n ↦ r)) := by
    refine not_hasConnectedExtension_cliqueUnion_of_forall_lt (Fin.cases ?_ (fun _ ↦ ?_))
    · simp only [ns, Fin.cases_zero, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have h2n : 2 * n ≤ n * r := by rw [Nat.mul_comm 2 n]; exact Nat.mul_le_mul_left n hr
      omega
    · simp only [ns, Fin.cases_succ, Fintype.card_sigma, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
      have hpos : 1 ≤ r * n := Nat.mul_pos (by omega) hn
      rw [Nat.mul_comm n r]; omega
  have hno_Gc : ¬ Gᶜ.HasConnectedExtension (cliqueUnion (fun _ : Fin n ↦ r)) := by
    intro h
    obtain ⟨S, hcl, hdisj⟩ := cliqueUnion_const_isContained_iff.mp h.isContained
    have hzero : ∀ k : Fin n, ∃ x : Fin (ns 0), (⟨0, x⟩ : Σ i, Fin (ns i)) ∈ S k := fun k ↦ by
      let π : S k → Fin (r' + 1) := fun u ↦ u.val.1
      have hπ_inj : Function.Injective π := fun ⟨u, hu⟩ ⟨v, hv⟩ hEq ↦ by
        by_contra hne
        have huv : u ≠ v := fun h ↦ hne (Subtype.ext h)
        exact ((G.compl_adj u v).mp ((hcl k).isClique hu hv huv)).2
          (cliqueUnion_adj.mpr ⟨huv, hEq⟩)
      have hcard_eq : Fintype.card (S k) = Fintype.card (Fin (r' + 1)) := by
        rw [Fintype.card_coe, (hcl k).card_eq, Fintype.card_fin, hr_eq]
      obtain ⟨⟨⟨i, x⟩, huS⟩, hu0⟩ :=
        ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, hcard_eq⟩).2 0
      change i = 0 at hu0; subst hu0; exact ⟨x, huS⟩
    let φ : Fin n → Fin (n - 1) := fun k ↦ (hzero k).choose
    have hφ_inj : Function.Injective φ := fun k₁ k₂ hEq ↦ by
      by_contra hne
      have h1 := (hzero k₁).choose_spec
      have h2 := (hzero k₂).choose_spec
      change (⟨0, φ k₁⟩ : Σ i, Fin (ns i)) ∈ S k₁ at h1
      change (⟨0, φ k₂⟩ : Σ i, Fin (ns i)) ∈ S k₂ at h2
      rw [hEq] at h1
      exact Finset.disjoint_left.mp (hdisj hne) h1 h2
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fin] at hcard; omega
  have hlt := lt_connectedEdgeRamseyNumber₂_of_avoid hno_G hno_Gc
  have hcardV : Nat.card (Σ i : Fin (r' + 1), Fin (ns i)) = (r ^ 2 - r + 1) * n - r := by
    rw [Nat.card_eq_fintype_card, card_cliqueUnion_verts, Fin.sum_univ_succ]
    simp only [ns, Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hrn : 1 ≤ r * n := Nat.mul_pos (by omega) hn
    have hrsq : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_self r
    have hle : r ≤ (r ^ 2 - r + 1) * n := by
      have h1 : r ≤ r ^ 2 - r + 1 := by
        have h2 : 2 * r ≤ r ^ 2 + 1 := by nlinarith
        omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ hn)
    have hrr' : (r' : ℤ) = (r : ℤ) - 1 := by simp [r', Nat.cast_sub (by omega : 1 ≤ r)]
    zify [hn, hrn, hrsq, hle]; rw [hrr']; ring
  rw [hcardV] at hlt; omega

/-- Concrete `[Nontrivial]` separation witnesses for connected-extension containment and
Burr–Roberts connected Ramsey numbers: evaluates `12 ≤ connectedMulticolorRamsey 2 (2 K_3)`,
proves `¬ (⊤ : SimpleGraph (Fin 11)).IsConnectedEdgeRamsey (fun _ : Fin 2 ↦ 2 K_3)`, and exhibits
positive and negative `HasConnectedExtension` witnesses on `8`-vertex graphs (`K_8`,
`4 K_1 ⊔ K_4`, and `2 K_4`). -/
theorem exists_nontrivial_connectedExtremal_witness :
    Nontrivial (Fin 8) ∧ Nontrivial (Fin 12) ∧
      12 ≤ connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 2 ↦ 3)) ∧
      ¬ (⊤ : SimpleGraph (Fin 11)).IsConnectedEdgeRamsey
        (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 2 ↦ 3)) ∧
      (⊤ : SimpleGraph (Fin 8)).HasConnectedExtension (cliqueUnion (fun _ : Fin 2 ↦ 3)) ∧
      ((⊥ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).HasConnectedExtension
        (cliqueUnion (fun _ : Fin 2 ↦ 2)) ∧
      cliqueUnion (fun _ : Fin 2 ↦ 3) ⊑ cliqueUnion (fun _ : Fin 2 ↦ 4) ∧
      ¬ (cliqueUnion (fun _ : Fin 2 ↦ 4)).HasConnectedExtension
        (cliqueUnion (fun _ : Fin 2 ↦ 3)) := by
  have h12 : 12 ≤ connectedMulticolorRamsey 2 (cliqueUnion (fun _ : Fin 2 ↦ 3)) := by
    rw [connectedMulticolorRamsey_two]
    simpa only [Nat.reducePow, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul] using
      le_connectedEdgeRamseyNumber₂_cliqueUnion (r := 3) (n := 2) (by decide) (by decide)
  have h11 : ¬ (⊤ : SimpleGraph (Fin 11)).IsConnectedEdgeRamsey
      (fun _ : Fin 2 ↦ cliqueUnion (fun _ : Fin 2 ↦ 3)) := by
    rw [← lt_connectedEdgeRamseyNumber_iff, ← connectedMulticolorRamsey_def]; omega
  have hpos_top : (⊤ : SimpleGraph (Fin 8)).HasConnectedExtension
      (cliqueUnion (fun _ : Fin 2 ↦ 3)) := by
    rw [hasConnectedExtension_iff_isContained_of_connected connected_top, isContained_top_iff]
    exact Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_sigma])
  have hpos_disc :
      ((⊥ : SimpleGraph (Fin 4)) ⊕g (⊤ : SimpleGraph (Fin 4))).HasConnectedExtension
        (cliqueUnion (fun _ : Fin 2 ↦ 2)) := by
    have h4 : IsConnectedExtension (cliqueUnion (fun _ : Fin 2 ↦ 2)) (⊤ : SimpleGraph (Fin 4)) :=
      ⟨connected_top, isContained_top_iff.mpr
        (Function.Embedding.nonempty_of_card_le (by simp [Fintype.card_sigma]))⟩
    exact HasConnectedExtension.of_isConnectedExtension h4
      (Embedding.sumInr (G := (⊥ : SimpleGraph (Fin 4)))
        (H := (⊤ : SimpleGraph (Fin 4)))).isContained
  have hsub : cliqueUnion (fun _ : Fin 2 ↦ 3) ⊑ cliqueUnion (fun _ : Fin 2 ↦ 4) :=
    ⟨⟨⟨fun ⟨i, x⟩ ↦ ⟨i, x.castLE (by decide)⟩, fun {u v} huv ↦ by
      rcases u with ⟨i, x⟩; rcases v with ⟨j, y⟩
      rcases cliqueUnion_adj.mp huv with ⟨hne, rfl⟩
      exact cliqueUnion_adj_mk_self.mpr fun h ↦
        hne (congrArg (Sigma.mk i) (Fin.castLE_injective (by decide) h))⟩,
      fun ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h ↦ by
        rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hx⟩
        exact congrArg (Sigma.mk i₁) (Fin.castLE_injective (by decide) (eq_of_heq hx))⟩⟩
  have hneg : ¬ (cliqueUnion (fun _ : Fin 2 ↦ 4)).HasConnectedExtension
      (cliqueUnion (fun _ : Fin 2 ↦ 3)) :=
    not_hasConnectedExtension_cliqueUnion_of_forall_lt fun _ ↦ by simp [Fintype.card_sigma]
  exact ⟨inferInstance, inferInstance, h12, h11, hpos_top, hpos_disc, hsub, hneg⟩

end BurrRobertsLowerBound

end SimpleGraph
