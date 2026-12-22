module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Induced Vertex-Ramsey Arrows, Complement Duality, and Disjoint-Union Invariance

This module develops the induced vertex-Ramsey arrow relation `SimpleGraph.IsInducedVertexRamsey`
on `SimpleGraph`, requiring monochromatic induced target embeddings (`H i ↪g G`) rather than
not-necessarily-induced copies (`Copy (H i) G`). We establish its induced color-class
characterization (`⊴`), functoriality under induced containment and graph isomorphism, implication
to `SimpleGraph.IsVertexRamsey` and extended-girth obstruction, exact De Morgan duality under graph
complementation (`SimpleGraph.Embedding.complEquiv`), collapse to `SimpleGraph.IsVertexRamsey` on
complete target graphs (`⊤`), single-component factorization and invariance under indexed and
binary disjoint unions when all target graphs are connected, and concrete separation and
sharpness witnesses on `Fin 3`, `Fin 5`, and the `6`-vertex wheel `K₁ ∨ C₅`.

## Main declarations

- `SimpleGraph.IsInducedVertexRamsey`, `SimpleGraph.isInducedVertexRamsey_def`,
  `SimpleGraph.isInducedVertexRamsey_iff`,
  `SimpleGraph.isInducedVertexRamsey_iff_exists_isIndContained_induce`:
  induced vertex-Ramsey arrow predicate and induced color-class characterization.
- `SimpleGraph.IsIndContained.isInducedVertexRamsey`,
  `SimpleGraph.IsInducedVertexRamsey.mono_target`,
  `SimpleGraph.Iso.isInducedVertexRamsey_iff`,
  `SimpleGraph.isInducedVertexRamsey_iff_of_target_iso`,
  `SimpleGraph.IsInducedVertexRamsey.isVertexRamsey`, `SimpleGraph.IsInducedVertexRamsey.egirth_le`:
  host/target monotonicity under `⊴`, isomorphism invariance, implication to `IsVertexRamsey`, and
  extended-girth obstruction.
- `SimpleGraph.IsInducedVertexRamsey.compl`, `SimpleGraph.isInducedVertexRamsey_compl_iff`,
  `SimpleGraph.isInducedVertexRamsey_completeGraph_iff`,
  `SimpleGraph.isInducedVertexRamsey_bot_iff_compl`,
  `SimpleGraph.isInducedVertexRamsey_completeGraph_fin_two_iff_not_colorable`,
  `SimpleGraph.isInducedVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber`:
  complement duality, complete-target and edgeless-target specializations, and chromatic-number
  characterizations.
- `SimpleGraph.Embedding.disjointUnionMk`, `SimpleGraph.Embedding.disjointUnionMk_apply`,
  `SimpleGraph.Hom.fst_eq_of_walk_disjointUnion`,
  `SimpleGraph.Connected.exists_disjointUnionMk_comp_eq`,
  `SimpleGraph.Connected.isIndContained_disjointUnion_iff`,
  `SimpleGraph.isInducedVertexRamsey_disjointUnion_iff_exists_of_connected`,
  `SimpleGraph.isInducedVertexRamsey_disjointUnion_iff_of_connected`,
  `SimpleGraph.isInducedVertexRamsey_sum_iff_of_connected`:
  canonical fiber embeddings into `disjointUnion` and connected-target disjoint-union invariance.
- `SimpleGraph.not_isInducedVertexRamsey_top_of_ne_top`,
  `SimpleGraph.isVertexRamsey_top_fin_five_pathGraph_three`,
  `SimpleGraph.not_isInducedVertexRamsey_top_fin_five_pathGraph_three`,
  `SimpleGraph.isInducedVertexRamsey_wheel_five_pathGraph_three`,
  `SimpleGraph.exists_nontrivial_isInducedVertexRamsey_separation`,
  `SimpleGraph.exists_nontrivial_isVertexRamsey_not_isInducedVertexRamsey`,
  `SimpleGraph.exists_not_connected_disjointUnion_isInducedVertexRamsey_separation`:
  complete-host obstruction, separation between `IsVertexRamsey` and `IsInducedVertexRamsey`,
  positive wheel witness for `(P₃, P₃)`, and sharpness of target connectivity.

## References

* Maria Axenovich, Patrick Schmitteckert, *Non-isomorphic graphs have distinct vertex-Ramsey
  classes*, arXiv:2610.03704 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced Vertex-Ramsey Definition, Functoriality, and Complement Duality -/

section DefsAndDuality

/-- A simple graph `G` on `V` is induced vertex-Ramsey for a `κ`-indexed family of target graphs
`H` if every vertex coloring `c : V → κ` admits a color `i : κ` and an induced graph embedding
`f : H i ↪g G` whose image is monochromatic of color `i`. -/
@[expose]
def IsInducedVertexRamsey {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) : Prop :=
  ∀ c : V → κ, ∃ (i : κ) (f : H i ↪g G), ∀ w : W i, c (f w) = i

/-- Definitional unfolding of `SimpleGraph.IsInducedVertexRamsey`. -/
lemma isInducedVertexRamsey_def {V κ : Type*} {W : κ → Type*} (G : SimpleGraph V)
    (H : ∀ i, SimpleGraph (W i)) :
    G.IsInducedVertexRamsey H =
      (∀ c : V → κ, ∃ (i : κ) (f : H i ↪g G), ∀ w : W i, c (f w) = i) := by rfl

/-- Characterization of `SimpleGraph.IsInducedVertexRamsey` via monochromatic induced target
embeddings. -/
lemma isInducedVertexRamsey_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    G.IsInducedVertexRamsey H ↔
      ∀ c : V → κ, ∃ (i : κ) (f : H i ↪g G), ∀ w : W i, c (f w) = i := by rfl

/-- A graph `G` is induced vertex-Ramsey for `H` if and only if for every vertex coloring
`c : V → κ`, some color class `{v | c v = i}` induces a subgraph inducingly containing `H i`. -/
theorem isInducedVertexRamsey_iff_exists_isIndContained_induce {V κ : Type*} {W : κ → Type*}
    {G : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} :
    G.IsInducedVertexRamsey H ↔ ∀ c : V → κ, ∃ i : κ, H i ⊴ G.induce {v | c v = i} := by
  rw [isInducedVertexRamsey_iff]
  refine forall_congr' fun c ↦ exists_congr fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨f, hf⟩
    exact ⟨⟨⟨fun w ↦ ⟨f w, hf w⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
      f.map_adj_iff⟩⟩
  · rintro ⟨g⟩
    exact ⟨(Embedding.induce {v | c v = i}).comp g, fun w ↦ (g w).property⟩

/-- Upward monotonicity of `SimpleGraph.IsInducedVertexRamsey` in the host graph under
`G ⊴ G'`. -/
theorem IsIndContained.isInducedVertexRamsey {V V' κ : Type*} {W : κ → Type*}
    {G : SimpleGraph V} {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)}
    (h : G ⊴ G') (hR : G.IsInducedVertexRamsey H) : G'.IsInducedVertexRamsey H := by
  obtain ⟨g⟩ := h
  rw [isInducedVertexRamsey_iff] at hR ⊢
  intro c
  obtain ⟨i, f, hf⟩ := hR (c ∘ g)
  exact ⟨i, g.comp f, hf⟩

/-- Downward monotonicity of `SimpleGraph.IsInducedVertexRamsey` in the target family under
`H' i ⊴ H i`. -/
theorem IsInducedVertexRamsey.mono_target {V κ : Type*} {W W' : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)}
    (hR : G.IsInducedVertexRamsey H) (hH : ∀ i, H' i ⊴ H i) : G.IsInducedVertexRamsey H' := by
  rw [isInducedVertexRamsey_iff] at hR ⊢
  intro c
  obtain ⟨i, f, hf⟩ := hR c
  obtain ⟨g⟩ := hH i
  exact ⟨i, f.comp g, fun w ↦ hf (g w)⟩

/-- Invariance of `SimpleGraph.IsInducedVertexRamsey` under graph isomorphism of the host
graph. -/
theorem Iso.isInducedVertexRamsey_iff {V V' κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {G' : SimpleGraph V'} {H : ∀ i, SimpleGraph (W i)} (e : G ≃g G') :
    G.IsInducedVertexRamsey H ↔ G'.IsInducedVertexRamsey H :=
  ⟨e.isIndContained.isInducedVertexRamsey, e.isIndContained'.isInducedVertexRamsey⟩

/-- Invariance of `SimpleGraph.IsInducedVertexRamsey` under componentwise graph isomorphisms of the
target family. -/
theorem isInducedVertexRamsey_iff_of_target_iso {V κ : Type*} {W W' : κ → Type*}
    {G : SimpleGraph V} {H : ∀ i, SimpleGraph (W i)} {H' : ∀ i, SimpleGraph (W' i)}
    (e : ∀ i, H i ≃g H' i) :
    G.IsInducedVertexRamsey H ↔ G.IsInducedVertexRamsey H' :=
  ⟨fun h ↦ h.mono_target fun i ↦ (e i).isIndContained',
    fun h ↦ h.mono_target fun i ↦ (e i).isIndContained⟩

/-- Every induced vertex-Ramsey host graph is also vertex-Ramsey for the same target family. -/
theorem IsInducedVertexRamsey.isVertexRamsey {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} (h : G.IsInducedVertexRamsey H) : G.IsVertexRamsey H := by
  rw [isInducedVertexRamsey_iff] at h
  rw [isVertexRamsey_iff]
  intro c
  obtain ⟨i, f, hf⟩ := h c
  exact ⟨i, f.toCopy, hf⟩

/-- Extended-girth obstruction for `SimpleGraph.IsInducedVertexRamsey`: if every target vertex type
`W j` is nonempty and `G` is induced vertex-Ramsey for `H`, then `G.egirth ≤ (H i).egirth` for
every color `i`. -/
theorem IsInducedVertexRamsey.egirth_le {V κ : Type*} {W : κ → Type*} [∀ j, Nonempty (W j)]
    {G : SimpleGraph V} {H : ∀ j, SimpleGraph (W j)} (hR : G.IsInducedVertexRamsey H) (i : κ) :
    G.egirth ≤ (H i).egirth :=
  hR.isVertexRamsey.egirth_le i

/-- Complement forward transport for `SimpleGraph.IsInducedVertexRamsey`. -/
theorem IsInducedVertexRamsey.compl {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} (h : G.IsInducedVertexRamsey H) :
    Gᶜ.IsInducedVertexRamsey (fun i ↦ (H i)ᶜ) := by
  rw [isInducedVertexRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, f, hf⟩ := h c
  exact ⟨i, Embedding.complEquiv f, hf⟩

/-- Complement duality for `SimpleGraph.IsInducedVertexRamsey`: `Gᶜ` is induced vertex-Ramsey for
`fun i ↦ (H i)ᶜ` if and only if `G` is induced vertex-Ramsey for `H`. -/
theorem isInducedVertexRamsey_compl_iff {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} :
    Gᶜ.IsInducedVertexRamsey (fun i ↦ (H i)ᶜ) ↔ G.IsInducedVertexRamsey H := by
  refine ⟨fun h ↦ ?_, IsInducedVertexRamsey.compl⟩
  rw [isInducedVertexRamsey_iff] at h ⊢
  intro c
  obtain ⟨i, f, hf⟩ := h c
  exact ⟨i, Embedding.complEquiv.symm f, hf⟩

/-- When all target graphs are complete (`⊤`), `SimpleGraph.IsInducedVertexRamsey` coincides with
`SimpleGraph.IsVertexRamsey`. -/
theorem isInducedVertexRamsey_completeGraph_iff {V κ : Type*} {W : κ → Type*}
    {G : SimpleGraph V} :
    G.IsInducedVertexRamsey (fun i ↦ (⊤ : SimpleGraph (W i))) ↔
      G.IsVertexRamsey (fun i ↦ (⊤ : SimpleGraph (W i))) := by
  simp only [isInducedVertexRamsey_iff_exists_isIndContained_induce,
    isVertexRamsey_iff_exists_isContained_induce, top_isIndContained_iff_top_isContained]

/-- Induced vertex-Ramsey arrowing of edgeless target graphs (`⊥`) is equivalent to ordinary
vertex-Ramsey arrowing of complete target graphs (`⊤`) by the complement host graph `Gᶜ`. -/
theorem isInducedVertexRamsey_bot_iff_compl {V κ : Type*} {W : κ → Type*} {G : SimpleGraph V} :
    G.IsInducedVertexRamsey (fun i ↦ (⊥ : SimpleGraph (W i))) ↔
      Gᶜ.IsVertexRamsey (fun i ↦ (⊤ : SimpleGraph (W i))) := by
  rw [← isInducedVertexRamsey_compl_iff]
  simp only [compl_bot, isInducedVertexRamsey_completeGraph_iff]

/-- A graph `G` is induced vertex-Ramsey for `k` copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) if and
only if `G` is not properly `k`-colorable. -/
theorem isInducedVertexRamsey_completeGraph_fin_two_iff_not_colorable {V : Type*}
    {G : SimpleGraph V} {k : ℕ} :
    G.IsInducedVertexRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin 2))) ↔ ¬ G.Colorable k := by
  rw [isInducedVertexRamsey_completeGraph_iff,
    isVertexRamsey_completeGraph_fin_two_iff_not_colorable]

/-- A graph `G` is induced vertex-Ramsey for `k` copies of `K₂` (`⊤ : SimpleGraph (Fin 2)`) if and
only if `(k + 1 : ℕ∞) ≤ G.chromaticNumber`. -/
theorem isInducedVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber {V : Type*}
    {G : SimpleGraph V} {k : ℕ} :
    G.IsInducedVertexRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin 2))) ↔
      (k + 1 : ℕ∞) ≤ G.chromaticNumber := by
  rw [isInducedVertexRamsey_completeGraph_iff,
    isVertexRamsey_completeGraph_fin_two_iff_le_chromaticNumber]

end DefsAndDuality

/-! ### 2. Disjoint-Union Embeddings and Connected-Target Invariance -/

section DisjointUnion

/-- Canonical induced graph embedding of the `j`-th component `G j` into `disjointUnion G`. -/
@[expose]
def Embedding.disjointUnionMk {ι : Type*} {W : ι → Type*} (G : ∀ i, SimpleGraph (W i))
    (j : ι) : G j ↪g disjointUnion G where
  toFun w := ⟨j, w⟩
  inj' _ _ h := sigma_mk_injective h
  map_rel_iff' := disjointUnion_adj_mk_mk G j _ _

@[simp, grind =]
theorem Embedding.disjointUnionMk_apply {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (j : ι) (w : W j) :
    Embedding.disjointUnionMk G j w = ⟨j, w⟩ := rfl

/-- Any graph homomorphism `f : K →g disjointUnion F` maps the endpoints of any walk in `K` into
the same index fiber of `Σ j, V j`. -/
theorem Hom.fst_eq_of_walk_disjointUnion {ι W : Type*} {V : ι → Type*} {K : SimpleGraph W}
    {F : ∀ j, SimpleGraph (V j)} (f : K →g disjointUnion F) {u v : W} (p : K.Walk u v) :
    (f u).1 = (f v).1 := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact ((disjointUnion_adj F _ _).mp (f.map_adj hadj)).1.trans ih

/-- Every induced embedding of a connected graph `K` into an indexed disjoint union
`disjointUnion F` factors through a single component `Embedding.disjointUnionMk F j`. -/
theorem Connected.exists_disjointUnionMk_comp_eq {ι W : Type*} {V : ι → Type*}
    {K : SimpleGraph W} {F : ∀ j, SimpleGraph (V j)} (hK : K.Connected)
    (f : K ↪g disjointUnion F) :
    ∃ (j : ι) (g : K ↪g F j), (Embedding.disjointUnionMk F j).comp g = f := by
  obtain ⟨w₀⟩ := hK.nonempty
  let j₀ : ι := (f w₀).1
  have hj (w : W) : (f w).1 = j₀ := by
    obtain ⟨p⟩ := hK w₀ w
    exact (Hom.fst_eq_of_walk_disjointUnion f.toHom p).symm
  have hsigma {x : Σ j, V j} (hx : x.1 = j₀) : (⟨j₀, hx ▸ x.2⟩ : Σ j, V j) = x := by
    rcases x with ⟨j, v⟩
    dsimp only at hx ⊢
    subst hx
    rfl
  refine ⟨j₀, ⟨⟨fun w ↦ hj w ▸ (f w).2, fun w₁ w₂ h ↦ ?_⟩, fun {w₁ w₂} ↦ ?_⟩, ?_⟩
  · have h12 : (⟨j₀, hj w₁ ▸ (f w₁).2⟩ : Σ j, V j) = ⟨j₀, hj w₂ ▸ (f w₂).2⟩ :=
      congrArg (Sigma.mk j₀) h
    rw [hsigma (hj w₁), hsigma (hj w₂)] at h12
    exact f.injective h12
  · change (F j₀).Adj (hj w₁ ▸ (f w₁).2) (hj w₂ ▸ (f w₂).2) ↔ K.Adj w₁ w₂
    rw [← disjointUnion_adj_mk_mk F j₀, hsigma (hj w₁), hsigma (hj w₂), f.map_adj_iff]
  · exact RelEmbedding.ext fun w ↦ hsigma (hj w)

/-- A connected graph `K` is inducingly contained in `disjointUnion F` if and only if `K` is
inducingly contained in `F j` for some index `j : ι`. -/
theorem Connected.isIndContained_disjointUnion_iff {ι W : Type*} {V : ι → Type*}
    {K : SimpleGraph W} {F : ∀ j, SimpleGraph (V j)} (hK : K.Connected) :
    K ⊴ disjointUnion F ↔ ∃ j : ι, K ⊴ F j := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨j, h⟩ ↦ h.trans (Embedding.disjointUnionMk F j).isIndContained⟩
  obtain ⟨j, g, -⟩ := hK.exists_disjointUnionMk_comp_eq f
  exact ⟨j, g.isIndContained⟩

/-- For any indexed family `F` of host graphs and any family `H` of connected target graphs,
`disjointUnion F` is induced vertex-Ramsey for `H` if and only if some component `F j` is induced
vertex-Ramsey for `H`. -/
theorem isInducedVertexRamsey_disjointUnion_iff_exists_of_connected
    {ι κ : Type*} {V : ι → Type*} {W : κ → Type*} {F : ∀ j, SimpleGraph (V j)}
    {H : ∀ i, SimpleGraph (W i)} (hconn : ∀ i, (H i).Connected) :
    (disjointUnion F).IsInducedVertexRamsey H ↔ ∃ j : ι, (F j).IsInducedVertexRamsey H := by
  refine ⟨fun hU ↦ ?_,
    fun ⟨j, hj⟩ ↦ (Embedding.disjointUnionMk F j).isIndContained.isInducedVertexRamsey hj⟩
  by_contra! hnone
  have hbad : ∀ j : ι, ∃ c : V j → κ, ∀ (i : κ) (g : H i ↪g F j), ¬ ∀ w : W i, c (g w) = i :=
    fun j ↦ by simpa only [isInducedVertexRamsey_iff, not_forall, not_exists] using hnone j
  choose c hc using hbad
  obtain ⟨i, f, hf⟩ := isInducedVertexRamsey_iff.mp hU (fun x ↦ c x.1 x.2)
  obtain ⟨j, g, hfg⟩ := (hconn i).exists_disjointUnionMk_comp_eq f
  refine hc j i g fun w ↦ ?_
  have hfw : f w = ⟨j, g w⟩ := by
    simpa [Embedding.disjointUnionMk_apply] using (DFunLike.congr_fun hfg w).symm
  have hfw' := hf w
  rw [hfw] at hfw'
  exact hfw'

/-- **Connected-target disjoint-union invariance for `SimpleGraph.IsInducedVertexRamsey`.** For any
nonempty index type `ι`, host graph `G`, and family `H` of connected target graphs, the `ι`-fold
disjoint union `disjointUnion (fun _ : ι ↦ G)` is induced vertex-Ramsey for `H` if and only if `G`
is induced vertex-Ramsey for `H`. -/
theorem isInducedVertexRamsey_disjointUnion_iff_of_connected
    {ι V κ : Type*} [Nonempty ι] {W : κ → Type*} {G : SimpleGraph V}
    {H : ∀ i, SimpleGraph (W i)} (hconn : ∀ i, (H i).Connected) :
    (disjointUnion (fun _ : ι ↦ G)).IsInducedVertexRamsey H ↔ G.IsInducedVertexRamsey H := by
  rw [isInducedVertexRamsey_disjointUnion_iff_exists_of_connected hconn, exists_const]

private lemma sum_isLeft_eq_of_walk {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {K : SimpleGraph W} (f : K →g G₁ ⊕g G₂) {u v : W} (p : K.Walk u v) :
    (f u).isLeft = (f v).isLeft := by
  induction p with
  | nil => rfl
  | @cons u m v hadj _ ih =>
    have hstep := f.map_adj hadj
    rcases hu : f u with u₁ | u₂ <;> rcases hm : f m with m₁ | m₂
    · rw [hm] at ih; exact ih
    · rw [hu, hm] at hstep; exact (not_adj_sum_inl_inr u₁ m₂ hstep).elim
    · rw [hu, hm] at hstep; exact (not_adj_sum_inl_inr m₁ u₂ hstep.symm).elim
    · rw [hm] at ih; exact ih

/-- For any two simple graphs `G₁` and `G₂` and any family `H` of connected target graphs, the
binary disjoint sum `G₁ ⊕g G₂` is induced vertex-Ramsey for `H` if and only if `G₁` or `G₂` is
induced vertex-Ramsey for `H`. -/
theorem isInducedVertexRamsey_sum_iff_of_connected {V₁ V₂ κ : Type*} {W : κ → Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : ∀ i, SimpleGraph (W i)}
    (hconn : ∀ i, (H i).Connected) :
    (G₁ ⊕g G₂).IsInducedVertexRamsey H ↔
      G₁.IsInducedVertexRamsey H ∨ G₂.IsInducedVertexRamsey H := by
  refine ⟨fun hS ↦ ?_, fun h ↦ h.elim Embedding.sumInl.isIndContained.isInducedVertexRamsey
    Embedding.sumInr.isIndContained.isInducedVertexRamsey⟩
  by_contra! hnot
  obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ :
      (∃ c₁ : V₁ → κ, ∀ (i : κ) (g : H i ↪g G₁), ¬ ∀ w : W i, c₁ (g w) = i) ∧
      (∃ c₂ : V₂ → κ, ∀ (i : κ) (g : H i ↪g G₂), ¬ ∀ w : W i, c₂ (g w) = i) := by
    simpa only [isInducedVertexRamsey_iff, not_forall, not_exists] using hnot
  obtain ⟨i, f, hf⟩ := isInducedVertexRamsey_iff.mp hS (Sum.elim c₁ c₂)
  obtain ⟨w₀⟩ := (hconn i).nonempty
  have hside (w : W i) : (f w).isLeft = (f w₀).isLeft := by
    obtain ⟨p⟩ := (hconn i) w w₀
    exact sum_isLeft_eq_of_walk f.toHom p
  rcases hw₀ : f w₀ with v₀ | v₀
  · have hleft (w : W i) : ∃ v : V₁, f w = .inl v := by
      rcases hfw : f w with v | v
      · exact ⟨v, rfl⟩
      · have hs := hside w; rw [hfw, hw₀] at hs; cases hs
    choose g hg using hleft
    let emb : H i ↪g G₁ :=
      ⟨⟨g, fun w₁ w₂ h ↦ f.injective (by rw [hg w₁, hg w₂, h])⟩, fun {w₁ w₂} ↦ by
        change G₁.Adj (g w₁) (g w₂) ↔ (H i).Adj w₁ w₂
        rw [← sum_adj_inl (G := G₁) (H := G₂), ← hg w₁, ← hg w₂, f.map_adj_iff]⟩
    refine hc₁ i emb fun w ↦ ?_
    have hfw := hf w
    rw [hg w] at hfw
    exact hfw
  · have hright (w : W i) : ∃ v : V₂, f w = .inr v := by
      rcases hfw : f w with v | v
      · have hs := hside w; rw [hfw, hw₀] at hs; cases hs
      · exact ⟨v, rfl⟩
    choose g hg using hright
    let emb : H i ↪g G₂ :=
      ⟨⟨g, fun w₁ w₂ h ↦ f.injective (by rw [hg w₁, hg w₂, h])⟩, fun {w₁ w₂} ↦ by
        change G₂.Adj (g w₁) (g w₂) ↔ (H i).Adj w₁ w₂
        rw [← sum_adj_inr (G := G₁) (H := G₂), ← hg w₁, ← hg w₂, f.map_adj_iff]⟩
    refine hc₂ i emb fun w ↦ ?_
    have hfw := hf w
    rw [hg w] at hfw
    exact hfw

end DisjointUnion

/-! ### 3. Complete-Host Obstruction, Separation Witnesses, and Connectivity Sharpness -/

section Witnesses

/-- Positive witness on `Fin 3`: `K₃` is induced vertex-Ramsey for two copies of `K₂`. -/
theorem isInducedVertexRamsey_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsInducedVertexRamsey
      (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) :=
  isInducedVertexRamsey_completeGraph_iff.mpr isVertexRamsey_top_fin_three

/-- Negative witness on `Fin 3`: `pathGraph 3` is not induced vertex-Ramsey for two copies of
`K₂`. -/
theorem not_isInducedVertexRamsey_pathGraph_three :
    ¬ (pathGraph 3).IsInducedVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) :=
  fun h ↦ not_isVertexRamsey_pathGraph_three h.isVertexRamsey

/-- Negative witness on `Fin 3`: `⊥` on `Fin 3` is not induced vertex-Ramsey for two copies of
`K₂`. -/
theorem not_isInducedVertexRamsey_bot_fin_three :
    ¬ (⊥ : SimpleGraph (Fin 3)).IsInducedVertexRamsey
      (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2))) :=
  fun h ↦ not_isVertexRamsey_bot_fin_three h.isVertexRamsey

/-- Positive and negative separation witness for `SimpleGraph.IsInducedVertexRamsey` on `Fin 3`. -/
theorem exists_nontrivial_isInducedVertexRamsey_separation :
    Nontrivial (Fin 3) ∧
      (∃ G : SimpleGraph (Fin 3),
        G.IsInducedVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))) ∧
      (∃ G : SimpleGraph (Fin 3),
        ¬ G.IsInducedVertexRamsey (fun _ : Fin 2 ↦ (⊤ : SimpleGraph (Fin 2)))) :=
  ⟨inferInstance, ⟨⊤, isInducedVertexRamsey_top_fin_three⟩,
    ⟨pathGraph 3, not_isInducedVertexRamsey_pathGraph_three⟩⟩

/-- **Complete-host obstruction for `SimpleGraph.IsInducedVertexRamsey`.** Over any nonempty
palette `κ`, if no target graph `H i` is complete (`∀ i, H i ≠ ⊤`), then no complete graph
`⊤ : SimpleGraph V` is induced vertex-Ramsey for `H`. -/
theorem not_isInducedVertexRamsey_top_of_ne_top {V κ : Type*} [Nonempty κ] {W : κ → Type*}
    {H : ∀ i, SimpleGraph (W i)} (hne : ∀ i, H i ≠ ⊤) :
    ¬ (⊤ : SimpleGraph V).IsInducedVertexRamsey H := by
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  intro hR
  obtain ⟨i, f, -⟩ := isInducedVertexRamsey_iff.mp hR (fun _ ↦ i₀)
  exact hne i (eq_top_of_isIndContained_top f.isIndContained)

/-- Positive ordinary vertex-Ramsey witness on `Fin 5`: `K₅` is vertex-Ramsey for two copies of
`pathGraph 3`. -/
theorem isVertexRamsey_top_fin_five_pathGraph_three :
    (⊤ : SimpleGraph (Fin 5)).IsVertexRamsey (fun _ : Fin 2 ↦ pathGraph 3) :=
  isVertexRamsey_top_of_sum_lt (fun _ : Fin 2 ↦ pathGraph 3) (by simp)

/-- Negative induced vertex-Ramsey witness on `Fin 5`: `K₅` is not induced vertex-Ramsey for two
copies of `pathGraph 3`. -/
theorem not_isInducedVertexRamsey_top_fin_five_pathGraph_three :
    ¬ (⊤ : SimpleGraph (Fin 5)).IsInducedVertexRamsey (fun _ : Fin 2 ↦ pathGraph 3) := by
  refine not_isInducedVertexRamsey_top_of_ne_top fun _ htop ↦ ?_
  have hadj : (pathGraph 3).Adj 0 2 := htop ▸ (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  exact (by decide : ¬ (pathGraph 3).Adj 0 2) hadj

private lemma exists_embedding_pathGraph_three {V : Type*} {G : SimpleGraph V} {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : ¬ G.Adj u w) (hne : u ≠ w) :
    ∃ f : pathGraph 3 ↪g G, f 0 = u ∧ f 1 = v ∧ f 2 = w := by
  let fn : Fin 3 → V := fun | 0 => u | 1 => v | 2 => w
  have hinj : Function.Injective fn := by
    intro x y hxy; fin_cases x <;> fin_cases y
    exacts [rfl, (huv.ne hxy).elim, (hne hxy).elim, (huv.ne hxy.symm).elim, rfl,
      (hvw.ne hxy).elim, (hne hxy.symm).elim, (hvw.ne hxy.symm).elim, rfl]
  refine ⟨⟨⟨fn, hinj⟩, fun {x y} ↦ ?_⟩, rfl, rfl, rfl⟩
  fin_cases x <;> fin_cases y <;> dsimp only [Function.Embedding.coeFn_mk, fn]
  exacts [⟨fun h ↦ (G.loopless.irrefl u h).elim,
      fun h ↦ ((by decide : ¬ (pathGraph 3).Adj 0 0) h).elim⟩,
    ⟨fun _ ↦ by decide, fun _ ↦ huv⟩,
    ⟨fun h ↦ (huw h).elim, fun h ↦ ((by decide : ¬ (pathGraph 3).Adj 0 2) h).elim⟩,
    ⟨fun _ ↦ by decide, fun _ ↦ huv.symm⟩,
    ⟨fun h ↦ (G.loopless.irrefl v h).elim,
      fun h ↦ ((by decide : ¬ (pathGraph 3).Adj 1 1) h).elim⟩,
    ⟨fun _ ↦ by decide, fun _ ↦ hvw⟩,
    ⟨fun h ↦ (huw h.symm).elim, fun h ↦ ((by decide : ¬ (pathGraph 3).Adj 2 0) h).elim⟩,
    ⟨fun _ ↦ by decide, fun _ ↦ hvw.symm⟩,
    ⟨fun h ↦ (G.loopless.irrefl w h).elim,
      fun h ↦ ((by decide : ¬ (pathGraph 3).Adj 2 2) h).elim⟩]

/-- Positive induced vertex-Ramsey witness for `(P₃, P₃)`: the `6`-vertex wheel
`(⊤ : SimpleGraph (Fin 1)).completeJoin (cycleGraph 5)` is induced vertex-Ramsey for two copies of
`pathGraph 3`. -/
theorem isInducedVertexRamsey_wheel_five_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 1)).completeJoin (cycleGraph 5)).IsInducedVertexRamsey
      (fun _ : Fin 2 ↦ pathGraph 3) := by
  set W₅ := (⊤ : SimpleGraph (Fin 1)).completeJoin (cycleGraph 5)
  rw [isInducedVertexRamsey_iff]
  intro c
  let i₀ : Fin 2 := c (.inl 0)
  have apex_case {x y : Fin 5} (hxy : x ≠ y) (hnadj : ¬ (cycleGraph 5).Adj x y)
      (hx : c (.inr x) = i₀) (hy : c (.inr y) = i₀) :
      ∃ (i : Fin 2) (f : pathGraph 3 ↪g W₅), ∀ w : Fin 3, c (f w) = i := by
    obtain ⟨f, hf0, hf1, hf2⟩ := exists_embedding_pathGraph_three (G := W₅)
      (u := .inr x) (v := .inl 0) (w := .inr y)
      (completeJoin_adj_inr_inl _ _ x 0) (completeJoin_adj_inl_inr _ _ 0 y)
      (by simpa [W₅] using hnadj) (fun h ↦ hxy (Sum.inr.inj h))
    refine ⟨i₀, f, fun w ↦ ?_⟩
    fin_cases w
    exacts [hf0 ▸ hx, hf1 ▸ rfl, hf2 ▸ hy]
  have rim_case {x y z : Fin 5} (hxy : (cycleGraph 5).Adj x y) (hyz : (cycleGraph 5).Adj y z)
      (hxz : ¬ (cycleGraph 5).Adj x z) (hne : x ≠ z)
      (hx : c (.inr x) ≠ i₀) (hy : c (.inr y) ≠ i₀) (hz : c (.inr z) ≠ i₀) :
      ∃ (i : Fin 2) (f : pathGraph 3 ↪g W₅), ∀ w : Fin 3, c (f w) = i := by
    obtain ⟨f, hf0, hf1, hf2⟩ := exists_embedding_pathGraph_three (G := W₅)
      (u := .inr x) (v := .inr y) (w := .inr z)
      (by simpa [W₅] using hxy) (by simpa [W₅] using hyz)
      (by simpa [W₅] using hxz) (fun h ↦ hne (Sum.inr.inj h))
    have hcx : c (.inr x) = 1 - i₀ := by omega
    have hcy : c (.inr y) = 1 - i₀ := by omega
    have hcz : c (.inr z) = 1 - i₀ := by omega
    refine ⟨1 - i₀, f, fun w ↦ ?_⟩
    fin_cases w
    exacts [hf0 ▸ hcx, hf1 ▸ hcy, hf2 ▸ hcz]
  by_cases h02 : c (.inr 0) = i₀ ∧ c (.inr 2) = i₀
  · exact apex_case (by decide) (by decide) h02.1 h02.2
  by_cases h03 : c (.inr 0) = i₀ ∧ c (.inr 3) = i₀
  · exact apex_case (by decide) (by decide) h03.1 h03.2
  by_cases h13 : c (.inr 1) = i₀ ∧ c (.inr 3) = i₀
  · exact apex_case (by decide) (by decide) h13.1 h13.2
  by_cases h14 : c (.inr 1) = i₀ ∧ c (.inr 4) = i₀
  · exact apex_case (by decide) (by decide) h14.1 h14.2
  by_cases h24 : c (.inr 2) = i₀ ∧ c (.inr 4) = i₀
  · exact apex_case (by decide) (by decide) h24.1 h24.2
  by_cases h0 : c (.inr 0) = i₀
  · have hn2 : c (.inr 2) ≠ i₀ := fun h2 ↦ h02 ⟨h0, h2⟩
    have hn3 : c (.inr 3) ≠ i₀ := fun h3 ↦ h03 ⟨h0, h3⟩
    by_cases h1 : c (.inr 1) = i₀
    · exact rim_case (by decide) (by decide) (by decide) (by decide) hn2 hn3
        (fun h4 ↦ h14 ⟨h1, h4⟩)
    · exact rim_case (by decide) (by decide) (by decide) (by decide) h1 hn2 hn3
  · by_cases h1 : c (.inr 1) = i₀
    · exact rim_case (by decide) (by decide) (by decide) (by decide)
        (fun h3 ↦ h13 ⟨h1, h3⟩) (fun h4 ↦ h14 ⟨h1, h4⟩) h0
    · by_cases h2 : c (.inr 2) = i₀
      · exact rim_case (by decide) (by decide) (by decide) (by decide)
          (fun h4 ↦ h24 ⟨h2, h4⟩) h0 h1
      · exact rim_case (by decide) (by decide) (by decide) (by decide) h0 h1 h2

/-- Nontrivial separation between `SimpleGraph.IsVertexRamsey` and
`SimpleGraph.IsInducedVertexRamsey` on `Fin 5`: `K₅` is vertex-Ramsey for `Fin 2 ↦ pathGraph 3`
yet not induced vertex-Ramsey for `Fin 2 ↦ pathGraph 3`. -/
theorem exists_nontrivial_isVertexRamsey_not_isInducedVertexRamsey :
    Nontrivial (Fin 5) ∧
      ∃ G : SimpleGraph (Fin 5),
        G.IsVertexRamsey (fun _ : Fin 2 ↦ pathGraph 3) ∧
        ¬ G.IsInducedVertexRamsey (fun _ : Fin 2 ↦ pathGraph 3) :=
  ⟨inferInstance, ⊤, isVertexRamsey_top_fin_five_pathGraph_three,
    not_isInducedVertexRamsey_top_fin_five_pathGraph_three⟩

/-- Positive witness for disconnected target `(⊥, ⊥)` on a `3`-component disjoint union of `K₁`:
`disjointUnion (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1)))` is induced vertex-Ramsey for
`fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))`. -/
theorem isInducedVertexRamsey_disjointUnion_fin_three_top_bot_fin_two :
    (disjointUnion (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1)))).IsInducedVertexRamsey
      (fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))) := by
  have he : disjointUnion (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1))) ≃g
      (⊥ : SimpleGraph (Fin 3)) :=
    { toFun := fun x ↦ x.1
      invFun := fun j ↦ ⟨j, 0⟩
      left_inv := fun ⟨j, u⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim 0 u))
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {x y} ↦ by
        simp only [bot_adj, disjointUnion_adj, false_iff, not_exists]
        intro _ hadj
        exact hadj.ne (Subsingleton.elim _ _) }
  rw [he.isInducedVertexRamsey_iff, isInducedVertexRamsey_bot_iff_compl, compl_bot]
  exact isVertexRamsey_top_fin_three

/-- Negative witness on `Fin 1`: `K₁` is not induced vertex-Ramsey for
`fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))`. -/
theorem not_isInducedVertexRamsey_top_fin_one_bot_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 1)).IsInducedVertexRamsey
      (fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))) :=
  not_isInducedVertexRamsey_top_of_ne_top fun _ hbot ↦ by
    have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 :=
      hbot.symm ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    exact hadj

/-- Sharpness of the connectivity hypothesis in
`SimpleGraph.isInducedVertexRamsey_disjointUnion_iff_of_connected`: for the disconnected target
`⊥ : SimpleGraph (Fin 2)`, the `3`-fold disjoint union of `K₁` is induced vertex-Ramsey whereas
`K₁` itself is not. -/
theorem exists_not_connected_disjointUnion_isInducedVertexRamsey_separation :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧
      (disjointUnion (fun _ : Fin 3 ↦ (⊤ : SimpleGraph (Fin 1)))).IsInducedVertexRamsey
        (fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))) ∧
      ¬ (⊤ : SimpleGraph (Fin 1)).IsInducedVertexRamsey
        (fun _ : Fin 2 ↦ (⊥ : SimpleGraph (Fin 2))) :=
  ⟨not_connected_bot, isInducedVertexRamsey_disjointUnion_fin_three_top_bot_fin_two,
    not_isInducedVertexRamsey_top_fin_one_bot_fin_two⟩

end Witnesses

end SimpleGraph
