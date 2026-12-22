module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.KernelPerfect

/-!
# Arc-Induced Subdigraphs, Kernels by Paths, and `(k, l)`-Kernels

This module develops looped-sink predicates, arc-induced subdigraphs on non-isolated spanned
vertices, pairwise independence and pairwise kernels on general (possibly looped) digraphs,
kernels by directed paths (`Digraph.IsPathKernel`), Berge's path-kernel existence theorem and
König's transitive kernel theorem on finite digraphs, the positive in-degree lemma for path-kernels
without isolated vertices, and `(k, l)`-kernels and `k`-kernels (`Digraph.IsKLKernel`,
`Digraph.IsKKernel`) with Zorn-based existence on arbitrary symmetric digraphs:

1. **Non-isolated induced subdigraphs, looped sinks, and arc-induced subdigraphs**:
   preservation of non-isolation on `D.induce D.nonIsolatedSet`
   (`Digraph.not_isIsolatedVertex_induce_nonIsolatedSet`), looped sinks (`Digraph.IsLoopedSink`)
   and looped-sink-free digraphs (`Digraph.IsLoopedSinkFree`), arc-spanned vertex sets
   (`Digraph.arcSpanVerts`) and arc-induced subdigraphs (`Digraph.arcInduce`) with non-isolation,
   homomorphism/copy/walk/distance lifts along `F₁ ⊆ F₂` and into `D`, loopless invariance of
   `Digraph.edist` (`Digraph.edist_loopless`), and isomorphism transport.
2. **Pairwise independence, incoming absorbency, pairwise kernels, and transitive digraphs**:
   `Digraph.IsPairwiseIndep`, `Digraph.IsAbsorbent`, `Digraph.IsPairwiseKernel`, their
   loopless-truncation bridges to `Digraph.IsIndepSet` and `Digraph.IsKernelSet`, mandatory
   containment of looped sinks, and collapse of distinct reachability to single arcs under
   `IsTrans V D.Adj`.
3. **Kernels by directed paths, Berge's theorem, König's theorem, and positive in-degree**:
   `Digraph.IsIndepByPaths`, `Digraph.IsAbsorbentByPaths`, and `Digraph.IsPathKernel`, equivalences
   with `TauCeti.ArrowWalk`, simple directed paths (`TauCeti.ArrowWalk.IsPath`), and
   `Digraph.edist`, equivalence with `Digraph.IsPairwiseKernel` under `IsTrans V D.Adj`, Berge's
   finite existence theorem (`Digraph.exists_isPathKernel`) via sink strongly connected components,
   König's finite transitive kernel theorem (`Digraph.exists_isPairwiseKernel_of_isTrans`), and
   the positive in-degree lemma (`Digraph.IsPathKernel.exists_adj_in_of_not_isIsolatedVertex`) on
   arbitrary vertex types without isolated vertices.
4. **`(k, l)`-kernels, `k`-kernels, maximal `k`-independent sets, and symmetric digraphs**:
   `Digraph.IsKIndep`, `Digraph.IsLAbsorbent`, `Digraph.IsKLKernel`, `Digraph.IsKKernel`, and
   `Digraph.IsMaximalKIndep`, walk/path/`edist` equivalences, loopless invariance, Zorn extension
   on arbitrary vertex types (`Digraph.IsKIndep.exists_isMaximalKIndep_superset`), and existence of
   `k`-kernels and `(k, l)`-kernels on arbitrary symmetric digraphs
   (`Digraph.IsSymmetric.isKKernel_of_isMaximalKIndep`,
   `Digraph.IsSymmetric.exists_isKKernel`, `Digraph.IsSymmetric.exists_isKLKernel`).
5. **Infinite sharpness and finite separation witnesses**:
   infinite counterexample `Digraph.ltNatDigraph` (`(ℕ, <)`) refuting path-kernels and pairwise
   kernels without `[Finite V]`, and concrete `Fin 4` witnesses (`Digraph.symCycleFinFour`)
   separating `3`-kernels from `2`-kernels and exhibiting a concrete arc-induced path-kernel.

## Main declarations

- `Digraph.not_isIsolatedVertex_induce_nonIsolatedSet`, `Digraph.IsLoopedSink`,
  `Digraph.IsLoopedSinkFree`, `Digraph.arcSpanVerts`, `Digraph.arcInduce`,
  `Digraph.not_isIsolatedVertex_arcInduce`, `Digraph.arcInduceMonoInclusion`,
  `Digraph.edist_loopless`
- `Digraph.IsPairwiseIndep`, `Digraph.IsAbsorbent`, `Digraph.IsPairwiseKernel`,
  `Digraph.adj_of_reflTransGen_of_ne_of_isTrans`
- `Digraph.IsIndepByPaths`, `Digraph.IsAbsorbentByPaths`, `Digraph.IsPathKernel`,
  `Digraph.isPathKernel_iff_isPairwiseKernel_of_isTrans`, `Digraph.exists_isPathKernel`,
  `Digraph.exists_isPairwiseKernel_of_isTrans`,
  `Digraph.IsPathKernel.exists_adj_in_of_not_isIsolatedVertex`
- `Digraph.IsKIndep`, `Digraph.IsLAbsorbent`, `Digraph.IsKLKernel`, `Digraph.IsKKernel`,
  `Digraph.IsMaximalKIndep`, `Digraph.IsKIndep.exists_isMaximalKIndep_superset`,
  `Digraph.exists_isMaximalKIndep`, `Digraph.IsSymmetric.isKKernel_of_isMaximalKIndep`,
  `Digraph.IsSymmetric.exists_isKKernel`, `Digraph.IsSymmetric.exists_isKLKernel`
- `Digraph.ltNatDigraph`, `Digraph.not_exists_isPathKernel_ltNatDigraph`,
  `Digraph.symCycleFinFour`, `Digraph.isKKernel_three_symCycleFinFour_singleton_zero`,
  `Digraph.not_isKKernel_two_symCycleFinFour_singleton_zero`,
  `Digraph.exists_fin_four_arcInduce_isPathKernel`

## References

* Hortensia Galeana-Sánchez, Miguel Tecpa-Galván, *On $(k,l,H)$-kernels by walks and the H-class
  digraph*, arXiv:2105.00044 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Relation

namespace Digraph

/-! ### 1. Non-Isolated Vertices, Looped Sinks, and Arc-Induced Subdigraphs -/
section LoopedSinksAndArcInduce
variable {V W : Type*}

private theorem exists_arrowWalk_loopless_length_le {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk D.loopless.AdjHom u v, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil u, le_rfl⟩
  | @cons x y _ e ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hxy : x = y
    · subst hxy; exact ⟨q, hq.trans (Nat.le_succ _)⟩
    · exact ⟨q.cons ⟨(loopless_adj D x y).mpr ⟨e.down, hxy⟩⟩, Nat.succ_le_succ hq⟩

/-- Directed reachability in `D.loopless` coincides with directed reachability in `D`. -/
@[simp] theorem reflTransGen_loopless_iff {D : Digraph V} {u v : V} :
    ReflTransGen D.loopless.Adj u v ↔ ReflTransGen D.Adj u v := by
  refine ⟨ReflTransGen.mono D.loopless_le _ _, fun h ↦ ?_⟩
  induction h with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    by_cases hne : x = y; exacts [hne ▸ ih, ih.tail ((loopless_adj D x y).mpr ⟨hxy, hne⟩)]

/-- Deleting self-loops preserves extended directed distance between every pair of vertices. -/
@[simp] theorem edist_loopless (D : Digraph V) (u v : V) :
    D.loopless.edist u v = D.edist u v := by
  refine le_antisymm ?_ (edist_anti D.loopless_le u v)
  rw [edist_def]; refine le_iInf fun p ↦ ?_
  obtain ⟨q, hq⟩ := exists_arrowWalk_loopless_length_le p
  exact (edist_le_length q).trans (Nat.cast_le.mpr hq)

/-- Pushing a simple directed path along an injective digraph homomorphism preserves simplicity. -/
theorem Hom.isPath_mapArrowWalk_of_injective {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    (hφ : Injective φ) {s t : V} {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : p.IsPath) :
    (φ.mapArrowWalk p).IsPath := by
  rw [TauCeti.ArrowWalk.isPath_def, φ.vertices_mapArrowWalk]
  exact ((TauCeti.ArrowWalk.isPath_def p).mp hp).map hφ

/-- Every vertex of `D.nonIsolatedSet` remains non-isolated in `D.induce D.nonIsolatedSet`. -/
theorem not_isIsolatedVertex_induce_nonIsolatedSet {D : Digraph V} (x : D.nonIsolatedSet) :
    ¬ (D.induce D.nonIsolatedSet).IsIsolatedVertex x := by
  intro hx
  have hx_noniso : ¬ D.IsIsolatedVertex x.val := mem_nonIsolatedSet_iff.mp x.property
  rw [isIsolatedVertex_iff] at hx hx_noniso; push Not at hx_noniso
  obtain ⟨w, hxw⟩ := hx_noniso
  by_cases h1 : D.Adj x.val w
  · have hw : w ∈ D.nonIsolatedSet :=
      mem_nonIsolatedSet_iff.mpr fun hw_iso ↦ (isIsolatedVertex_iff.mp hw_iso x.val).2 h1
    exact (hx ⟨w, hw⟩).1 (induce_adj.mpr h1)
  · have h2 : D.Adj w x.val := hxw h1
    have hw : w ∈ D.nonIsolatedSet :=
      mem_nonIsolatedSet_iff.mpr fun hw_iso ↦ (isIsolatedVertex_iff.mp hw_iso x.val).1 h2
    exact (hx ⟨w, hw⟩).2 (induce_adj.mpr h2)

/-- A vertex `v` is a looped sink of `D` if no directed arc leaves `v` to any vertex distinct from
`v` (permitting a self-loop at `v`). -/
def IsLoopedSink (D : Digraph V) (v : V) : Prop := ∀ ⦃w : V⦄, w ≠ v → ¬ D.Adj v w

lemma isLoopedSink_def (D : Digraph V) (v : V) :
    D.IsLoopedSink v = ∀ ⦃w : V⦄, w ≠ v → ¬ D.Adj v w := rfl

@[simp, grind =] theorem isLoopedSink_iff {D : Digraph V} {v : V} :
    D.IsLoopedSink v ↔ ∀ ⦃w : V⦄, w ≠ v → ¬ D.Adj v w := .rfl

/-- A vertex `v` is a looped sink of `D` if and only if `v` is a sink of `D.loopless`. -/
theorem isLoopedSink_iff_loopless {D : Digraph V} {v : V} :
    D.IsLoopedSink v ↔ D.loopless.IsSink v := by
  rw [isLoopedSink_iff, isSink_iff]; refine forall_congr' fun w ↦ ?_; rw [loopless_adj]
  exact ⟨fun h ⟨hvw, hne⟩ ↦ h hne.symm hvw, fun h hne hvw ↦ h ⟨hvw, hne.symm⟩⟩

/-- In a loopless digraph, looped sinks coincide with sinks. -/
theorem IsLoopless.isLoopedSink_iff_isSink {D : Digraph V} (hD : D.IsLoopless) {v : V} :
    D.IsLoopedSink v ↔ D.IsSink v := by
  rw [isLoopedSink_iff_loopless, isLoopless_iff_loopless_eq.mp hD]

/-- Every sink of `D` is a looped sink of `D`. -/
theorem IsSink.isLoopedSink {D : Digraph V} {v : V} (h : D.IsSink v) : D.IsLoopedSink v :=
  fun _ _ hvw ↦ isSink_iff.mp h _ hvw

/-- A looped sink reaches only itself under directed reachability. -/
theorem IsLoopedSink.eq_of_reflTransGen {D : Digraph V} {v : V} (h : D.IsLoopedSink v) {w : V}
    (hvw : ReflTransGen D.Adj v w) : w = v := by
  induction hvw with
  | refl => rfl
  | tail _ hadj ih => by_contra hne; exact Digraph.isLoopedSink_iff.mp h hne (ih ▸ hadj)

/-- Digraph isomorphisms preserve and reflect looped sinks. -/
theorem Iso.isLoopedSink_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {v : V} :
    E.IsLoopedSink (φ v) ↔ D.IsLoopedSink v := by
  rw [Digraph.isLoopedSink_iff, Digraph.isLoopedSink_iff]
  refine ⟨fun h w hne hvw ↦ h (φ.injective.ne hne) (φ.map_rel_iff.mpr hvw), fun h y hne hvy ↦ ?_⟩
  obtain ⟨w, rfl⟩ := φ.surjective y
  exact h (fun heq ↦ hne (congrArg φ heq)) (φ.map_rel_iff.mp hvy)

/-- `D` is looped-sink-free if every vertex has an outgoing arc to some distinct vertex. -/
def IsLoopedSinkFree (D : Digraph V) : Prop := ∀ v : V, ¬ D.IsLoopedSink v

lemma isLoopedSinkFree_def (D : Digraph V) :
    D.IsLoopedSinkFree = ∀ v : V, ¬ D.IsLoopedSink v := rfl

/-- Pointwise existential characterization of `Digraph.IsLoopedSinkFree`. -/
@[grind =] theorem isLoopedSinkFree_iff {D : Digraph V} :
    D.IsLoopedSinkFree ↔ ∀ v : V, ∃ w : V, w ≠ v ∧ D.Adj v w := by
  simp only [isLoopedSinkFree_def, isLoopedSink_iff, not_forall, not_not, exists_prop]

/-- A digraph `D` is looped-sink-free if and only if `D.loopless` is sink-free. -/
theorem isLoopedSinkFree_iff_loopless {D : Digraph V} :
    D.IsLoopedSinkFree ↔ D.loopless.IsSinkFree := by
  simp only [isLoopedSinkFree_def, isSinkFree_def, isLoopedSink_iff_loopless]

/-- In a loopless digraph, being looped-sink-free coincides with being sink-free. -/
theorem IsLoopless.isLoopedSinkFree_iff_isSinkFree {D : Digraph V} (hD : D.IsLoopless) :
    D.IsLoopedSinkFree ↔ D.IsSinkFree := by
  rw [isLoopedSinkFree_iff_loopless, isLoopless_iff_loopless_eq.mp hD]

/-- Every looped-sink-free digraph is sink-free. -/
theorem IsLoopedSinkFree.isSinkFree {D : Digraph V} (h : D.IsLoopedSinkFree) : D.IsSinkFree :=
  isSinkFree_iff.mpr fun v ↦ let ⟨w, _, hvw⟩ := isLoopedSinkFree_iff.mp h v; ⟨w, hvw⟩

/-- Being looped-sink-free is upward closed under spanning subdigraph inclusion. -/
theorem IsLoopedSinkFree.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsLoopedSinkFree) :
    D₂.IsLoopedSinkFree :=
  isLoopedSinkFree_iff.mpr fun v ↦
    let ⟨w, hne, hvw⟩ := isLoopedSinkFree_iff.mp h v; ⟨w, hne, hle hvw⟩

/-- Digraph isomorphisms preserve and reflect `Digraph.IsLoopedSinkFree`. -/
theorem Iso.isLoopedSinkFree_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsLoopedSinkFree ↔ E.IsLoopedSinkFree := by
  rw [isLoopedSinkFree_def, isLoopedSinkFree_def]
  refine ⟨fun h y hy ↦ ?_, fun h v hv ↦ h (φ v) (φ.isLoopedSink_iff.mpr hv)⟩
  obtain ⟨v, rfl⟩ := φ.surjective y; exact h v (φ.isLoopedSink_iff.mp hy)

/-- The set of vertices of `D` incident to at least one arc of `D` lying in `F : Set (V × V)`. -/
def arcSpanVerts (D : Digraph V) (F : Set (V × V)) : Set V :=
  {v | ∃ w, (D.Adj v w ∧ (v, w) ∈ F) ∨ (D.Adj w v ∧ (w, v) ∈ F)}

lemma arcSpanVerts_def (D : Digraph V) (F : Set (V × V)) :
    D.arcSpanVerts F = {v | ∃ w, (D.Adj v w ∧ (v, w) ∈ F) ∨ (D.Adj w v ∧ (w, v) ∈ F)} := rfl

@[simp, grind =] theorem mem_arcSpanVerts_iff {D : Digraph V} {F : Set (V × V)} {v : V} :
    v ∈ D.arcSpanVerts F ↔ ∃ w, (D.Adj v w ∧ (v, w) ∈ F) ∨ (D.Adj w v ∧ (w, v) ∈ F) := .rfl

/-- The tail of any arc of `D` belonging to `F` lies in `D.arcSpanVerts F`. -/
theorem mem_arcSpanVerts_left {D : Digraph V} {F : Set (V × V)} {u v : V} (hadj : D.Adj u v)
    (hF : (u, v) ∈ F) : u ∈ D.arcSpanVerts F := ⟨v, .inl ⟨hadj, hF⟩⟩

/-- The head of any arc of `D` belonging to `F` lies in `D.arcSpanVerts F`. -/
theorem mem_arcSpanVerts_right {D : Digraph V} {F : Set (V × V)} {u v : V} (hadj : D.Adj u v)
    (hF : (u, v) ∈ F) : v ∈ D.arcSpanVerts F := ⟨u, .inr ⟨hadj, hF⟩⟩

@[simp] theorem arcSpanVerts_empty (D : Digraph V) : D.arcSpanVerts ∅ = ∅ := by ext v; simp

@[simp] theorem arcSpanVerts_univ (D : Digraph V) :
    D.arcSpanVerts Set.univ = D.nonIsolatedSet := by
  ext v
  simp only [mem_arcSpanVerts_iff, Set.mem_univ, and_true, mem_nonIsolatedSet_iff,
    isIsolatedVertex_iff]
  exact ⟨fun ⟨w, h⟩ hall ↦ h.elim (hall w).1 (hall w).2, fun h ↦ by
    by_contra hno
    exact h fun w ↦ ⟨fun h1 ↦ hno ⟨w, .inl h1⟩, fun h2 ↦ hno ⟨w, .inr h2⟩⟩⟩

/-- `Digraph.arcSpanVerts` is monotone in the arc subset `F`. -/
theorem arcSpanVerts_mono {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂) :
    D.arcSpanVerts F₁ ⊆ D.arcSpanVerts F₂ :=
  fun _ ⟨w, hw⟩ ↦ ⟨w, hw.imp (fun ⟨ha, hf⟩ ↦ ⟨ha, h hf⟩) (fun ⟨ha, hf⟩ ↦ ⟨ha, h hf⟩)⟩

/-- Every vertex in `D.arcSpanVerts F` is non-isolated in `D`. -/
theorem arcSpanVerts_subset_nonIsolatedSet (D : Digraph V) (F : Set (V × V)) :
    D.arcSpanVerts F ⊆ D.nonIsolatedSet := by
  rw [← arcSpanVerts_univ]; exact arcSpanVerts_mono (Set.subset_univ F)

/-- Whenever `F` contains at least one arc of `D`, `D.arcSpanVerts F` is nonempty. -/
theorem nonempty_arcSpanVerts_of_nonempty {D : Digraph V} {F : Set (V × V)}
    (h : ∃ e ∈ F, D.Adj e.1 e.2) : (D.arcSpanVerts F).Nonempty := by
  obtain ⟨⟨u, v⟩, hF, hadj⟩ := h; exact ⟨u, mem_arcSpanVerts_left hadj hF⟩

/-- The subdigraph of `D` arc-induced by `F : Set (V × V)` on the spanned vertex set
`D.arcSpanVerts F`. -/
def arcInduce (D : Digraph V) (F : Set (V × V)) : Digraph (D.arcSpanVerts F) where
  Adj x y := D.Adj x.val y.val ∧ (x.val, y.val) ∈ F

lemma arcInduce_def (D : Digraph V) (F : Set (V × V)) :
    D.arcInduce F = ⟨fun x y ↦ D.Adj x.val y.val ∧ (x.val, y.val) ∈ F⟩ := rfl

@[simp, grind =] theorem arcInduce_adj {D : Digraph V} {F : Set (V × V)}
    {x y : D.arcSpanVerts F} :
    (D.arcInduce F).Adj x y ↔ D.Adj x.val y.val ∧ (x.val, y.val) ∈ F := .rfl

/-- Arc-induced subdigraphs of a loopless digraph are loopless. -/
theorem IsLoopless.arcInduce {D : Digraph V} (hD : D.IsLoopless) (F : Set (V × V)) :
    (D.arcInduce F).IsLoopless := fun x hx ↦ isLoopless_iff.mp hD x.val hx.1

/-- Arc-induced subdigraphs of an oriented digraph are oriented. -/
theorem IsOriented.arcInduce {D : Digraph V} (hD : D.IsOriented) (F : Set (V × V)) :
    (D.arcInduce F).IsOriented := fun _ _ hxy hyx ↦ isOriented_iff.mp hD hxy.1 hyx.1

/-- An arc-induced subdigraph `D.arcInduce F` has no isolated vertices. -/
theorem not_isIsolatedVertex_arcInduce {D : Digraph V} {F : Set (V × V)}
    (x : D.arcSpanVerts F) : ¬ (D.arcInduce F).IsIsolatedVertex x := by
  intro hx
  obtain ⟨w, ⟨hadj, hF⟩ | ⟨hadj, hF⟩⟩ := mem_arcSpanVerts_iff.mp x.property
  · exact (isIsolatedVertex_iff.mp hx ⟨w, mem_arcSpanVerts_right hadj hF⟩).1 ⟨hadj, hF⟩
  · exact (isIsolatedVertex_iff.mp hx ⟨w, mem_arcSpanVerts_left hadj hF⟩).2 ⟨hadj, hF⟩

/-- Monotone inclusion homomorphism `(D.arcInduce F₁).Hom (D.arcInduce F₂)` along `F₁ ⊆ F₂`. -/
def arcInduceMonoInclusion {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂) :
    (D.arcInduce F₁).Hom (D.arcInduce F₂) where
  toFun x := ⟨x.val, arcSpanVerts_mono h x.property⟩
  map_rel' hadj := ⟨hadj.1, h hadj.2⟩

lemma arcInduceMonoInclusion_def {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂) :
    arcInduceMonoInclusion (D := D) h =
      ⟨fun x ↦ ⟨x.val, arcSpanVerts_mono h x.property⟩, fun hadj ↦ ⟨hadj.1, h hadj.2⟩⟩ := rfl

@[simp, grind =] theorem arcInduceMonoInclusion_coe {D : Digraph V} {F₁ F₂ : Set (V × V)}
    (h : F₁ ⊆ F₂) (x : D.arcSpanVerts F₁) : (arcInduceMonoInclusion h x : V) = x.val := rfl

/-- The inclusion map `arcInduceMonoInclusion h` is injective on vertices. -/
theorem arcInduceMonoInclusion_injective {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂) :
    Injective (arcInduceMonoInclusion (D := D) h) :=
  fun _ _ heq ↦ Subtype.ext (congrArg (fun z : D.arcSpanVerts F₂ ↦ z.val) heq)

/-- Canonical inclusion homomorphism from `D.arcInduce F` into the ambient digraph `D`. -/
def arcInduceHom (D : Digraph V) (F : Set (V × V)) : (D.arcInduce F).Hom D where
  toFun := Subtype.val
  map_rel' hadj := hadj.1

lemma arcInduceHom_def (D : Digraph V) (F : Set (V × V)) :
    D.arcInduceHom F = ⟨Subtype.val, fun hadj ↦ hadj.1⟩ := rfl

@[simp, grind =] theorem arcInduceHom_apply (D : Digraph V) (F : Set (V × V))
    (x : D.arcSpanVerts F) : D.arcInduceHom F x = x.val := rfl

/-- The inclusion homomorphism `D.arcInduceHom F` is injective on vertices. -/
theorem arcInduceHom_injective (D : Digraph V) (F : Set (V × V)) :
    Injective (D.arcInduceHom F) := Subtype.val_injective

/-- Canonical copy of `D.arcInduce F` inside the ambient digraph `D`. -/
def Copy.arcInduce (D : Digraph V) (F : Set (V × V)) : (D.arcInduce F).Copy D where
  toHom := D.arcInduceHom F
  injective' := D.arcInduceHom_injective F

lemma Copy.arcInduce_def (D : Digraph V) (F : Set (V × V)) :
    Copy.arcInduce D F = ⟨D.arcInduceHom F, D.arcInduceHom_injective F⟩ := rfl

@[simp, grind =] theorem Copy.arcInduce_apply (D : Digraph V) (F : Set (V × V))
    (x : D.arcSpanVerts F) : Copy.arcInduce D F x = x.val := rfl

/-- Directed reachability lifts monotonically along `arcInduceMonoInclusion`. -/
theorem reflTransGen_arcInduce_mono {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂)
    {x y : D.arcSpanVerts F₁} (hxy : ReflTransGen (D.arcInduce F₁).Adj x y) :
    ReflTransGen (D.arcInduce F₂).Adj (arcInduceMonoInclusion h x)
      (arcInduceMonoInclusion h y) := by
  induction hxy with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail ((arcInduceMonoInclusion h).map_rel hadj)

/-- Directed reachability in `D.arcInduce F` lifts to directed reachability in `D`. -/
theorem reflTransGen_of_arcInduce {D : Digraph V} {F : Set (V × V)} {x y : D.arcSpanVerts F}
    (hxy : ReflTransGen (D.arcInduce F).Adj x y) : ReflTransGen D.Adj x.val y.val := by
  induction hxy with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail hadj.1

/-- Extended directed distance decreases monotonically along `arcInduceMonoInclusion`. -/
theorem edist_arcInduce_mono {D : Digraph V} {F₁ F₂ : Set (V × V)} (h : F₁ ⊆ F₂)
    (x y : D.arcSpanVerts F₁) :
    (D.arcInduce F₂).edist (arcInduceMonoInclusion h x) (arcInduceMonoInclusion h y) ≤
      (D.arcInduce F₁).edist x y := (arcInduceMonoInclusion h).edist_le x y

/-- Extended directed distance in `D` is bounded above by extended directed distance in
`D.arcInduce F`. -/
theorem edist_le_edist_arcInduce (D : Digraph V) (F : Set (V × V)) (x y : D.arcSpanVerts F) :
    D.edist x.val y.val ≤ (D.arcInduce F).edist x y := (D.arcInduceHom F).edist_le x y

/-- Digraph isomorphisms commute with `Digraph.arcSpanVerts` under product image of arc sets. -/
theorem Iso.arcSpanVerts_image {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (F : Set (V × V)) :
    E.arcSpanVerts (Prod.map φ φ '' F) = φ '' D.arcSpanVerts F := by
  ext y; obtain ⟨u, rfl⟩ := φ.surjective y
  simp only [mem_arcSpanVerts_iff, Set.mem_image, Prod.exists, Prod.map_apply, Prod.mk.injEq,
    φ.injective.eq_iff, exists_eq_right]
  constructor
  · rintro ⟨z, ⟨huz, a, b, hab, rfl, hbz⟩ | ⟨hzu, a, b, hab, haz, rfl⟩⟩
    · subst hbz; exact ⟨b, .inl ⟨φ.map_rel_iff.mp huz, hab⟩⟩
    · subst haz; exact ⟨a, .inr ⟨φ.map_rel_iff.mp hzu, hab⟩⟩
  · rintro ⟨w, ⟨huw, hF⟩ | ⟨hwu, hF⟩⟩
    · exact ⟨φ w, .inl ⟨φ.map_rel_iff.mpr huw, u, w, hF, rfl, rfl⟩⟩
    · exact ⟨φ w, .inr ⟨φ.map_rel_iff.mpr hwu, w, u, hF, rfl, rfl⟩⟩

/-- Canonical isomorphism between `D.arcInduce F` and `E.arcInduce (Prod.map φ φ '' F)` induced by
`φ : D.Iso E`. -/
def Iso.arcInduce {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (F : Set (V × V)) :
    (D.arcInduce F).Iso (E.arcInduce (Prod.map φ φ '' F)) where
  toFun x := ⟨φ x.val, by rw [φ.arcSpanVerts_image F]; exact Set.mem_image_of_mem φ x.property⟩
  invFun y := ⟨φ.symm y.val, by
    obtain ⟨u, hu, huy⟩ : y.val ∈ φ '' D.arcSpanVerts F := φ.arcSpanVerts_image F ▸ y.property
    rw [← huy, φ.symm_apply_apply]; exact hu⟩
  left_inv x := Subtype.ext (φ.symm_apply_apply x.val)
  right_inv y := Subtype.ext (φ.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, arcInduce_adj, Set.mem_image, Prod.exists, Prod.map_apply,
      Prod.mk.injEq, φ.injective.eq_iff, φ.map_rel_iff]
    exact ⟨fun ⟨hadj, a, b, hab, ha, hb⟩ ↦ ⟨hadj, ha ▸ hb ▸ hab⟩,
      fun ⟨hadj, hF⟩ ↦ ⟨hadj, x.val, y.val, hF, rfl, rfl⟩⟩

@[simp, grind =] theorem Iso.arcInduce_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Set (V × V)) (x : D.arcSpanVerts F) : (φ.arcInduce F x : W) = φ x.val := rfl

@[simp, grind =] theorem Iso.arcInduce_symm_apply_coe {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Set (V × V)) (y : E.arcSpanVerts (Prod.map φ φ '' F)) :
    ((φ.arcInduce F).symm y : V) = φ.symm y.val := rfl

end LoopedSinksAndArcInduce

/-! ### 2. Pairwise Independence, Incoming Absorbency, Pairwise Kernels, and Transitivity -/
section PairwiseKernelsAndTransitive
variable {V W : Type*}

/-- A vertex subset `S : Set V` is pairwise independent in `D` if no directed arc joins two
distinct vertices of `S` (ignoring any self-loops inside `S`). -/
def IsPairwiseIndep (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ D.Adj u v

lemma isPairwiseIndep_def (D : Digraph V) (S : Set V) :
    D.IsPairwiseIndep S = ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ D.Adj u v := rfl

@[grind =] theorem isPairwiseIndep_iff {D : Digraph V} {S : Set V} :
    D.IsPairwiseIndep S ↔ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ D.Adj u v := .rfl

/-- Pairwise independence in `D` coincides with independence (`Digraph.IsIndepSet`) in
`D.loopless`. -/
theorem isPairwiseIndep_iff_loopless {D : Digraph V} {S : Set V} :
    D.IsPairwiseIndep S ↔ D.loopless.IsIndepSet S := by
  rw [isPairwiseIndep_iff, isIndepSet_iff]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ ?_; rw [loopless_adj]
  exact ⟨fun h ⟨hadj, hne⟩ ↦ h hne hadj, fun h hne hadj ↦ h ⟨hadj, hne⟩⟩

/-- In a loopless digraph, `Digraph.IsPairwiseIndep` coincides with `Digraph.IsIndepSet`. -/
theorem IsLoopless.isPairwiseIndep_iff_isIndepSet {D : Digraph V} (hD : D.IsLoopless)
    {S : Set V} : D.IsPairwiseIndep S ↔ D.IsIndepSet S := by
  rw [isPairwiseIndep_iff_loopless, isLoopless_iff_loopless_eq.mp hD]

/-- Every independent set of `D` is pairwise independent in `D`. -/
theorem IsIndepSet.isPairwiseIndep {D : Digraph V} {S : Set V} (h : D.IsIndepSet S) :
    D.IsPairwiseIndep S := fun _ hu _ hv _ ↦ isIndepSet_iff.mp h hu hv

@[simp] theorem isPairwiseIndep_empty (D : Digraph V) : D.IsPairwiseIndep ∅ := fun _ hu ↦ hu.elim

/-- Every singleton `{v}` is pairwise independent in any digraph (even if `v` has a self-loop). -/
@[simp] theorem isPairwiseIndep_singleton (D : Digraph V) (v : V) : D.IsPairwiseIndep {v} :=
  fun _ hu _ hw hne ↦ (hne (hu.trans hw.symm)).elim

/-- Every subsingleton vertex set is pairwise independent. -/
theorem isPairwiseIndep_subsingleton (D : Digraph V) {S : Set V} (hS : S.Subsingleton) :
    D.IsPairwiseIndep S := fun _ hu _ hv hne ↦ (hne (hS hu hv)).elim

/-- Pairwise independence is hereditary under subset inclusion. -/
theorem IsPairwiseIndep.mono {D : Digraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsPairwiseIndep S₂) : D.IsPairwiseIndep S₁ :=
  fun _ hu _ hv hne ↦ h (hsub hu) (hsub hv) hne

/-- Pairwise independence is downward closed under spanning subdigraph inclusion. -/
theorem IsPairwiseIndep.anti_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₂.IsPairwiseIndep S) : D₁.IsPairwiseIndep S :=
  fun _ hu _ hv hne hadj ↦ h hu hv hne (hle hadj)

@[simp] theorem isPairwiseIndep_loopless_iff {D : Digraph V} {S : Set V} :
    D.loopless.IsPairwiseIndep S ↔ D.IsPairwiseIndep S := by
  rw [isPairwiseIndep_iff_loopless, loopless_idem, ← isPairwiseIndep_iff_loopless]

@[simp] theorem isPairwiseIndep_reverse_iff {D : Digraph V} {S : Set V} :
    D.reverse.IsPairwiseIndep S ↔ D.IsPairwiseIndep S :=
  ⟨fun h _ hu _ hv hne huv ↦ h hv hu hne.symm huv,
   fun h _ hu _ hv hne huv ↦ h hv hu hne.symm huv⟩

/-- Pairwise independence in an induced subdigraph coincides with pairwise independence of its
ambient image. -/
theorem isPairwiseIndep_induce_iff {D : Digraph V} {U : Set V} {S : Set U} :
    (D.induce U).IsPairwiseIndep S ↔ D.IsPairwiseIndep (Subtype.val '' S) := by
  refine ⟨?_, fun h x hx y hy hne hxy ↦
    h ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (Subtype.val_injective.ne hne) (induce_adj.mp hxy)⟩
  rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hxy
  exact h hx hy (fun heq ↦ hne (congrArg Subtype.val heq)) (induce_adj.mpr hxy)

/-- Digraph isomorphisms preserve and reflect pairwise independent sets. -/
theorem Iso.isPairwiseIndep_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsPairwiseIndep (φ '' S) ↔ D.IsPairwiseIndep S := by
  refine ⟨fun h u hu v hv hne huv ↦
    h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.injective.ne hne) (φ.map_rel_iff.mpr huv), ?_⟩
  rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne huv
  exact h hu hv (fun heq ↦ hne (congrArg φ heq)) (φ.map_rel_iff.mp huv)

/-- A vertex subset `S : Set V` is incoming absorbent in `D` if every vertex outside `S` has an
outgoing arc into `S`. -/
def IsAbsorbent (D : Digraph V) (S : Set V) : Prop := ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.Adj u v

lemma isAbsorbent_def (D : Digraph V) (S : Set V) :
    D.IsAbsorbent S = ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.Adj u v := rfl

@[grind =] theorem isAbsorbent_iff {D : Digraph V} {S : Set V} :
    D.IsAbsorbent S ↔ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.Adj u v := .rfl

/-- Incoming absorbency in `D` is equivalent to incoming absorbency via `D.loopless.Adj`. -/
theorem isAbsorbent_iff_loopless {D : Digraph V} {S : Set V} :
    D.IsAbsorbent S ↔ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.loopless.Adj u v := by
  rw [isAbsorbent_iff]
  refine forall₂_congr fun u hu ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  rw [loopless_adj]; exact ⟨fun hadj ↦ ⟨hadj, fun heq ↦ hu (heq ▸ hv)⟩, And.left⟩

@[simp] theorem isAbsorbent_loopless_iff {D : Digraph V} {S : Set V} :
    D.loopless.IsAbsorbent S ↔ D.IsAbsorbent S := isAbsorbent_iff_loopless.symm

/-- `S` is incoming absorbent in `D` if and only if `D.closedInNeighborSet S = Set.univ`. -/
theorem isAbsorbent_iff_closedInNeighborSet_eq_univ {D : Digraph V} {S : Set V} :
    D.IsAbsorbent S ↔ D.closedInNeighborSet S = Set.univ := by
  rw [isAbsorbent_iff, Set.eq_univ_iff_forall]
  refine forall_congr' fun u ↦ ?_; rw [mem_closedInNeighborSet_iff, or_iff_not_imp_left]

@[simp] theorem isAbsorbent_univ (D : Digraph V) : D.IsAbsorbent Set.univ :=
  fun _ hu ↦ (hu (Set.mem_univ _)).elim

@[simp] theorem isAbsorbent_empty_iff {D : Digraph V} : D.IsAbsorbent ∅ ↔ IsEmpty V := by
  simp [isAbsorbent_iff, isEmpty_iff]

/-- Every incoming absorbent set of a digraph on a nonempty vertex type is nonempty. -/
theorem IsAbsorbent.nonempty [Nonempty V] {D : Digraph V} {S : Set V} (h : D.IsAbsorbent S) :
    S.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]; rintro rfl
  exact not_isEmpty_of_nonempty V (isAbsorbent_empty_iff.mp h)

/-- Incoming absorbency is upward closed under superset inclusion. -/
theorem IsAbsorbent.mono {D : Digraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsAbsorbent S₁) : D.IsAbsorbent S₂ := by
  intro u hu; obtain ⟨v, hv, huv⟩ := h fun hu₁ ↦ hu (hsub hu₁); exact ⟨v, hsub hv, huv⟩

/-- Incoming absorbency is upward closed under spanning subdigraph inclusion. -/
theorem IsAbsorbent.mono_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₁.IsAbsorbent S) : D₂.IsAbsorbent S := by
  intro u hu; obtain ⟨v, hv, huv⟩ := h hu; exact ⟨v, hv, hle huv⟩

/-- Every looped sink of `D` belongs to every incoming absorbent set of `D`. -/
theorem IsAbsorbent.isLoopedSink_mem {D : Digraph V} {S : Set V} (hS : D.IsAbsorbent S) {v : V}
    (hv : D.IsLoopedSink v) : v ∈ S := by
  by_contra hvS; obtain ⟨w, hwS, hvw⟩ := hS hvS
  exact isLoopedSink_iff.mp hv (fun heq ↦ hvS (heq ▸ hwS)) hvw

/-- Digraph isomorphisms preserve and reflect incoming absorbent sets. -/
theorem Iso.isAbsorbent_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {S : Set V} :
    E.IsAbsorbent (φ '' S) ↔ D.IsAbsorbent S := by
  rw [isAbsorbent_iff_closedInNeighborSet_eq_univ, isAbsorbent_iff_closedInNeighborSet_eq_univ,
    φ.closedInNeighborSet_image, ← Set.image_univ_of_surjective φ.surjective,
    Set.image_eq_image φ.injective]

/-- A subset `K : Set V` is a pairwise kernel of `D` if `K` is pairwise independent and incoming
absorbent in `D` (ignoring self-loops at vertices of `K`). -/
def IsPairwiseKernel (D : Digraph V) (K : Set V) : Prop := D.IsPairwiseIndep K ∧ D.IsAbsorbent K

lemma isPairwiseKernel_def (D : Digraph V) (K : Set V) :
    D.IsPairwiseKernel K = (D.IsPairwiseIndep K ∧ D.IsAbsorbent K) := rfl

@[grind =] theorem isPairwiseKernel_iff {D : Digraph V} {K : Set V} :
    D.IsPairwiseKernel K ↔ D.IsPairwiseIndep K ∧ D.IsAbsorbent K := .rfl

theorem IsPairwiseKernel.isPairwiseIndep {D : Digraph V} {K : Set V} (h : D.IsPairwiseKernel K) :
    D.IsPairwiseIndep K := h.1

theorem IsPairwiseKernel.isAbsorbent {D : Digraph V} {K : Set V} (h : D.IsPairwiseKernel K) :
    D.IsAbsorbent K := h.2

/-- A subset `K` is a pairwise kernel of `D` if and only if `K` is a kernel (`Digraph.IsKernelSet`)
of `D.loopless`. -/
theorem isPairwiseKernel_iff_loopless {D : Digraph V} {K : Set V} :
    D.IsPairwiseKernel K ↔ D.loopless.IsKernelSet K := by
  rw [isPairwiseKernel_iff, isPairwiseIndep_iff_loopless, isAbsorbent_iff_loopless,
    isKernelSet_iff_sdiff]

/-- In a loopless digraph, pairwise kernels coincide with kernels (`Digraph.IsKernelSet`). -/
theorem IsLoopless.isPairwiseKernel_iff_isKernelSet {D : Digraph V} (hD : D.IsLoopless)
    {K : Set V} : D.IsPairwiseKernel K ↔ D.IsKernelSet K := by
  rw [isPairwiseKernel_iff_loopless, isLoopless_iff_loopless_eq.mp hD]

@[simp] theorem isPairwiseKernel_loopless_iff {D : Digraph V} {K : Set V} :
    D.loopless.IsPairwiseKernel K ↔ D.IsPairwiseKernel K := by
  rw [isPairwiseKernel_iff, isPairwiseKernel_iff, isPairwiseIndep_loopless_iff,
    isAbsorbent_loopless_iff]

/-- Every kernel (`Digraph.IsKernelSet`) of `D` is a pairwise kernel of `D`. -/
theorem IsKernelSet.isPairwiseKernel {D : Digraph V} {K : Set V} (h : D.IsKernelSet K) :
    D.IsPairwiseKernel K := ⟨h.isIndepSet.isPairwiseIndep, (isKernelSet_iff_sdiff.mp h).2⟩

@[simp] theorem isPairwiseKernel_empty_iff {D : Digraph V} :
    D.IsPairwiseKernel ∅ ↔ IsEmpty V := by simp [isPairwiseKernel_iff]

/-- Every pairwise kernel on a nonempty vertex type is nonempty. -/
theorem IsPairwiseKernel.nonempty [Nonempty V] {D : Digraph V} {K : Set V}
    (h : D.IsPairwiseKernel K) : K.Nonempty := h.2.nonempty

/-- Every looped sink of `D` belongs to every pairwise kernel of `D`. -/
theorem IsPairwiseKernel.isLoopedSink_mem {D : Digraph V} {K : Set V} (hK : D.IsPairwiseKernel K)
    {v : V} (hv : D.IsLoopedSink v) : v ∈ K := hK.2.isLoopedSink_mem hv

/-- Digraph isomorphisms preserve and reflect pairwise kernels. -/
theorem Iso.isPairwiseKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {K : Set V} : E.IsPairwiseKernel (φ '' K) ↔ D.IsPairwiseKernel K := by
  rw [isPairwiseKernel_iff, isPairwiseKernel_iff, φ.isPairwiseIndep_image_iff,
    φ.isAbsorbent_image_iff]

/-- Positive-length reachability in a digraph with transitive adjacency collapses to a single
arc. -/
theorem adj_of_transGen_of_isTrans {D : Digraph V} (hD : IsTrans V D.Adj) {u v : V}
    (h : TransGen D.Adj u v) : D.Adj u v := by
  induction h with
  | single hadj => exact hadj
  | tail _ hadj ih => exact hD.trans _ _ _ ih hadj

/-- In a digraph with transitive adjacency, reachability between distinct vertices `u ≠ v` implies
`D.Adj u v`. -/
theorem adj_of_reflTransGen_of_ne_of_isTrans {D : Digraph V} {u v : V} (hD : IsTrans V D.Adj)
    (hne : u ≠ v) (h : ReflTransGen D.Adj u v) : D.Adj u v := by
  induction h with
  | refl => exact (hne rfl).elim
  | @tail b _ _ hbc ih => by_cases hub : u = b; exacts [hub ▸ hbc, hD.trans _ _ _ (ih hub) hbc]

/-- Digraph isomorphisms preserve and reflect transitivity of adjacency. -/
theorem Iso.isTrans_adj_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    IsTrans V D.Adj ↔ IsTrans W E.Adj := by
  refine ⟨fun h ↦ ⟨fun x y z hxy hyz ↦ ?_⟩, fun h ↦ ⟨fun u v w huv hvw ↦
    φ.map_rel_iff.mp (h.trans _ _ _ (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvw))⟩⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  obtain ⟨w, rfl⟩ := φ.surjective z
  exact φ.map_rel_iff.mpr (h.trans _ _ _ (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyz))

end PairwiseKernelsAndTransitive

/-! ### 3. Kernels by Directed Paths, Berge's Theorem, König's Theorem, and Positive In-Degree -/
section PathKernels
variable {V W : Type*}

/-- A vertex subset `S : Set V` is independent by directed paths in `D` if no directed walk in `D`
joins any two distinct vertices of `S`. -/
def IsIndepByPaths (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ ReflTransGen D.Adj u v

lemma isIndepByPaths_def (D : Digraph V) (S : Set V) :
    D.IsIndepByPaths S =
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ ReflTransGen D.Adj u v := rfl

@[grind =] theorem isIndepByPaths_iff {D : Digraph V} {S : Set V} :
    D.IsIndepByPaths S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → ¬ ReflTransGen D.Adj u v := .rfl

/-- Characterization of `Digraph.IsIndepByPaths` via emptiness of `TauCeti.ArrowWalk D.AdjHom u v`
between distinct vertices of `S`. -/
theorem isIndepByPaths_iff_isEmpty_arrowWalk {D : Digraph V} {S : Set V} :
    D.IsIndepByPaths S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → IsEmpty (TauCeti.ArrowWalk D.AdjHom u v) := by
  rw [isIndepByPaths_iff]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_
  rw [← nonempty_arrowWalk_iff_reflTransGen, not_nonempty_iff]

/-- Characterization of `Digraph.IsIndepByPaths` via absence of simple directed paths
(`TauCeti.ArrowWalk.IsPath`) between distinct vertices of `S`. -/
theorem isIndepByPaths_iff_isPath {D : Digraph V} {S : Set V} :
    D.IsIndepByPaths S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
        ∀ p : TauCeti.ArrowWalk D.AdjHom u v, ¬ p.IsPath := by
  rw [isIndepByPaths_iff_isEmpty_arrowWalk]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_
  refine ⟨fun h p _ ↦ h.false p, fun h ↦ ⟨fun W ↦ ?_⟩⟩
  obtain ⟨p, hp, -⟩ := W.exists_isPath_arrows_subset; exact h p hp

/-- Characterization of `Digraph.IsIndepByPaths` via `D.edist u v = ⊤` between distinct vertices
of `S`. -/
theorem isIndepByPaths_iff_edist_eq_top {D : Digraph V} {S : Set V} :
    D.IsIndepByPaths S ↔
      ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → D.edist u v = ⊤ := by
  rw [isIndepByPaths_iff]
  refine forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ ?_
  exact edist_eq_top_iff_not_reflTransGen.symm

@[simp] theorem isIndepByPaths_empty (D : Digraph V) : D.IsIndepByPaths ∅ := fun _ hu ↦ hu.elim

@[simp] theorem isIndepByPaths_singleton (D : Digraph V) (v : V) : D.IsIndepByPaths {v} :=
  fun _ hu _ hv hne ↦ (hne (hu.trans hv.symm)).elim

/-- Independence by directed paths is hereditary under subset inclusion. -/
theorem IsIndepByPaths.mono {D : Digraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsIndepByPaths S₂) : D.IsIndepByPaths S₁ :=
  fun _ hu _ hv hne ↦ h (hsub hu) (hsub hv) hne

/-- Independence by directed paths is downward closed under spanning subdigraph inclusion. -/
theorem IsIndepByPaths.anti_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₂.IsIndepByPaths S) : D₁.IsIndepByPaths S :=
  fun _ hu _ hv hne hrt ↦ h hu hv hne (ReflTransGen.mono hle _ _ hrt)

/-- Every set independent by directed paths is pairwise independent. -/
theorem IsIndepByPaths.isPairwiseIndep {D : Digraph V} {S : Set V} (h : D.IsIndepByPaths S) :
    D.IsPairwiseIndep S := fun _ hu _ hv hne hadj ↦ h hu hv hne (.single hadj)

@[simp] theorem isIndepByPaths_loopless_iff {D : Digraph V} {S : Set V} :
    D.loopless.IsIndepByPaths S ↔ D.IsIndepByPaths S := by
  simp only [isIndepByPaths_iff, reflTransGen_loopless_iff]

@[simp] theorem isIndepByPaths_reverse_iff {D : Digraph V} {S : Set V} :
    D.reverse.IsIndepByPaths S ↔ D.IsIndepByPaths S := by
  simp only [isIndepByPaths_iff, reflTransGen_reverse_iff]
  exact ⟨fun h _ hu _ hv hne hrt ↦ h hv hu hne.symm hrt,
    fun h _ hu _ hv hne hrt ↦ h hv hu hne.symm hrt⟩

/-- In a digraph with transitive adjacency, independence by directed paths coincides with pairwise
independence. -/
theorem isIndepByPaths_iff_isPairwiseIndep_of_isTrans {D : Digraph V} (hD : IsTrans V D.Adj)
    {S : Set V} : D.IsIndepByPaths S ↔ D.IsPairwiseIndep S :=
  ⟨IsIndepByPaths.isPairwiseIndep,
    fun h _ hu _ hv hne hrt ↦ h hu hv hne (adj_of_reflTransGen_of_ne_of_isTrans hD hne hrt)⟩

/-- Digraph isomorphisms preserve and reflect independence by directed paths. -/
theorem Iso.isIndepByPaths_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsIndepByPaths (φ '' S) ↔ D.IsIndepByPaths S := by
  rw [isIndepByPaths_iff_edist_eq_top, isIndepByPaths_iff_edist_eq_top]
  refine ⟨fun h u hu v hv hne ↦ ?_, ?_⟩
  · rw [← φ.edist_eq u v]; exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.injective.ne hne)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [φ.edist_eq u v]; exact h hu hv (fun heq ↦ hne (congrArg φ heq))

/-- A vertex subset `S : Set V` is absorbent by directed paths in `D` if every vertex outside `S`
reaches some vertex of `S` along a directed walk in `D`. -/
def IsAbsorbentByPaths (D : Digraph V) (S : Set V) : Prop :=
  ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ReflTransGen D.Adj u v

lemma isAbsorbentByPaths_def (D : Digraph V) (S : Set V) :
    D.IsAbsorbentByPaths S = ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ReflTransGen D.Adj u v := rfl

@[grind =] theorem isAbsorbentByPaths_iff {D : Digraph V} {S : Set V} :
    D.IsAbsorbentByPaths S ↔ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ReflTransGen D.Adj u v := .rfl

/-- Characterization of `Digraph.IsAbsorbentByPaths` via `Nonempty (TauCeti.ArrowWalk D.AdjHom u v)`
to some vertex `v ∈ S`. -/
theorem isAbsorbentByPaths_iff_nonempty_arrowWalk {D : Digraph V} {S : Set V} :
    D.IsAbsorbentByPaths S ↔
      ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, Nonempty (TauCeti.ArrowWalk D.AdjHom u v) := by
  simp only [isAbsorbentByPaths_iff, nonempty_arrowWalk_iff_reflTransGen]

/-- Characterization of `Digraph.IsAbsorbentByPaths` via existence of a simple directed path
(`TauCeti.ArrowWalk.IsPath`) into `S`. -/
theorem isAbsorbentByPaths_iff_exists_isPath {D : Digraph V} {S : Set V} :
    D.IsAbsorbentByPaths S ↔
      ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath := by
  rw [isAbsorbentByPaths_iff_nonempty_arrowWalk]
  refine forall₂_congr fun u _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun ⟨W⟩ ↦ ?_, fun ⟨p, _⟩ ↦ ⟨p⟩⟩
  obtain ⟨p, hp, -⟩ := W.exists_isPath_arrows_subset; exact ⟨p, hp⟩

/-- Characterization of `Digraph.IsAbsorbentByPaths` via finite extended directed distance into
`S`. -/
theorem isAbsorbentByPaths_iff_edist_ne_top {D : Digraph V} {S : Set V} :
    D.IsAbsorbentByPaths S ↔ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.edist u v ≠ ⊤ := by
  simp only [isAbsorbentByPaths_iff, edist_ne_top_iff_reflTransGen]

/-- Global reachability characterization of `Digraph.IsAbsorbentByPaths`: every vertex of `V`
reaches some vertex of `S`. -/
theorem isAbsorbentByPaths_iff_forall {D : Digraph V} {S : Set V} :
    D.IsAbsorbentByPaths S ↔ ∀ u : V, ∃ v ∈ S, ReflTransGen D.Adj u v := by
  refine ⟨fun h u ↦ ?_, fun h _ _ ↦ h _⟩
  by_cases hu : u ∈ S; exacts [⟨u, hu, .refl⟩, h hu]

@[simp] theorem isAbsorbentByPaths_loopless_iff {D : Digraph V} {S : Set V} :
    D.loopless.IsAbsorbentByPaths S ↔ D.IsAbsorbentByPaths S := by
  simp only [isAbsorbentByPaths_iff, reflTransGen_loopless_iff]

/-- Every incoming absorbent set is absorbent by directed paths. -/
theorem IsAbsorbent.isAbsorbentByPaths {D : Digraph V} {S : Set V} (h : D.IsAbsorbent S) :
    D.IsAbsorbentByPaths S := by
  intro u hu; obtain ⟨v, hv, huv⟩ := h hu; exact ⟨v, hv, .single huv⟩

/-- Absorbency by directed paths is upward closed under superset inclusion. -/
theorem IsAbsorbentByPaths.mono {D : Digraph V} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsAbsorbentByPaths S₁) : D.IsAbsorbentByPaths S₂ := by
  intro u hu; obtain ⟨v, hv, huv⟩ := h fun hu₁ ↦ hu (hsub hu₁); exact ⟨v, hsub hv, huv⟩

/-- Absorbency by directed paths is upward closed under spanning subdigraph inclusion. -/
theorem IsAbsorbentByPaths.mono_digraph {D₁ D₂ : Digraph V} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₁.IsAbsorbentByPaths S) : D₂.IsAbsorbentByPaths S := by
  intro u hu; obtain ⟨v, hv, huv⟩ := h hu; exact ⟨v, hv, ReflTransGen.mono hle _ _ huv⟩

@[simp] theorem isAbsorbentByPaths_univ (D : Digraph V) : D.IsAbsorbentByPaths Set.univ :=
  fun _ hu ↦ (hu (Set.mem_univ _)).elim

@[simp] theorem isAbsorbentByPaths_empty_iff {D : Digraph V} :
    D.IsAbsorbentByPaths ∅ ↔ IsEmpty V := by simp [isAbsorbentByPaths_iff, isEmpty_iff]

/-- Every set absorbent by directed paths on a nonempty vertex type is nonempty. -/
theorem IsAbsorbentByPaths.nonempty [Nonempty V] {D : Digraph V} {S : Set V}
    (h : D.IsAbsorbentByPaths S) : S.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]; rintro rfl
  exact not_isEmpty_of_nonempty V (isAbsorbentByPaths_empty_iff.mp h)

/-- Every looped sink of `D` belongs to every set absorbent by directed paths in `D`. -/
theorem IsAbsorbentByPaths.isLoopedSink_mem {D : Digraph V} {S : Set V}
    (hS : D.IsAbsorbentByPaths S) {v : V} (hv : D.IsLoopedSink v) : v ∈ S := by
  by_contra hvS; obtain ⟨w, hwS, hvw⟩ := hS hvS; exact hvS (hv.eq_of_reflTransGen hvw ▸ hwS)

/-- In a digraph with transitive adjacency, absorbency by directed paths coincides with incoming
absorbency. -/
theorem isAbsorbentByPaths_iff_isAbsorbent_of_isTrans {D : Digraph V} (hD : IsTrans V D.Adj)
    {S : Set V} : D.IsAbsorbentByPaths S ↔ D.IsAbsorbent S := by
  refine ⟨fun h u hu ↦ ?_, IsAbsorbent.isAbsorbentByPaths⟩
  obtain ⟨v, hv, hrt⟩ := h hu
  exact ⟨v, hv, adj_of_reflTransGen_of_ne_of_isTrans hD (fun heq ↦ hu (heq ▸ hv)) hrt⟩

/-- Digraph isomorphisms preserve and reflect absorbency by directed paths. -/
theorem Iso.isAbsorbentByPaths_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {S : Set V} : E.IsAbsorbentByPaths (φ '' S) ↔ D.IsAbsorbentByPaths S := by
  rw [isAbsorbentByPaths_iff_edist_ne_top, isAbsorbentByPaths_iff_edist_ne_top]
  constructor
  · intro h u hu
    obtain ⟨_, ⟨v, hv, rfl⟩, hne⟩ := h (u := φ u) (fun ⟨x, hx, hxu⟩ ↦ hu (φ.injective hxu ▸ hx))
    exact ⟨v, hv, φ.edist_eq u v ▸ hne⟩
  · intro h y hy; obtain ⟨u, rfl⟩ := φ.surjective y
    obtain ⟨v, hv, hne⟩ := h (fun huS ↦ hy ⟨u, huS, rfl⟩)
    exact ⟨φ v, ⟨v, hv, rfl⟩, (φ.edist_eq u v).symm ▸ hne⟩

/-- A subset `K : Set V` is a kernel by directed paths (path-kernel) of `D` if `K` is both
independent by directed paths and absorbent by directed paths in `D`. -/
def IsPathKernel (D : Digraph V) (K : Set V) : Prop :=
  D.IsIndepByPaths K ∧ D.IsAbsorbentByPaths K

lemma isPathKernel_def (D : Digraph V) (K : Set V) :
    D.IsPathKernel K = (D.IsIndepByPaths K ∧ D.IsAbsorbentByPaths K) := rfl

@[grind =] theorem isPathKernel_iff {D : Digraph V} {K : Set V} :
    D.IsPathKernel K ↔ D.IsIndepByPaths K ∧ D.IsAbsorbentByPaths K := .rfl

theorem IsPathKernel.isIndepByPaths {D : Digraph V} {K : Set V} (h : D.IsPathKernel K) :
    D.IsIndepByPaths K := h.1

theorem IsPathKernel.isAbsorbentByPaths {D : Digraph V} {K : Set V} (h : D.IsPathKernel K) :
    D.IsAbsorbentByPaths K := h.2

@[simp] theorem isPathKernel_loopless_iff {D : Digraph V} {K : Set V} :
    D.loopless.IsPathKernel K ↔ D.IsPathKernel K := by
  rw [isPathKernel_iff, isPathKernel_iff, isIndepByPaths_loopless_iff,
    isAbsorbentByPaths_loopless_iff]

/-- In a digraph with transitive adjacency, kernels by directed paths coincide with pairwise
kernels. -/
theorem isPathKernel_iff_isPairwiseKernel_of_isTrans {D : Digraph V} (hD : IsTrans V D.Adj)
    {K : Set V} : D.IsPathKernel K ↔ D.IsPairwiseKernel K := by
  rw [isPathKernel_iff, isPairwiseKernel_iff, isIndepByPaths_iff_isPairwiseIndep_of_isTrans hD,
    isAbsorbentByPaths_iff_isAbsorbent_of_isTrans hD]

@[simp] theorem isPathKernel_empty_iff {D : Digraph V} :
    D.IsPathKernel ∅ ↔ IsEmpty V := by simp [isPathKernel_iff]

/-- Every path-kernel on a nonempty vertex type is nonempty. -/
theorem IsPathKernel.nonempty [Nonempty V] {D : Digraph V} {K : Set V} (h : D.IsPathKernel K) :
    K.Nonempty := h.2.nonempty

/-- Every looped sink of `D` belongs to every path-kernel of `D`. -/
theorem IsPathKernel.isLoopedSink_mem {D : Digraph V} {K : Set V} (hK : D.IsPathKernel K) {v : V}
    (hv : D.IsLoopedSink v) : v ∈ K := hK.2.isLoopedSink_mem hv

/-- Digraph isomorphisms preserve and reflect path-kernels. -/
theorem Iso.isPathKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {K : Set V} :
    E.IsPathKernel (φ '' K) ↔ D.IsPathKernel K := by
  rw [isPathKernel_iff, isPathKernel_iff, φ.isIndepByPaths_image_iff,
    φ.isAbsorbentByPaths_image_iff]

/-- **Berge's Path-Kernel Theorem**: every digraph on a finite vertex type admits a kernel by
directed paths, obtained by selecting one representative vertex from each sink strongly connected
component of `D`. -/
theorem exists_isPathKernel [Finite V] (D : Digraph V) : ∃ K : Set V, D.IsPathKernel K := by
  let rep : {S : D.SCC // S.IsSink} → V := fun S ↦ Classical.choose S.val.carrier_nonempty
  have hrep_scc : ∀ S : {S : D.SCC // S.IsSink}, D.toSCC (rep S) = S.val :=
    fun S ↦ Classical.choose_spec S.val.carrier_nonempty
  refine ⟨Set.range rep, ?_, isAbsorbentByPaths_iff_forall.mpr fun u ↦ ?_⟩
  · rintro _ ⟨S₁, rfl⟩ _ ⟨S₂, rfl⟩ hne hrt
    have hle : S₁.val ≤ S₂.val := by rw [← hrep_scc S₁, ← hrep_scc S₂, toSCC_le_iff]; exact hrt
    exact hne (congrArg rep (Subtype.ext (S₁.property.eq_of_le hle).symm))
  · obtain ⟨S, hS, hle⟩ := D.exists_isSink_le (D.toSCC u)
    refine ⟨rep ⟨S, hS⟩, ⟨⟨S, hS⟩, rfl⟩, toSCC_le_iff.mp ?_⟩
    rw [hrep_scc ⟨S, hS⟩]; exact hle

/-- **König's Kernel Theorem for Finite Transitive Digraphs**: every digraph with transitive
adjacency on a finite vertex type admits a pairwise kernel. -/
theorem exists_isPairwiseKernel_of_isTrans [Finite V] {D : Digraph V} (hD : IsTrans V D.Adj) :
    ∃ K : Set V, D.IsPairwiseKernel K := by
  obtain ⟨K, hK⟩ := D.exists_isPathKernel
  exact ⟨K, (isPathKernel_iff_isPairwiseKernel_of_isTrans hD).mp hK⟩

/-- Every non-isolated vertex belonging to a path-kernel `K` of `D` admits at least one incoming
arc in `D` (on arbitrary vertex types, without finiteness assumptions). -/
theorem IsPathKernel.exists_adj_in_of_mem_nonIsolatedSet {D : Digraph V} {K : Set V}
    (hK : D.IsPathKernel K) {x : V} (hxK : x ∈ K) (hx : ¬ D.IsIsolatedVertex x) :
    ∃ u : V, D.Adj u x := by
  rw [isIsolatedVertex_iff] at hx; push Not at hx
  obtain ⟨w, hxw⟩ := hx
  by_cases hwx : D.Adj w x
  · exact ⟨w, hwx⟩
  · have hxw_adj : D.Adj x w := by by_contra hn; exact hwx (hxw hn)
    by_cases hweq : w = x
    · exact ⟨x, hweq ▸ hxw_adj⟩
    · have hwK : w ∉ K := fun hwK ↦
        hK.isIndepByPaths hxK hwK (Ne.symm hweq) (.single hxw_adj)
      obtain ⟨v, hvK, hwv⟩ := hK.isAbsorbentByPaths hwK
      have hxv_eq : x = v := by
        by_contra hne
        exact hK.isIndepByPaths hxK hvK hne (ReflTransGen.head hxw_adj hwv)
      subst hxv_eq
      cases hwv with
      | refl => exact (hweq rfl).elim
      | @tail b _ _ hbx => exact ⟨b, hbx⟩

/-- In a digraph without isolated vertices, every vertex belonging to a path-kernel `K` of `D` has
at least one incoming arc in `D` (on arbitrary vertex types). -/
theorem IsPathKernel.exists_adj_in_of_not_isIsolatedVertex {D : Digraph V} {K : Set V}
    (hK : D.IsPathKernel K) (hD : ∀ v : V, ¬ D.IsIsolatedVertex v) {x : V} (hx : x ∈ K) :
    ∃ u : V, D.Adj u x :=
  hK.exists_adj_in_of_mem_nonIsolatedSet hx (hD x)

end PathKernels

/-! ### 4. `(k, l)`-Kernels, `k`-Kernels, Maximal `k`-Independent Sets, and Symmetric Digraphs -/
section KLKernelsAndSymmetric
variable {V W : Type*}

/-- A vertex subset `S : Set V` is `k`-independent in `D` if `2 ≤ k` and every directed walk
between two distinct vertices of `S` has length at least `k`. -/
def IsKIndep (D : Digraph V) (k : ℕ) (S : Set V) : Prop :=
  2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
    ∀ W : TauCeti.ArrowWalk D.AdjHom u v, k ≤ W.length

lemma isKIndep_def (D : Digraph V) (k : ℕ) (S : Set V) :
    D.IsKIndep k S = (2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
      ∀ W : TauCeti.ArrowWalk D.AdjHom u v, k ≤ W.length) := rfl

@[grind =] theorem isKIndep_iff {D : Digraph V} {k : ℕ} {S : Set V} :
    D.IsKIndep k S ↔ 2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
      ∀ W : TauCeti.ArrowWalk D.AdjHom u v, k ≤ W.length := .rfl

theorem IsKIndep.two_le {D : Digraph V} {k : ℕ} {S : Set V} (h : D.IsKIndep k S) : 2 ≤ k := h.1

/-- Extended directed distance characterization of `Digraph.IsKIndep`. -/
theorem isKIndep_iff_edist {D : Digraph V} {k : ℕ} {S : Set V} :
    D.IsKIndep k S ↔
      2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v → (k : ℕ∞) ≤ D.edist u v := by
  rw [isKIndep_iff]
  refine and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_
  rw [edist_def, le_iInf_iff]; exact forall_congr' fun _ ↦ Nat.cast_le.symm

/-- Simple-path (`TauCeti.ArrowWalk.IsPath`) characterization of `Digraph.IsKIndep`. -/
theorem isKIndep_iff_isPath {D : Digraph V} {k : ℕ} {S : Set V} :
    D.IsKIndep k S ↔ 2 ≤ k ∧ ∀ ⦃u : V⦄, u ∈ S → ∀ ⦃v : V⦄, v ∈ S → u ≠ v →
      ∀ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath → k ≤ p.length := by
  rw [isKIndep_iff_edist]
  refine and_congr_right fun _ ↦
    forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun _ ↦ ?_
  refine ⟨fun h p _ ↦ Nat.cast_le.mp (h.trans (edist_le_length p)), fun h ↦ ?_⟩
  by_contra hlt; rw [not_le] at hlt
  have hle : D.edist u v ≤ ((k - 1 : ℕ) : ℕ∞) := by
    cases hed : D.edist u v with
    | top => simp [hed] at hlt
    | coe m => rw [hed] at hlt; exact_mod_cast Nat.le_sub_one_of_lt (Nat.cast_lt.mp hlt)
  obtain ⟨p, hp, _⟩ := edist_le_iff_exists_isPath.mp hle
  have hkp := h p hp; omega

/-- At parameter `k = 2`, `Digraph.IsKIndep 2 S` coincides with `Digraph.IsPairwiseIndep S`. -/
theorem isKIndep_two_iff {D : Digraph V} {S : Set V} :
    D.IsKIndep 2 S ↔ D.IsPairwiseIndep S := by
  rw [isKIndep_iff_edist, isPairwiseIndep_iff]; simp only [Nat.le_refl, true_and]
  refine forall₂_congr fun u _ ↦ forall₂_congr fun v _ ↦ forall_congr' fun hne ↦ ?_
  refine ⟨fun h hadj ↦ absurd (h.trans (edist_le_of_adj hadj)) (by decide), fun h ↦ ?_⟩
  by_contra hlt; rw [not_le] at hlt
  have heq1 : D.edist u v = 1 :=
    le_antisymm (Order.le_of_lt_add_one hlt) (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))
  exact h (edist_eq_one_iff.mp heq1).1

/-- Deleting self-loops preserves and reflects `k`-independence. -/
@[simp] theorem isKIndep_loopless_iff {D : Digraph V} {k : ℕ} {S : Set V} :
    D.loopless.IsKIndep k S ↔ D.IsKIndep k S := by simp only [isKIndep_iff_edist, edist_loopless]

/-- `k`-independence is antitone in `k` down to `2 ≤ k₁`. -/
theorem IsKIndep.anti_k {D : Digraph V} {k₁ k₂ : ℕ} {S : Set V} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    (h : D.IsKIndep k₂ S) : D.IsKIndep k₁ S :=
  ⟨hk₁, fun _ hu _ hv hne W ↦ hle.trans (h.2 hu hv hne W)⟩

/-- Every `k`-independent set is pairwise independent. -/
theorem IsKIndep.isPairwiseIndep {D : Digraph V} {k : ℕ} {S : Set V} (h : D.IsKIndep k S) :
    D.IsPairwiseIndep S := isKIndep_two_iff.mp (h.anti_k le_rfl h.two_le)

/-- Every set independent by directed paths is `k`-independent for every `k ≥ 2`. -/
theorem IsIndepByPaths.isKIndep {D : Digraph V} {S : Set V} (h : D.IsIndepByPaths S) {k : ℕ}
    (hk : 2 ≤ k) : D.IsKIndep k S :=
  ⟨hk, fun _ hu _ hv hne W ↦ (h hu hv hne (nonempty_arrowWalk_iff_reflTransGen.mp ⟨W⟩)).elim⟩

@[simp] theorem isKIndep_empty {D : Digraph V} {k : ℕ} : D.IsKIndep k ∅ ↔ 2 ≤ k := by
  simp [isKIndep_iff]

@[simp] theorem isKIndep_singleton {D : Digraph V} {k : ℕ} {v : V} :
    D.IsKIndep k {v} ↔ 2 ≤ k := by simp [isKIndep_iff]

/-- `k`-independence is hereditary under subset inclusion. -/
theorem IsKIndep.mono {D : Digraph V} {k : ℕ} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsKIndep k S₂) : D.IsKIndep k S₁ :=
  ⟨h.1, fun _ hu _ hv hne ↦ h.2 (hsub hu) (hsub hv) hne⟩

/-- `k`-independence is downward closed under spanning subdigraph inclusion. -/
theorem IsKIndep.anti_digraph {D₁ D₂ : Digraph V} {k : ℕ} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₂.IsKIndep k S) : D₁.IsKIndep k S := by
  rw [isKIndep_iff_edist] at h ⊢
  exact ⟨h.1, fun u hu v hv hne ↦ (h.2 hu hv hne).trans (edist_anti hle u v)⟩

@[simp] theorem isKIndep_reverse_iff {D : Digraph V} {k : ℕ} {S : Set V} :
    D.reverse.IsKIndep k S ↔ D.IsKIndep k S := by
  simp only [isKIndep_iff_edist, edist_reverse]
  exact and_congr_right fun _ ↦
    ⟨fun h _ hu _ hv hne ↦ h hv hu hne.symm, fun h _ hu _ hv hne ↦ h hv hu hne.symm⟩

/-- Digraph isomorphisms preserve and reflect `k`-independent sets. -/
theorem Iso.isKIndep_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    {S : Set V} : E.IsKIndep k (φ '' S) ↔ D.IsKIndep k S := by
  rw [isKIndep_iff_edist, isKIndep_iff_edist]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv hne ↦ ?_, ?_⟩
  · rw [← φ.edist_eq u v]; exact h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.injective.ne hne)
  · rintro h _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ hne
    rw [φ.edist_eq u v]; exact h hu hv (fun heq ↦ hne (congrArg φ heq))

/-- A vertex subset `S : Set V` is `l`-absorbent in `D` if `1 ≤ l` and every vertex outside `S`
admits a directed walk into `S` of length at most `l`. -/
def IsLAbsorbent (D : Digraph V) (l : ℕ) (S : Set V) : Prop :=
  1 ≤ l ∧ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ∃ W : TauCeti.ArrowWalk D.AdjHom u v, W.length ≤ l

lemma isLAbsorbent_def (D : Digraph V) (l : ℕ) (S : Set V) :
    D.IsLAbsorbent l S =
      (1 ≤ l ∧ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ∃ W : TauCeti.ArrowWalk D.AdjHom u v, W.length ≤ l) :=
  rfl

@[grind =] theorem isLAbsorbent_iff {D : Digraph V} {l : ℕ} {S : Set V} :
    D.IsLAbsorbent l S ↔
      1 ≤ l ∧ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, ∃ W : TauCeti.ArrowWalk D.AdjHom u v, W.length ≤ l :=
  .rfl

theorem IsLAbsorbent.one_le {D : Digraph V} {l : ℕ} {S : Set V} (h : D.IsLAbsorbent l S) :
    1 ≤ l := h.1

/-- Extended directed distance characterization of `Digraph.IsLAbsorbent`. -/
theorem isLAbsorbent_iff_edist {D : Digraph V} {l : ℕ} {S : Set V} :
    D.IsLAbsorbent l S ↔ 1 ≤ l ∧ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S, D.edist u v ≤ l := by
  simp only [isLAbsorbent_iff, edist_le_iff_exists_arrowWalk]

/-- Simple-path (`TauCeti.ArrowWalk.IsPath`) characterization of `Digraph.IsLAbsorbent`. -/
theorem isLAbsorbent_iff_isPath {D : Digraph V} {l : ℕ} {S : Set V} :
    D.IsLAbsorbent l S ↔ 1 ≤ l ∧ ∀ ⦃u : V⦄, u ∉ S → ∃ v ∈ S,
      ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.length ≤ l := by
  simp only [isLAbsorbent_iff_edist, edist_le_iff_exists_isPath]

/-- Global extended-distance characterization of `Digraph.IsLAbsorbent`. -/
theorem isLAbsorbent_iff_forall_edist {D : Digraph V} {l : ℕ} {S : Set V} :
    D.IsLAbsorbent l S ↔ 1 ≤ l ∧ ∀ u : V, ∃ v ∈ S, D.edist u v ≤ l := by
  rw [isLAbsorbent_iff_edist]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ ?_, fun h u _ ↦ h u⟩
  by_cases hu : u ∈ S; exacts [⟨u, hu, by simp⟩, h hu]

/-- At parameter `l = 1`, `Digraph.IsLAbsorbent 1 S` coincides with `Digraph.IsAbsorbent S`. -/
theorem isLAbsorbent_one_iff {D : Digraph V} {S : Set V} :
    D.IsLAbsorbent 1 S ↔ D.IsAbsorbent S := by
  rw [isLAbsorbent_iff_edist, isAbsorbent_iff]; simp only [Nat.le_refl, true_and, Nat.cast_one]
  refine forall₂_congr fun u hu ↦ exists_congr fun v ↦ and_congr_right fun hv ↦ ?_
  have hne : u ≠ v := fun heq ↦ hu (heq ▸ hv)
  refine ⟨fun hle ↦ ?_, edist_le_of_adj⟩
  have heq : D.edist u v = 1 :=
    le_antisymm hle (Order.one_le_iff_pos.mpr (edist_pos_of_ne hne))
  exact (edist_eq_one_iff.mp heq).1

/-- Deleting self-loops preserves and reflects `l`-absorbency. -/
@[simp] theorem isLAbsorbent_loopless_iff {D : Digraph V} {l : ℕ} {S : Set V} :
    D.loopless.IsLAbsorbent l S ↔ D.IsLAbsorbent l S := by
  simp only [isLAbsorbent_iff_edist, edist_loopless]

/-- `l`-absorbency is monotone in the step bound `l`. -/
theorem IsLAbsorbent.mono {D : Digraph V} {l₁ l₂ : ℕ} {S : Set V} (hle : l₁ ≤ l₂)
    (h : D.IsLAbsorbent l₁ S) : D.IsLAbsorbent l₂ S :=
  ⟨h.1.trans hle, fun _ hu ↦ let ⟨v, hv, W, hW⟩ := h.2 hu; ⟨v, hv, W, hW.trans hle⟩⟩

/-- `l`-absorbency is upward closed under superset inclusion. -/
theorem IsLAbsorbent.mono_set {D : Digraph V} {l : ℕ} {S₁ S₂ : Set V} (hsub : S₁ ⊆ S₂)
    (h : D.IsLAbsorbent l S₁) : D.IsLAbsorbent l S₂ :=
  ⟨h.1, fun _ hu ↦ let ⟨v, hv, W, hW⟩ := h.2 (fun hu₁ ↦ hu (hsub hu₁)); ⟨v, hsub hv, W, hW⟩⟩

/-- `l`-absorbency is upward closed under spanning subdigraph inclusion. -/
theorem IsLAbsorbent.mono_digraph {D₁ D₂ : Digraph V} {l : ℕ} {S : Set V} (hle : D₁ ≤ D₂)
    (h : D₁.IsLAbsorbent l S) : D₂.IsLAbsorbent l S := by
  rw [isLAbsorbent_iff_edist] at h ⊢
  refine ⟨h.1, fun u hu ↦ ?_⟩
  obtain ⟨v, hv, huv⟩ := h.2 hu; exact ⟨v, hv, (edist_anti hle u v).trans huv⟩

/-- Every `l`-absorbent set is absorbent by directed paths. -/
theorem IsLAbsorbent.isAbsorbentByPaths {D : Digraph V} {l : ℕ} {S : Set V}
    (h : D.IsLAbsorbent l S) : D.IsAbsorbentByPaths S := by
  intro u hu; obtain ⟨v, hv, W, -⟩ := h.2 hu
  exact ⟨v, hv, nonempty_arrowWalk_iff_reflTransGen.mp ⟨W⟩⟩

/-- Digraph isomorphisms preserve and reflect `l`-absorbent sets. -/
theorem Iso.isLAbsorbent_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {l : ℕ}
    {S : Set V} : E.IsLAbsorbent l (φ '' S) ↔ D.IsLAbsorbent l S := by
  rw [isLAbsorbent_iff_edist, isLAbsorbent_iff_edist]
  refine and_congr_right fun _ ↦ ⟨fun h u hu ↦ ?_, fun h y hy ↦ ?_⟩
  · obtain ⟨_, ⟨v, hv, rfl⟩, huv⟩ := h (u := φ u) (fun ⟨x, hx, hxu⟩ ↦ hu (φ.injective hxu ▸ hx))
    exact ⟨v, hv, φ.edist_eq u v ▸ huv⟩
  · obtain ⟨u, rfl⟩ := φ.surjective y
    obtain ⟨v, hv, huv⟩ := h (fun huS ↦ hy ⟨u, huS, rfl⟩)
    exact ⟨φ v, ⟨v, hv, rfl⟩, (φ.edist_eq u v).symm ▸ huv⟩

/-- A subset `K : Set V` is a `(k, l)`-kernel of `D` if `K` is `k`-independent and `l`-absorbent
in `D`. -/
def IsKLKernel (D : Digraph V) (k l : ℕ) (K : Set V) : Prop := D.IsKIndep k K ∧ D.IsLAbsorbent l K

lemma isKLKernel_def (D : Digraph V) (k l : ℕ) (K : Set V) :
    D.IsKLKernel k l K = (D.IsKIndep k K ∧ D.IsLAbsorbent l K) := rfl

@[grind =] theorem isKLKernel_iff {D : Digraph V} {k l : ℕ} {K : Set V} :
    D.IsKLKernel k l K ↔ D.IsKIndep k K ∧ D.IsLAbsorbent l K := .rfl

theorem IsKLKernel.isKIndep {D : Digraph V} {k l : ℕ} {K : Set V} (h : D.IsKLKernel k l K) :
    D.IsKIndep k K := h.1

theorem IsKLKernel.isLAbsorbent {D : Digraph V} {k l : ℕ} {K : Set V} (h : D.IsKLKernel k l K) :
    D.IsLAbsorbent l K := h.2

/-- A `(2, 1)`-kernel coincides with a pairwise kernel (`Digraph.IsPairwiseKernel`). -/
theorem isKLKernel_two_one_iff {D : Digraph V} {K : Set V} :
    D.IsKLKernel 2 1 K ↔ D.IsPairwiseKernel K := by
  rw [isKLKernel_iff, isKIndep_two_iff, isLAbsorbent_one_iff, isPairwiseKernel_iff]

@[simp] theorem isKLKernel_loopless_iff {D : Digraph V} {k l : ℕ} {K : Set V} :
    D.loopless.IsKLKernel k l K ↔ D.IsKLKernel k l K := by
  rw [isKLKernel_iff, isKLKernel_iff, isKIndep_loopless_iff, isLAbsorbent_loopless_iff]

/-- Every `(k, l₁)`-kernel is a `(k, l₂)`-kernel whenever `l₁ ≤ l₂`. -/
theorem IsKLKernel.mono_right {D : Digraph V} {k l₁ l₂ : ℕ} {K : Set V} (hle : l₁ ≤ l₂)
    (h : D.IsKLKernel k l₁ K) : D.IsKLKernel k l₂ K := ⟨h.1, h.2.mono hle⟩

/-- Every `(k₂, l)`-kernel is a `(k₁, l)`-kernel whenever `2 ≤ k₁ ≤ k₂`. -/
theorem IsKLKernel.anti_left {D : Digraph V} {k₁ k₂ l : ℕ} {K : Set V} (hk₁ : 2 ≤ k₁)
    (hle : k₁ ≤ k₂) (h : D.IsKLKernel k₂ l K) : D.IsKLKernel k₁ l K :=
  ⟨h.1.anti_k hk₁ hle, h.2⟩

/-- Digraph isomorphisms preserve and reflect `(k, l)`-kernels. -/
theorem Iso.isKLKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k l : ℕ}
    {K : Set V} : E.IsKLKernel k l (φ '' K) ↔ D.IsKLKernel k l K := by
  rw [isKLKernel_iff, isKLKernel_iff, φ.isKIndep_image_iff, φ.isLAbsorbent_image_iff]

/-- A subset `K : Set V` is a `k`-kernel of `D` if `2 ≤ k` and `K` is a `(k, k - 1)`-kernel of
`D`. -/
def IsKKernel (D : Digraph V) (k : ℕ) (K : Set V) : Prop := 2 ≤ k ∧ D.IsKLKernel k (k - 1) K

lemma isKKernel_def (D : Digraph V) (k : ℕ) (K : Set V) :
    D.IsKKernel k K = (2 ≤ k ∧ D.IsKLKernel k (k - 1) K) := rfl

@[grind =] theorem isKKernel_iff {D : Digraph V} {k : ℕ} {K : Set V} :
    D.IsKKernel k K ↔ 2 ≤ k ∧ D.IsKLKernel k (k - 1) K := .rfl

theorem IsKKernel.two_le {D : Digraph V} {k : ℕ} {K : Set V} (h : D.IsKKernel k K) : 2 ≤ k := h.1

theorem IsKKernel.isKLKernel {D : Digraph V} {k : ℕ} {K : Set V} (h : D.IsKKernel k K) :
    D.IsKLKernel k (k - 1) K := h.2

theorem IsKKernel.isKIndep {D : Digraph V} {k : ℕ} {K : Set V} (h : D.IsKKernel k K) :
    D.IsKIndep k K := h.2.1

theorem IsKKernel.isLAbsorbent {D : Digraph V} {k : ℕ} {K : Set V} (h : D.IsKKernel k K) :
    D.IsLAbsorbent (k - 1) K := h.2.2

/-- Since `Digraph.IsKIndep k K` already enforces `2 ≤ k`, `D.IsKKernel k K` is equivalent to
`D.IsKLKernel k (k - 1) K`. -/
theorem isKKernel_iff_isKLKernel {D : Digraph V} {k : ℕ} {K : Set V} :
    D.IsKKernel k K ↔ D.IsKLKernel k (k - 1) K := ⟨And.right, fun h ↦ ⟨h.1.two_le, h⟩⟩

/-- A `2`-kernel coincides with a pairwise kernel (`Digraph.IsPairwiseKernel`). -/
theorem isKKernel_two_iff {D : Digraph V} {K : Set V} :
    D.IsKKernel 2 K ↔ D.IsPairwiseKernel K :=
  isKKernel_iff_isKLKernel.trans isKLKernel_two_one_iff

@[simp] theorem isKKernel_loopless_iff {D : Digraph V} {k : ℕ} {K : Set V} :
    D.loopless.IsKKernel k K ↔ D.IsKKernel k K := by
  rw [isKKernel_iff, isKKernel_iff, isKLKernel_loopless_iff]

/-- Digraph isomorphisms preserve and reflect `k`-kernels. -/
theorem Iso.isKKernel_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    {K : Set V} : E.IsKKernel k (φ '' K) ↔ D.IsKKernel k K := by
  rw [isKKernel_iff, isKKernel_iff, φ.isKLKernel_image_iff]

/-- A subset `S : Set V` is a maximal `k`-independent set of `D` if it is maximal under subset
inclusion among `k`-independent sets of `D`. -/
def IsMaximalKIndep (D : Digraph V) (k : ℕ) (S : Set V) : Prop := Maximal (D.IsKIndep k) S

lemma isMaximalKIndep_def (D : Digraph V) (k : ℕ) (S : Set V) :
    D.IsMaximalKIndep k S = Maximal (D.IsKIndep k) S := rfl

@[grind =] theorem isMaximalKIndep_iff {D : Digraph V} {k : ℕ} {S : Set V} :
    D.IsMaximalKIndep k S ↔
      D.IsKIndep k S ∧ ∀ ⦃T : Set V⦄, D.IsKIndep k T → S ⊆ T → T = S :=
  ⟨fun h ↦ ⟨h.prop, fun _ hT hST ↦ le_antisymm (h.le_of_ge hT hST) hST⟩,
    fun ⟨hS, hmax⟩ ↦ ⟨hS, fun _ hT hST ↦ (hmax hT hST).le⟩⟩

/-- Single-vertex insertion characterization of `Digraph.IsMaximalKIndep`. -/
theorem isMaximalKIndep_iff_insert {D : Digraph V} {k : ℕ} {S : Set V} :
    D.IsMaximalKIndep k S ↔
      D.IsKIndep k S ∧ ∀ v : V, v ∉ S → ¬ D.IsKIndep k (insert v S) := by
  refine ⟨fun h ↦ ⟨h.prop, fun v hv hins ↦ ?_⟩, fun ⟨hS, hno⟩ ↦ ⟨hS, fun T hT hST v hvT ↦ ?_⟩⟩
  · exact hv (h.le_of_ge hins (Set.subset_insert v S) (Set.mem_insert v S))
  · by_contra hvS; exact hno v hvS (hT.mono (Set.insert_subset_iff.mpr ⟨hvT, hST⟩))

/-- Every maximal `k`-independent set is `k`-independent. -/
theorem IsMaximalKIndep.isKIndep {D : Digraph V} {k : ℕ} {S : Set V}
    (h : D.IsMaximalKIndep k S) : D.IsKIndep k S := h.prop

/-- Every `k`-independent set `S₀` of any digraph `D` (on an arbitrary vertex type) extends to a
maximal `k`-independent set `S ⊇ S₀` via Zorn's lemma. -/
theorem IsKIndep.exists_isMaximalKIndep_superset {D : Digraph V} {k : ℕ} {S₀ : Set V}
    (hS₀ : D.IsKIndep k S₀) : ∃ S : Set V, S₀ ⊆ S ∧ D.IsMaximalKIndep k S := by
  have hchain : ∀ c ⊆ Set.ofPred (D.IsKIndep k), IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ Set.ofPred (D.IsKIndep k), ∀ z ∈ c, z ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ⟨hS₀.two_le, fun u ⟨I, hIc, hu⟩ v ⟨J, hJc, hv⟩ hne W ↦ ?_⟩,
      fun _ hz ↦ Set.subset_sUnion_of_mem hz⟩
    rcases hch.total hIc hJc with hIJ | hJI
    exacts [(hc hJc).2 (hIJ hu) hv hne W, (hc hIc).2 hu (hJI hv) hne W]
  obtain ⟨S, hsub, hmax⟩ := zorn_subset_nonempty (Set.ofPred (D.IsKIndep k)) hchain S₀ hS₀
  exact ⟨S, hsub, hmax⟩

/-- For every `2 ≤ k`, every digraph `D` on an arbitrary vertex type possesses at least one maximal
`k`-independent set. -/
theorem exists_isMaximalKIndep (D : Digraph V) {k : ℕ} (hk : 2 ≤ k) :
    ∃ S : Set V, D.IsMaximalKIndep k S := by
  obtain ⟨S, -, hS⟩ := (isKIndep_empty.mpr hk).exists_isMaximalKIndep_superset
  exact ⟨S, hS⟩

/-- Digraph isomorphisms preserve and reflect maximal `k`-independent sets. -/
theorem Iso.isMaximalKIndep_image_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {k : ℕ}
    {S : Set V} : E.IsMaximalKIndep k (φ '' S) ↔ D.IsMaximalKIndep k S := by
  rw [isMaximalKIndep_iff_insert, isMaximalKIndep_iff_insert, φ.isKIndep_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v hv hins ↦ ?_, fun h y hy hins ↦ ?_⟩
  · refine h (φ v) (fun ⟨x, hx, hxv⟩ ↦ hv (φ.injective hxv ▸ hx)) ?_
    rw [← Set.image_insert_eq]; exact φ.isKIndep_image_iff.mpr hins
  · obtain ⟨v, rfl⟩ := φ.surjective y
    rw [← Set.image_insert_eq, φ.isKIndep_image_iff] at hins
    exact h v (fun hvS ↦ hy ⟨v, hvS, rfl⟩) hins

/-- Extended directed distance in a symmetric digraph is symmetric: `D.edist u v = D.edist v u`. -/
theorem IsSymmetric.edist_comm' {D : Digraph V} (hD : D.IsSymmetric) (u v : V) :
    D.edist u v = D.edist v u := by
  conv_lhs => rw [← isSymmetric_iff_reverse_eq.mp hD]
  exact D.edist_reverse u v

/-- **Symmetric Digraph `k`-Kernel Theorem**: in any symmetric digraph `D` on an arbitrary vertex
type, every maximal `k`-independent set is a `k`-kernel of `D`. -/
theorem IsSymmetric.isKKernel_of_isMaximalKIndep {D : Digraph V} (hD : D.IsSymmetric) {k : ℕ}
    {K : Set V} (hK : D.IsMaximalKIndep k K) : D.IsKKernel k K := by
  obtain ⟨hK_ind, hmax⟩ := isMaximalKIndep_iff_insert.mp hK
  have hk : 2 ≤ k := hK_ind.two_le
  refine ⟨hk, hK_ind, isLAbsorbent_iff_edist.mpr ⟨by omega, fun u hu ↦ ?_⟩⟩
  by_contra hnot; push Not at hnot
  have hge : ∀ v ∈ K, (k : ℕ∞) ≤ D.edist u v := by
    intro v hv; have hlt := hnot v hv
    cases hed : D.edist u v with
    | top => exact le_top
    | coe m =>
      rw [hed] at hlt
      exact_mod_cast (Nat.lt_iff_add_one_le.mp (Nat.cast_lt.mp hlt)).trans' (by omega)
  refine hmax u hu (isKIndep_iff_edist.mpr ⟨hk, fun x hx y hy hne ↦ ?_⟩)
  rcases Set.mem_insert_iff.mp hx with hxu | hxK <;>
    rcases Set.mem_insert_iff.mp hy with hyu | hyK
  · exact (hne (hxu.trans hyu.symm)).elim
  · subst hxu; exact hge y hyK
  · rw [hyu, hD.edist_comm' x u]; exact hge x hxK
  · exact (isKIndep_iff_edist.mp hK_ind).2 hxK hyK hne

/-- Every symmetric digraph `D` on an arbitrary vertex type admits a `k`-kernel for every
`2 ≤ k`. -/
theorem IsSymmetric.exists_isKKernel {D : Digraph V} (hD : D.IsSymmetric) {k : ℕ} (hk : 2 ≤ k) :
    ∃ K : Set V, D.IsKKernel k K := by
  obtain ⟨K, hK⟩ := D.exists_isMaximalKIndep hk
  exact ⟨K, hD.isKKernel_of_isMaximalKIndep hK⟩

/-- Every symmetric digraph `D` on an arbitrary vertex type admits a `(k, l)`-kernel whenever
`2 ≤ k` and `k - 1 ≤ l`. -/
theorem IsSymmetric.exists_isKLKernel {D : Digraph V} (hD : D.IsSymmetric) {k l : ℕ} (hk : 2 ≤ k)
    (hl : k - 1 ≤ l) : ∃ K : Set V, D.IsKLKernel k l K := by
  obtain ⟨K, hK⟩ := hD.exists_isKKernel hk
  exact ⟨K, hK.isKLKernel.mono_right hl⟩

end KLKernelsAndSymmetric

/-! ### 5. Infinite Sharpness and Finite Separation Witnesses -/
section Witnesses

/-- The infinite strict-order digraph `(ℕ, <)`. -/
def ltNatDigraph : Digraph ℕ where Adj u v := u < v

lemma ltNatDigraph_def : ltNatDigraph = ⟨(· < ·)⟩ := rfl

@[simp, grind =] theorem ltNatDigraph_adj {u v : ℕ} : ltNatDigraph.Adj u v ↔ u < v := .rfl

/-- `Digraph.ltNatDigraph` is loopless. -/
theorem isLoopless_ltNatDigraph : ltNatDigraph.IsLoopless := fun n ↦ Nat.lt_irrefl n

/-- `Digraph.ltNatDigraph` has transitive adjacency. -/
theorem isTrans_ltNatDigraph_adj : IsTrans ℕ ltNatDigraph.Adj := ⟨fun _ _ _ ↦ Nat.lt_trans⟩

private theorem le_of_reflTransGen_ltNatDigraph {u v : ℕ}
    (h : ReflTransGen ltNatDigraph.Adj u v) : u ≤ v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hxy ih => exact ih.trans (Nat.le_of_lt hxy)

/-- Sharpness of `[Finite V]` in `Digraph.exists_isPathKernel`: the infinite strict-order digraph
`Digraph.ltNatDigraph` admits no kernel by directed paths. -/
theorem not_exists_isPathKernel_ltNatDigraph :
    ¬ ∃ K : Set ℕ, ltNatDigraph.IsPathKernel K := by
  rintro ⟨K, hK⟩; obtain ⟨n, hn⟩ := hK.nonempty
  by_cases hn1 : n + 1 ∈ K
  · exact hK.isIndepByPaths hn hn1 (Nat.ne_of_lt (Nat.lt_succ_self n))
      (.single (Nat.lt_succ_self n))
  · obtain ⟨m, hm, hrt⟩ := hK.isAbsorbentByPaths hn1
    have hnm : n < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (le_of_reflTransGen_ltNatDigraph hrt)
    exact hK.isIndepByPaths hn hm (Nat.ne_of_lt hnm) (.single hnm)

/-- Sharpness of `[Finite V]` in `Digraph.exists_isPairwiseKernel_of_isTrans`: the infinite
transitive digraph `Digraph.ltNatDigraph` admits no pairwise kernel. -/
theorem not_exists_isPairwiseKernel_ltNatDigraph :
    ¬ ∃ K : Set ℕ, ltNatDigraph.IsPairwiseKernel K := by
  rintro ⟨K, hK⟩
  exact not_exists_isPathKernel_ltNatDigraph
    ⟨K, (isPathKernel_iff_isPairwiseKernel_of_isTrans isTrans_ltNatDigraph_adj).mpr hK⟩

/-- The symmetric `4`-cycle on `Fin 4`, with arcs between consecutive residues modulo `4`. -/
def symCycleFinFour : Digraph (Fin 4) where Adj u v := u + 1 = v ∨ v + 1 = u

lemma symCycleFinFour_def :
    symCycleFinFour = ⟨fun u v : Fin 4 ↦ u + 1 = v ∨ v + 1 = u⟩ := rfl

@[simp, grind =] theorem symCycleFinFour_adj {u v : Fin 4} :
    symCycleFinFour.Adj u v ↔ u + 1 = v ∨ v + 1 = u := .rfl

/-- `Digraph.symCycleFinFour` is loopless. -/
theorem isLoopless_symCycleFinFour : symCycleFinFour.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv

/-- `Digraph.symCycleFinFour` is symmetric. -/
theorem isSymmetric_symCycleFinFour : symCycleFinFour.IsSymmetric := fun _ _ h ↦ h.symm

/-- On `Digraph.symCycleFinFour`, the singleton `{(0 : Fin 4)}` is a `3`-kernel. -/
theorem isKKernel_three_symCycleFinFour_singleton_zero :
    symCycleFinFour.IsKKernel 3 {(0 : Fin 4)} := by
  have e10 : symCycleFinFour.AdjHom 1 0 := ⟨.inr rfl⟩
  have e21 : symCycleFinFour.AdjHom 2 1 := ⟨.inr rfl⟩
  have e30 : symCycleFinFour.AdjHom 3 0 := ⟨.inl rfl⟩
  refine ⟨by decide, isKIndep_singleton.mpr (by decide), by decide, fun u hu ↦ ⟨0, rfl, ?_⟩⟩
  fin_cases u
  · exact (hu rfl).elim
  · exact ⟨(TauCeti.ArrowWalk.nil 1).cons e10, Nat.le_succ 1⟩
  · exact ⟨((TauCeti.ArrowWalk.nil 2).cons e21).cons e10, le_rfl⟩
  · exact ⟨(TauCeti.ArrowWalk.nil 3).cons e30, Nat.le_succ 1⟩

/-- On `Digraph.symCycleFinFour`, the singleton `{(0 : Fin 4)}` is not a `2`-kernel because vertex
`2` is at distance `2` from `0`. -/
theorem not_isKKernel_two_symCycleFinFour_singleton_zero :
    ¬ symCycleFinFour.IsKKernel 2 {(0 : Fin 4)} := by
  intro h
  obtain ⟨v, hv, hadj⟩ := (isKKernel_two_iff.mp h).isAbsorbent (u := 2) (by decide)
  rw [Set.mem_singleton_iff] at hv; subst hv; simp at hadj

/-- Concrete `Fin 4` witness for `Digraph.arcInduce` and `Digraph.IsPathKernel`: restricting
`Digraph.symCycleFinFour` to the directed path `F = {(0, 1), (1, 2)}` spans `{0, 1, 2}` and admits
`{⟨2, _⟩}` as a path-kernel with positive in-degree. -/
theorem exists_fin_four_arcInduce_isPathKernel :
    ∃ F : Set (Fin 4 × Fin 4),
      symCycleFinFour.arcSpanVerts F = {0, 1, 2} ∧
      ∃ K : Set (symCycleFinFour.arcSpanVerts F),
        (symCycleFinFour.arcInduce F).IsPathKernel K ∧
        ∀ x ∈ K, ∃ u : symCycleFinFour.arcSpanVerts F, (symCycleFinFour.arcInduce F).Adj u x := by
  let F : Set (Fin 4 × Fin 4) := {(0, 1), (1, 2)}
  have h01 : symCycleFinFour.Adj 0 1 ∧ ((0 : Fin 4), (1 : Fin 4)) ∈ F := ⟨by simp, by simp [F]⟩
  have h12 : symCycleFinFour.Adj 1 2 ∧ ((1 : Fin 4), (2 : Fin 4)) ∈ F := ⟨by simp, by simp [F]⟩
  have hspan : symCycleFinFour.arcSpanVerts F = {0, 1, 2} := by
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
    · obtain ⟨w, ⟨_, hF⟩ | ⟨_, hF⟩⟩ := mem_arcSpanVerts_iff.mp hv
      · rcases hF with h | h <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp
      · rcases hF with h | h <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h <;>
          rcases h with ⟨rfl, rfl⟩ <;> simp
    · rcases hv with rfl | rfl | rfl
      exacts [mem_arcSpanVerts_left h01.1 h01.2, mem_arcSpanVerts_right h01.1 h01.2,
        mem_arcSpanVerts_right h12.1 h12.2]
  have h0 : (0 : Fin 4) ∈ symCycleFinFour.arcSpanVerts F := mem_arcSpanVerts_left h01.1 h01.2
  have h1 : (1 : Fin 4) ∈ symCycleFinFour.arcSpanVerts F := mem_arcSpanVerts_right h01.1 h01.2
  have h2 : (2 : Fin 4) ∈ symCycleFinFour.arcSpanVerts F := mem_arcSpanVerts_right h12.1 h12.2
  have hadj01 : (symCycleFinFour.arcInduce F).Adj ⟨0, h0⟩ ⟨1, h1⟩ := h01
  have hadj12 : (symCycleFinFour.arcInduce F).Adj ⟨1, h1⟩ ⟨2, h2⟩ := h12
  have hK : (symCycleFinFour.arcInduce F).IsPathKernel {⟨2, h2⟩} := by
    refine ⟨isIndepByPaths_singleton _ _, ?_⟩
    rintro ⟨u, hu⟩ hnot
    have hu' : u = 0 ∨ u = 1 ∨ u = 2 := by
      simpa only [hspan, Set.mem_insert_iff, Set.mem_singleton_iff] using hu
    rcases hu' with rfl | rfl | rfl
    · exact ⟨⟨2, h2⟩, rfl, (ReflTransGen.single hadj01).tail hadj12⟩
    · exact ⟨⟨2, h2⟩, rfl, .single hadj12⟩
    · exact (hnot rfl).elim
  exact ⟨F, hspan, {⟨2, h2⟩}, hK, fun _ hx ↦
    hK.exists_adj_in_of_not_isIsolatedVertex not_isIsolatedVertex_arcInduce hx⟩

end Witnesses

end Digraph
