module

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic

/-!
# Vertex-Distinguishing and Sum-Distinguishing Edge Colorings

This module develops proper edge-$k$-colorings (`[1, k]`), vertex-distinguishing edge-$k$-colorings,
and sum-distinguishing edge-$k$-colorings of simple graphs (`SimpleGraph V`), together with the
`ℕ∞`-valued vertex-distinguishing chromatic index $\chi'_{\mathrm{vd}}(G)$ and sum-distinguishing
chromatic index $\chi'_{\mathrm{sd}}(G)$ and the characterization of distinguishing-admissible
graphs.

## Main declarations

- **Edge-$k$-colorings & incident sets**: `SimpleGraph.IsEdgeKColoring`,
  `SimpleGraph.exists_isEdgeKColoring_iff_colorable_lineGraph`,
  `SimpleGraph.IsProperEdgeColoring.injOn_incidenceSet`,
  `SimpleGraph.IsProperEdgeColoring.inducedWeight_eq_sum_incidentColorSet`,
  `SimpleGraph.IsProperEdgeColoring.inducedWeight_eq_of_incidentColorSet_eq`.
- **Distinguishing colorings & indices**: `SimpleGraph.IsVDEdgeKColoring`,
  `SimpleGraph.IsSDEdgeKColoring`, `SimpleGraph.IsSDEdgeKColoring.isVDEdgeKColoring`,
  `SimpleGraph.vdChromaticIndex`, `SimpleGraph.sdChromaticIndex`,
  `SimpleGraph.chromaticNumber_lineGraph_le_vdChromaticIndex`,
  `SimpleGraph.vdChromaticIndex_le_sdChromaticIndex`.
- **Admissibility characterization**: `SimpleGraph.IsDistinguishingAdmissible`,
  `SimpleGraph.isDistinguishingAdmissible_iff_degree`,
  `SimpleGraph.exists_isVDEdgeKColoring_iff_isDistinguishingAdmissible`,
  `SimpleGraph.exists_isSDEdgeKColoring_iff_isDistinguishingAdmissible`,
  `SimpleGraph.vdChromaticIndex_lt_top_iff_isDistinguishingAdmissible`,
  `SimpleGraph.sdChromaticIndex_lt_top_iff_isDistinguishingAdmissible`.

## References

* Yuping Gao Songling Shan Guanghui Wang, *Vertex‐Distinguishing and Sum‐Distinguishing Edge
  Coloring of Regular Graphs*, arXiv:2412.05352 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Proper Edge-`k`-Colorings (`[1, k]`) and Incident Color Sets -/

section EdgeKColoring

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A **proper edge-`k`-coloring** of a simple graph `G` is a proper edge coloring
`φ : G.EdgeLabeling ℕ` taking values in the integer interval `Set.Icc 1 k`. -/
def IsEdgeKColoring (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) : Prop :=
  G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∈ Set.Icc 1 k

lemma isEdgeKColoring_def (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) :
    G.IsEdgeKColoring k φ = (G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∈ Set.Icc 1 k) := (rfl)

@[simp, grind =]
theorem isEdgeKColoring_iff {k : ℕ} {φ : G.EdgeLabeling ℕ} :
    G.IsEdgeKColoring k φ ↔ G.IsProperEdgeColoring φ ∧ ∀ e : G.edgeSet, φ e ∈ Set.Icc 1 k :=
  Iff.rfl

/-- Underlying proper edge coloring of `SimpleGraph.IsEdgeKColoring`. -/
theorem IsEdgeKColoring.isProperEdgeColoring {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) : G.IsProperEdgeColoring φ := h.1

/-- Every edge label of an edge-`k`-coloring lies in `Set.Icc 1 k`. -/
theorem IsEdgeKColoring.mem_Icc {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) (e : G.edgeSet) : φ e ∈ Set.Icc 1 k := h.2 e

/-- Lower palette bound `1 ≤ φ e` for an edge-`k`-coloring. -/
theorem IsEdgeKColoring.one_le {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) (e : G.edgeSet) : 1 ≤ φ e := (h.mem_Icc e).1

/-- Upper palette bound `φ e ≤ k` for an edge-`k`-coloring. -/
theorem IsEdgeKColoring.le {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) (e : G.edgeSet) : φ e ≤ k := (h.mem_Icc e).2

/-- Monotonicity of `SimpleGraph.IsEdgeKColoring` in the palette bound `k`. -/
theorem IsEdgeKColoring.mono {k k' : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) (hkk' : k ≤ k') : G.IsEdgeKColoring k' φ :=
  ⟨h.1, fun e ↦ ⟨h.one_le e, (h.le e).trans hkk'⟩⟩

/-- Under a proper edge-`k`-coloring, every incident color set is contained in `Set.Icc 1 k`. -/
theorem IsEdgeKColoring.incidentColorSet_subset_Icc {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsEdgeKColoring k φ) (v : V) : φ.incidentColorSet v ⊆ Set.Icc 1 k := fun _ hc ↦
  let ⟨u, hadj, hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
  hget ▸ h.mem_Icc ⟨s(v, u), hadj⟩

/-- Pulling back a proper edge-`k`-coloring along an injective graph homomorphism yields a proper
edge-`k`-coloring. -/
theorem IsEdgeKColoring.pullback_of_injective {k : ℕ} {φ : H.EdgeLabeling ℕ}
    (h : H.IsEdgeKColoring k φ) (f : G →g H) (hf : Function.Injective f) :
    G.IsEdgeKColoring k (φ.pullback f) :=
  ⟨h.1.pullback_of_injective f hf, fun e ↦ h.mem_Icc (f.mapEdgeSet e)⟩

private lemma pullback_symm_pullback {K : Type*} (ψ : G ≃g H) (φ : H.EdgeLabeling K) :
    (φ.pullback ψ.toHom).pullback ψ.symm.toHom = φ := by
  ext x y hxy; simp only [EdgeLabeling.get_eq, EdgeLabeling.pullback_apply]
  exact congrArg φ (Subtype.ext (by simp))

/-- Graph isomorphisms preserve proper edge-`k`-colorings under pullback. -/
theorem Iso.isEdgeKColoring_pullback_iff (ψ : G ≃g H) (k : ℕ) (φ : H.EdgeLabeling ℕ) :
    G.IsEdgeKColoring k (φ.pullback ψ.toHom) ↔ H.IsEdgeKColoring k φ :=
  ⟨fun h ↦ pullback_symm_pullback ψ φ ▸ h.pullback_of_injective ψ.symm.toHom ψ.symm.injective,
    fun h ↦ h.pullback_of_injective ψ.toHom ψ.injective⟩

/-- A simple graph `G` admits a proper edge-`k`-coloring if and only if its line graph
`G.lineGraph` is `k`-colorable. -/
theorem exists_isEdgeKColoring_iff_colorable_lineGraph {k : ℕ} :
    (∃ φ : G.EdgeLabeling ℕ, G.IsEdgeKColoring k φ) ↔ G.lineGraph.Colorable k := by
  rw [colorable_lineGraph_iff_exists_isProperEdgeColoring]
  refine ⟨fun ⟨φ, hprop, hmem⟩ ↦
    ⟨fun e ↦ ⟨φ e - 1, by have := (hmem e).1; have := (hmem e).2; omega⟩, fun e₁ e₂ hadj heq ↦ by
      have hval : φ e₁ - 1 = φ e₂ - 1 := congrArg Fin.val heq
      have := (hmem e₁).1; have := (hmem e₂).1
      exact hprop hadj (by omega)⟩, fun ⟨c, hc⟩ ↦
    ⟨c.compRight fun i : Fin k ↦ i.val + 1,
      hc.compRight_of_injective fun i j hij ↦ Fin.ext (by omega), fun e ↦ by
        simp only [EdgeLabeling.compRight_apply, Set.mem_Icc]; have := (c e).isLt; omega⟩⟩

/-- Under a proper edge coloring, adjacent edges sharing an endpoint `v` with equal colors have
equal opposite endpoints. -/
theorem IsProperEdgeColoring.eq_of_get_eq {φ : G.EdgeLabeling α} (hφ : G.IsProperEdgeColoring φ)
    {v w₁ w₂ : V} (h₁ : G.Adj v w₁) (h₂ : G.Adj v w₂)
    (heq : φ.get v w₁ h₁ = φ.get v w₂ h₂) : w₁ = w₂ :=
  isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ h₁ h₂ heq

/-- Under a proper edge coloring, `φ` is injective on the edges incident to any vertex `v`. -/
theorem IsProperEdgeColoring.injOn_incidenceSet {φ : G.EdgeLabeling α}
    (hφ : G.IsProperEdgeColoring φ) (v : V) :
    Set.InjOn φ {e : G.edgeSet | e.val ∈ G.incidenceSet v} := by
  rintro ⟨e₁, he₁⟩ hv₁ ⟨e₂, he₂⟩ hv₂ hcol
  obtain ⟨w₁, rfl⟩ := Sym2.mem_iff_exists.mp hv₁.2; obtain ⟨w₂, rfl⟩ := Sym2.mem_iff_exists.mp hv₂.2
  obtain rfl := isProperEdgeColoring_iff_forall_adj.mp hφ v w₁ w₂ he₁ he₂ hcol; rfl

/-- On a finite-edge graph, every vertex has a finite incident color set under any labeling. -/
lemma EdgeLabeling.finite_incidentColorSet_of_finite_edgeSet [Finite G.edgeSet]
    (φ : G.EdgeLabeling α) (v : V) : (φ.incidentColorSet v).Finite :=
  (Set.finite_range φ).subset fun _ hc ↦
    let ⟨u, hadj, hget⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hc
    ⟨⟨s(v, u), hadj⟩, hget⟩

private lemma inducedWeight_eq_sum_toFinset_incidentColorSet {M : Type*} [AddCommMonoid M]
    [Finite G.edgeSet] {φ : G.EdgeLabeling M} (hφ : G.IsProperEdgeColoring φ) (v : V)
    (hfin : (φ.incidentColorSet v).Finite) :
    G.inducedWeight φ v = ∑ c ∈ hfin.toFinset, c := by
  rw [inducedWeight_def]
  refine Finset.sum_bij (fun e _ ↦ φ e) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro e he
    rw [Set.Finite.mem_toFinset] at he ⊢
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
    refine EdgeLabeling.mem_incidentColorSet_iff.mpr ⟨w, G.mem_edgeSet.mp (hw ▸ e.property), ?_⟩
    rw [EdgeLabeling.get_eq]
    exact congrArg φ (Subtype.ext hw.symm)
  · intro e₁ he₁ e₂ he₂ hcol
    exact hφ.injOn_incidenceSet v ((Set.Finite.mem_toFinset _).mp he₁)
      ((Set.Finite.mem_toFinset _).mp he₂) hcol
  · intro c hc
    obtain ⟨w, hadj, rfl⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp
      ((Set.Finite.mem_toFinset _).mp hc)
    exact ⟨⟨s(v, w), hadj⟩, (Set.Finite.mem_toFinset _).mpr ⟨hadj, Sym2.mem_mk_left v w⟩, rfl⟩

/-- On a locally finite graph with finitely many edges, the induced vertex weight under a proper
edge coloring equals the sum of the elements of its incident color set. -/
theorem IsProperEdgeColoring.inducedWeight_eq_sum_incidentColorSet {M : Type*} [AddCommMonoid M]
    [G.LocallyFinite] [Finite G.edgeSet] {φ : G.EdgeLabeling M} (hφ : G.IsProperEdgeColoring φ)
    (v : V) : G.inducedWeight φ v = ∑ c ∈ (φ.finite_incidentColorSet v).toFinset, c :=
  inducedWeight_eq_sum_toFinset_incidentColorSet hφ v (φ.finite_incidentColorSet v)

/-- Under a proper edge coloring of a finite-edge graph, vertices with equal incident color sets
have equal induced weights. -/
theorem IsProperEdgeColoring.inducedWeight_eq_of_incidentColorSet_eq {M : Type*} [AddCommMonoid M]
    [Finite G.edgeSet] {φ : G.EdgeLabeling M} (hφ : G.IsProperEdgeColoring φ) {u v : V}
    (huv : φ.incidentColorSet u = φ.incidentColorSet v) :
    G.inducedWeight φ u = G.inducedWeight φ v := by
  rw [inducedWeight_eq_sum_toFinset_incidentColorSet hφ u
      (φ.finite_incidentColorSet_of_finite_edgeSet u),
    inducedWeight_eq_sum_toFinset_incidentColorSet hφ v
      (φ.finite_incidentColorSet_of_finite_edgeSet v)]
  congr 1
  ext c
  simp [huv]

end EdgeKColoring

/-! ### 2. Vertex-Distinguishing and Sum-Distinguishing Edge-`k`-Colorings -/

section DistinguishingColorings

variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A **vertex-distinguishing edge-`k`-coloring** (`vd-edge-k-coloring`) of `G` is a proper
edge-`k`-coloring `φ` whose incident-color-set map `φ.incidentColorSet : V → Set ℕ` is
injective. -/
def IsVDEdgeKColoring (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) : Prop :=
  G.IsEdgeKColoring k φ ∧ Function.Injective φ.incidentColorSet

lemma isVDEdgeKColoring_def (G : SimpleGraph V) (k : ℕ) (φ : G.EdgeLabeling ℕ) :
    G.IsVDEdgeKColoring k φ = (G.IsEdgeKColoring k φ ∧ Function.Injective φ.incidentColorSet) :=
  (rfl)

@[simp, grind =]
theorem isVDEdgeKColoring_iff {k : ℕ} {φ : G.EdgeLabeling ℕ} :
    G.IsVDEdgeKColoring k φ ↔ G.IsEdgeKColoring k φ ∧ Function.Injective φ.incidentColorSet :=
  Iff.rfl

/-- Underlying proper edge-`k`-coloring of `SimpleGraph.IsVDEdgeKColoring`. -/
theorem IsVDEdgeKColoring.isEdgeKColoring {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) : G.IsEdgeKColoring k φ := h.1

/-- Underlying proper edge coloring of `SimpleGraph.IsVDEdgeKColoring`. -/
theorem IsVDEdgeKColoring.isProperEdgeColoring {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) : G.IsProperEdgeColoring φ := h.1.1

/-- Injectivity of `φ.incidentColorSet` for `SimpleGraph.IsVDEdgeKColoring`. -/
theorem IsVDEdgeKColoring.injective_incidentColorSet {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) : Function.Injective φ.incidentColorSet := h.2

/-- Monotonicity of `SimpleGraph.IsVDEdgeKColoring` in `k`. -/
theorem IsVDEdgeKColoring.mono {k k' : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) (hkk' : k ≤ k') : G.IsVDEdgeKColoring k' φ :=
  ⟨h.1.mono hkk', h.2⟩

/-- Graph isomorphisms preserve vertex-distinguishing edge-`k`-colorings under pullback. -/
theorem Iso.isVDEdgeKColoring_pullback_iff (ψ : G ≃g H) (k : ℕ) (φ : H.EdgeLabeling ℕ) :
    G.IsVDEdgeKColoring k (φ.pullback ψ.toHom) ↔ H.IsVDEdgeKColoring k φ := by
  rw [isVDEdgeKColoring_iff, isVDEdgeKColoring_iff, ψ.isEdgeKColoring_pullback_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinj w₁ w₂ hw ↦ ψ.symm.injective (hinj (by simp [hw])),
    fun hinj u₁ u₂ hu ↦ ψ.injective (hinj (by simpa using hu))⟩

/-- A **sum-distinguishing edge-`k`-coloring** (`sd-edge-k-coloring`) of a finite-edge graph `G` is
a proper edge-`k`-coloring `φ` whose induced vertex-weight map `G.inducedWeight φ : V → ℕ` is
injective. -/
def IsSDEdgeKColoring (G : SimpleGraph V) [Finite G.edgeSet] (k : ℕ)
    (φ : G.EdgeLabeling ℕ) : Prop :=
  G.IsEdgeKColoring k φ ∧ Function.Injective (G.inducedWeight φ)

lemma isSDEdgeKColoring_def (G : SimpleGraph V) [Finite G.edgeSet] (k : ℕ)
    (φ : G.EdgeLabeling ℕ) :
    G.IsSDEdgeKColoring k φ = (G.IsEdgeKColoring k φ ∧ Function.Injective (G.inducedWeight φ)) :=
  (rfl)

@[simp, grind =]
theorem isSDEdgeKColoring_iff [Finite G.edgeSet] {k : ℕ} {φ : G.EdgeLabeling ℕ} :
    G.IsSDEdgeKColoring k φ ↔ G.IsEdgeKColoring k φ ∧ Function.Injective (G.inducedWeight φ) :=
  Iff.rfl

/-- Underlying proper edge-`k`-coloring of `SimpleGraph.IsSDEdgeKColoring`. -/
theorem IsSDEdgeKColoring.isEdgeKColoring [Finite G.edgeSet] {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsSDEdgeKColoring k φ) : G.IsEdgeKColoring k φ := h.1

/-- Underlying proper edge coloring of `SimpleGraph.IsSDEdgeKColoring`. -/
theorem IsSDEdgeKColoring.isProperEdgeColoring [Finite G.edgeSet] {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsSDEdgeKColoring k φ) : G.IsProperEdgeColoring φ := h.1.1

/-- Injectivity of `G.inducedWeight φ` for `SimpleGraph.IsSDEdgeKColoring`. -/
theorem IsSDEdgeKColoring.injective_inducedWeight [Finite G.edgeSet] {k : ℕ}
    {φ : G.EdgeLabeling ℕ} (h : G.IsSDEdgeKColoring k φ) :
    Function.Injective (G.inducedWeight φ) := h.2

/-- Monotonicity of `SimpleGraph.IsSDEdgeKColoring` in `k`. -/
theorem IsSDEdgeKColoring.mono [Finite G.edgeSet] {k k' : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsSDEdgeKColoring k φ) (hkk' : k ≤ k') : G.IsSDEdgeKColoring k' φ :=
  ⟨h.1.mono hkk', h.2⟩

/-- Graph isomorphisms preserve sum-distinguishing edge-`k`-colorings under pullback. -/
theorem Iso.isSDEdgeKColoring_pullback_iff [Finite G.edgeSet] [Finite H.edgeSet]
    (ψ : G ≃g H) (k : ℕ) (φ : H.EdgeLabeling ℕ) :
    G.IsSDEdgeKColoring k (φ.pullback ψ.toHom) ↔ H.IsSDEdgeKColoring k φ := by
  rw [isSDEdgeKColoring_iff, isSDEdgeKColoring_iff, ψ.isEdgeKColoring_pullback_iff]
  refine and_congr_right fun _ ↦ ⟨fun hinj w₁ w₂ hw ↦ ?_, fun hinj u₁ u₂ hu ↦ ?_⟩
  · refine ψ.symm.injective (hinj ?_)
    rw [ψ.inducedWeight_pullback, ψ.inducedWeight_pullback, ψ.apply_symm_apply,
      ψ.apply_symm_apply, hw]
  · rw [ψ.inducedWeight_pullback, ψ.inducedWeight_pullback] at hu
    exact ψ.injective (hinj hu)

/-- Every sum-distinguishing edge-`k`-coloring of a finite-edge graph is vertex-distinguishing. -/
theorem IsSDEdgeKColoring.isVDEdgeKColoring [Finite G.edgeSet] {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsSDEdgeKColoring k φ) : G.IsVDEdgeKColoring k φ :=
  ⟨h.1, fun _ _ huv ↦ h.2 (h.1.1.inducedWeight_eq_of_incidentColorSet_eq huv)⟩

end DistinguishingColorings

/-! ### 3. Vertex-Distinguishing and Sum-Distinguishing Chromatic Indices (`ℕ∞`) -/

section ChromaticIndices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **vertex-distinguishing chromatic index**
$\chi'_{\mathrm{vd}}(G) \in \mathbb{N}\cup\{\infty\}$ of a simple graph `G`: the infimum of all
`k : ℕ` for which `G` admits a vertex-distinguishing edge-`k`-coloring (`⊤` if none exists). -/
noncomputable def vdChromaticIndex (G : SimpleGraph V) : ℕ∞ :=
  ⨅ k : ℕ, ⨅ (_ : ∃ φ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring k φ), (k : ℕ∞)

lemma vdChromaticIndex_def (G : SimpleGraph V) :
    G.vdChromaticIndex =
      ⨅ k : ℕ, ⨅ (_ : ∃ φ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring k φ), (k : ℕ∞) := (rfl)

/-- The **sum-distinguishing chromatic index**
$\chi'_{\mathrm{sd}}(G) \in \mathbb{N}\cup\{\infty\}$ of a finite-edge simple graph `G`: the
infimum of all `k : ℕ` for which `G` admits a sum-distinguishing edge-`k`-coloring. -/
noncomputable def sdChromaticIndex (G : SimpleGraph V) [Finite G.edgeSet] : ℕ∞ :=
  ⨅ k : ℕ, ⨅ (_ : ∃ φ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring k φ), (k : ℕ∞)

lemma sdChromaticIndex_def (G : SimpleGraph V) [Finite G.edgeSet] :
    G.sdChromaticIndex =
      ⨅ k : ℕ, ⨅ (_ : ∃ φ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring k φ), (k : ℕ∞) := (rfl)

/-- Any vertex-distinguishing edge-`k`-coloring witnesses `G.vdChromaticIndex ≤ k`. -/
theorem vdChromaticIndex_le_of_isVDEdgeKColoring {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) : G.vdChromaticIndex ≤ (k : ℕ∞) :=
  iInf₂_le k ⟨φ, h⟩

/-- Any sum-distinguishing edge-`k`-coloring witnesses `G.sdChromaticIndex ≤ k`. -/
theorem sdChromaticIndex_le_of_isSDEdgeKColoring [Finite G.edgeSet] {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsSDEdgeKColoring k φ) : G.sdChromaticIndex ≤ (k : ℕ∞) :=
  iInf₂_le k ⟨φ, h⟩

/-- Lower-bound characterization of `SimpleGraph.vdChromaticIndex`. -/
theorem le_vdChromaticIndex_iff {m : ℕ∞} :
    m ≤ G.vdChromaticIndex ↔
      ∀ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsVDEdgeKColoring k φ → m ≤ (k : ℕ∞) := by
  simp [vdChromaticIndex]

/-- Lower-bound characterization of `SimpleGraph.sdChromaticIndex`. -/
theorem le_sdChromaticIndex_iff [Finite G.edgeSet] {m : ℕ∞} :
    m ≤ G.sdChromaticIndex ↔
      ∀ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsSDEdgeKColoring k φ → m ≤ (k : ℕ∞) := by
  simp [sdChromaticIndex]

private lemma iInf_nat_le_iff {P : ℕ → Prop} (hmono : Monotone P) {k : ℕ} :
    (⨅ n : ℕ, ⨅ (_ : P n), (n : ℕ∞)) ≤ (k : ℕ∞) ↔ P k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ iInf₂_le k hk⟩
  have hlt : (⨅ n : ℕ, ⨅ (_ : P n), (n : ℕ∞)) ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ : ∃ m, P m := by simpa using hlt
  have hne : {n : ℕ | P n}.Nonempty := ⟨m, hm⟩
  have hle_inf : ((sInf {n : ℕ | P n} : ℕ) : ℕ∞) ≤ ⨅ n : ℕ, ⨅ (_ : P n), (n : ℕ∞) :=
    le_iInf₂ fun n hn ↦ Nat.cast_le.mpr (Nat.sInf_le hn)
  exact hmono (Nat.cast_le.mp (hle_inf.trans h)) (Nat.sInf_mem hne)

private lemma iInf_nat_eq_nat_iff {P : ℕ → Prop} (hmono : Monotone P) {k : ℕ} :
    (⨅ n : ℕ, ⨅ (_ : P n), (n : ℕ∞)) = (k : ℕ∞) ↔ P k ∧ ∀ m < k, ¬ P m := by
  rw [le_antisymm_iff, iInf_nat_le_iff hmono, le_iInf₂_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hmk hm ↦ not_le_of_gt hmk (Nat.cast_le.mp (h m hm)),
    fun h m hm ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ h m hlt hm)⟩

private lemma iInf_nat_lt_top_iff {P : ℕ → Prop} :
    (⨅ n : ℕ, ⨅ (_ : P n), (n : ℕ∞)) < ⊤ ↔ ∃ n : ℕ, P n := by
  simp [lt_top_iff_ne_top]

/-- `G.vdChromaticIndex < ⊤` iff `G` admits a vertex-distinguishing edge-`k`-coloring. -/
theorem vdChromaticIndex_lt_top_iff :
    G.vdChromaticIndex < ⊤ ↔ ∃ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsVDEdgeKColoring k φ :=
  iInf_nat_lt_top_iff

/-- `G.sdChromaticIndex < ⊤` iff `G` admits a sum-distinguishing edge-`k`-coloring. -/
theorem sdChromaticIndex_lt_top_iff [Finite G.edgeSet] :
    G.sdChromaticIndex < ⊤ ↔ ∃ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsSDEdgeKColoring k φ :=
  iInf_nat_lt_top_iff

/-- `G.vdChromaticIndex ≤ k` iff `G` admits a vertex-distinguishing edge-`k`-coloring. -/
theorem vdChromaticIndex_le_iff {k : ℕ} :
    G.vdChromaticIndex ≤ (k : ℕ∞) ↔ ∃ φ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring k φ :=
  iInf_nat_le_iff fun _ _ hle ⟨φ, hφ⟩ ↦ ⟨φ, hφ.mono hle⟩

/-- `G.sdChromaticIndex ≤ k` iff `G` admits a sum-distinguishing edge-`k`-coloring. -/
theorem sdChromaticIndex_le_iff [Finite G.edgeSet] {k : ℕ} :
    G.sdChromaticIndex ≤ (k : ℕ∞) ↔ ∃ φ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring k φ :=
  iInf_nat_le_iff fun _ _ hle ⟨φ, hφ⟩ ↦ ⟨φ, hφ.mono hle⟩

/-- Exact finite-value characterization of `SimpleGraph.vdChromaticIndex`. -/
theorem vdChromaticIndex_eq_nat_iff {k : ℕ} :
    G.vdChromaticIndex = (k : ℕ∞) ↔
      (∃ φ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring k φ) ∧
        ∀ m < k, ¬ ∃ φ : G.EdgeLabeling ℕ, G.IsVDEdgeKColoring m φ :=
  iInf_nat_eq_nat_iff fun _ _ hle ⟨φ, hφ⟩ ↦ ⟨φ, hφ.mono hle⟩

/-- Exact finite-value characterization of `SimpleGraph.sdChromaticIndex`. -/
theorem sdChromaticIndex_eq_nat_iff [Finite G.edgeSet] {k : ℕ} :
    G.sdChromaticIndex = (k : ℕ∞) ↔
      (∃ φ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring k φ) ∧
        ∀ m < k, ¬ ∃ φ : G.EdgeLabeling ℕ, G.IsSDEdgeKColoring m φ :=
  iInf_nat_eq_nat_iff fun _ _ hle ⟨φ, hφ⟩ ↦ ⟨φ, hφ.mono hle⟩

/-- Graph isomorphisms preserve the vertex-distinguishing chromatic index. -/
theorem Iso.vdChromaticIndex_eq (ψ : G ≃g H) : G.vdChromaticIndex = H.vdChromaticIndex :=
  le_antisymm
    (le_vdChromaticIndex_iff.mpr fun k φ hφ ↦
      vdChromaticIndex_le_of_isVDEdgeKColoring ((ψ.isVDEdgeKColoring_pullback_iff k φ).mpr hφ))
    (le_vdChromaticIndex_iff.mpr fun k φ hφ ↦
      vdChromaticIndex_le_of_isVDEdgeKColoring
        ((ψ.symm.isVDEdgeKColoring_pullback_iff k φ).mpr hφ))

/-- Graph isomorphisms preserve the sum-distinguishing chromatic index. -/
theorem Iso.sdChromaticIndex_eq [Finite G.edgeSet] [Finite H.edgeSet] (ψ : G ≃g H) :
    G.sdChromaticIndex = H.sdChromaticIndex :=
  le_antisymm
    (le_sdChromaticIndex_iff.mpr fun k φ hφ ↦
      sdChromaticIndex_le_of_isSDEdgeKColoring ((ψ.isSDEdgeKColoring_pullback_iff k φ).mpr hφ))
    (le_sdChromaticIndex_iff.mpr fun k φ hφ ↦
      sdChromaticIndex_le_of_isSDEdgeKColoring
        ((ψ.symm.isSDEdgeKColoring_pullback_iff k φ).mpr hφ))

/-- The ordinary chromatic index `G.lineGraph.chromaticNumber` never exceeds the
vertex-distinguishing chromatic index `G.vdChromaticIndex`. -/
theorem chromaticNumber_lineGraph_le_vdChromaticIndex (G : SimpleGraph V) :
    G.lineGraph.chromaticNumber ≤ G.vdChromaticIndex :=
  le_vdChromaticIndex_iff.mpr fun _ φ hφ ↦
    (exists_isEdgeKColoring_iff_colorable_lineGraph.mp ⟨φ, hφ.isEdgeKColoring⟩).chromaticNumber_le

/-- For any finite-edge simple graph `G`, the vertex-distinguishing chromatic index never exceeds
the sum-distinguishing chromatic index: `χ'_{vd}(G) ≤ χ'_{sd}(G)`. -/
theorem vdChromaticIndex_le_sdChromaticIndex (G : SimpleGraph V) [Finite G.edgeSet] :
    G.vdChromaticIndex ≤ G.sdChromaticIndex :=
  le_sdChromaticIndex_iff.mpr fun _ _ hφ ↦
    vdChromaticIndex_le_of_isVDEdgeKColoring hφ.isVDEdgeKColoring

end ChromaticIndices

/-! ### 4. Admissibility Characterization -/

section Admissibility

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is **distinguishing-admissible** if it contains at most one isolated vertex
and no isolated edge (every adjacent pair has at least one endpoint with another neighbor). -/
def IsDistinguishingAdmissible (G : SimpleGraph V) : Prop :=
  (∀ u v : V, (∀ w, ¬ G.Adj u w) → (∀ w, ¬ G.Adj v w) → u = v) ∧
    ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)

lemma isDistinguishingAdmissible_def (G : SimpleGraph V) :
    G.IsDistinguishingAdmissible =
      ((∀ u v : V, (∀ w, ¬ G.Adj u w) → (∀ w, ¬ G.Adj v w) → u = v) ∧
        ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) := (rfl)

@[grind =]
theorem isDistinguishingAdmissible_iff :
    G.IsDistinguishingAdmissible ↔
      (∀ u v : V, (∀ w, ¬ G.Adj u w) → (∀ w, ¬ G.Adj v w) → u = v) ∧
        ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u) := Iff.rfl

private lemma Iso.isDistinguishingAdmissible_imp (ψ : G ≃g H)
    (h : G.IsDistinguishingAdmissible) : H.IsDistinguishingAdmissible := by
  rw [isDistinguishingAdmissible_iff] at h ⊢
  have hadj_symm : ∀ x : W, ∀ y : V, G.Adj (ψ.symm x) y → H.Adj x (ψ y) := fun x y hxy ↦ by
    have h' := ψ.map_adj_iff.mpr hxy; rwa [ψ.apply_symm_apply] at h'
  refine ⟨fun u v hu hv ↦ ψ.symm.injective (h.1 (ψ.symm u) (ψ.symm v)
    (fun w hw ↦ hu (ψ w) (hadj_symm u w hw)) (fun w hw ↦ hv (ψ w) (hadj_symm v w hw))),
    fun u v huv ↦ ?_⟩
  have huv' : G.Adj (ψ.symm u) (ψ.symm v) := by
    rwa [← ψ.map_adj_iff, ψ.apply_symm_apply, ψ.apply_symm_apply]
  rcases h.2 (ψ.symm u) (ψ.symm v) huv' with ⟨w, hw, hne⟩ | ⟨w, hw, hne⟩
  · exact Or.inl ⟨ψ w, hadj_symm u w hw, fun heq ↦ hne (by simpa using congrArg ψ.symm heq)⟩
  · exact Or.inr ⟨ψ w, hadj_symm v w hw, fun heq ↦ hne (by simpa using congrArg ψ.symm heq)⟩

/-- Graph isomorphisms preserve `SimpleGraph.IsDistinguishingAdmissible`. -/
theorem Iso.isDistinguishingAdmissible_iff (ψ : G ≃g H) :
    G.IsDistinguishingAdmissible ↔ H.IsDistinguishingAdmissible :=
  ⟨ψ.isDistinguishingAdmissible_imp, ψ.symm.isDistinguishingAdmissible_imp⟩

/-- Degree characterization of `SimpleGraph.IsDistinguishingAdmissible` on finite simple graphs:
at most one vertex of degree `0`, and no adjacent pair of vertices both of degree at most `1`. -/
@[simp]
theorem isDistinguishingAdmissible_iff_degree [Fintype V] [DecidableRel G.Adj] :
    G.IsDistinguishingAdmissible ↔
      (∀ u v : V, G.degree u = 0 → G.degree v = 0 → u = v) ∧
        ∀ u v : V, G.Adj u v → 1 < G.degree u ∨ 1 < G.degree v := by
  have hdeg0 : ∀ x : V, (∀ w, ¬ G.Adj x w) ↔ G.degree x = 0 := fun x ↦ by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp [G.mem_neighborFinset]
  have hdeg1 : ∀ x y : V, G.Adj x y → ((∃ w, G.Adj x w ∧ w ≠ y) ↔ 1 < G.degree x) := by
    intro x y hxy
    rw [← G.card_neighborFinset_eq_degree, Finset.one_lt_card_iff]
    refine ⟨fun ⟨w, hxw, hwy⟩ ↦
      ⟨w, y, (G.mem_neighborFinset x w).mpr hxw, (G.mem_neighborFinset x y).mpr hxy, hwy⟩, ?_⟩
    rintro ⟨a, b, ha, hb, hab⟩
    by_cases hay : a = y
    · exact ⟨b, (G.mem_neighborFinset x b).mp hb, hay ▸ hab.symm⟩
    · exact ⟨a, (G.mem_neighborFinset x a).mp ha, hay⟩
  rw [isDistinguishingAdmissible_iff]
  refine and_congr (forall₂_congr fun u v ↦ by rw [hdeg0 u, hdeg0 v])
    (forall₂_congr fun u v ↦ imp_congr_right fun huv ↦ by rw [hdeg1 u v huv, hdeg1 v u huv.symm])

/-- Every graph admitting a vertex-distinguishing edge-`k`-coloring is distinguishing-admissible. -/
theorem IsVDEdgeKColoring.isDistinguishingAdmissible {k : ℕ} {φ : G.EdgeLabeling ℕ}
    (h : G.IsVDEdgeKColoring k φ) : G.IsDistinguishingAdmissible := by
  rw [isDistinguishingAdmissible_iff]
  refine ⟨fun u v hu hv ↦ h.2 (Set.ext fun c ↦ by
    simp only [EdgeLabeling.mem_incidentColorSet_iff]
    exact ⟨fun ⟨w, hadj, _⟩ ↦ (hu w hadj).elim, fun ⟨w, hadj, _⟩ ↦ (hv w hadj).elim⟩),
    fun u v huv ↦ ?_⟩
  by_contra hno; push Not at hno; rcases hno with ⟨hu, hv⟩
  refine G.ne_of_adj huv (h.2 (Set.ext fun c ↦ ?_))
  simp only [EdgeLabeling.mem_incidentColorSet_iff, EdgeLabeling.get_eq]
  exact ⟨fun ⟨w, hadj, hc⟩ ↦ by
      obtain rfl := hu w hadj
      exact ⟨u, huv.symm, (congrArg φ (Subtype.ext Sym2.eq_swap)).trans hc⟩,
    fun ⟨w, hadj, hc⟩ ↦ by
      obtain rfl := hv w hadj
      exact ⟨v, huv, (congrArg φ (Subtype.ext Sym2.eq_swap)).trans hc⟩⟩

private lemma sum_two_pow_lt :
    ∀ (n : ℕ) (S : Finset ℕ), (∀ i ∈ S, i < n) → ∑ i ∈ S, 2 ^ i < 2 ^ n
  | 0, S, hS => by
    have hemp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hS i hi; omega
    simp [hemp]
  | n + 1, S, hS => by
    have hlt := sum_two_pow_lt n (S.erase n) fun i hi ↦ by
      have := (Finset.mem_erase.mp hi).1; have := hS i (Finset.mem_erase.mp hi).2; omega
    by_cases hn : n ∈ S
    · rw [(Finset.sum_erase_add S (fun i ↦ 2 ^ i) hn).symm, Nat.pow_succ]; omega
    · rw [← Finset.erase_eq_of_notMem hn, Nat.pow_succ]; omega

private lemma mem_iff_of_sum_two_pow_eq {n : ℕ} {A B : Finset ℕ}
    (hA : ∀ i ∈ A, i < n + 1) (hB : ∀ i ∈ B, i < n + 1)
    (hsum : ∑ i ∈ A, 2 ^ i = ∑ i ∈ B, 2 ^ i) : n ∈ A ↔ n ∈ B := by
  have haux : ∀ {X Y : Finset ℕ}, (∀ i ∈ Y, i < n + 1) →
      ∑ i ∈ X, 2 ^ i = ∑ i ∈ Y, 2 ^ i → n ∈ X → n ∈ Y := fun {X Y} hY hs hnX ↦ by
    by_contra hnY
    have hlt := sum_two_pow_lt n Y fun i hi ↦ by
      have : i ≠ n := fun h ↦ hnY (h ▸ hi); have := hY i hi; omega
    have hge : 2 ^ n ≤ ∑ i ∈ X, 2 ^ i := by
      rw [← Finset.sum_erase_add X (fun i ↦ 2 ^ i) hnX]; omega
    omega
  exact ⟨haux hB hsum, haux hA hsum.symm⟩

private lemma finset_eq_of_sum_two_pow_eq :
    ∀ (n : ℕ) (A B : Finset ℕ), (∀ i ∈ A, i < n) → (∀ i ∈ B, i < n) →
      ∑ i ∈ A, 2 ^ i = ∑ i ∈ B, 2 ^ i → A = B
  | 0, A, B, hA, hB, _ => by
    have hA₀ : A = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hA i hi; omega
    have hB₀ : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by have := hB i hi; omega
    rw [hA₀, hB₀]
  | n + 1, A, B, hA, hB, hsum => by
    have hAe : ∀ i ∈ A.erase n, i < n := fun i hi ↦ by
      have := (Finset.mem_erase.mp hi).1; have := hA i (Finset.mem_erase.mp hi).2; omega
    have hBe : ∀ i ∈ B.erase n, i < n := fun i hi ↦ by
      have := (Finset.mem_erase.mp hi).1; have := hB i (Finset.mem_erase.mp hi).2; omega
    have hiff := mem_iff_of_sum_two_pow_eq hA hB hsum
    by_cases hnA : n ∈ A
    · have hnB : n ∈ B := hiff.mp hnA
      have h1 := (Finset.sum_erase_add A (fun i ↦ 2 ^ i) hnA).symm
      have h2 := (Finset.sum_erase_add B (fun i ↦ 2 ^ i) hnB).symm
      rw [← Finset.insert_erase hnA, ← Finset.insert_erase hnB,
        finset_eq_of_sum_two_pow_eq n (A.erase n) (B.erase n) hAe hBe (by omega)]
    · have hnB : n ∉ B := fun h ↦ hnA (hiff.mpr h)
      rw [← Finset.erase_eq_of_notMem hnA, ← Finset.erase_eq_of_notMem hnB]
      refine finset_eq_of_sum_two_pow_eq n (A.erase n) (B.erase n) hAe hBe ?_
      rwa [Finset.erase_eq_of_notMem hnA, Finset.erase_eq_of_notMem hnB]

/-- A finite-edge graph `G` admits a sum-distinguishing edge-`k`-coloring for some `k` if and only
if `G` is distinguishing-admissible. -/
theorem exists_isSDEdgeKColoring_iff_isDistinguishingAdmissible [Finite G.edgeSet] :
    (∃ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsSDEdgeKColoring k φ) ↔
      G.IsDistinguishingAdmissible := by
  refine ⟨fun ⟨_, _, hφ⟩ ↦ hφ.isVDEdgeKColoring.isDistinguishingAdmissible, fun hadm ↦ ?_⟩
  classical
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let m : ℕ := Fintype.card G.edgeSet
  let eqv : G.edgeSet ≃ Fin m := Fintype.equivFin G.edgeSet
  let φ : G.EdgeLabeling ℕ := fun e ↦ 2 ^ ((eqv e).val + 1)
  have hφ_inj : Function.Injective φ := fun e₁ e₂ heq ↦
    eqv.injective (Fin.ext (by have := Nat.pow_right_injective (by decide : 2 ≤ 2) heq; omega))
  have hk : G.IsEdgeKColoring (2 ^ m) φ :=
    ⟨fun _ _ hadj hcol ↦ hadj.ne (hφ_inj hcol), fun e ↦
      ⟨Nat.one_le_pow _ 2 (by decide),
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by have := (eqv e).isLt; omega)⟩⟩
  refine ⟨2 ^ m, φ, hk, fun u v hw ↦ ?_⟩
  let inc : V → Finset G.edgeSet :=
    fun x ↦ (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet x}).toFinset
  let idx : V → Finset ℕ := fun x ↦ (inc x).image fun e ↦ (eqv e).val + 1
  have hidx_sum : ∀ x : V, G.inducedWeight φ x = ∑ i ∈ idx x, 2 ^ i := fun x ↦ by
    rw [inducedWeight_def]
    exact (Finset.sum_image (f := fun i : ℕ ↦ 2 ^ i) fun e₁ _ e₂ _ heq ↦
      eqv.injective (Fin.ext (by omega))).symm
  have hidx_lt : ∀ x : V, ∀ i ∈ idx x, i < m + 1 := fun x i hi ↦ by
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hi; have := (eqv e).isLt; omega
  rw [hidx_sum u, hidx_sum v] at hw
  have hidx_eq : idx u = idx v :=
    finset_eq_of_sum_two_pow_eq (m + 1) (idx u) (idx v) (hidx_lt u) (hidx_lt v) hw
  have hinc_iff : ∀ e : G.edgeSet, e.val ∈ G.incidenceSet u ↔ e.val ∈ G.incidenceSet v := fun e ↦ by
    have hmem : ∀ x : V, (eqv e).val + 1 ∈ idx x ↔ e.val ∈ G.incidenceSet x := fun x ↦ by
      simp only [idx, inc, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun ⟨e', he', heq⟩ ↦ ?_, fun he ↦ ⟨e, he, rfl⟩⟩
      have he'e : e' = e := eqv.injective (Fin.ext (by omega))
      exact he'e ▸ he'
    rw [← hmem u, ← hmem v, hidx_eq]
  rw [isDistinguishingAdmissible_iff] at hadm
  by_cases hu_iso : ∀ w, ¬ G.Adj u w
  · refine hadm.1 u v hu_iso fun w hvw ↦ ?_
    obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.mp
      ((hinc_iff ⟨s(v, w), hvw⟩).mpr ⟨hvw, Sym2.mem_mk_left v w⟩).2
    exact hu_iso z (G.mem_edgeSet.mp (hz ▸ (hinc_iff ⟨s(v, w), hvw⟩).mpr
      ⟨hvw, Sym2.mem_mk_left v w⟩ |>.1))
  · push Not at hu_iso
    obtain ⟨w₀, huw₀⟩ := hu_iso
    rcases Sym2.mem_iff.mp
        (((hinc_iff ⟨s(u, w₀), huw₀⟩).mp ⟨huw₀, Sym2.mem_mk_left u w₀⟩).2) with rfl | rfl
    · rfl
    · rcases hadm.2 u v huw₀ with ⟨w, huw, hwv⟩ | ⟨w, hvw, hwu⟩
      · rcases Sym2.mem_iff.mp
            (((hinc_iff ⟨s(u, w), huw⟩).mp ⟨huw, Sym2.mem_mk_left u w⟩).2) with rfl | rfl
        · rfl
        · exact (hwv rfl).elim
      · rcases Sym2.mem_iff.mp
            (((hinc_iff ⟨s(v, w), hvw⟩).mpr ⟨hvw, Sym2.mem_mk_left v w⟩).2) with rfl | rfl
        · rfl
        · exact (hwu rfl).elim

/-- A finite-edge graph `G` admits a vertex-distinguishing edge-`k`-coloring for some `k` if and
only if `G` is distinguishing-admissible. -/
theorem exists_isVDEdgeKColoring_iff_isDistinguishingAdmissible [Finite G.edgeSet] :
    (∃ (k : ℕ) (φ : G.EdgeLabeling ℕ), G.IsVDEdgeKColoring k φ) ↔
      G.IsDistinguishingAdmissible :=
  ⟨fun ⟨_, _, hφ⟩ ↦ hφ.isDistinguishingAdmissible, fun hadm ↦
    let ⟨k, φ, hφ⟩ := exists_isSDEdgeKColoring_iff_isDistinguishingAdmissible.mpr hadm
    ⟨k, φ, hφ.isVDEdgeKColoring⟩⟩

/-- For a finite-edge simple graph `G`, `G.vdChromaticIndex < ⊤` if and only if `G` is
distinguishing-admissible. -/
theorem vdChromaticIndex_lt_top_iff_isDistinguishingAdmissible [Finite G.edgeSet] :
    G.vdChromaticIndex < ⊤ ↔ G.IsDistinguishingAdmissible :=
  vdChromaticIndex_lt_top_iff.trans exists_isVDEdgeKColoring_iff_isDistinguishingAdmissible

/-- For a finite-edge simple graph `G`, `G.sdChromaticIndex < ⊤` if and only if `G` is
distinguishing-admissible. -/
theorem sdChromaticIndex_lt_top_iff_isDistinguishingAdmissible [Finite G.edgeSet] :
    G.sdChromaticIndex < ⊤ ↔ G.IsDistinguishingAdmissible :=
  sdChromaticIndex_lt_top_iff.trans exists_isSDEdgeKColoring_iff_isDistinguishingAdmissible

/-- For a finite-edge simple graph `G`, `G.vdChromaticIndex = ⊤` if and only if `G` is not
distinguishing-admissible. -/
theorem vdChromaticIndex_eq_top_iff_not_isDistinguishingAdmissible [Finite G.edgeSet] :
    G.vdChromaticIndex = ⊤ ↔ ¬ G.IsDistinguishingAdmissible := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top]
  exact vdChromaticIndex_lt_top_iff_isDistinguishingAdmissible

/-- For a finite-edge simple graph `G`, `G.sdChromaticIndex = ⊤` if and only if `G` is not
distinguishing-admissible. -/
theorem sdChromaticIndex_eq_top_iff_not_isDistinguishingAdmissible [Finite G.edgeSet] :
    G.sdChromaticIndex = ⊤ ↔ ¬ G.IsDistinguishingAdmissible := by
  rw [← not_iff_not, not_not, ← ne_eq, ← lt_top_iff_ne_top]
  exact sdChromaticIndex_lt_top_iff_isDistinguishingAdmissible

/-- Concrete admissibility witness: `⊤ : SimpleGraph (Fin 2)` (`K_2`, an isolated edge) is not
distinguishing-admissible, whereas `⊤ : SimpleGraph (Fin 3)` (`K_3`) is distinguishing-admissible.
-/
theorem not_isDistinguishingAdmissible_top_fin_two_and_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsDistinguishingAdmissible ∧
      (⊤ : SimpleGraph (Fin 3)).IsDistinguishingAdmissible := by
  refine ⟨?_, ?_⟩
  · rw [isDistinguishingAdmissible_iff_degree, not_and_or]
    refine Or.inr ?_; push Not; refine ⟨0, 1, by decide, ?_, ?_⟩ <;> decide
  · rw [isDistinguishingAdmissible_iff_degree]
    refine ⟨fun u v hu _ ↦ ?_, fun u _ _ ↦ Or.inl ?_⟩
    · fin_cases u <;> simp at hu
    · fin_cases u <;> decide

end Admissibility

end SimpleGraph
