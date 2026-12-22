module

public import PaperLib.Combinatorics.EdgeColoring.GallaiColoring
public import PaperLib.Combinatorics.Ramsey.GallaiRamsey
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Weakened Gallai–Ramsey Numbers and Indexed Gallai Partitions

This module builds on `SimpleGraph.TopEdgeLabeling.IsGallaiColoring` (from
`PaperLib.Combinatorics.EdgeColoring.GallaiColoring`) and `SimpleGraph.gallaiRamseyNumber` (from
`PaperLib.Combinatorics.Ramsey.GallaiRamsey`), bridging between complete-graph Gallai
colorings and rainbow-triangle-free Ramsey thresholds and developing weakened Gallai–Ramsey numbers
together with indexed-block minimal Gallai partitions.

## Main declarations

- **Bridges between Gallai colorings and `K₃`-Gallai–Ramsey**:
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three`,
  `SimpleGraph.EdgeLabeling.not_hasRainbowCopy_top_fin_three_of_card_le_two`,
  `SimpleGraph.TopEdgeLabeling.isGallaiColoring_of_card_le_two`,
  `SimpleGraph.isGallaiRamsey_top_fin_three_iff`,
  `SimpleGraph.gallaiRamseyNumber_one_top_fin_three`,
  `SimpleGraph.gallaiRamseyNumber_two_top_fin_three`.
- **Color budgets and weakened Gallai–Ramsey numbers**:
  `SimpleGraph.EdgeLabeling.UsesAtMostColors`,
  `SimpleGraph.IsWeakenedGallaiRamsey`, `SimpleGraph.isWeakenedGallaiRamsey_top_iff`,
  `SimpleGraph.weakenedGallaiRamseyNumber`, together with finiteness, threshold characterizations,
  monotonicity, palette invariance, and `weakenedGallaiRamseyNumber_one_eq_gallaiRamseyNumber`.
- **Indexed Gallai partitions and minimal-base structure**:
  `SimpleGraph.TopEdgeLabeling.IsIndexedGallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition`, `SimpleGraph.blockFiber`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiColoring.exists_isIndexedGallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition`,
  `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition.card_ne_three`,
  `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition.exists_adj_both_colors`,
  `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition.isPrimeGraph_base`,
  `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition.base_iso_pathGraph_four`.
- **Concrete separation witnesses**:
  `SimpleGraph.exists_isMinimalIndexedGallaiPartition_four_pathGraph`,
  `SimpleGraph.weakenedGallaiRamseyNumber_three_two_top_fin_three`, and
  `SimpleGraph.weakenedGallaiRamseyNumber_lt_gallaiRamseyNumber_top_fin_three`.

## References

* Mark Budden, Adam Gregory, *Weakened Gallai-Ramsey Numbers for Books*, arXiv:2608.12673 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Bridges Between Gallai Colorings and `K₃`-Gallai–Ramsey -/

section Bridges

variable {V W κ K : Type*} {G : SimpleGraph V}

private lemma top_get_congr {U α : Type*} (C : TopEdgeLabeling U α) {a₁ a₂ b₁ b₂ : U}
    (h₁ : a₁ ≠ b₁) (h₂ : a₂ ≠ b₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    C.get a₁ b₁ h₁ = C.get a₂ b₂ h₂ := by subst ha hb; rfl

/-- A complete-graph edge labeling `C` is a Gallai coloring if and only if it contains no rainbow
copy of `K₃ = ⊤ : SimpleGraph (Fin 3)`. -/
theorem TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three
    {C : TopEdgeLabeling V κ} :
    C.IsGallaiColoring ↔ ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) := by
  rw [TopEdgeLabeling.isGallaiColoring_iff_not_rainbow]
  constructor
  · rintro h ⟨f, hrain⟩
    have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
    have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
    have h20 : f 2 ≠ f 0 := f.injective.ne (by decide)
    have hr := Copy.isRainbow_iff_forall_ne.mp hrain
    exact h h01 h12 h20
      ⟨by simpa [EdgeLabeling.get] using @hr s(0, 1) s(1, 2) (by decide) (by decide) (by decide),
       by simpa [EdgeLabeling.get] using @hr s(1, 2) s(2, 0) (by decide) (by decide) (by decide),
       by simpa [EdgeLabeling.get] using @hr s(2, 0) s(0, 1) (by decide) (by decide) (by decide)⟩
  · intro hnot u v w huv hvw hwu ⟨h1, h2, h3⟩
    apply hnot
    let g : Fin 3 → V := ![u, v, w]
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> first
        | rfl | exact absurd hab huv | exact absurd hab.symm huv | exact absurd hab hvw
        | exact absurd hab.symm hvw | exact absurd hab hwu | exact absurd hab.symm hwu
    refine ⟨⟨⟨g, fun {a b} hab ↦ hg_inj.ne hab⟩, hg_inj⟩,
      Copy.isRainbow_iff_forall_ne.mpr fun e₁ e₂ he₁ he₂ hne hc ↦ ?_⟩
    have hedge : ∀ {e : Sym2 (Fin 3)}, e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet →
        e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 0) := by
      intro e he; induction e using Sym2.inductionOn with | mk a b =>
      fin_cases a <;> fin_cases b <;> simp_all [Sym2.eq_swap]
    rcases hedge he₁ with rfl | rfl | rfl <;> rcases hedge he₂ with rfl | rfl | rfl <;> first
      | exact absurd rfl hne | exact h1 hc | exact h1 hc.symm
      | exact h2 hc | exact h2 hc.symm | exact h3 hc | exact h3 hc.symm

/-- Any edge labeling into a finite palette of cardinality at most `2` contains no rainbow copy of
`K₃ = ⊤ : SimpleGraph (Fin 3)`. -/
theorem EdgeLabeling.not_hasRainbowCopy_top_fin_three_of_card_le_two [Fintype κ]
    (hκ : Fintype.card κ ≤ 2) (C : G.EdgeLabeling κ) :
    ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) := by
  classical
  refine EdgeLabeling.not_hasRainbowCopy_of_card_lt_edgeFinset C ?_
  have h3 : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  omega

/-- Every complete-graph edge labeling into a finite palette of cardinality at most `2` is a Gallai
coloring. -/
theorem TopEdgeLabeling.isGallaiColoring_of_card_le_two [Fintype K] (hK : Fintype.card K ≤ 2)
    (C : TopEdgeLabeling V K) : C.IsGallaiColoring :=
  TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three.mpr
    (EdgeLabeling.not_hasRainbowCopy_top_fin_three_of_card_le_two hK C)

/-- Complete-graph `K₃`-Gallai–Ramsey equivalence in terms of `TopEdgeLabeling.IsGallaiColoring`. -/
theorem isGallaiRamsey_top_fin_three_iff {H : SimpleGraph W} :
    (⊤ : SimpleGraph V).IsGallaiRamsey κ (⊤ : SimpleGraph (Fin 3)) H ↔
      ∀ C : TopEdgeLabeling V κ, C.IsGallaiColoring → ∃ c : κ, H ⊑ C.labelGraph c := by
  rw [isGallaiRamsey_iff]
  refine forall_congr' fun C ↦ ?_
  rw [TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three,
    EdgeLabeling.hasMonoCopy_iff, or_iff_not_imp_left]

/-- Exact `1`-color triangle Gallai–Ramsey number for nonempty finite target graphs:
`gallaiRamseyNumber 1 (⊤ : SimpleGraph (Fin 3)) H = Fintype.card W`. -/
theorem gallaiRamseyNumber_one_top_fin_three [Fintype W] [Nonempty W] (H : SimpleGraph W) :
    gallaiRamseyNumber 1 (⊤ : SimpleGraph (Fin 3)) H = Fintype.card W := by
  apply le_antisymm
  · rw [gallaiRamseyNumber_le_iff Fintype.card_pos, isGallaiRamsey_top_fin_three_iff]
    intro C _
    have hlg : C.labelGraph 0 = ⊤ := by
      ext x y
      simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, Subsingleton.elim _ _⟩⟩
    refine ⟨0, ?_⟩
    rw [hlg, isContained_top_iff]
    exact ⟨(Fintype.equivFin W).toEmbedding⟩
  · have hR := isGallaiRamsey_top_fin_three_iff.mp
      (isGallaiRamsey_gallaiRamseyNumber 1 (⊤ : SimpleGraph (Fin 3)) H)
    let C : TopEdgeLabeling (Fin (gallaiRamseyNumber 1 (⊤ : SimpleGraph (Fin 3)) H)) (Fin 1) :=
      fun _ ↦ 0
    have hC : C.IsGallaiColoring := TopEdgeLabeling.isGallaiColoring_const (fun _ _ _ ↦ rfl)
    obtain ⟨_, hi⟩ := hR C hC
    obtain ⟨f⟩ := isContained_top_iff.mp (hi.mono_right (EdgeLabeling.labelGraph_le _))
    simpa using Fintype.card_le_of_embedding f

/-- Exact `2`-color triangle Gallai–Ramsey number for nonempty finite target graphs:
`gallaiRamseyNumber 2 (⊤ : SimpleGraph (Fin 3)) H = edgeRamseyNumber₂ H H`. -/
theorem gallaiRamseyNumber_two_top_fin_three [Finite W] [Nonempty W] (H : SimpleGraph W) :
    gallaiRamseyNumber 2 (⊤ : SimpleGraph (Fin 3)) H = edgeRamseyNumber₂ H H := by
  have hiff : ∀ N : ℕ,
      (⊤ : SimpleGraph (Fin N)).IsGallaiRamsey (Fin 2) (⊤ : SimpleGraph (Fin 3)) H ↔
        (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H H := fun N ↦ by
    rw [isGallaiRamsey_iff, isEdgeRamsey₂_iff]
    refine forall_congr' fun C ↦ ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h₀ ↦ Or.inr ⟨0, h₀⟩)
        (fun h₁ ↦ Or.inr ⟨1, h₁⟩)⟩
    have hnot : ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) :=
      EdgeLabeling.not_hasRainbowCopy_top_fin_three_of_card_le_two (by simp) C
    obtain ⟨i, hi⟩ := h.resolve_left hnot; fin_cases i; exacts [Or.inl hi, Or.inr hi]
  have hpos : 1 ≤ edgeRamseyNumber₂ H H := by
    by_contra! h0
    have hER : (⊤ : SimpleGraph (Fin 0)).IsEdgeRamsey₂ H H :=
      edgeRamseyNumber₂_le_iff.mp (Nat.lt_one_iff.mp h0).le
    rcases isEdgeRamsey₂_iff.mp hER (fun e ↦ False.elim (Fin.elim0 e.val.out.1)) with
        ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> exact Fin.elim0 (f (Classical.arbitrary W))
  exact le_antisymm
    ((gallaiRamseyNumber_le_iff hpos).mpr ((hiff _).mpr (isEdgeRamsey₂_top_edgeRamseyNumber₂ H H)))
    (edgeRamseyNumber₂_le_iff.mpr ((hiff _).mp
      (isGallaiRamsey_gallaiRamseyNumber 2 (⊤ : SimpleGraph (Fin 3)) H)))

end Bridges

/-! ### 2. Color Budgets and Weakened Gallai–Ramsey Numbers -/

section ColorBudgetsAndWeakened

variable {V V' W W' κ : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {H : SimpleGraph W}
  {H' : SimpleGraph W'}

/-- A copy `f : Copy H G` uses at most `s` colors under `C : G.EdgeLabeling κ` if there exists a
`Finset κ` of cardinality at most `s` containing the color of every edge of `H` along `f`. -/
def EdgeLabeling.UsesAtMostColors (C : G.EdgeLabeling κ) (f : Copy H G) (s : ℕ) : Prop :=
  ∃ S : Finset κ, S.card ≤ s ∧ ∀ e : H.edgeSet, (C.pullback f.toHom) e ∈ S

/-- Definitional unfolding of `SimpleGraph.EdgeLabeling.UsesAtMostColors`. -/
lemma EdgeLabeling.usesAtMostColors_def (C : G.EdgeLabeling κ) (f : Copy H G) (s : ℕ) :
    C.UsesAtMostColors f s =
      (∃ S : Finset κ, S.card ≤ s ∧ ∀ e : H.edgeSet, (C.pullback f.toHom) e ∈ S) := by rfl

/-- Characterization of `SimpleGraph.EdgeLabeling.UsesAtMostColors`. -/
@[simp, grind =] lemma EdgeLabeling.usesAtMostColors_iff {C : G.EdgeLabeling κ} {f : Copy H G}
    {s : ℕ} : C.UsesAtMostColors f s ↔
      ∃ S : Finset κ, S.card ≤ s ∧ ∀ e : H.edgeSet, (C.pullback f.toHom) e ∈ S := by rfl

/-- Characterization of `UsesAtMostColors` on a complete host graph in terms of adjacent vertices
of `H`. -/
theorem TopEdgeLabeling.usesAtMostColors_iff {C : TopEdgeLabeling V κ}
    {f : Copy H (⊤ : SimpleGraph V)} {s : ℕ} :
    C.UsesAtMostColors f s ↔ ∃ S : Finset κ, S.card ≤ s ∧
      ∀ u v : W, ∀ h : H.Adj u v, C.get (f u) (f v) (f.toHom.map_adj h) ∈ S := by
  rw [EdgeLabeling.usesAtMostColors_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ⟨fun hS u v huv ↦ hS ⟨s(u, v), huv⟩,
    fun hS ⟨e, he⟩ ↦ Sym2.inductionOn e (fun u v he ↦ hS u v he) he⟩

/-- Upward monotonicity of `UsesAtMostColors` in the color budget `s`. -/
theorem EdgeLabeling.UsesAtMostColors.mono {C : G.EdgeLabeling κ} {f : Copy H G} {s₁ s₂ : ℕ}
    (h : C.UsesAtMostColors f s₁) (hs : s₁ ≤ s₂) : C.UsesAtMostColors f s₂ :=
  let ⟨S, hc, hm⟩ := h; ⟨S, hc.trans hs, hm⟩

/-- Composing a copy `f : Copy H G` with `g : Copy H' H` preserves `UsesAtMostColors`. -/
theorem EdgeLabeling.UsesAtMostColors.comp {C : G.EdgeLabeling κ} {f : Copy H G} {s : ℕ}
    (h : C.UsesAtMostColors f s) (g : Copy H' H) : C.UsesAtMostColors (f.comp g) s :=
  let ⟨S, hc, hm⟩ := h
  ⟨S, hc, fun ⟨e, he⟩ ↦ Sym2.inductionOn e (fun u v he ↦ hm ⟨s(g u, g v), g.toHom.map_adj he⟩) he⟩

/-- Any copy into a finite palette of cardinality at most `s` uses at most `s` colors. -/
theorem EdgeLabeling.usesAtMostColors_of_fintype_le [Fintype κ] (C : G.EdgeLabeling κ)
    (f : Copy H G) {s : ℕ} (hs : Fintype.card κ ≤ s) : C.UsesAtMostColors f s :=
  ⟨Finset.univ, by simpa using hs, fun _ ↦ Finset.mem_univ _⟩

/-- Existence of a `1`-color copy of `H` in `G` is equivalent to existence of a monochromatic copy
of `H` when the palette `κ` is nonempty. -/
theorem EdgeLabeling.usesAtMostColors_one_iff [Nonempty κ] {C : G.EdgeLabeling κ} :
    (∃ f : Copy H G, C.UsesAtMostColors f 1) ↔ ∃ c : κ, H ⊑ C.labelGraph c := by
  refine ⟨fun ⟨f, S, hc, hm⟩ ↦ ?_, fun ⟨c, ⟨g⟩⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.mp hc
    exact ⟨c, ⟨⟨⟨f, fun {u v} huv ↦ (EdgeLabeling.labelGraph_adj (f u) (f v)).mpr
      ⟨f.toHom.map_adj huv, Finset.mem_singleton.mp (hc (hm ⟨s(u, v), huv⟩))⟩⟩, f.injective⟩⟩⟩
  · refine ⟨(Copy.ofLE _ _ C.labelGraph_le).comp g, {c}, by simp, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.inductionOn with | mk u v =>
    exact Finset.mem_singleton.mpr ((EdgeLabeling.labelGraph_adj (g u) (g v)).mp
      (g.toHom.map_adj he)).2

/-- Existence of a `1`-color copy of `H` in `G` is equivalent to existence of a monochromatic copy
of `H` whenever `H` has at least one edge. -/
theorem EdgeLabeling.usesAtMostColors_one_iff_of_edgeSet_nonempty (hne : H.edgeSet.Nonempty)
    {C : G.EdgeLabeling κ} :
    (∃ f : Copy H G, C.UsesAtMostColors f 1) ↔ ∃ c : κ, H ⊑ C.labelGraph c := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨c, ⟨g⟩⟩ ↦ ?_⟩
  · have : Nonempty κ := ⟨(C.pullback f.toHom) ⟨hne.some, hne.some_mem⟩⟩
    exact (EdgeLabeling.usesAtMostColors_one_iff (C := C)).mp ⟨f, hf⟩
  · have : Nonempty κ := ⟨c⟩
    exact (EdgeLabeling.usesAtMostColors_one_iff (C := C)).mpr ⟨c, ⟨g⟩⟩

/-- `G` is weakened Gallai–Ramsey for `(H, κ, s)` if every `K₃`-rainbow-free `κ`-edge-labeling
of `G` yields a copy of `H` whose edges use at most `s` colors. -/
def IsWeakenedGallaiRamsey (G : SimpleGraph V) (H : SimpleGraph W) (κ : Type*) (s : ℕ) : Prop :=
  ∀ C : G.EdgeLabeling κ, ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) →
    ∃ f : Copy H G, C.UsesAtMostColors f s

/-- Definitional unfolding of `SimpleGraph.IsWeakenedGallaiRamsey`. -/
lemma isWeakenedGallaiRamsey_def (G : SimpleGraph V) (H : SimpleGraph W) (κ : Type*) (s : ℕ) :
    G.IsWeakenedGallaiRamsey H κ s =
      (∀ C : G.EdgeLabeling κ, ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) →
        ∃ f : Copy H G, C.UsesAtMostColors f s) := by rfl

/-- Characterization of `SimpleGraph.IsWeakenedGallaiRamsey`. -/
@[simp, grind =] lemma isWeakenedGallaiRamsey_iff {G : SimpleGraph V} {H : SimpleGraph W}
    {κ : Type*} {s : ℕ} : G.IsWeakenedGallaiRamsey H κ s ↔
      ∀ C : G.EdgeLabeling κ, ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) →
        ∃ f : Copy H G, C.UsesAtMostColors f s := by rfl

/-- Characterization of `IsWeakenedGallaiRamsey` on a complete host graph via
`TopEdgeLabeling.IsGallaiColoring`. -/
theorem isWeakenedGallaiRamsey_top_iff {H : SimpleGraph W} {s : ℕ} :
    (⊤ : SimpleGraph V).IsWeakenedGallaiRamsey H κ s ↔
      ∀ C : TopEdgeLabeling V κ, C.IsGallaiColoring →
        ∃ f : Copy H (⊤ : SimpleGraph V), C.UsesAtMostColors f s := by
  rw [isWeakenedGallaiRamsey_iff]
  exact forall_congr' fun _ ↦ by
    rw [TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three]

/-- Upward monotonicity of `SimpleGraph.IsWeakenedGallaiRamsey` in the color budget `s`. -/
theorem IsWeakenedGallaiRamsey.mono_s {G : SimpleGraph V} {H : SimpleGraph W} {s₁ s₂ : ℕ}
    (hR : G.IsWeakenedGallaiRamsey H κ s₁) (hs : s₁ ≤ s₂) :
    G.IsWeakenedGallaiRamsey H κ s₂ :=
  fun C hC ↦ let ⟨f, hf⟩ := hR C hC; ⟨f, hf.mono hs⟩

/-- Downward monotonicity of `SimpleGraph.IsWeakenedGallaiRamsey` in the target graph. -/
theorem IsWeakenedGallaiRamsey.mono_target {G : SimpleGraph V} {H : SimpleGraph W}
    {H' : SimpleGraph W'} {s : ℕ} (hR : G.IsWeakenedGallaiRamsey H κ s) (hH : H' ⊑ H) :
    G.IsWeakenedGallaiRamsey H' κ s :=
  let ⟨g⟩ := hH; fun C hC ↦ let ⟨f, hf⟩ := hR C hC; ⟨f.comp g, hf.comp g⟩

/-- Upward monotonicity of `SimpleGraph.IsWeakenedGallaiRamsey` in the host graph under
`G ⊑ G'`. -/
theorem IsContained.isWeakenedGallaiRamsey {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {s : ℕ} (h : G ⊑ G') (hR : G.IsWeakenedGallaiRamsey H κ s) :
    G'.IsWeakenedGallaiRamsey H κ s := by
  obtain ⟨g⟩ := h; intro C hC
  obtain ⟨f, S, hc, hm⟩ := hR (C.pullback g.toHom) (fun hr ↦ hC (hr.of_pullback g))
  exact ⟨g.comp f, S, hc, fun ⟨e, he⟩ ↦ Sym2.inductionOn e (fun u v he ↦ hm ⟨s(u, v), he⟩) he⟩

/-- Triangle Gallai–Ramsey implies weakened Gallai–Ramsey for any color budget `1 ≤ s`. -/
theorem IsGallaiRamsey.isWeakenedGallaiRamsey {G : SimpleGraph V} {H : SimpleGraph W} {s : ℕ}
    (hR : G.IsGallaiRamsey κ (⊤ : SimpleGraph (Fin 3)) H) (hs : 1 ≤ s) :
    G.IsWeakenedGallaiRamsey H κ s := by
  intro C hC; obtain ⟨i, ⟨g⟩⟩ := (hR C).resolve_left hC
  refine ⟨(Copy.ofLE _ _ C.labelGraph_le).comp g, {i}, by simpa using hs, fun ⟨e, he⟩ ↦ ?_⟩
  induction e using Sym2.inductionOn with | mk u v =>
  exact Finset.mem_singleton.mpr ((EdgeLabeling.labelGraph_adj (g u) (g v)).mp
    (g.toHom.map_adj he)).2

/-- Existence of a finite complete host graph satisfying `IsWeakenedGallaiRamsey H (Fin t) s`. -/
theorem exists_top_isWeakenedGallaiRamsey [Finite W] (t : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (H : SimpleGraph W) :
    ∃ p : ℕ, (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s :=
  let ⟨p, hp⟩ := exists_top_isGallaiRamsey (κ := Fin t) (⊤ : SimpleGraph (Fin 3)) H
  ⟨p, hp.isWeakenedGallaiRamsey hs⟩

/-- The weakened Gallai–Ramsey number `gr^t_s(H)`, defined as the least `p : ℕ` such that every
Gallai `t`-edge-coloring of `⊤ : SimpleGraph (Fin p)` contains a copy of `H` using at most `s`
colors. -/
noncomputable def weakenedGallaiRamseyNumber (t s : ℕ) (H : SimpleGraph W) : ℕ :=
  sInf {p : ℕ | (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s}

/-- Definitional unfolding of `SimpleGraph.weakenedGallaiRamseyNumber`. -/
lemma weakenedGallaiRamseyNumber_def (t s : ℕ) (H : SimpleGraph W) :
    weakenedGallaiRamseyNumber t s H =
      sInf {p : ℕ | (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s} := by rfl

/-- Attainment of `SimpleGraph.weakenedGallaiRamseyNumber` for finite `H`, `t : ℕ`, and
`1 ≤ s`. -/
theorem isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber [Finite W] (t : ℕ) {s : ℕ}
    (hs : 1 ≤ s) (H : SimpleGraph W) :
    (⊤ : SimpleGraph (Fin (weakenedGallaiRamseyNumber t s H))).IsWeakenedGallaiRamsey
      H (Fin t) s :=
  Nat.sInf_mem (s := {p : ℕ | (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s})
    (exists_top_isWeakenedGallaiRamsey t hs H)

/-- Threshold characterization of `SimpleGraph.weakenedGallaiRamseyNumber` for `1 ≤ s`. -/
@[simp, grind =] theorem weakenedGallaiRamseyNumber_le_iff [Finite W] {t s p : ℕ} (hs : 1 ≤ s)
    {H : SimpleGraph W} : weakenedGallaiRamseyNumber t s H ≤ p ↔
      (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s :=
  ⟨fun hle ↦ (isContained_top_iff.mpr ⟨Fin.castLEEmb hle⟩).isWeakenedGallaiRamsey
    (isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t hs H), fun h ↦ Nat.sInf_le h⟩

/-- Strict lower-bound characterization of `SimpleGraph.weakenedGallaiRamseyNumber` for
`1 ≤ s`. -/
theorem lt_weakenedGallaiRamseyNumber_iff [Finite W] {t s p : ℕ} (hs : 1 ≤ s)
    {H : SimpleGraph W} : p < weakenedGallaiRamseyNumber t s H ↔
      ¬ (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) s := by
  rw [← not_le, weakenedGallaiRamseyNumber_le_iff hs]

/-- Antitonicity of `SimpleGraph.weakenedGallaiRamseyNumber` in the color budget `s` (`1 ≤ s₁`).
-/
theorem weakenedGallaiRamseyNumber_anti_s [Finite W] {t s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁)
    (hs : s₁ ≤ s₂) (H : SimpleGraph W) :
    weakenedGallaiRamseyNumber t s₂ H ≤ weakenedGallaiRamseyNumber t s₁ H :=
  (weakenedGallaiRamseyNumber_le_iff (hs₁.trans hs)).mpr
    ((isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t hs₁ H).mono_s hs)

/-- Equality between `weakenedGallaiRamseyNumber t 1 H` and
`gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) H` for finite nonempty `H` and `1 ≤ t`. -/
theorem weakenedGallaiRamseyNumber_one_eq_gallaiRamseyNumber [Finite W] [Nonempty W] {t : ℕ}
    (ht : 1 ≤ t) (H : SimpleGraph W) :
    weakenedGallaiRamseyNumber t 1 H = gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) H := by
  have hne : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  have hiff : ∀ p : ℕ,
      (⊤ : SimpleGraph (Fin p)).IsWeakenedGallaiRamsey H (Fin t) 1 ↔
        (⊤ : SimpleGraph (Fin p)).IsGallaiRamsey (Fin t) (⊤ : SimpleGraph (Fin 3)) H := fun p ↦ by
    rw [isWeakenedGallaiRamsey_iff, isGallaiRamsey_iff]
    refine forall_congr' fun C ↦ ?_
    rw [EdgeLabeling.usesAtMostColors_one_iff, ← EdgeLabeling.hasMonoCopy_iff,
      or_iff_not_imp_left]
  have hpos : 1 ≤ weakenedGallaiRamseyNumber t 1 H := by
    by_contra! h0
    have hW := (weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 1)).mp
      (Nat.lt_one_iff.mp h0).le
    obtain ⟨f, _⟩ | ⟨_, ⟨f⟩⟩ := (hiff 0).mp hW (fun e ↦ False.elim (Fin.elim0 e.val.out.1))
    · exact Fin.elim0 (f 0)
    · exact Fin.elim0 (f (Classical.arbitrary W))
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide : 1 ≤ 1), hiff]
    exact isGallaiRamsey_gallaiRamseyNumber t (⊤ : SimpleGraph (Fin 3)) H
  · rw [gallaiRamseyNumber_le_iff hpos, ← hiff]
    exact isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t (by decide : 1 ≤ 1) H

/-- Monotonicity of `SimpleGraph.weakenedGallaiRamseyNumber` in the palette size `t`
(`1 ≤ s`). -/
theorem weakenedGallaiRamseyNumber_mono_palette [Finite W] {t₁ t₂ s : ℕ} (hs : 1 ≤ s)
    (ht : t₁ ≤ t₂) (H : SimpleGraph W) :
    weakenedGallaiRamseyNumber t₁ s H ≤ weakenedGallaiRamseyNumber t₂ s H := by
  rw [weakenedGallaiRamseyNumber_le_iff hs, isWeakenedGallaiRamsey_iff]; intro C hC
  have hC' : ¬ (C.compRight (Fin.castLE ht)).HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) := by
    rwa [EdgeLabeling.hasRainbowCopy_compRight_iff (Fin.castLE_injective ht)]
  obtain ⟨f, S, hc, hm⟩ :=
    isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t₂ hs H (C.compRight (Fin.castLE ht)) hC'
  let S' : Finset (Fin t₁) := Finset.univ.filter (fun c ↦ Fin.castLE ht c ∈ S)
  refine ⟨f, S', ?_, fun e ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm e⟩⟩
  rw [← Finset.card_image_of_injective S' (Fin.castLE_injective ht)]
  exact (Finset.card_le_card fun _ hx ↦
    let ⟨_, hc, h⟩ := Finset.mem_image.mp hx; h ▸ (Finset.mem_filter.mp hc).2).trans hc

/-- Monotonicity of `SimpleGraph.weakenedGallaiRamseyNumber` under target graph containment
(`1 ≤ s`). -/
theorem weakenedGallaiRamseyNumber_mono_target [Finite W] {t s : ℕ} (hs : 1 ≤ s)
    {H : SimpleGraph W} {H' : SimpleGraph W'} (hH : H' ⊑ H) :
    weakenedGallaiRamseyNumber t s H' ≤ weakenedGallaiRamseyNumber t s H :=
  have : Finite W' := let ⟨f⟩ := hH; Finite.of_injective f f.injective
  (weakenedGallaiRamseyNumber_le_iff hs).mpr
    ((isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t hs H).mono_target hH)

/-- Invariance of `SimpleGraph.weakenedGallaiRamseyNumber` under target graph isomorphism. -/
theorem weakenedGallaiRamseyNumber_eq_of_iso {t s : ℕ} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (e : H ≃g H') : weakenedGallaiRamseyNumber t s H = weakenedGallaiRamseyNumber t s H' := by
  rw [weakenedGallaiRamseyNumber_def, weakenedGallaiRamseyNumber_def]
  congr 1; ext p; exact ⟨fun h ↦ h.mono_target e.isContained', fun h ↦ h.mono_target e.isContained⟩

/-- Vertex-cardinality lower bound: `Fintype.card W ≤ weakenedGallaiRamseyNumber t s H` whenever
`1 ≤ t` and `1 ≤ s`. -/
theorem card_le_weakenedGallaiRamseyNumber [Fintype W] {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s)
    (H : SimpleGraph W) : Fintype.card W ≤ weakenedGallaiRamseyNumber t s H := by
  have hne : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  let C : TopEdgeLabeling (Fin (weakenedGallaiRamseyNumber t s H)) (Fin t) :=
    fun _ ↦ Classical.arbitrary (Fin t)
  have hC : ¬ C.HasRainbowCopy (⊤ : SimpleGraph (Fin 3)) :=
    TopEdgeLabeling.isGallaiColoring_iff_not_hasRainbowCopy_top_fin_three.mp
      (TopEdgeLabeling.isGallaiColoring_const (fun _ _ _ ↦ rfl))
  obtain ⟨f, _⟩ := isWeakenedGallaiRamsey_top_weakenedGallaiRamseyNumber t hs H C hC
  simpa using Fintype.card_le_of_embedding f.toEmbedding

/-- Lower-bound witness criterion: any Gallai `t`-edge-coloring of `K_p` with no copy of `H`
using at most `s` colors witnesses `p < weakenedGallaiRamseyNumber t s H` (`1 ≤ s`). -/
theorem lt_weakenedGallaiRamseyNumber_of_avoid [Finite W] {t s p : ℕ} (hs : 1 ≤ s)
    {H : SimpleGraph W} (C : TopEdgeLabeling (Fin p) (Fin t)) (hC : C.IsGallaiColoring)
    (havoid : ∀ f : Copy H (⊤ : SimpleGraph (Fin p)), ¬ C.UsesAtMostColors f s) :
    p < weakenedGallaiRamseyNumber t s H := by
  rw [lt_weakenedGallaiRamseyNumber_iff hs, isWeakenedGallaiRamsey_top_iff]
  exact fun hR ↦ let ⟨f, hf⟩ := hR C hC; havoid f hf

end ColorBudgetsAndWeakened

/-! ### 3. Indexed Gallai Partitions, Fiber API, and Minimal Base Structure -/

section IndexedGallaiPartitions

variable {V κ : Type*}

/-- A `k`-block *indexed Gallai partition* of `C : TopEdgeLabeling V κ` consists of a surjection
`block : V → Fin k` (`2 ≤ k`), two base colors `c₀ c₁ : κ`, and a `2`-coloring
`B : TopEdgeLabeling (Fin k) (Fin 2)` such that every edge between distinct blocks gets the color
`c₀` or `c₁` prescribed by `B`. -/
def TopEdgeLabeling.IsIndexedGallaiPartition (C : TopEdgeLabeling V κ) {k : ℕ}
    (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)) : Prop :=
  2 ≤ k ∧ Function.Surjective block ∧ ∀ {u v : V} (h : u ≠ v) (hb : block u ≠ block v),
    C.get u v h = if B.get (block u) (block v) hb = 0 then c₀ else c₁

/-- Definitional unfolding of `SimpleGraph.TopEdgeLabeling.IsIndexedGallaiPartition`. -/
lemma TopEdgeLabeling.isIndexedGallaiPartition_def (C : TopEdgeLabeling V κ) {k : ℕ}
    (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)) :
    C.IsIndexedGallaiPartition block c₀ c₁ B = (2 ≤ k ∧ Function.Surjective block ∧
      ∀ {u v : V} (h : u ≠ v) (hb : block u ≠ block v),
        C.get u v h = if B.get (block u) (block v) hb = 0 then c₀ else c₁) := by rfl

/-- Characterization of `SimpleGraph.TopEdgeLabeling.IsIndexedGallaiPartition`. -/
@[simp, grind =] lemma TopEdgeLabeling.isIndexedGallaiPartition_iff {C : TopEdgeLabeling V κ}
    {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)} :
    C.IsIndexedGallaiPartition block c₀ c₁ B ↔ 2 ≤ k ∧ Function.Surjective block ∧
      ∀ {u v : V} (h : u ≠ v) (hb : block u ≠ block v),
        C.get u v h = if B.get (block u) (block v) hb = 0 then c₀ else c₁ := by rfl

/-- Number of blocks is at least `2` in any indexed Gallai partition. -/
theorem TopEdgeLabeling.IsIndexedGallaiPartition.two_le {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) : 2 ≤ k := hP.1

/-- The block assignment of an indexed Gallai partition is surjective. -/
theorem TopEdgeLabeling.IsIndexedGallaiPartition.surjective {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) : Function.Surjective block := hP.2.1

/-- Edge colors between distinct blocks of an indexed Gallai partition are determined by `B`,
`c₀`, and `c₁`. -/
theorem TopEdgeLabeling.IsIndexedGallaiPartition.get_eq {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} {c₀ c₁ : κ} {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hP : C.IsIndexedGallaiPartition block c₀ c₁ B) {u v : V} (h : u ≠ v)
    (hb : block u ≠ block v) :
    C.get u v h = if B.get (block u) (block v) hb = 0 then c₀ else c₁ := hP.2.2 h hb

/-- An indexed Gallai partition of `C` of order `k` is *minimal* if `C` admits no indexed Gallai
partition of strictly smaller order `k' < k`. -/
def TopEdgeLabeling.IsMinimalIndexedGallaiPartition (C : TopEdgeLabeling V κ) {k : ℕ}
    (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)) : Prop :=
  C.IsIndexedGallaiPartition block c₀ c₁ B ∧ ∀ (k' : ℕ), k' < k →
    ∀ (block' : V → Fin k') (c₀' c₁' : κ) (B' : TopEdgeLabeling (Fin k') (Fin 2)),
      ¬ C.IsIndexedGallaiPartition block' c₀' c₁' B'

/-- Definitional unfolding of `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition`. -/
lemma TopEdgeLabeling.isMinimalIndexedGallaiPartition_def (C : TopEdgeLabeling V κ) {k : ℕ}
    (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)) :
    C.IsMinimalIndexedGallaiPartition block c₀ c₁ B =
      (C.IsIndexedGallaiPartition block c₀ c₁ B ∧ ∀ (k' : ℕ), k' < k →
        ∀ (block' : V → Fin k') (c₀' c₁' : κ) (B' : TopEdgeLabeling (Fin k') (Fin 2)),
          ¬ C.IsIndexedGallaiPartition block' c₀' c₁' B') := by rfl

/-- Characterization of `SimpleGraph.TopEdgeLabeling.IsMinimalIndexedGallaiPartition`. -/
@[simp, grind =] lemma TopEdgeLabeling.isMinimalIndexedGallaiPartition_iff
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)} :
    C.IsMinimalIndexedGallaiPartition block c₀ c₁ B ↔
      C.IsIndexedGallaiPartition block c₀ c₁ B ∧ ∀ (k' : ℕ), k' < k →
        ∀ (block' : V → Fin k') (c₀' c₁' : κ) (B' : TopEdgeLabeling (Fin k') (Fin 2)),
          ¬ C.IsIndexedGallaiPartition block' c₀' c₁' B' := by rfl

/-- Underlying indexed Gallai partition of a minimal indexed Gallai partition. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.isIndexedGallaiPartition
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)} (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B) :
    C.IsIndexedGallaiPartition block c₀ c₁ B := hmin.1

/-- Minimality witness: a minimal indexed Gallai partition of order `k` forbids any indexed Gallai
partition of order `k' < k`. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.not_isIndexedGallaiPartition
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)} (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B)
    {k' : ℕ} (hk' : k' < k) (block' : V → Fin k') (c₀' c₁' : κ)
    (B' : TopEdgeLabeling (Fin k') (Fin 2)) :
    ¬ C.IsIndexedGallaiPartition block' c₀' c₁' B' := hmin.2 k' hk' block' c₀' c₁' B'

/-- Finite fiber `block⁻¹({i})` of a block map `block : V → Fin k`. -/
def blockFiber [Fintype V] {k : ℕ} (block : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter (fun v ↦ block v = i)

/-- Definitional unfolding of `SimpleGraph.blockFiber`. -/
lemma blockFiber_def [Fintype V] {k : ℕ} (block : V → Fin k) (i : Fin k) :
    blockFiber block i = Finset.univ.filter (fun v ↦ block v = i) := by rfl

/-- Membership characterization for `SimpleGraph.blockFiber`. -/
@[simp, grind =] lemma mem_blockFiber [Fintype V] {k : ℕ} {block : V → Fin k} {i : Fin k}
    {v : V} : v ∈ blockFiber block i ↔ block v = i := by simp [blockFiber]

/-- Every block fiber of a surjective block assignment is nonempty. -/
theorem blockFiber_nonempty [Fintype V] {k : ℕ} {block : V → Fin k}
    (hsurj : Function.Surjective block) (i : Fin k) : (blockFiber block i).Nonempty :=
  let ⟨v, hv⟩ := hsurj i; ⟨v, mem_blockFiber.mpr hv⟩

/-- Every block fiber of an indexed Gallai partition is nonempty. -/
theorem TopEdgeLabeling.IsIndexedGallaiPartition.blockFiber_nonempty [Fintype V]
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)} (hP : C.IsIndexedGallaiPartition block c₀ c₁ B)
    (i : Fin k) : (blockFiber block i).Nonempty :=
  SimpleGraph.blockFiber_nonempty hP.surjective i

/-- Distinct block fibers are disjoint. -/
theorem disjoint_blockFiber [Fintype V] {k : ℕ} (block : V → Fin k) {i j : Fin k}
    (hij : i ≠ j) : Disjoint (blockFiber block i) (blockFiber block j) :=
  Finset.disjoint_left.mpr fun _ hvi hvj ↦
    hij ((mem_blockFiber.mp hvi).symm.trans (mem_blockFiber.mp hvj))

/-- Pairwise disjointness of block fibers across `Fin k`. -/
theorem pairwise_disjoint_blockFiber [Fintype V] {k : ℕ} (block : V → Fin k) :
    Pairwise (fun i j : Fin k ↦ Disjoint (blockFiber block i) (blockFiber block j)) :=
  fun _ _ hij ↦ disjoint_blockFiber block hij

/-- Sum of block fiber cardinalities equals `Fintype.card V`. -/
theorem sum_card_blockFiber_eq [Fintype V] {k : ℕ} (block : V → Fin k) :
    ∑ i : Fin k, (blockFiber block i).card = Fintype.card V := by
  classical
  have huniv : Finset.univ.biUnion (blockFiber block) = (Finset.univ : Finset V) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_blockFiber, true_and, exists_eq']
  rw [← Finset.card_univ, ← huniv, Finset.card_biUnion]
  exact fun _ _ _ _ hij ↦ disjoint_blockFiber block hij

/-- Every Gallai edge coloring of a finite complete graph on at least `2` vertices admits an
indexed Gallai partition (derived from `TopEdgeLabeling.IsGallaiColoring.exists_isGallaiPartition`).
-/
theorem TopEdgeLabeling.IsGallaiColoring.exists_isIndexedGallaiPartition [Fintype V]
    {C : TopEdgeLabeling V κ} (hC : C.IsGallaiColoring) (hV : 2 ≤ Fintype.card V) :
    ∃ (k : ℕ) (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)),
      C.IsIndexedGallaiPartition block c₀ c₁ B := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hV
  obtain ⟨P, hP⟩ := hC.exists_isGallaiPartition
  have hpart := hP.isPartition
  let _ : Fintype P := (Set.toFinite P).fintype
  let k : ℕ := Fintype.card P
  have hk2 : 2 ≤ k := Fintype.one_lt_card_iff_nontrivial.mpr (Set.Nontrivial.coe_sort hP.nontrivial)
  let e : P ≃ Fin k := Fintype.equivFin P
  let partOf : V → P := fun v ↦ ⟨(hpart.2 v).choose, (hpart.2 v).choose_spec.1.1⟩
  have hmem : ∀ v : V, v ∈ (partOf v : Set V) := fun v ↦ (hpart.2 v).choose_spec.1.2
  have hpart_eq : ∀ {v : V} {A : Set V}, A ∈ P → v ∈ A → (partOf v : Set V) = A :=
    fun hA hvA ↦ ((hpart.2 _).choose_spec.2 _ ⟨hA, hvA⟩).symm
  let block : V → Fin k := fun v ↦ e (partOf v)
  have hsurj : Function.Surjective block := fun i ↦ by
    obtain ⟨v, hv⟩ := Set.ne_empty_iff_nonempty.mp fun h ↦ hpart.1 (h ▸ (e.symm i).property)
    exact ⟨v, by simpa [block] using congrArg e (Subtype.ext (hpart_eq (e.symm i).property hv))⟩
  let rep : Fin k → V := fun i ↦ (hsurj i).choose
  have hrep : ∀ i : Fin k, block (rep i) = i := fun i ↦ (hsurj i).choose_spec
  have hrep_ne : ∀ {i j : Fin k}, i ≠ j → rep i ≠ rep j := fun {i j} hij heq ↦
    hij (by rw [← hrep i, ← hrep j, heq])
  obtain ⟨c₀, c₁, htwo⟩ := hP.exists_two_colors
  let B : TopEdgeLabeling (Fin k) (Fin 2) :=
    EdgeLabeling.mk
      (fun i j hij ↦ if C.get (rep i) (rep j) (hrep_ne hij) = c₀ then 0 else 1)
      (fun i j hij ↦ by simp only [EdgeLabeling.get_comm (C := C) (rep i) (rep j)])
  refine ⟨k, block, c₀, c₁, B, hk2, hsurj, fun {u v} huv hb ↦ ?_⟩
  have hne : (partOf u : Set V) ≠ (partOf v : Set V) := fun h ↦ hb (congrArg e (Subtype.ext h))
  have hu_rep : rep (block u) ∈ (partOf u : Set V) :=
    (e.injective (hrep (block u))) ▸ hmem (rep (block u))
  have hv_rep : rep (block v) ∈ (partOf v : Set V) :=
    (e.injective (hrep (block v))) ▸ hmem (rep (block v))
  have heq_c : C.get u v huv = C.get (rep (block u)) (rep (block v)) (hrep_ne hb) :=
    hP.get_eq (partOf u).property (partOf v).property hne (hmem u) hu_rep (hmem v) hv_rep huv
        (hrep_ne hb)
  rw [EdgeLabeling.get_mk]
  rcases htwo (partOf u).property (partOf v).property hne (hmem u) (hmem v) huv with hc0 | hc1
  · simp [hc0, ← heq_c]
  · by_cases h01 : c₁ = c₀ <;> simp [hc1, ← heq_c, h01]

/-- Every Gallai edge coloring of a finite complete graph on at least `2` vertices admits a
minimal-order indexed Gallai partition. -/
theorem TopEdgeLabeling.IsGallaiColoring.exists_isMinimalIndexedGallaiPartition [Fintype V]
    {C : TopEdgeLabeling V κ} (hC : C.IsGallaiColoring) (hV : 2 ≤ Fintype.card V) :
    ∃ (k : ℕ) (block : V → Fin k) (c₀ c₁ : κ) (B : TopEdgeLabeling (Fin k) (Fin 2)),
      C.IsMinimalIndexedGallaiPartition block c₀ c₁ B := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ (block : V → Fin k) (c₀ c₁ : κ)
    (B : TopEdgeLabeling (Fin k) (Fin 2)), C.IsIndexedGallaiPartition block c₀ c₁ B
  have hexP : ∃ k, P k := hC.exists_isIndexedGallaiPartition hV
  obtain ⟨block, c₀, c₁, B, hP⟩ := Nat.find_spec hexP
  exact ⟨Nat.find hexP, block, c₀, c₁, B, hP,
    fun k' hk' block' c₀' c₁' B' hP' ↦ Nat.find_min hexP hk' ⟨block', c₀', c₁', B', hP'⟩⟩

private lemma isIndexedGallaiPartition_two_merge_of_uniform {C : TopEdgeLabeling V κ} {k : ℕ}
    {block : V → Fin k} (hsurj : Function.Surjective block) {i j₁ : Fin k} (hji : j₁ ≠ i) (c : κ)
    (huniform : ∀ {u v : V} (h : u ≠ v), block u = i → block v ≠ i → C.get u v h = c) :
    ∃ (block' : V → Fin 2), C.IsIndexedGallaiPartition block' c c (fun _ ↦ 0) := by
  let block' : V → Fin 2 := fun v ↦ if block v = i then 0 else 1
  refine ⟨block', le_rfl, fun a ↦ ?_, fun {u v} huv hb ↦ ?_⟩
  · fin_cases a
    · obtain ⟨u, hu⟩ := hsurj i; exact ⟨u, by simp [block', hu]⟩
    · obtain ⟨v, hv⟩ := hsurj j₁; exact ⟨v, by simp [block', hv, hji]⟩
  · by_cases hui : block u = i
    · have hvi : block v ≠ i := fun hv ↦ hb (by simp [block', hui, hv])
      simp [huniform huv hui hvi]
    · have hvi : block v = i := by by_contra hvni; exact hb (by simp [block', hui, hvni])
      simp [EdgeLabeling.get_comm (C := C) v u huv, huniform huv.symm hvi hui]

private lemma exists_uniform_vertex_fin_three (B : TopEdgeLabeling (Fin 3) (Fin 2)) :
    ∃ (i : Fin 3) (a : Fin 2), ∀ (j : Fin 3) (hij : i ≠ j), B.get i j hij = a := by
  by_cases h01 : B.get 0 1 (by decide) = B.get 0 2 (by decide)
  · exact ⟨0, B.get 0 1 (by decide), fun j hij ↦ by
      fin_cases j <;> first | exact absurd rfl hij | rfl | exact h01.symm⟩
  · by_cases h10 : B.get 1 0 (by decide) = B.get 1 2 (by decide)
    · exact ⟨1, B.get 1 0 (by decide), fun j hij ↦ by
        fin_cases j <;> first | rfl | exact absurd rfl hij | exact h10.symm⟩
    · have := EdgeLabeling.get_comm (C := B) 1 0 (by decide)
      have := EdgeLabeling.get_comm (C := B) 2 0 (by decide)
      have := EdgeLabeling.get_comm (C := B) 2 1 (by decide)
      have h2eq : B.get 2 0 (by decide) = B.get 2 1 (by decide) := by
        have := Fin.is_lt (B.get 0 1 (by decide)); have := Fin.is_lt (B.get 0 2 (by decide))
        have := Fin.is_lt (B.get 1 2 (by decide)); omega
      exact ⟨2, B.get 2 0 (by decide), fun j hij ↦ by
        fin_cases j <;> first | rfl | exact h2eq.symm | exact absurd rfl hij⟩

/-- **Magnant–Nowbandegani Lemma 3.1**: the base graph of a minimal indexed Gallai partition
never has order `3`. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.card_ne_three
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B) : k ≠ 3 := by
  rintro rfl; obtain ⟨i, a, hi⟩ := exists_uniform_vertex_fin_three B
  let j₁ : Fin 3 := if i = 0 then 1 else 0
  have hji : j₁ ≠ i := by fin_cases i <;> decide
  let c : κ := if a = 0 then c₀ else c₁
  have huniform : ∀ {u v : V} (h : u ≠ v), block u = i → block v ≠ i → C.get u v h = c := by
    intro u v huv hui hvi; have hbv : block u ≠ block v := by rw [hui]; exact hvi.symm
    rw [hmin.isIndexedGallaiPartition.get_eq huv hbv, top_get_congr B hbv (hui ▸ hbv) hui rfl,
      hi (block v) (hui ▸ hbv)]
  obtain ⟨block', hP'⟩ := isIndexedGallaiPartition_two_merge_of_uniform
    hmin.isIndexedGallaiPartition.surjective hji c huniform
  exact hmin.not_isIndexedGallaiPartition (by decide) block' c c (fun _ ↦ 0) hP'

/-- In any minimal indexed Gallai partition of order `3 ≤ k`, the two base colors are distinct and
every base vertex is incident to both base colors `0` and `1`. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.exists_adj_both_colors
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B) (hk : 3 ≤ k) :
    c₀ ≠ c₁ ∧ ∀ i : Fin k, (∃ j : Fin k, ∃ hij : i ≠ j, B.get i j hij = 0) ∧
      (∃ l : Fin k, ∃ hil : i ≠ l, B.get i l hil = 1) := by
  have hP := hmin.isIndexedGallaiPartition
  have hnot_uniform : ∀ (i : Fin k) (a : Fin 2),
      ¬ ∀ (j : Fin k) (hij : i ≠ j), B.get i j hij = a := by
    intro i a hall
    let j₁ : Fin k := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hji : j₁ ≠ i := by
      dsimp [j₁]; split_ifs with h0; exacts [h0 ▸ Fin.ne_of_val_ne Nat.one_ne_zero, Ne.symm h0]
    let c : κ := if a = 0 then c₀ else c₁
    have huniform : ∀ {u v : V} (h : u ≠ v), block u = i → block v ≠ i → C.get u v h = c := by
      intro u v huv hui hvi; have hbv : block u ≠ block v := by rw [hui]; exact hvi.symm
      rw [hP.get_eq huv hbv, top_get_congr B hbv (hui ▸ hbv) hui rfl, hall (block v) (hui ▸ hbv)]
    obtain ⟨block', hP'⟩ :=
      isIndexedGallaiPartition_two_merge_of_uniform hP.surjective hji c huniform
    exact hmin.not_isIndexedGallaiPartition (by omega) block' c c (fun _ ↦ 0) hP'
  refine ⟨fun hc ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
  · have huniform : ∀ {u v : V} (h : u ≠ v),
        block u = ⟨0, by omega⟩ → block v ≠ ⟨0, by omega⟩ → C.get u v h = c₀ := by
      intro u v huv hu0 hv0
      rw [hP.get_eq huv (by rw [hu0]; exact hv0.symm)]; split_ifs <;> simp [hc]
    obtain ⟨block', hP'⟩ := isIndexedGallaiPartition_two_merge_of_uniform hP.surjective
      (Fin.ne_of_val_ne Nat.one_ne_zero : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩) c₀ huniform
    exact hmin.not_isIndexedGallaiPartition (by omega) block' c₀ c₀ (fun _ ↦ 0) hP'
  · by_contra hno0; push Not at hno0; exact hnot_uniform i 1 fun j hij ↦ by
      have := hno0 j hij; have := Fin.is_lt (B.get i j hij); omega
  · by_contra hno1; push Not at hno1; exact hnot_uniform i 0 fun j hij ↦ by
      have := hno1 j hij; have := Fin.is_lt (B.get i j hij); omega

/-- The color-`0` base graph `B.labelGraph 0` of any minimal indexed Gallai partition is prime. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.isPrimeGraph_base
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B) : (B.labelGraph 0).IsPrimeGraph := by
  classical
  have hP := hmin.isIndexedGallaiPartition
  rcases eq_or_lt_of_le hP.two_le with hk2 | hk3
  · subst hk2; exact isPrimeGraph_of_ncard_le_two (by simp)
  · by_contra hnp
    obtain ⟨M, hM, hM_univ, m₀, hm₀, m₁, hm₁, hmne⟩ := not_isPrimeGraph_iff.mp hnp
    let S : Finset (Fin k) := insert m₀ (Finset.univ.filter (fun i ↦ i ∉ M))
    have hS_lt : S.card < k := by
      have hm₁_nmem : m₁ ∉ S := by simp [S, hmne.symm, hm₁]
      simpa using Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, fun h ↦ hm₁_nmem (h ▸ Finset.mem_univ m₁)⟩)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin k, x₀ ∉ M := by
      by_contra hall; push Not at hall; exact hM_univ (Set.eq_univ_of_forall hall)
    have hS_two : 2 ≤ S.card := by
      have hpair : ({m₀, x₀} : Finset (Fin k)) ⊆ S := by
        intro a ha; rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Finset.mem_insert_self a _
        · rw [Finset.mem_singleton.mp ha']
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩)
      exact (Finset.card_pair (show m₀ ≠ x₀ from fun h ↦ hx₀ (h ▸ hm₀))).symm.trans_le
        (Finset.card_le_card hpair)
    let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
    let rep : Fin k → Fin k := fun i ↦ if i ∈ M then m₀ else i
    have hrep_mem : ∀ i : Fin k, rep i ∈ S := fun i ↦ by
      dsimp [rep]; split_ifs with hi; exacts [Finset.mem_insert_self m₀ _,
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
    let collapse : Fin k → Fin S.card := fun i ↦ e ⟨rep i, hrep_mem i⟩
    have hcollapse_surj : Function.Surjective collapse := fun j ↦ by
      rcases hsj : e.symm j with ⟨s, hs⟩
      have he_eq : e ⟨s, hs⟩ = j := by rw [← hsj, e.apply_symm_apply]
      by_cases hsM : s ∈ M
      · have hsm₀ : s = m₀ :=
          (Finset.mem_insert.mp hs).elim id fun h ↦ False.elim ((Finset.mem_filter.mp h).2 hsM)
        exact ⟨m₀, by dsimp [collapse]; rw [show (⟨rep m₀, hrep_mem m₀⟩ : S) = ⟨s, hs⟩ from
          Subtype.ext (by simp [rep, hsm₀]), he_eq]⟩
      · exact ⟨s, by dsimp [collapse]; rw [show (⟨rep s, hrep_mem s⟩ : S) = ⟨s, hs⟩ from
          Subtype.ext (by simp [rep, hsM]), he_eq]⟩
    let embS : Fin S.card ↪ Fin k :=
      ⟨fun j ↦ (e.symm j).val, fun _ _ h ↦ e.symm.injective (Subtype.ext h)⟩
    refine hmin.not_isIndexedGallaiPartition hS_lt (collapse ∘ block) c₀ c₁ (B.pullback embS)
      ⟨hS_two, hcollapse_surj.comp hP.surjective, fun {u v} huv hb' ↦ ?_⟩
    have hb : block u ≠ block v := fun h ↦ hb' (by simp [Function.comp_apply, h])
    have hrep_eq : ∀ w : V, embS (collapse (block w)) = rep (block w) := fun w ↦
      congrArg Subtype.val (e.symm_apply_apply ⟨rep (block w), hrep_mem (block w)⟩)
    have hrep_ne : rep (block u) ≠ rep (block v) := fun h ↦ hb' (congrArg e (Subtype.ext h))
    have hB_eq : B.get (block u) (block v) hb = B.get (rep (block u)) (rep (block v)) hrep_ne := by
      have hadj_iff : (B.labelGraph 0).Adj (block u) (block v) ↔
          (B.labelGraph 0).Adj (rep (block u)) (rep (block v)) := by
        by_cases huM : block u ∈ M <;> by_cases hvM : block v ∈ M
        · exact False.elim (hrep_ne (by simp [rep, huM, hvM]))
        · dsimp [rep]; simp only [huM, hvM, ↓reduceIte]; exact hM.adj_iff_left hvM huM hm₀
        · dsimp [rep]; simp only [huM, hvM, ↓reduceIte]; exact hM.adj_iff huM hvM hm₀
        · dsimp [rep]; simp only [huM, hvM, ↓reduceIte]
      rw [TopEdgeLabeling.labelGraph_adj, TopEdgeLabeling.labelGraph_adj] at hadj_iff
      have : B.get (block u) (block v) hb = 0 ↔
          B.get (rep (block u)) (rep (block v)) hrep_ne = 0 := by simpa [hb, hrep_ne] using hadj_iff
      have := Fin.is_lt (B.get (block u) (block v) hb)
      have := Fin.is_lt (B.get (rep (block u)) (rep (block v)) hrep_ne); omega
    have hB_pull : (B.pullback embS).get ((collapse ∘ block) u) ((collapse ∘ block) v) hb' =
        B.get (rep (block u)) (rep (block v)) hrep_ne := by
      change B.get (embS ((collapse ∘ block) u)) (embS ((collapse ∘ block) v)) _ = _
      exact top_get_congr B _ hrep_ne (hrep_eq u) (hrep_eq v)
    rw [hP.get_eq huv hb, hB_eq, hB_pull]

private lemma not_isModule_pair_fin_four {G : SimpleGraph (Fin 4)} (hG : G.IsPrimeGraph)
    {a b : Fin 4} (hab : a ≠ b) : ¬ G.IsModule ({a, b} : Set (Fin 4)) := fun hM ↦ by
  rcases hG hM with huniv | hsub
  · have heq : ({a, b} : Finset (Fin 4)) = Finset.univ := by
      ext y; simpa using Set.ext_iff.mp huniv y
    have h2 : ({a, b} : Finset (Fin 4)).card = 2 := Finset.card_pair hab
    rw [heq, Finset.card_fin] at h2; omega
  · exact hab (hsub (Or.inl rfl) (Or.inr rfl))

private lemma exists_adj_and_not_adj_fin_four {G : SimpleGraph (Fin 4)} (hG : G.IsPrimeGraph)
    (v : Fin 4) : (∃ u, G.Adj v u) ∧ (∃ w ≠ v, ¬ G.Adj v w) := by
  have hnM : ¬ G.IsModule ({v}ᶜ : Set (Fin 4)) := fun hM ↦ by
    rcases hG hM with huniv | hsub
    · exact (huniv ▸ Set.mem_univ v : v ∈ ({v}ᶜ : Set (Fin 4))) rfl
    · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
        (show 1 < ({v}ᶜ : Finset (Fin 4)).card by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; decide)
      exact hab (hsub (by simpa using ha) (by simpa using hb))
  rw [isModule_iff_forall_or_forall_not] at hnM; push Not at hnM
  obtain ⟨x, hx, ⟨w, hw, hxw⟩, ⟨u, _, hxu⟩⟩ := hnM
  have hxv : x = v := by by_contra h; exact hx (Set.mem_compl_singleton_iff.mpr h)
  subst hxv; exact ⟨⟨u, hxu⟩, ⟨w, Set.mem_compl_singleton_iff.mp hw, hxw⟩⟩

private lemma isPrimeGraph_fin_four_iso_pathGraph_four {G : SimpleGraph (Fin 4)}
    (hG : G.IsPrimeGraph) : Nonempty (G ≃g pathGraph 4) := by
  have hex_deg1 : ∃ v₀ v₁ : Fin 4, G.Adj v₀ v₁ ∧ ∀ w : Fin 4, G.Adj v₀ w → w = v₁ := by
    by_contra hno; push Not at hno
    have huniq : ∀ v : Fin 4, ∃ c ≠ v, ¬ G.Adj v c ∧ ∀ y, y ≠ v → y ≠ c → G.Adj v y := by
      intro v; obtain ⟨c, hcv, hnc⟩ := (exists_adj_and_not_adj_fin_four hG v).2
      refine ⟨c, hcv, hnc, fun y hyv hyc ↦ ?_⟩; by_contra hny
      obtain ⟨u, hvu⟩ := (exists_adj_and_not_adj_fin_four hG v).1
      obtain ⟨u', hvu', hu'u⟩ := hno v u hvu
      have hne1 : u ≠ v := (G.ne_of_adj hvu).symm; have hne2 : u' ≠ v := (G.ne_of_adj hvu').symm
      have huc : u ≠ c := fun h ↦ hnc (h ▸ hvu); have hu'c : u' ≠ c := fun h ↦ hnc (h ▸ hvu')
      have hyu : y ≠ u := fun h ↦ hny (h ▸ hvu); have hyu' : y ≠ u' := fun h ↦ hny (h ▸ hvu')
      simp only [Fin.ne_iff_vne] at hcv hyv hyc hne1 hne2 huc hu'c hyu hyu' hu'u; omega
    obtain ⟨c, hc0, hnc0, h0adj⟩ := huniq 0; obtain ⟨c', _, _, hcadj⟩ := huniq c
    have hc'0 : c' = 0 := by
      by_contra hne; exact hnc0 (hcadj 0 hc0.symm (Ne.symm hne)).symm
    subst hc'0
    refine not_isModule_pair_fin_four hG hc0.symm fun x hx u v hu hv ↦ ?_
    have ha0 : G.Adj x 0 := (h0adj x (fun h ↦ hx (Or.inl h)) (fun h ↦ hx (Or.inr h))).symm
    have hac : G.Adj x c := (hcadj x (fun h ↦ hx (Or.inr h)) (fun h ↦ hx (Or.inl h))).symm
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [ha0, hac]
  obtain ⟨v₀, v₁, h01, h0uniq⟩ := hex_deg1; have hne01 : v₀ ≠ v₁ := G.ne_of_adj h01
  have hnM01 := not_isModule_pair_fin_four hG hne01
  rw [isModule_iff_forall_or_forall_not] at hnM01; push Not at hnM01
  obtain ⟨v₂, hv₂, _, ⟨b, hb, hvb⟩⟩ := hnM01
  have hne02 : v₀ ≠ v₂ := fun h ↦ hv₂ (Or.inl h.symm)
  have hne12 : v₁ ≠ v₂ := fun h ↦ hv₂ (Or.inr h.symm)
  have hn02 : ¬ G.Adj v₀ v₂ := fun h ↦ hne12 (h0uniq v₂ h).symm
  have h12 : G.Adj v₁ v₂ :=
    hb.elim (fun h ↦ False.elim (hn02 (h ▸ hvb.symm))) (fun h ↦ h ▸ hvb.symm)
  obtain ⟨v₃, hne30, hne31, hne32⟩ : ∃ v₃ : Fin 4, v₃ ≠ v₀ ∧ v₃ ≠ v₁ ∧ v₃ ≠ v₂ := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin 4)) ⊆ {v₀, v₁, v₂} := fun x _ ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton, or_iff_not_imp_left] using hno x
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_insert_le v₁ ({v₂} : Finset (Fin 4)); simp at h1 h2; omega
  have hn03 : ¬ G.Adj v₀ v₃ := fun h ↦ hne31 (h0uniq v₃ h)
  have hn13 : ¬ G.Adj v₁ v₃ := fun h13 ↦
    not_isModule_pair_fin_four hG hne32.symm fun x hx u v hu hv ↦ by
      have hx_eq : x = v₀ ∨ x = v₁ := by
        have hx2 : x ≠ v₂ := fun h ↦ hx (Or.inl h); have hx3 : x ≠ v₃ := fun h ↦ hx (Or.inr h)
        simp only [Fin.ne_iff_vne, Fin.ext_iff] at hne01 hne02 hne12 hne30 hne31 hne32 hx2 hx3 ⊢
        omega
      rcases hx_eq with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        simp [hn02, hn03, h12, h13]
  have h23 : G.Adj v₂ v₃ := by
    obtain ⟨w, h3w⟩ := (exists_adj_and_not_adj_fin_four hG v₃).1
    have hw3 : w ≠ v₃ := (G.ne_of_adj h3w).symm
    have hw0 : w ≠ v₀ := fun h ↦ hn03 (h ▸ h3w.symm)
    have hw1 : w ≠ v₁ := fun h ↦ hn13 (h ▸ h3w.symm)
    have hw2 : w = v₂ := by
      simp only [Fin.ne_iff_vne, Fin.ext_iff] at hne01 hne02 hne12 hne30 hne31 hne32 hw3 hw0 hw1 ⊢
      omega
    exact (hw2 ▸ h3w).symm
  let f : Fin 4 → Fin 4 := ![v₀, v₁, v₂, v₃]
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> dsimp [f] at hab <;> simp_all [Ne.symm]
  exact ⟨(⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩),
    fun {a b} ↦ by
      change G.Adj (f a) (f b) ↔ (pathGraph 4).Adj a b; fin_cases a <;> fin_cases b <;>
        dsimp [f] <;> simp [pathGraph_adj, h01, h12, h23, hn02, hn03, hn13, adj_comm]⟩ :
      pathGraph 4 ≃g G).symm⟩

/-- For any minimal indexed Gallai partition of order `k = 4`, the color-`0` base graph
`B.labelGraph 0` is isomorphic to `pathGraph 4`. -/
theorem TopEdgeLabeling.IsMinimalIndexedGallaiPartition.base_iso_pathGraph_four
    {C : TopEdgeLabeling V κ} {k : ℕ} {block : V → Fin k} {c₀ c₁ : κ}
    {B : TopEdgeLabeling (Fin k) (Fin 2)}
    (hmin : C.IsMinimalIndexedGallaiPartition block c₀ c₁ B) (hk : k = 4) :
    Nonempty (B.labelGraph 0 ≃g pathGraph 4) := by
  subst hk; exact isPrimeGraph_fin_four_iso_pathGraph_four hmin.isPrimeGraph_base

end IndexedGallaiPartitions

/-! ### 4. Concrete Separation Witnesses -/

section SeparationWitnesses

/-- Concrete minimal indexed Gallai partition of order `4` realizing `pathGraph 4` as its base
graph. -/
theorem exists_isMinimalIndexedGallaiPartition_four_pathGraph :
    ∃ (C : TopEdgeLabeling (Fin 4) (Fin 2)) (block : Fin 4 → Fin 4) (c₀ c₁ : Fin 2)
      (B : TopEdgeLabeling (Fin 4) (Fin 2)),
      C.IsMinimalIndexedGallaiPartition block c₀ c₁ B ∧
        Nonempty (B.labelGraph 0 ≃g pathGraph 4) := by
  let C : TopEdgeLabeling (Fin 4) (Fin 2) := (pathGraph 4).toTopEdgeLabeling
  have hP : C.IsIndexedGallaiPartition id 0 1 C :=
    ⟨by decide, Function.surjective_id, fun {u v} huv _ ↦ by
      change C.get u v huv = if C.get u v huv = 0 then 0 else 1
      by_cases h0 : C.get u v huv = 0
      · simp [h0]
      · have h1 : C.get u v huv = 1 :=
          Fin.ext (by have := Fin.is_lt (C.get u v huv); have : (C.get u v huv).val ≠ 0 :=
            fun hv ↦ h0 (Fin.ext hv); omega)
        simp [h1]⟩
  refine ⟨C, id, 0, 1, C, ⟨hP, fun k' hk' block' c₀' c₁' B' hP' ↦ ?_⟩,
    ⟨(toTopEdgeLabeling_labelGraph_compl (pathGraph 4)).symm ▸ pathGraphFourComplIso.symm⟩⟩
  obtain ⟨u, v, huv, heq_blk⟩ := Fintype.exists_ne_map_eq_of_card_lt block' (by simp [hk'])
  have hnot_mod :
      ¬ (pathGraph 4).IsModule (blockFiber block' (block' u) : Set (Fin 4)) := fun hM ↦ by
    rcases isPrimeGraph_pathGraph_four hM with huniv | hsub
    · have hk2 : 2 ≤ k' := hP'.two_le
      let i : Fin k' := if block' u = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi : i ≠ block' u := by
        dsimp [i]; split_ifs with h0
        exacts [h0 ▸ Fin.ne_of_val_ne Nat.one_ne_zero, Ne.symm h0]
      obtain ⟨w, hw⟩ := hP'.surjective i
      have hmem : w ∈ (blockFiber block' (block' u) : Set (Fin 4)) := huniv ▸ Set.mem_univ w
      exact hi (hw.symm.trans (mem_blockFiber.mp (Finset.mem_coe.mp hmem)))
    · exact huv (hsub (mem_blockFiber.mpr rfl) (mem_blockFiber.mpr heq_blk.symm))
  rw [isModule_iff] at hnot_mod; push Not at hnot_mod
  obtain ⟨x, hx, a, b, ha, hb, hadj⟩ := hnot_mod
  rw [Finset.mem_coe, mem_blockFiber] at hx ha hb
  have hxa : x ≠ a := fun h ↦ hx (h ▸ ha); have hxb : x ≠ b := fun h ↦ hx (h ▸ hb)
  have hCeq : C.get x a hxa = C.get x b hxb := by
    rw [hP'.get_eq hxa (ha ▸ hx), hP'.get_eq hxb (hb ▸ hx),
      top_get_congr B' (ha ▸ hx) (hb ▸ hx) rfl (ha.trans hb.symm)]
  simp only [C, toTopEdgeLabeling_get] at hCeq
  rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at hCeq <;> simp_all

/-- Exact weakened Gallai–Ramsey evaluation separating weakened and standard Gallai–Ramsey
numbers: `weakenedGallaiRamseyNumber 3 2 (⊤ : SimpleGraph (Fin 3)) = 3`. -/
theorem weakenedGallaiRamseyNumber_three_two_top_fin_three :
    weakenedGallaiRamseyNumber 3 2 (⊤ : SimpleGraph (Fin 3)) = 3 := by
  apply le_antisymm
  · rw [weakenedGallaiRamseyNumber_le_iff (by decide), isWeakenedGallaiRamsey_top_iff]
    intro C hC; refine ⟨Copy.id _, TopEdgeLabeling.usesAtMostColors_iff.mpr ?_⟩
    let c01 := C.get 0 1 (by decide); let c12 := C.get 1 2 (by decide)
    let c20 := C.get 2 0 (by decide); let S : Finset (Fin 3) := {c01, c12, c20}
    have hScard : S.card ≤ 2 := by
      rcases TopEdgeLabeling.isGallaiColoring_iff.mp hC (by decide : (0 : Fin 3) ≠ 1)
          (by decide : (1 : Fin 3) ≠ 2) (by decide : (2 : Fin 3) ≠ 0) with e1 | e2 | e3
      · rw [show S = {c12, c20} from by ext x; simp [S, c01, c12, e1]]; exact Finset.card_le_two
      · rw [show S = {c01, c20} from by ext x; simp [S, c12, e2]; tauto]; exact Finset.card_le_two
      · rw [show S = {c01, c12} from by ext x; simp [S, c20, e3]; tauto]; exact Finset.card_le_two
    refine ⟨S, hScard, fun u v huv ↦ ?_⟩
    have hmem : ∀ {x y : Fin 3} (h : x ≠ y), C.get x y h ∈ S := fun {x y} h ↦ by
      fin_cases x <;> fin_cases y <;> first
        | exact False.elim (h rfl) | exact Finset.mem_insert_self _ _
        | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        | (rw [EdgeLabeling.get_comm]; first
            | exact Finset.mem_insert_self _ _
            | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            | exact Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    simpa [Copy.coe_id] using hmem huv
  · simpa using card_le_weakenedGallaiRamseyNumber (t := 3) (s := 2) (by decide) (by decide)
      (⊤ : SimpleGraph (Fin 3))

/-- Strict separation witness between weakened and standard Gallai–Ramsey numbers for `K₃`:
`weakenedGallaiRamseyNumber 3 2 (⊤ : SimpleGraph (Fin 3)) <
  gallaiRamseyNumber 3 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3))`. -/
theorem weakenedGallaiRamseyNumber_lt_gallaiRamseyNumber_top_fin_three :
    weakenedGallaiRamseyNumber 3 2 (⊤ : SimpleGraph (Fin 3)) <
      gallaiRamseyNumber 3 (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  rw [weakenedGallaiRamseyNumber_three_two_top_fin_three,
    lt_gallaiRamseyNumber_iff (by decide : 1 ≤ 3), isGallaiRamsey_top_fin_three_iff]
  push Not
  let C : TopEdgeLabeling (Fin 3) (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then 1 else 0)
      (fun u v _ ↦ by fin_cases u <;> fin_cases v <;> decide)
  refine ⟨C, TopEdgeLabeling.isGallaiColoring_iff.mpr fun {x y z} hxy hyz hzx ↦ ?_,
    fun i ↦ ⟨fun g ↦ ?_⟩⟩
  · simp only [C, EdgeLabeling.get_mk]
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      first | exact absurd rfl hxy | exact absurd rfl hyz | exact absurd rfl hzx | decide
  · have hbij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, rfl⟩
    obtain ⟨u₀, hu₀⟩ := hbij.2 0; obtain ⟨u₁, hu₁⟩ := hbij.2 1; obtain ⟨u₂, hu₂⟩ := hbij.2 2
    have h01 : (⊤ : SimpleGraph (Fin 3)).Adj u₀ u₁ :=
      fun h ↦ absurd (hu₀ ▸ hu₁ ▸ congrArg g h) (by decide)
    have h02 : (⊤ : SimpleGraph (Fin 3)).Adj u₀ u₂ :=
      fun h ↦ absurd (hu₀ ▸ hu₂ ▸ congrArg g h) (by decide)
    obtain ⟨_, hc01⟩ := (TopEdgeLabeling.labelGraph_adj (g u₀) (g u₁)).mp (g.toHom.map_adj h01)
    obtain ⟨_, hc02⟩ := (TopEdgeLabeling.labelGraph_adj (g u₀) (g u₂)).mp (g.toHom.map_adj h02)
    have hc1 : C.get 0 1 (by decide) = i := by simpa [hu₀, hu₁] using hc01
    have hc2 : C.get 0 2 (by decide) = i := by simpa [hu₀, hu₂] using hc02
    exact absurd ((rfl : C.get 0 1 (by decide) = 1).symm.trans
      (hc1.trans (hc2.symm.trans (rfl : C.get 0 2 (by decide) = 0)))) (by decide)

end SeparationWitnesses

end SimpleGraph
