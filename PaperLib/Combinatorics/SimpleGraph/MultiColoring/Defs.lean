module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.Kneser

/-!
# Proper Multi-Colorings, `(n, k)`-Colorability, and Multi-Chromatic Numbers

This module develops proper `k`-multi-colorings (`SimpleGraph.MultiColoring`), `(n, k)`-colorability
(`SimpleGraph.MultiColorable`), and the `k`-th multi-chromatic number
(`SimpleGraph.multiChromaticNumber`, $\chi_k(G)$) on canonical Mathlib `SimpleGraph` carriers:

1. **Proper `k`-multi-colorings**: `SimpleGraph.MultiColoring G α k` assigning a `k`-element
   `Finset α` to each vertex so adjacent vertices receive disjoint color sets, coerced to
   `V → Finset α` via `FunLike`, together with color classes (`MultiColoring.colorClass`,
   `MultiColoring.colorClassFinset`), the double-counting identity
   `MultiColoring.sum_card_colorClassFinset`, functorial pullback/recoloring, disjoint palette sums,
   subset restriction, and canonical equivalences with `SimpleGraph.Coloring` at `k = 1` and with
   homomorphisms into `SimpleGraph.kneserGraph α k` for `1 ≤ k`.
2. **`(n, k)`-colorability**: `SimpleGraph.MultiColorable G n k`, palette monotonicity, pullback
   along homomorphisms and graph isomorphisms, boundary cases (`k = 0`, `IsEmpty V`, `k = 1`),
   Kneser homomorphism characterization (`1 ≤ k`), subadditivity (`MultiColorable.add`,
   `MultiColorable.nsmul`), edge lower bound `2 * k ≤ n`, bipartite `(2 * k, k)`-colorability, and
   characterization via `n`-colorability of the lexicographic product
   `G.lexProd (⊤ : SimpleGraph (Fin k))`.
3. **`k`-th multi-chromatic number**: `SimpleGraph.multiChromaticNumber G k` on `[Finite V]`,
   attainability and order characterizations, values on `k = 0`, empty graphs, edgeless graphs `⊥`,
   and complete graphs `⊤`, agreement with `SimpleGraph.chromaticNumber` at `k = 1` and via
   `G.lexProd (⊤ : SimpleGraph (Fin k))`, subadditivity, exact additivity on
   `SimpleGraph.completeJoin`, independence number of `G.lexProd (⊤ : SimpleGraph (Fin k))` for
   `1 ≤ k`, fractional independence lower bounds (`card_mul_le_multiChromaticNumber_mul_indepNum`,
   `div_indepNum_le_multiChromaticNumber_rat`), and exact value `2 * k` on bipartite graphs with an
   edge.
4. **Nontrivial benchmark and guard witnesses**: sharpness witnesses at `k = 0` for
   `multiColorable_iff_nonempty_hom_kneserGraph` and `indepNum_lexProd_top`, and the exact odd-cycle
   benchmark `(cycleGraph 5).multiChromaticNumber 2 = 5`.

## Main declarations

- **Multi-colorings**: `SimpleGraph.MultiColoring`, `SimpleGraph.instFunLikeMultiColoring`,
  `SimpleGraph.MultiColoring.colorClass`, `SimpleGraph.MultiColoring.isIndepSet_colorClass`,
  `SimpleGraph.MultiColoring.colorClassFinset`,
  `SimpleGraph.MultiColoring.card_colorClassFinset_le_indepNum`,
  `SimpleGraph.MultiColoring.sum_card_colorClassFinset`, `SimpleGraph.MultiColoring.comap`,
  `SimpleGraph.MultiColoring.recolorOfEmbedding`, `SimpleGraph.MultiColoring.recolorOfEquiv`,
  `SimpleGraph.MultiColoring.disjointSum`, `SimpleGraph.MultiColoring.ofSubset`,
  `SimpleGraph.MultiColoring.oneEquivColoring`, `SimpleGraph.MultiColoring.equivHomKneserGraph`.
- **`(n, k)`-colorability**: `SimpleGraph.MultiColorable`, `SimpleGraph.MultiColorable.mono_colors`,
  `SimpleGraph.MultiColorable.of_hom`, `SimpleGraph.Iso.multiColorable_iff`,
  `SimpleGraph.multiColorable_zero_right`, `SimpleGraph.multiColorable_of_isEmpty`,
  `SimpleGraph.multiColorable_one_iff`, `SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph`,
  `SimpleGraph.kneserGraph_multiColorable_self`, `SimpleGraph.MultiColorable.add`,
  `SimpleGraph.MultiColorable.nsmul`, `SimpleGraph.two_mul_le_of_adj_of_multiColorable`,
  `SimpleGraph.multiColorable_two_mul_of_colorable_two`,
  `SimpleGraph.multiColorable_iff_colorable_lexProd_top`.
- **Multi-chromatic number**: `SimpleGraph.multiChromaticNumber`,
  `SimpleGraph.multiColorable_mul_card`, `SimpleGraph.multiChromaticNumber_spec`,
  `SimpleGraph.multiChromaticNumber_le`, `SimpleGraph.multiChromaticNumber_le_iff`,
  `SimpleGraph.le_multiChromaticNumber_iff`, `SimpleGraph.multiChromaticNumber_eq_iff`,
  `SimpleGraph.multiChromaticNumber_zero`, `SimpleGraph.multiChromaticNumber_of_isEmpty`,
  `SimpleGraph.multiChromaticNumber_bot_of_nonempty`, `SimpleGraph.multiChromaticNumber_top`,
  `SimpleGraph.coe_multiChromaticNumber_one`, `SimpleGraph.multiChromaticNumber_mono_of_hom`,
  `SimpleGraph.Iso.multiChromaticNumber_eq`, `SimpleGraph.multiChromaticNumber_add_le`,
  `SimpleGraph.multiChromaticNumber_nsmul_le`, `SimpleGraph.multiChromaticNumber_completeJoin`,
  `SimpleGraph.coe_multiChromaticNumber_eq_chromaticNumber_lexProd_top`,
  `SimpleGraph.indepNum_lexProd_top`,
  `SimpleGraph.card_mul_le_multiChromaticNumber_mul_indepNum`,
  `SimpleGraph.div_indepNum_le_multiChromaticNumber_rat`,
  `SimpleGraph.multiChromaticNumber_eq_two_mul_of_bipartite`.
- **Benchmark & guard witnesses**: `SimpleGraph.multiColorable_zero_not_hom_kneserGraph`,
  `SimpleGraph.indepNum_lexProd_top_zero_guard`,
  `SimpleGraph.multiChromaticNumber_cycleGraph_five_two`.

## References

* Jan van den Heuvel, Xinyi Xu, *Multi-Colouring of Kneser Graphs: Notes on Stahl's Conjecture*,
  arXiv:2407.05730 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Proper `k`-Multi-Colorings -/

/-- A proper `k`-multi-coloring of a simple graph `G` with colors from `α`: each vertex `v : V`
receives a `k`-element finite subset `colorSet v : Finset α`, and adjacent vertices receive
disjoint color sets. -/
@[ext]
structure MultiColoring {V : Type*} (G : SimpleGraph V) (α : Type*) (k : ℕ) where
  /-- The `k`-element finite set of colors assigned to each vertex. -/
  colorSet : V → Finset α
  /-- Every vertex receives a color set of cardinality `k`. -/
  card_colorSet : ∀ v : V, (colorSet v).card = k
  /-- Adjacent vertices receive disjoint color sets. -/
  disjoint_of_adj : ∀ {u v : V}, G.Adj u v → Disjoint (colorSet u) (colorSet v)

/-- Coercion of a `k`-multi-coloring `C : G.MultiColoring α k` to a map `V → Finset α`. -/
instance instFunLikeMultiColoring {V : Type*} {G : SimpleGraph V} {α : Type*} {k : ℕ} :
    FunLike (G.MultiColoring α k) V (Finset α) where
  coe C := C.colorSet
  coe_injective C₁ C₂ h := by cases C₁; cases C₂; congr

namespace MultiColoring

section Basic

variable {V V' α β : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {k : ℕ}

@[simp]
theorem colorSet_eq_coe (C : G.MultiColoring α k) : C.colorSet = ⇑C := rfl

@[simp]
theorem coe_mk (colorSet : V → Finset α) (hcard : ∀ v : V, (colorSet v).card = k)
    (hdisj : ∀ {u v : V}, G.Adj u v → Disjoint (colorSet u) (colorSet v)) :
    ⇑(MultiColoring.mk colorSet hcard hdisj : G.MultiColoring α k) = colorSet := rfl

@[simp, grind =]
theorem card_apply (C : G.MultiColoring α k) (v : V) : (C v).card = k :=
  C.card_colorSet v

/-- Adjacent vertices receive disjoint color sets under a proper `k`-multi-coloring. -/
theorem disjoint {u v : V} (C : G.MultiColoring α k) (h : G.Adj u v) : Disjoint (C u) (C v) :=
  C.disjoint_of_adj h

/-- The color class of `a : α` under `C`: the set of vertices whose assigned color set contains
`a`. -/
def colorClass (C : G.MultiColoring α k) (a : α) : Set V :=
  {v : V | a ∈ C v}

/-- Definitional unfolding of `SimpleGraph.MultiColoring.colorClass`. -/
theorem colorClass_def (C : G.MultiColoring α k) (a : α) :
    C.colorClass a = {v : V | a ∈ C v} := rfl

@[simp, grind =]
theorem mem_colorClass_iff {C : G.MultiColoring α k} {a : α} {v : V} :
    v ∈ C.colorClass a ↔ a ∈ C v := Iff.rfl

/-- Every color class of a proper multi-coloring is an independent set in `G`. -/
theorem isIndepSet_colorClass (C : G.MultiColoring α k) (a : α) :
    G.IsIndepSet (C.colorClass a) :=
  fun _ hu _ hv _ hadj ↦ Finset.disjoint_left.mp (C.disjoint hadj) hu hv

/-- The finite color class of `a : α` under `C` on a finite vertex type `V`. -/
def colorClassFinset [Fintype V] [DecidableEq α] (C : G.MultiColoring α k) (a : α) : Finset V :=
  Finset.univ.filter (fun v ↦ a ∈ C v)

/-- Definitional unfolding of `SimpleGraph.MultiColoring.colorClassFinset`. -/
theorem colorClassFinset_def [Fintype V] [DecidableEq α] (C : G.MultiColoring α k) (a : α) :
    C.colorClassFinset a = Finset.univ.filter (fun v ↦ a ∈ C v) := rfl

@[simp, grind =]
theorem mem_colorClassFinset_iff [Fintype V] [DecidableEq α] {C : G.MultiColoring α k}
    {a : α} {v : V} : v ∈ C.colorClassFinset a ↔ a ∈ C v := by
  simp [colorClassFinset]

@[simp]
theorem coe_colorClassFinset [Fintype V] [DecidableEq α] (C : G.MultiColoring α k) (a : α) :
    (C.colorClassFinset a : Set V) = C.colorClass a := by
  ext v; simp

/-- Every finite color class `C.colorClassFinset a` is an independent set in `G`. -/
theorem isIndepSet_colorClassFinset [Fintype V] [DecidableEq α] (C : G.MultiColoring α k)
    (a : α) : G.IsIndepSet (C.colorClassFinset a : Set V) := by
  rw [coe_colorClassFinset]
  exact C.isIndepSet_colorClass a

/-- Each finite color class has cardinality at most `G.indepNum`. -/
theorem card_colorClassFinset_le_indepNum [Fintype V] [DecidableEq α] (C : G.MultiColoring α k)
    (a : α) : (C.colorClassFinset a).card ≤ G.indepNum :=
  (C.isIndepSet_colorClassFinset a).card_le_indepNum

/-- Double-counting identity for finite multi-colorings: the sum of color-class cardinalities over
all colors `a : α` equals `Fintype.card V * k`. -/
theorem sum_card_colorClassFinset [Fintype V] [Fintype α] [DecidableEq α]
    (C : G.MultiColoring α k) :
    ∑ a : α, (C.colorClassFinset a).card = Fintype.card V * k := by
  calc
    ∑ a : α, (C.colorClassFinset a).card
      = ∑ a : α, ∑ v : V, if a ∈ C v then 1 else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [colorClassFinset_def, Finset.card_filter]
    _ = ∑ v : V, ∑ a : α, if a ∈ C v then 1 else 0 := Finset.sum_comm
    _ = ∑ v : V, (C v).card := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.card_filter]
          congr 1
          ext a
          simp
    _ = ∑ _v : V, k := Finset.sum_congr rfl fun v _ ↦ C.card_apply v
    _ = Fintype.card V * k := by simp

/-- Pullback of a `k`-multi-coloring along a graph homomorphism `f : G →g G'`. -/
def comap (C : G'.MultiColoring α k) (f : G →g G') : G.MultiColoring α k where
  colorSet v := C (f v)
  card_colorSet v := C.card_apply (f v)
  disjoint_of_adj h := C.disjoint (f.map_adj h)

@[simp, grind =]
theorem comap_apply (C : G'.MultiColoring α k) (f : G →g G') (v : V) :
    C.comap f v = C (f v) := rfl

/-- Pushforward of a `k`-multi-coloring along an injection `e : α ↪ β` of color palettes. -/
def recolorOfEmbedding (C : G.MultiColoring α k) (e : α ↪ β) : G.MultiColoring β k where
  colorSet v := (C v).map e
  card_colorSet v := by rw [Finset.card_map, C.card_apply]
  disjoint_of_adj h := Finset.disjoint_left.mpr fun _ hb₁ hb₂ ↦ by
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp hb₁
    obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_map.mp hb₂
    exact Finset.disjoint_left.mp (C.disjoint h) ha₁ (e.injective heq ▸ ha₂)

@[simp, grind =]
theorem recolorOfEmbedding_apply (C : G.MultiColoring α k) (e : α ↪ β) (v : V) :
    C.recolorOfEmbedding e v = (C v).map e := rfl

/-- Equivalence of `k`-multi-colorings induced by a bijection `e : α ≃ β` of color palettes. -/
def recolorOfEquiv (e : α ≃ β) : G.MultiColoring α k ≃ G.MultiColoring β k where
  toFun C := C.recolorOfEmbedding e.toEmbedding
  invFun C := C.recolorOfEmbedding e.symm.toEmbedding
  left_inv C := by ext v a; simp
  right_inv C := by ext v b; simp

@[simp, grind =]
theorem recolorOfEquiv_apply (e : α ≃ β) (C : G.MultiColoring α k) (v : V) :
    recolorOfEquiv e C v = (C v).map e.toEmbedding := rfl

@[simp]
theorem recolorOfEquiv_symm (e : α ≃ β) :
    (recolorOfEquiv (G := G) (k := k) e).symm = recolorOfEquiv e.symm := rfl

/-- Disjoint palette sum of a `k₁`-multi-coloring in `α` and a `k₂`-multi-coloring in `β`,
producing a `(k₁ + k₂)`-multi-coloring in `α ⊕ β` via `Finset.disjSum`. -/
def disjointSum {k₁ k₂ : ℕ} (C₁ : G.MultiColoring α k₁) (C₂ : G.MultiColoring β k₂) :
    G.MultiColoring (α ⊕ β) (k₁ + k₂) where
  colorSet v := (C₁ v).disjSum (C₂ v)
  card_colorSet v := by rw [Finset.card_disjSum, C₁.card_apply, C₂.card_apply]
  disjoint_of_adj h := by
    refine Finset.disjoint_left.mpr ?_
    rintro (a | b) h₁ h₂
    · exact Finset.disjoint_left.mp (C₁.disjoint h)
        (Finset.inl_mem_disjSum.mp h₁) (Finset.inl_mem_disjSum.mp h₂)
    · exact Finset.disjoint_left.mp (C₂.disjoint h)
        (Finset.inr_mem_disjSum.mp h₁) (Finset.inr_mem_disjSum.mp h₂)

@[simp, grind =]
theorem disjointSum_apply {k₁ k₂ : ℕ} (C₁ : G.MultiColoring α k₁) (C₂ : G.MultiColoring β k₂)
    (v : V) : C₁.disjointSum C₂ v = (C₁ v).disjSum (C₂ v) := rfl

/-- Restricting each vertex's color set `C v` to a `k'`-element subset `S v ⊆ C v` produces a
proper `k'`-multi-coloring. -/
def ofSubset {k' : ℕ} (C : G.MultiColoring α k) (S : V → Finset α)
    (hsub : ∀ v, S v ⊆ C v) (hcard : ∀ v, (S v).card = k') : G.MultiColoring α k' where
  colorSet := S
  card_colorSet := hcard
  disjoint_of_adj {u v} h := (C.disjoint h).mono (hsub u) (hsub v)

@[simp, grind =]
theorem ofSubset_apply {k' : ℕ} (C : G.MultiColoring α k) (S : V → Finset α)
    (hsub : ∀ v, S v ⊆ C v) (hcard : ∀ v, (S v).card = k') (v : V) :
    C.ofSubset S hsub hcard v = S v := rfl

/-- Canonical equivalence between `1`-multi-colorings `G.MultiColoring α 1` and ordinary proper
colorings `G.Coloring α`. -/
noncomputable def oneEquivColoring (G : SimpleGraph V) (α : Type*) :
    G.MultiColoring α 1 ≃ G.Coloring α where
  toFun C := Coloring.mk (fun v ↦ (Finset.card_eq_one.mp (C.card_apply v)).choose) fun {u v} h ↦ by
    have hu := (Finset.card_eq_one.mp (C.card_apply u)).choose_spec
    have hv := (Finset.card_eq_one.mp (C.card_apply v)).choose_spec
    have hdisj := C.disjoint h
    rw [hu, hv] at hdisj
    exact Finset.disjoint_singleton.mp hdisj
  invFun C :=
    { colorSet := fun v ↦ {C v}
      card_colorSet := fun v ↦ Finset.card_singleton (C v)
      disjoint_of_adj := fun h ↦ Finset.disjoint_singleton.mpr (C.valid h) }
  left_inv C := MultiColoring.ext <| funext fun v ↦
    (Finset.card_eq_one.mp (C.card_apply v)).choose_spec.symm
  right_inv C := RelHom.ext fun v ↦ Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton (C v))).choose_spec.symm

@[simp]
theorem oneEquivColoring_symm_apply (C : G.Coloring α) (v : V) :
    (oneEquivColoring G α).symm C v = {C v} := rfl

/-- For `1 ≤ k`, proper `k`-multi-colorings `G.MultiColoring α k` correspond bijectively to graph
homomorphisms `G →g kneserGraph α k`. -/
def equivHomKneserGraph (G : SimpleGraph V) (α : Type*) {k : ℕ} (hk : 1 ≤ k) :
    G.MultiColoring α k ≃ (G →g kneserGraph α k) where
  toFun C :=
    { toFun := fun v ↦ ⟨C v, C.card_apply v⟩
      map_rel' := fun h ↦ (kneserGraph_adj_iff_disjoint hk _ _).mpr (C.disjoint h) }
  invFun f :=
    { colorSet := fun v ↦ (f v).val
      card_colorSet := fun v ↦ (f v).property
      disjoint_of_adj := fun h ↦ ((kneserGraph_adj k _ _).mp (f.map_adj h)).2 }
  left_inv _ := MultiColoring.ext rfl
  right_inv _ := RelHom.ext fun _ ↦ Subtype.ext rfl

@[simp, grind =]
theorem equivHomKneserGraph_apply_val {k : ℕ} (hk : 1 ≤ k) (C : G.MultiColoring α k) (v : V) :
    (equivHomKneserGraph G α hk C v).val = C v := rfl

@[simp, grind =]
theorem equivHomKneserGraph_symm_apply {k : ℕ} (hk : 1 ≤ k) (f : G →g kneserGraph α k) (v : V) :
    (equivHomKneserGraph G α hk).symm f v = (f v).val := rfl

end Basic

end MultiColoring

/-! ### 2. `(n, k)`-Colorability -/

section MultiColorable

variable {V V' : Type*}

/-- A simple graph `G` is `(n, k)`-colorable (`G.MultiColorable n k`) if it admits a proper
`k`-multi-coloring with colors in `Fin n`. -/
def MultiColorable (G : SimpleGraph V) (n k : ℕ) : Prop :=
  Nonempty (G.MultiColoring (Fin n) k)

/-- Definitional unfolding of `SimpleGraph.MultiColorable`. -/
theorem multiColorable_def (G : SimpleGraph V) (n k : ℕ) :
    G.MultiColorable n k = Nonempty (G.MultiColoring (Fin n) k) := rfl

@[grind =]
theorem multiColorable_iff {G : SimpleGraph V} {n k : ℕ} :
    G.MultiColorable n k ↔ Nonempty (G.MultiColoring (Fin n) k) := Iff.rfl

/-- Monotonicity of `(n, k)`-colorability in the palette size `n`. -/
theorem MultiColorable.mono_colors {G : SimpleGraph V} {n m k : ℕ} (h : n ≤ m)
    (hc : G.MultiColorable n k) : G.MultiColorable m k :=
  let ⟨C⟩ := hc; ⟨C.recolorOfEmbedding (Fin.castLEEmb h)⟩

/-- Pullback of `(n, k)`-colorability along a graph homomorphism `f : G →g G'`. -/
theorem MultiColorable.of_hom {G : SimpleGraph V} {G' : SimpleGraph V'} {n k : ℕ}
    (f : G →g G') (h : G'.MultiColorable n k) : G.MultiColorable n k :=
  let ⟨C⟩ := h; ⟨C.comap f⟩

/-- Graph isomorphisms preserve and reflect `(n, k)`-colorability. -/
theorem Iso.multiColorable_iff {G : SimpleGraph V} {G' : SimpleGraph V'} (e : G ≃g G')
    {n k : ℕ} : G.MultiColorable n k ↔ G'.MultiColorable n k :=
  ⟨fun h ↦ h.of_hom e.symm.toHom, fun h ↦ h.of_hom e.toHom⟩

/-- Every simple graph is `(n, 0)`-colorable via the empty color set at each vertex. -/
@[simp]
theorem multiColorable_zero_right (G : SimpleGraph V) (n : ℕ) : G.MultiColorable n 0 :=
  ⟨⟨fun _ ↦ ∅, fun _ ↦ Finset.card_empty, fun _ ↦ Finset.disjoint_empty_left _⟩⟩

/-- Every simple graph on an empty vertex type is `(n, k)`-colorable for all `n` and `k`. -/
theorem multiColorable_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (n k : ℕ) :
    G.MultiColorable n k :=
  ⟨⟨isEmptyElim, fun v ↦ isEmptyElim v, fun {u _} _ ↦ isEmptyElim u⟩⟩

/-- `(n, 1)`-colorability coincides with ordinary `n`-colorability. -/
@[simp]
theorem multiColorable_one_iff (G : SimpleGraph V) (n : ℕ) :
    G.MultiColorable n 1 ↔ G.Colorable n :=
  (MultiColoring.oneEquivColoring G (Fin n)).nonempty_congr

/-- For `1 ≤ k`, `G` is `(n, k)`-colorable if and only if there is a graph homomorphism from `G`
into the Kneser graph `kneserGraph (Fin n) k`. -/
theorem multiColorable_iff_nonempty_hom_kneserGraph {G : SimpleGraph V} {n k : ℕ} (hk : 1 ≤ k) :
    G.MultiColorable n k ↔ Nonempty (G →g kneserGraph (Fin n) k) :=
  (MultiColoring.equivHomKneserGraph G (Fin n) hk).nonempty_congr

/-- The Kneser graph `kneserGraph (Fin n) k` is tautologically `(n, k)`-colorable for all
`n, k : ℕ`. -/
theorem kneserGraph_multiColorable_self (n k : ℕ) :
    (kneserGraph (Fin n) k).MultiColorable n k :=
  ⟨⟨Subtype.val, Subtype.prop, fun h ↦ ((kneserGraph_adj k _ _).mp h).2⟩⟩

/-- Subadditivity of multi-colorability: combining an `(n₁, k₁)`-coloring and an
`(n₂, k₂)`-coloring on disjoint palette blocks yields an `(n₁ + n₂, k₁ + k₂)`-coloring. -/
theorem MultiColorable.add {G : SimpleGraph V} {n₁ k₁ n₂ k₂ : ℕ}
    (h₁ : G.MultiColorable n₁ k₁) (h₂ : G.MultiColorable n₂ k₂) :
    G.MultiColorable (n₁ + n₂) (k₁ + k₂) :=
  let ⟨C₁⟩ := h₁; let ⟨C₂⟩ := h₂
  ⟨MultiColoring.recolorOfEquiv finSumFinEquiv (C₁.disjointSum C₂)⟩

/-- Iterated disjoint sum: if `G` is `(n, k)`-colorable, then `G` is `(q * n, q * k)`-colorable
for every `q : ℕ`. -/
theorem MultiColorable.nsmul {G : SimpleGraph V} {n k : ℕ} (q : ℕ) (h : G.MultiColorable n k) :
    G.MultiColorable (q * n) (q * k) := by
  induction q with
  | zero => simp
  | succ q ih => simpa [Nat.add_mul] using ih.add h

/-- Any `(n, k)`-colorable graph containing at least one edge satisfies `2 * k ≤ n`. -/
theorem two_mul_le_of_adj_of_multiColorable {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    {n k : ℕ} (h : G.MultiColorable n k) : 2 * k ≤ n := by
  obtain ⟨C⟩ := h
  have hcard : (C u ∪ C v).card = 2 * k := by
    rw [Finset.card_union_of_disjoint (C.disjoint hadj), C.card_apply, C.card_apply, two_mul]
  have hle : (C u ∪ C v).card ≤ n := by
    simpa using (C u ∪ C v).card_le_univ
  omega

/-- Every `2`-colorable graph is `(2 * k, k)`-colorable for all `k : ℕ`. -/
theorem multiColorable_two_mul_of_colorable_two {G : SimpleGraph V} (hG : G.Colorable 2)
    (k : ℕ) : G.MultiColorable (2 * k) k := by
  simpa [Nat.mul_comm] using ((G.multiColorable_one_iff 2).mpr hG).nsmul k

/-- `G` is `(n, k)`-colorable if and only if the lexicographic product
`G.lexProd (⊤ : SimpleGraph (Fin k))` is `n`-colorable. -/
theorem multiColorable_iff_colorable_lexProd_top (G : SimpleGraph V) (n k : ℕ) :
    G.MultiColorable n k ↔ (G.lexProd (⊤ : SimpleGraph (Fin k))).Colorable n := by
  constructor
  · rintro ⟨C⟩
    have heqv : ∀ v : V, Fin k ≃ C v := fun v ↦
      Fintype.equivOfCardEq (by simp [C.card_apply v])
    refine ⟨Coloring.mk (fun p ↦ (heqv p.1 p.2).val) fun {x y} hadj heq ↦ ?_⟩
    rcases x with ⟨u₁, i₁⟩; rcases y with ⟨u₂, i₂⟩
    rcases lexProd_adj.mp hadj with hG | ⟨hfst, hsnd⟩
    · exact Finset.disjoint_left.mp (C.disjoint hG) (heqv u₁ i₁).property (heq ▸
        (heqv u₂ i₂).property)
    · dsimp only at hfst hsnd heq
      subst hfst
      exact hsnd ((heqv u₁).injective (Subtype.ext heq))
  · rintro ⟨c⟩
    let emb (v : V) : Fin k ↪ Fin n :=
      ⟨fun i ↦ c (v, i), fun i j hij ↦ by
        dsimp only at hij
        by_contra hne
        have hadj : (G.lexProd (⊤ : SimpleGraph (Fin k))).Adj (v, i) (v, j) := Or.inr ⟨rfl, hne⟩
        exact c.valid hadj hij⟩
    refine ⟨⟨fun v ↦ Finset.univ.map (emb v), fun _ ↦ by simp, fun {u v} hadj ↦ ?_⟩⟩
    refine Finset.disjoint_left.mpr fun _ ha₁ ha₂ ↦ ?_
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha₁
    obtain ⟨j, _, heq⟩ := Finset.mem_map.mp ha₂
    exact c.valid (lexProd_adj.mpr (Or.inl hadj)) heq.symm

end MultiColorable

/-! ### 3. The `k`-th Multi-Chromatic Number -/

section MultiChromaticNumber

variable {V W : Type*}

/-- The `k`-th multi-chromatic number $\chi_k(G)$ of a finite simple graph `G`: the smallest
natural number `n` such that `G` is `(n, k)`-colorable. -/
@[nolint unusedArguments]
noncomputable def multiChromaticNumber (G : SimpleGraph V) [Finite V] (k : ℕ) : ℕ :=
  sInf {n : ℕ | G.MultiColorable n k}

/-- Definitional unfolding of `SimpleGraph.multiChromaticNumber`. -/
theorem multiChromaticNumber_def (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.multiChromaticNumber k = sInf {n : ℕ | G.MultiColorable n k} := rfl

/-- Every finite simple graph `G` on `V` is `(k * Fintype.card V, k)`-colorable by assigning
pairwise disjoint `k`-element color blocks indexed by `Fintype.equivFin V`. -/
theorem multiColorable_mul_card [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.MultiColorable (k * Fintype.card V) k := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb (v : V) : Fin k ↪ Fin (k * Fintype.card V) :=
    ⟨fun j ↦ finProdFinEquiv (j, e v), fun j₁ j₂ h ↦
      (Prod.mk.inj (finProdFinEquiv.injective h)).1⟩
  refine ⟨⟨fun v ↦ Finset.univ.map (emb v), fun _ ↦ by simp, fun {u v} hadj ↦ ?_⟩⟩
  refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
  obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨j₂, _, heq⟩ := Finset.mem_map.mp hx₂
  have huv : e v = e u := (Prod.mk.inj (finProdFinEquiv.injective heq)).2
  exact G.ne_of_adj hadj (e.injective huv.symm)

/-- Every finite simple graph `G` is `(G.multiChromaticNumber k, k)`-colorable. -/
theorem multiChromaticNumber_spec (G : SimpleGraph V) [Finite V] (k : ℕ) :
    G.MultiColorable (G.multiChromaticNumber k) k := by
  let _ : Fintype V := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {n : ℕ | G.MultiColorable n k})
    ⟨k * Fintype.card V, G.multiColorable_mul_card k⟩

/-- If `G` is `(n, k)`-colorable, then `G.multiChromaticNumber k ≤ n`. -/
theorem multiChromaticNumber_le {G : SimpleGraph V} [Finite V] {n k : ℕ}
    (h : G.MultiColorable n k) : G.multiChromaticNumber k ≤ n :=
  Nat.sInf_le h

@[simp, grind =]
theorem multiChromaticNumber_le_iff {G : SimpleGraph V} [Finite V] {n k : ℕ} :
    G.multiChromaticNumber k ≤ n ↔ G.MultiColorable n k :=
  ⟨fun h ↦ (G.multiChromaticNumber_spec k).mono_colors h, multiChromaticNumber_le⟩

/-- `n ≤ G.multiChromaticNumber k` holds if and only if `G` is not `(m, k)`-colorable for any
`m < n`. -/
theorem le_multiChromaticNumber_iff {G : SimpleGraph V} [Finite V] {n k : ℕ} :
    n ≤ G.multiChromaticNumber k ↔ ∀ m < n, ¬ G.MultiColorable m k :=
  ⟨fun hn _ hm hmc ↦ absurd (multiChromaticNumber_le hmc) (not_le_of_gt (hm.trans_le hn)),
    fun h ↦ not_lt.mp fun hlt ↦ h _ hlt (G.multiChromaticNumber_spec k)⟩

/-- Exact characterization of `G.multiChromaticNumber k = n` by `(n, k)`-colorability together
with non-`(m, k)`-colorability for all `m < n`. -/
theorem multiChromaticNumber_eq_iff {G : SimpleGraph V} [Finite V] {n k : ℕ} :
    G.multiChromaticNumber k = n ↔ G.MultiColorable n k ∧ ∀ m < n, ¬ G.MultiColorable m k := by
  rw [le_antisymm_iff, multiChromaticNumber_le_iff, le_multiChromaticNumber_iff]

/-- The `0`-th multi-chromatic number of any finite graph is `0`. -/
@[simp]
theorem multiChromaticNumber_zero (G : SimpleGraph V) [Finite V] :
    G.multiChromaticNumber 0 = 0 :=
  Nat.eq_zero_of_le_zero (multiChromaticNumber_le (G.multiColorable_zero_right 0))

/-- Every graph on an empty vertex type has `k`-th multi-chromatic number `0`. -/
@[simp]
theorem multiChromaticNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    G.multiChromaticNumber k = 0 :=
  Nat.eq_zero_of_le_zero (multiChromaticNumber_le (G.multiColorable_of_isEmpty 0 k))

/-- On a nonempty finite vertex type, the edgeless graph `⊥` has `k`-th multi-chromatic number
`k`. -/
@[simp]
theorem multiChromaticNumber_bot_of_nonempty [Finite V] [Nonempty V] (k : ℕ) :
    (⊥ : SimpleGraph V).multiChromaticNumber k = k := by
  refine le_antisymm ?_ (le_multiChromaticNumber_iff.mpr fun m hm ⟨C⟩ ↦ ?_)
  · exact multiChromaticNumber_le ⟨⟨fun _ ↦ Finset.univ, fun _ ↦ by simp, fun h ↦ h.elim⟩⟩
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hle : k ≤ m := by
      simpa [C.card_apply v₀] using (C v₀).card_le_univ
    omega

/-- On a finite vertex type `V`, the complete graph `⊤` has `k`-th multi-chromatic number
`k * Fintype.card V`. -/
@[simp]
theorem multiChromaticNumber_top [Fintype V] (k : ℕ) :
    (⊤ : SimpleGraph V).multiChromaticNumber k = k * Fintype.card V := by
  refine le_antisymm (multiChromaticNumber_le ((⊤ : SimpleGraph V).multiColorable_mul_card k))
    (le_multiChromaticNumber_iff.mpr fun m hm ⟨C⟩ ↦ ?_)
  have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V) C :=
    fun _ _ _ _ hne ↦ C.disjoint hne
  have hcard : (Finset.univ.biUnion C).card = k * Fintype.card V := by
    rw [Finset.card_biUnion hpw]
    calc
      ∑ v : V, (C v).card = ∑ _v : V, k := Finset.sum_congr rfl fun v _ ↦ C.card_apply v
      _ = k * Fintype.card V := by simp [Nat.mul_comm]
  have hle : (Finset.univ.biUnion C).card ≤ m := by
    simpa using (Finset.univ.biUnion C).card_le_univ
  omega

/-- For any finite simple graph `G`, `(G.multiChromaticNumber 1 : ℕ∞) = G.chromaticNumber`. -/
@[simp]
theorem coe_multiChromaticNumber_one (G : SimpleGraph V) [Finite V] :
    (G.multiChromaticNumber 1 : ℕ∞) = G.chromaticNumber := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [G.colorable_of_fintype.chromaticNumber_eq_sInf, multiChromaticNumber_def]
  congr 2
  ext n
  exact G.multiColorable_one_iff n

/-- A graph homomorphism `f : G →g G'` between finite graphs satisfies
`G.multiChromaticNumber k ≤ G'.multiChromaticNumber k`. -/
theorem multiChromaticNumber_mono_of_hom [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (f : G →g G') (k : ℕ) :
    G.multiChromaticNumber k ≤ G'.multiChromaticNumber k :=
  multiChromaticNumber_le ((G'.multiChromaticNumber_spec k).of_hom f)

/-- Graph isomorphisms preserve the `k`-th multi-chromatic number. -/
theorem Iso.multiChromaticNumber_eq [Finite V] [Finite W]
    {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (k : ℕ) :
    G.multiChromaticNumber k = G'.multiChromaticNumber k :=
  le_antisymm (multiChromaticNumber_mono_of_hom e.toHom k)
    (multiChromaticNumber_mono_of_hom e.symm.toHom k)

/-- Subadditivity of `multiChromaticNumber` in `k`:
`G.multiChromaticNumber (k₁ + k₂) ≤ G.multiChromaticNumber k₁ + G.multiChromaticNumber k₂`. -/
theorem multiChromaticNumber_add_le (G : SimpleGraph V) [Finite V] (k₁ k₂ : ℕ) :
    G.multiChromaticNumber (k₁ + k₂) ≤ G.multiChromaticNumber k₁ + G.multiChromaticNumber k₂ :=
  multiChromaticNumber_le ((G.multiChromaticNumber_spec k₁).add (G.multiChromaticNumber_spec k₂))

/-- Submultiplicativity of `multiChromaticNumber` under natural-number scaling:
`G.multiChromaticNumber (q * k) ≤ q * G.multiChromaticNumber k`. -/
theorem multiChromaticNumber_nsmul_le (G : SimpleGraph V) [Finite V] (q k : ℕ) :
    G.multiChromaticNumber (q * k) ≤ q * G.multiChromaticNumber k :=
  multiChromaticNumber_le ((G.multiChromaticNumber_spec k).nsmul q)

private lemma multiColorable_card_of_subset {α : Type*} {G : SimpleGraph V}
    {k : ℕ} (C : G.MultiColoring α k) (U : Finset α) (hU : ∀ v, C v ⊆ U) :
    G.MultiColorable U.card k := by
  classical
  let S (v : V) : Finset U := U.attach.filter (fun x ↦ x.val ∈ C v)
  have hmap (v : V) : (S v).map (Function.Embedding.subtype _) = C v := by
    ext a
    simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, ha, heq⟩ ↦ heq ▸ ha, fun ha ↦ ⟨a, hU v ha, ha, rfl⟩⟩
  have hcard (v : V) : (S v).card = k := by
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap, C.card_apply]
  have CU : G.MultiColoring U k :=
    { colorSet := S
      card_colorSet := hcard
      disjoint_of_adj := fun {u v} hadj ↦ Finset.disjoint_left.mpr fun x hxu hxv ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_attach, true_and] at hxu hxv
        exact Finset.disjoint_left.mp (C.disjoint hadj) hxu hxv }
  have heq : Fintype.card U = U.card := Fintype.card_coe U
  exact ⟨heq ▸ MultiColoring.recolorOfEquiv (Fintype.equivFin U) CU⟩

/-- Exact additivity of the `k`-th multi-chromatic number on a complete join `G.completeJoin H`. -/
theorem multiChromaticNumber_completeJoin [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (G.completeJoin H).multiChromaticNumber k =
      G.multiChromaticNumber k + H.multiChromaticNumber k := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype W := Fintype.ofFinite W
  refine le_antisymm ?_ ?_
  · obtain ⟨C₁⟩ := G.multiChromaticNumber_spec k
    obtain ⟨C₂⟩ := H.multiChromaticNumber_spec k
    let Csum : (G.completeJoin H).MultiColoring
        (Fin (G.multiChromaticNumber k) ⊕ Fin (H.multiChromaticNumber k)) k :=
      { colorSet
          | .inl u => (C₁ u).map Function.Embedding.inl
          | .inr w => (C₂ w).map Function.Embedding.inr
        card_colorSet
          | .inl u => by rw [Finset.card_map, C₁.card_apply]
          | .inr w => by rw [Finset.card_map, C₂.card_apply]
        disjoint_of_adj := by
          rintro (u | w) (v | z) hadj
          · exact (C₁.recolorOfEmbedding Function.Embedding.inl).disjoint
              ((completeJoin_adj_inl G H u v).mp hadj)
          · refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
            obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx₂
            exact Sum.inl_ne_inr heq.symm
          · refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ ?_
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx₁
            obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hx₂
            exact Sum.inl_ne_inr heq
          · exact (C₂.recolorOfEmbedding Function.Embedding.inr).disjoint
              ((completeJoin_adj_inr G H w z).mp hadj) }
    exact multiChromaticNumber_le ⟨MultiColoring.recolorOfEquiv finSumFinEquiv Csum⟩
  · obtain ⟨C⟩ := (G.completeJoin H).multiChromaticNumber_spec k
    let inlHom : G →g G.completeJoin H := ⟨Sum.inl, fun h ↦ (completeJoin_adj_inl G H _ _).mpr h⟩
    let inrHom : H →g G.completeJoin H := ⟨Sum.inr, fun h ↦ (completeJoin_adj_inr G H _ _).mpr h⟩
    let UV : Finset (Fin ((G.completeJoin H).multiChromaticNumber k)) :=
      Finset.univ.biUnion (fun u : V ↦ C (.inl u))
    let UW : Finset (Fin ((G.completeJoin H).multiChromaticNumber k)) :=
      Finset.univ.biUnion (fun w : W ↦ C (.inr w))
    have hdisj : Disjoint UV UW := by
      refine Finset.disjoint_left.mpr fun a haV haW ↦ ?_
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp haV
      obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp haW
      exact Finset.disjoint_left.mp (C.disjoint (completeJoin_adj_inl_inr G H u w)) hu hw
    have hG : G.multiChromaticNumber k ≤ UV.card :=
      multiChromaticNumber_le <| multiColorable_card_of_subset (C.comap inlHom) UV
        fun u ↦ Finset.subset_biUnion_of_mem (fun u : V ↦ C (.inl u)) (Finset.mem_univ u)
    have hH : H.multiChromaticNumber k ≤ UW.card :=
      multiChromaticNumber_le <| multiColorable_card_of_subset (C.comap inrHom) UW
        fun w ↦ Finset.subset_biUnion_of_mem (fun w : W ↦ C (.inr w)) (Finset.mem_univ w)
    have htot : UV.card + UW.card ≤ (G.completeJoin H).multiChromaticNumber k := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa using (UV ∪ UW).card_le_univ
    omega

/-- The `k`-th multi-chromatic number of a finite graph `G` equals the chromatic number of
`G.lexProd (⊤ : SimpleGraph (Fin k))` in `ℕ∞`. -/
theorem coe_multiChromaticNumber_eq_chromaticNumber_lexProd_top (G : SimpleGraph V) [Finite V]
    (k : ℕ) :
    (G.multiChromaticNumber k : ℕ∞) = (G.lexProd (⊤ : SimpleGraph (Fin k))).chromaticNumber := by
  let _ : Fintype (V × Fin k) := Fintype.ofFinite (V × Fin k)
  rw [(G.lexProd (⊤ : SimpleGraph (Fin k))).colorable_of_fintype.chromaticNumber_eq_sInf,
    multiChromaticNumber_def]
  congr 2
  ext n
  exact G.multiColorable_iff_colorable_lexProd_top n k

/-- For `1 ≤ k`, blowing up vertices into `k`-cliques via `G.lexProd (⊤ : SimpleGraph (Fin k))`
preserves the independence number `G.indepNum`. -/
theorem indepNum_lexProd_top [Finite V] (G : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (G.lexProd (⊤ : SimpleGraph (Fin k))).indepNum = G.indepNum := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_
    (indepNum_mono_embedding (Embedding.lexProdBase G (⊤ : SimpleGraph (Fin k)) ⟨0, hk⟩))
  obtain ⟨S, hS⟩ := (G.lexProd (⊤ : SimpleGraph (Fin k))).exists_isNIndepSet_indepNum
  have hinj : Set.InjOn Prod.fst (S : Set (V × Fin k)) := fun p hp q hq heq ↦ by
    by_contra hne
    have hsnd : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext heq h2)
    exact hS.isIndepSet hp hq hne (lexProd_adj.mpr (Or.inr ⟨heq, hsnd⟩))
  let I : Finset V := S.image Prod.fst
  have hI : G.IsIndepSet (I : Set V) := by
    intro u hu v hv huv hadj
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hv
    exact hS.isIndepSet hpS hqS (fun hpq ↦ huv (congrArg Prod.fst hpq))
      (lexProd_adj.mpr (Or.inl hadj))
  rw [← hS.card_eq, ← Finset.card_image_of_injOn hinj]
  exact hI.card_le_indepNum

/-- Color-class double-counting bound: `k * Fintype.card V ≤ G.multiChromaticNumber k * G.indepNum`
for every finite simple graph `G`. -/
theorem card_mul_le_multiChromaticNumber_mul_indepNum [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    k * Fintype.card V ≤ G.multiChromaticNumber k * G.indepNum := by
  obtain ⟨C⟩ := G.multiChromaticNumber_spec k
  calc
    k * Fintype.card V = Fintype.card V * k := Nat.mul_comm _ _
    _ = ∑ a : Fin (G.multiChromaticNumber k), (C.colorClassFinset a).card :=
          C.sum_card_colorClassFinset.symm
    _ ≤ ∑ _a : Fin (G.multiChromaticNumber k), G.indepNum :=
          Finset.sum_le_sum fun a _ ↦ C.card_colorClassFinset_le_indepNum a
    _ = G.multiChromaticNumber k * G.indepNum := by simp

/-- Rational fractional-independence lower bound on the `k`-th multi-chromatic number of a
nonempty finite simple graph: `(k * Fintype.card V : ℚ) / G.indepNum ≤ G.multiChromaticNumber k`. -/
theorem div_indepNum_le_multiChromaticNumber_rat [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) :
    (k * Fintype.card V : ℚ) / G.indepNum ≤ G.multiChromaticNumber k := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hind : G.IsIndepSet ({v₀} : Finset V) := by
    intro u hu v hv huv _
    rw [Finset.mem_coe, Finset.mem_singleton] at hu hv
    exact huv (hu.trans hv.symm)
  have hpos : (0 : ℚ) < G.indepNum := by
    have h1 : 1 ≤ G.indepNum := by simpa using hind.card_le_indepNum
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one h1
  rw [div_le_iff₀ hpos]
  exact_mod_cast G.card_mul_le_multiChromaticNumber_mul_indepNum k

/-- Every `2`-colorable finite graph containing at least one edge has `k`-th multi-chromatic
number `2 * k`. -/
theorem multiChromaticNumber_eq_two_mul_of_bipartite [Finite V] {G : SimpleGraph V}
    (h2 : G.Colorable 2) {u v : V} (hadj : G.Adj u v) (k : ℕ) :
    G.multiChromaticNumber k = 2 * k :=
  le_antisymm (multiChromaticNumber_le (multiColorable_two_mul_of_colorable_two h2 k))
    (two_mul_le_of_adj_of_multiColorable hadj (G.multiChromaticNumber_spec k))

end MultiChromaticNumber

/-! ### 4. Nontrivial Benchmark and Guard Witnesses -/

section Witnesses

/-- Guard witness for `1 ≤ k` in `SimpleGraph.multiColorable_iff_nonempty_hom_kneserGraph`: at
`k = 0`, `K₂` is `(1, 0)`-colorable whereas no graph homomorphism exists from `K₂` into the
edgeless Kneser graph `kneserGraph (Fin 1) 0`. -/
theorem multiColorable_zero_not_hom_kneserGraph :
    (⊤ : SimpleGraph (Fin 2)).MultiColorable 1 0 ∧
      IsEmpty ((⊤ : SimpleGraph (Fin 2)) →g kneserGraph (Fin 1) 0) := by
  refine ⟨multiColorable_zero_right _ 1, ⟨fun f ↦ ?_⟩⟩
  have hne : f 0 ≠ f 1 := ((kneserGraph_adj 0 (f 0) (f 1)).mp (f.map_adj (by decide))).1
  exact hne (Subtype.ext ((Finset.card_eq_zero.mp (f 0).property).trans
    (Finset.card_eq_zero.mp (f 1).property).symm))

/-- Guard witness for `1 ≤ k` in `SimpleGraph.indepNum_lexProd_top`: at `k = 0`,
`((⊥ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 0))).indepNum = 0`, whereas
`(⊥ : SimpleGraph (Fin 2)).indepNum = 2`. -/
theorem indepNum_lexProd_top_zero_guard :
    ((⊥ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 0))).indepNum = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).indepNum = 2 := by
  refine ⟨indepNum_of_isEmpty _, ?_⟩
  rw [indepNum_bot]
  simp

/-- Exact benchmark value on the `5`-cycle: `(cycleGraph 5).multiChromaticNumber 2 = 5`,
witnessing strict submultiplicativity `5 < 2 * 3` relative to the ordinary chromatic number of
`cycleGraph 5`. -/
theorem multiChromaticNumber_cycleGraph_five_two :
    (cycleGraph 5).multiChromaticNumber 2 = 5 := by
  refine le_antisymm ?_ ?_
  · refine multiChromaticNumber_le ⟨⟨fun v ↦ {2 * v, 2 * v + 1}, ?_, ?_⟩⟩
    · decide
    · intro u v hadj
      revert u v hadj
      decide
  · have hmul := card_mul_le_multiChromaticNumber_mul_indepNum (cycleGraph 5) 2
    obtain ⟨S, hS⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    have hcardS : ∀ T : Finset (Fin 5),
        (∀ u ∈ T, ∀ v ∈ T, u ≠ v → ¬ (cycleGraph 5).Adj u v) → T.card ≤ 2 := by
      decide
    have hind : (cycleGraph 5).indepNum ≤ 2 :=
      hS.card_eq ▸ hcardS S fun u hu v hv huv ↦ hS.isIndepSet hu hv huv
    have h5 : Fintype.card (Fin 5) = 5 := Fintype.card_fin 5
    rw [h5] at hmul
    have hle : 2 * 5 ≤ (cycleGraph 5).multiChromaticNumber 2 * 2 :=
      hmul.trans (Nat.mul_le_mul_left _ hind)
    omega

end Witnesses

end SimpleGraph
