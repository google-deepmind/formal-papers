module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Countably Branching Bundle Graphs and Shortest-Path Metrics

This module develops the combinatorial and metric theory of countably branching top-bottom bundle
graphs following Swift (2018) and Baudier–Gartland–Schlumprecht (2020):

1. **Inductive specification and quotient-free vertex realization**: `SimpleGraph.BundleGraph`
   generated from the single-edge path `edge` by end-to-end `series` composition and countably
   infinite `parallel` composition, realized on a quotient-free vertex type `G.Vert` with
   distinct poles `G.bot ≠ G.top`, symmetric irreflexive adjacency `G.toSimpleGraph`, countable
   vertex set, and injective structural graph homomorphisms `seriesLeftHom`, `seriesRightHom`,
   and `parallelBranchHom`.
2. **Height, canonical level function, connectedness, and shortest-path metric**: recursive
   pole-to-pole `height`, $1$-Lipschitz `level` function, canonical geodesic `poleWalk`,
   connectedness `G.connected`, canonical `MetricSpace G.Vert` with `dist u v` given by the
   real-valued shortest-path distance `(G.toSimpleGraph.dist u v : ℝ)`, exact formulas
   `dist G.bot u = G.level u`, `dist G.bot G.top = G.height`, uniform bound `dist u v ≤ G.height`,
   and metric isometry of `seriesLeftHom`, `seriesRightHom`, and `parallelBranchHom`.
3. **Non-triviality criterion and parallel single-edge degeneracy**: equivalence between
   `G.IsNonTrivial` (`Infinite G.Vert`) and the syntactic predicate `G.HasInternalBranching`,
   implying `2 ≤ G.height` whenever `G.IsNonTrivial`, contrasted with the degenerate finite
   two-vertex graph `parallel edge` (`parallelEdgeIsoEdge`, `parallelEdgeIsometryEquiv`,
   `fintype_vert_parallel_edge`).
4. **Edge replacement, iterated bundle graphs, and the countably branching diamond**: monoid laws
   for edge replacement `BundleGraph.replace`, multiplicative height formula `height_replace`,
   iterated bundle graphs `BundleGraph.iterated`, isometric edge copies `replaceRightHom`,
   preservation of `IsNonTrivial` under replacement and iteration, and the countably branching
   `diamondGraph`.

## Main declarations

- `SimpleGraph.BundleGraph`, `SimpleGraph.BundleGraph.Vert`, `SimpleGraph.BundleGraph.bot`,
  `SimpleGraph.BundleGraph.top`, `SimpleGraph.BundleGraph.toSimpleGraph`
- `SimpleGraph.BundleGraph.seriesLeftHom`, `SimpleGraph.BundleGraph.seriesRightHom`,
  `SimpleGraph.BundleGraph.parallelBranchHom`, `SimpleGraph.BundleGraph.connected`,
  `SimpleGraph.BundleGraph.instMetricSpaceVert`, `SimpleGraph.BundleGraph.dist_bot_top`
- `SimpleGraph.BundleGraph.IsNonTrivial`, `SimpleGraph.BundleGraph.HasInternalBranching`,
  `SimpleGraph.BundleGraph.isNonTrivial_iff_hasInternalBranching`,
  `SimpleGraph.BundleGraph.fintype_vert_parallel_edge`
- `SimpleGraph.BundleGraph.replace`, `SimpleGraph.BundleGraph.iterated`,
  `SimpleGraph.BundleGraph.diamondGraph`, `SimpleGraph.BundleGraph.height_replace`,
  `SimpleGraph.BundleGraph.IsNonTrivial.iterated`

## References

* Yoël Perreau, *On the embeddability of countably branching bundle graphs into dual spaces*,
  arXiv:2104.10494 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-- Inductive specification of a countably branching top-bottom bundle graph, following
Swift (2018) and Baudier–Gartland–Schlumprecht (2020):
- `edge` is the single-edge path $P_1$ between two distinguished poles `bot` and `top`;
- `series G₁ G₂` concatenates `G₁` and `G₂` end-to-end by identifying `G₁.top` with `G₂.bot`,
  taking `G₁.bot` as the bottom pole and `G₂.top` as the top pole;
- `parallel G` glues countably infinitely many copies $\mathbb{N} \times G$ by identifying all
  bottom poles `(n, G.bot)` into `bot` and all top poles `(n, G.top)` into `top`.

Note: some authors in the Banach-space literature reverse the names "series" and "parallel". -/
inductive BundleGraph : Type
  | edge : BundleGraph
  | series : BundleGraph → BundleGraph → BundleGraph
  | parallel : BundleGraph → BundleGraph
  deriving DecidableEq

namespace BundleGraph

/-! ### 1. Vertex Realization, Poles, Adjacency, and Structural Graph Homomorphisms -/

/-- Decomposition of a top-bottom graph's vertex set into its bottom pole, top pole, or an
internal vertex in `α`. -/
inductive PoleOrInternal (α : Type*) : Type _
  | bot : PoleOrInternal α
  | top : PoleOrInternal α
  | intern : α → PoleOrInternal α
  deriving DecidableEq

private def poleOrInternalEquivOption {α : Type*} :
    PoleOrInternal α ≃ Option (Option α) where
  toFun | .bot => none | .top => some none | .intern x => some (some x)
  invFun | none => .bot | some none => .top | some (some x) => .intern x
  left_inv u := by cases u <;> rfl
  right_inv u := by rcases u with _ | _ | x <;> rfl

/-- Type of internal (non-pole) vertices of a countably branching bundle graph `G`. -/
@[expose]
def InternalVert : BundleGraph → Type
  | edge => Empty
  | series G₁ G₂ => G₁.InternalVert ⊕ Unit ⊕ G₂.InternalVert
  | parallel G => ℕ × G.InternalVert

/-- Decidable equality on the internal vertices of a bundle graph. -/
instance instDecidableEqInternalVert : (G : BundleGraph) → DecidableEq G.InternalVert
  | edge => inferInstanceAs (DecidableEq Empty)
  | series G₁ G₂ =>
      let _ := instDecidableEqInternalVert G₁; let _ := instDecidableEqInternalVert G₂
      inferInstanceAs (DecidableEq (G₁.InternalVert ⊕ Unit ⊕ G₂.InternalVert))
  | parallel G₀ =>
      let _ := instDecidableEqInternalVert G₀
      inferInstanceAs (DecidableEq (ℕ × G₀.InternalVert))

private lemma countable_internalVert : (G : BundleGraph) → Countable G.InternalVert
  | edge => inferInstanceAs (Countable Empty)
  | series G₁ G₂ =>
      let _ := countable_internalVert G₁; let _ := countable_internalVert G₂
      inferInstanceAs (Countable (G₁.InternalVert ⊕ Unit ⊕ G₂.InternalVert))
  | parallel G₀ =>
      let _ := countable_internalVert G₀
      inferInstanceAs (Countable (ℕ × G₀.InternalVert))

/-- Vertex type of a countably branching bundle graph `G`, consisting of two distinct poles
`G.bot` and `G.top` together with `G.InternalVert`. -/
@[expose]
def Vert (G : BundleGraph) : Type := PoleOrInternal G.InternalVert

/-- Decidable equality on the vertex type of a bundle graph. -/
instance instDecidableEqVert (G : BundleGraph) : DecidableEq G.Vert :=
  inferInstanceAs (DecidableEq (PoleOrInternal G.InternalVert))

/-- Countability of the vertex set of a countably branching bundle graph. -/
instance instCountableVert (G : BundleGraph) : Countable G.Vert :=
  let _ := countable_internalVert G
  Countable.of_equiv (Option (Option G.InternalVert)) poleOrInternalEquivOption.symm

/-- Distinguished bottom pole of a bundle graph `G`. -/
def bot (G : BundleGraph) : G.Vert := PoleOrInternal.bot

/-- Distinguished top pole of a bundle graph `G`. -/
def top (G : BundleGraph) : G.Vert := PoleOrInternal.top

/-- Internal junction vertex of `series G₁ G₂` obtained by identifying `G₁.top` with `G₂.bot`. -/
def mid (G₁ G₂ : BundleGraph) : (series G₁ G₂).Vert :=
  PoleOrInternal.intern (Sum.inr (Sum.inl ()))

/-- Definitional characterization of `G.bot` in `PoleOrInternal`. -/
theorem bot_eq (G : BundleGraph) : G.bot = PoleOrInternal.bot := by rfl

/-- Definitional characterization of `G.top` in `PoleOrInternal`. -/
theorem top_eq (G : BundleGraph) : G.top = PoleOrInternal.top := by rfl

/-- Definitional characterization of `mid G₁ G₂` in `PoleOrInternal`. -/
theorem mid_eq (G₁ G₂ : BundleGraph) :
    mid G₁ G₂ = PoleOrInternal.intern (Sum.inr (Sum.inl ())) := by rfl

/-- The bottom and top poles of any bundle graph are distinct. -/
@[simp]
theorem bot_ne_top (G : BundleGraph) : G.bot ≠ G.top := by intro h; cases h

@[simp]
theorem top_ne_bot (G : BundleGraph) : G.top ≠ G.bot := (bot_ne_top G).symm

/-- Every bundle graph has a nonempty vertex set. -/
instance instNonemptyVert (G : BundleGraph) : Nonempty G.Vert := ⟨G.bot⟩

/-- Every bundle graph has at least two distinct vertices (`G.bot` and `G.top`). -/
instance instNontrivialVert (G : BundleGraph) : Nontrivial G.Vert :=
  ⟨⟨G.bot, G.top, G.bot_ne_top⟩⟩

private def seriesLeftVert (G₁ G₂ : BundleGraph) : G₁.Vert → (series G₁ G₂).Vert
  | .bot => .bot | .top => .intern (Sum.inr (Sum.inl ())) | .intern x => .intern (Sum.inl x)

private def seriesRightVert (G₁ G₂ : BundleGraph) : G₂.Vert → (series G₁ G₂).Vert
  | .bot => .intern (Sum.inr (Sum.inl ())) | .top => .top
  | .intern y => .intern (Sum.inr (Sum.inr y))

private def parallelBranchVert (G : BundleGraph) (n : ℕ) : G.Vert → (parallel G).Vert
  | .bot => .bot | .top => .top | .intern x => .intern (n, x)

private lemma seriesLeftVert_injective (G₁ G₂ : BundleGraph) :
    Function.Injective (seriesLeftVert G₁ G₂) := by
  intro u v h; cases u <;> cases v <;> cases h <;> rfl

private lemma seriesRightVert_injective (G₁ G₂ : BundleGraph) :
    Function.Injective (seriesRightVert G₁ G₂) := by
  intro u v h; cases u <;> cases v <;> cases h <;> rfl

private lemma parallelBranchVert_injective (G : BundleGraph) (n : ℕ) :
    Function.Injective (parallelBranchVert G n) := by
  intro u v h; cases u <;> cases v <;> cases h <;> rfl

private def adj : (G : BundleGraph) → G.Vert → G.Vert → Prop
  | edge, u, v => (u = edge.bot ∧ v = edge.top) ∨ (u = edge.top ∧ v = edge.bot)
  | series G₁ G₂, u, v =>
      (∃ a b : G₁.Vert, seriesLeftVert G₁ G₂ a = u ∧ seriesLeftVert G₁ G₂ b = v ∧ G₁.adj a b) ∨
      (∃ a b : G₂.Vert, seriesRightVert G₁ G₂ a = u ∧ seriesRightVert G₁ G₂ b = v ∧ G₂.adj a b)
  | parallel G₀, u, v =>
      ∃ (n : ℕ) (a b : G₀.Vert),
        parallelBranchVert G₀ n a = u ∧ parallelBranchVert G₀ n b = v ∧ G₀.adj a b

private lemma adj_symm : (G : BundleGraph) → ∀ ⦃u v : G.Vert⦄, G.adj u v → G.adj v u
  | edge, _, _, h => h.elim (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩) (fun ⟨hu, hv⟩ ↦ Or.inl ⟨hv, hu⟩)
  | series G₁ G₂, _, _, h => h.elim
      (fun ⟨a, b, ha, hb, hab⟩ ↦ Or.inl ⟨b, a, hb, ha, adj_symm G₁ hab⟩)
      (fun ⟨a, b, ha, hb, hab⟩ ↦ Or.inr ⟨b, a, hb, ha, adj_symm G₂ hab⟩)
  | parallel G₀, _, _, ⟨n, a, b, ha, hb, hab⟩ => ⟨n, b, a, hb, ha, adj_symm G₀ hab⟩

private lemma adj_loopless : (G : BundleGraph) → ∀ (u : G.Vert), ¬ G.adj u u
  | edge, _, h => by
      rcases h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
      · exact edge.bot_ne_top h'
      · exact edge.bot_ne_top h'.symm
  | series G₁ G₂, _, h => by
      rcases h with ⟨a, _, rfl, hb, hab⟩ | ⟨a, _, rfl, hb, hab⟩
      · exact adj_loopless G₁ a (seriesLeftVert_injective G₁ G₂ hb ▸ hab)
      · exact adj_loopless G₂ a (seriesRightVert_injective G₁ G₂ hb ▸ hab)
  | parallel G₀, _, h => by
      rcases h with ⟨n, a, _, rfl, hb, hab⟩
      exact adj_loopless G₀ a (parallelBranchVert_injective G₀ n hb ▸ hab)

/-- Underlying simple graph of a countably branching bundle graph `G`. -/
def toSimpleGraph (G : BundleGraph) : SimpleGraph G.Vert where
  Adj := G.adj
  symm := ⟨fun _ _ h ↦ adj_symm G h⟩
  loopless := ⟨adj_loopless G⟩

@[simp]
theorem adj_edge_bot_top : edge.toSimpleGraph.Adj edge.bot edge.top := by
  exact Or.inl ⟨rfl, rfl⟩

@[simp]
theorem adj_edge_top_bot : edge.toSimpleGraph.Adj edge.top edge.bot := by
  exact Or.inr ⟨rfl, rfl⟩

/-- Adjacency characterization for the single-edge bundle graph `edge`. -/
theorem adj_edge_iff (u v : edge.Vert) :
    edge.toSimpleGraph.Adj u v ↔
      (u = edge.bot ∧ v = edge.top) ∨ (u = edge.top ∧ v = edge.bot) := by rfl

/-- Structural graph homomorphism embedding `G₁` as the bottom half of `series G₁ G₂`, sending
`G₁.bot` to `(series G₁ G₂).bot` and `G₁.top` to `mid G₁ G₂`. -/
def seriesLeftHom (G₁ G₂ : BundleGraph) :
    G₁.toSimpleGraph →g (series G₁ G₂).toSimpleGraph where
  toFun := seriesLeftVert G₁ G₂
  map_rel' h := Or.inl ⟨_, _, rfl, rfl, h⟩

/-- Structural graph homomorphism embedding `G₂` as the top half of `series G₁ G₂`, sending
`G₂.bot` to `mid G₁ G₂` and `G₂.top` to `(series G₁ G₂).top`. -/
def seriesRightHom (G₁ G₂ : BundleGraph) :
    G₂.toSimpleGraph →g (series G₁ G₂).toSimpleGraph where
  toFun := seriesRightVert G₁ G₂
  map_rel' h := Or.inr ⟨_, _, rfl, rfl, h⟩

/-- Structural graph homomorphism embedding the `n`-th branch copy of `G` into `parallel G`,
preserving both poles. -/
def parallelBranchHom (G : BundleGraph) (n : ℕ) :
    G.toSimpleGraph →g (parallel G).toSimpleGraph where
  toFun := parallelBranchVert G n
  map_rel' h := ⟨n, _, _, rfl, rfl, h⟩

@[simp] theorem seriesLeftHom_bot (G₁ G₂ : BundleGraph) :
    seriesLeftHom G₁ G₂ G₁.bot = (series G₁ G₂).bot := by rfl

@[simp] theorem seriesLeftHom_top (G₁ G₂ : BundleGraph) :
    seriesLeftHom G₁ G₂ G₁.top = mid G₁ G₂ := by rfl

@[simp] theorem seriesLeftHom_intern (G₁ G₂ : BundleGraph) (x : G₁.InternalVert) :
    seriesLeftHom G₁ G₂ (.intern x) = .intern (.inl x) := by rfl

theorem seriesLeftHom_injective (G₁ G₂ : BundleGraph) :
    Function.Injective (seriesLeftHom G₁ G₂) := seriesLeftVert_injective G₁ G₂

@[simp] theorem seriesRightHom_bot (G₁ G₂ : BundleGraph) :
    seriesRightHom G₁ G₂ G₂.bot = mid G₁ G₂ := by rfl

@[simp] theorem seriesRightHom_top (G₁ G₂ : BundleGraph) :
    seriesRightHom G₁ G₂ G₂.top = (series G₁ G₂).top := by rfl

@[simp] theorem seriesRightHom_intern (G₁ G₂ : BundleGraph) (y : G₂.InternalVert) :
    seriesRightHom G₁ G₂ (.intern y) = .intern (.inr (.inr y)) := by rfl

theorem seriesRightHom_injective (G₁ G₂ : BundleGraph) :
    Function.Injective (seriesRightHom G₁ G₂) := seriesRightVert_injective G₁ G₂

@[simp] theorem parallelBranchHom_bot (G : BundleGraph) (n : ℕ) :
    parallelBranchHom G n G.bot = (parallel G).bot := by rfl

@[simp] theorem parallelBranchHom_top (G : BundleGraph) (n : ℕ) :
    parallelBranchHom G n G.top = (parallel G).top := by rfl

@[simp] theorem parallelBranchHom_intern (G : BundleGraph) (n : ℕ) (x : G.InternalVert) :
    parallelBranchHom G n (.intern x) = .intern (n, x) := by rfl

theorem parallelBranchHom_injective (G : BundleGraph) (n : ℕ) :
    Function.Injective (parallelBranchHom G n) := parallelBranchVert_injective G n

/-- Adjacency characterization for `series G₁ G₂` via `seriesLeftHom` and `seriesRightHom`. -/
theorem adj_series_iff (G₁ G₂ : BundleGraph) (u v : (series G₁ G₂).Vert) :
    (series G₁ G₂).toSimpleGraph.Adj u v ↔
      (∃ a b : G₁.Vert, seriesLeftHom G₁ G₂ a = u ∧ seriesLeftHom G₁ G₂ b = v ∧
        G₁.toSimpleGraph.Adj a b) ∨
      (∃ a b : G₂.Vert, seriesRightHom G₁ G₂ a = u ∧ seriesRightHom G₁ G₂ b = v ∧
        G₂.toSimpleGraph.Adj a b) := by rfl

/-- Adjacency characterization for `parallel G₀` via `parallelBranchHom`. -/
theorem adj_parallel_iff (G₀ : BundleGraph) (u v : (parallel G₀).Vert) :
    (parallel G₀).toSimpleGraph.Adj u v ↔
      ∃ (n : ℕ) (a b : G₀.Vert),
        parallelBranchHom G₀ n a = u ∧ parallelBranchHom G₀ n b = v ∧
        G₀.toSimpleGraph.Adj a b := by rfl

theorem series_vert_cases (G₁ G₂ : BundleGraph) (u : (series G₁ G₂).Vert) :
    (∃ x : G₁.Vert, seriesLeftHom G₁ G₂ x = u) ∨
      (∃ y : G₂.Vert, seriesRightHom G₁ G₂ y = u) := by
  rcases u with _ | _ | (x | ⟨⟨⟩⟩ | y)
  · exact Or.inl ⟨G₁.bot, rfl⟩
  · exact Or.inr ⟨G₂.top, rfl⟩
  · exact Or.inl ⟨.intern x, rfl⟩
  · exact Or.inl ⟨G₁.top, rfl⟩
  · exact Or.inr ⟨.intern y, rfl⟩

theorem parallel_vert_exists (G : BundleGraph) (u : (parallel G).Vert) :
    ∃ (n : ℕ) (x : G.Vert), parallelBranchHom G n x = u := by
  rcases u with _ | _ | ⟨n, x⟩
  · exact ⟨0, G.bot, rfl⟩
  · exact ⟨0, G.top, rfl⟩
  · exact ⟨n, .intern x, rfl⟩

/-! ### 2. Height, Canonical Level Function, Connectedness, and Shortest-Path Metric -/

/-- Pole-to-pole combinatorial height of a bundle graph `G`. -/
def height : BundleGraph → ℕ
  | edge => 1
  | series G₁ G₂ => G₁.height + G₂.height
  | parallel G₀ => G₀.height

@[simp, grind =] theorem height_edge : edge.height = 1 := by rfl

@[simp, grind =] theorem height_series (G₁ G₂ : BundleGraph) :
    (series G₁ G₂).height = G₁.height + G₂.height := by rfl

@[simp, grind =] theorem height_parallel (G : BundleGraph) :
    (parallel G).height = G.height := by rfl

/-- Every bundle graph has height at least `1`. -/
theorem one_le_height : (G : BundleGraph) → 1 ≤ G.height
  | edge => by simp
  | series G₁ G₂ => by
      have h₁ := one_le_height G₁; have h₂ := one_le_height G₂
      rw [height_series]; omega
  | parallel G₀ => by rw [height_parallel]; exact one_le_height G₀

theorem height_pos (G : BundleGraph) : 0 < G.height :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one G.one_le_height

@[simp] theorem height_ne_zero (G : BundleGraph) : G.height ≠ 0 := Nat.ne_of_gt G.height_pos

/-- Canonical integer level (distance from `G.bot`) of a vertex in `G`. -/
def level : (G : BundleGraph) → G.Vert → ℕ
  | edge, .bot => 0
  | edge, .top => 1
  | edge, .intern x => Empty.elim x
  | series _ _, .bot => 0
  | series G₁ G₂, .top => G₁.height + G₂.height
  | series G₁ _, .intern (Sum.inl x) => G₁.level (.intern x)
  | series G₁ _, .intern (Sum.inr (Sum.inl ())) => G₁.height
  | series G₁ G₂, .intern (Sum.inr (Sum.inr y)) => G₁.height + G₂.level (.intern y)
  | parallel _, .bot => 0
  | parallel G₀, .top => G₀.height
  | parallel G₀, .intern (_, x) => G₀.level (.intern x)

@[simp, grind =] theorem level_bot (G : BundleGraph) : G.level G.bot = 0 := by cases G <;> rfl

@[simp, grind =] theorem level_top (G : BundleGraph) : G.level G.top = G.height := by
  cases G <;> rfl

@[simp] theorem level_mid (G₁ G₂ : BundleGraph) :
    (series G₁ G₂).level (mid G₁ G₂) = G₁.height := by rfl

@[simp]
theorem level_seriesLeftHom (G₁ G₂ : BundleGraph) (u : G₁.Vert) :
    (series G₁ G₂).level (seriesLeftHom G₁ G₂ u) = G₁.level u := by
  cases u with
  | bot => change (series G₁ G₂).level (series G₁ G₂).bot = G₁.level G₁.bot; simp
  | top => change (series G₁ G₂).level (mid G₁ G₂) = G₁.level G₁.top; simp
  | intern _ => rfl

@[simp]
theorem level_seriesRightHom (G₁ G₂ : BundleGraph) (v : G₂.Vert) :
    (series G₁ G₂).level (seriesRightHom G₁ G₂ v) = G₁.height + G₂.level v := by
  cases v with
  | bot => change (series G₁ G₂).level (mid G₁ G₂) = G₁.height + G₂.level G₂.bot; simp
  | top => change (series G₁ G₂).level (series G₁ G₂).top = G₁.height + G₂.level G₂.top; simp
  | intern _ => rfl

@[simp]
theorem level_parallelBranchHom (G : BundleGraph) (n : ℕ) (u : G.Vert) :
    (parallel G).level (parallelBranchHom G n u) = G.level u := by
  cases u with
  | bot => change (parallel G).level (parallel G).bot = G.level G.bot; simp
  | top => change (parallel G).level (parallel G).top = G.level G.top; simp
  | intern _ => rfl

/-- Every vertex in `G` has level bounded by `G.height`. -/
theorem level_le_height : (G : BundleGraph) → (u : G.Vert) → G.level u ≤ G.height
  | edge, .bot => Nat.zero_le _
  | edge, .top => by simp [level]
  | edge, .intern x => Empty.elim x
  | series G₁ G₂, u => by
      rcases series_vert_cases G₁ G₂ u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rw [level_seriesLeftHom, height_series]
        exact le_trans (level_le_height G₁ x) (Nat.le_add_right _ _)
      · rw [level_seriesRightHom, height_series]
        exact Nat.add_le_add_left (level_le_height G₂ y) _
  | parallel G₀, u => by
      rcases parallel_vert_exists G₀ u with ⟨n, x, rfl⟩
      rw [level_parallelBranchHom, height_parallel]
      exact level_le_height G₀ x

/-- Adjacent vertices in `G` have levels differing by at most `1`. -/
theorem natAbs_level_sub_le_one_of_adj :
    {G : BundleGraph} → {u v : G.Vert} → G.toSimpleGraph.Adj u v →
      ((G.level u : ℤ) - (G.level v : ℤ)).natAbs ≤ 1
  | edge, _, _, h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | series G₁ G₂, _, _, h => by
      rcases h with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
      · change ((level (series G₁ G₂) (seriesLeftHom G₁ G₂ a) : ℤ) -
            (level (series G₁ G₂) (seriesLeftHom G₁ G₂ b) : ℤ)).natAbs ≤ 1
        rw [level_seriesLeftHom, level_seriesLeftHom]
        exact natAbs_level_sub_le_one_of_adj hab
      · change ((level (series G₁ G₂) (seriesRightHom G₁ G₂ a) : ℤ) -
            (level (series G₁ G₂) (seriesRightHom G₁ G₂ b) : ℤ)).natAbs ≤ 1
        rw [level_seriesRightHom, level_seriesRightHom]
        have hsub : ((G₁.height + G₂.level a : ℕ) : ℤ) - ((G₁.height + G₂.level b : ℕ) : ℤ) =
            (G₂.level a : ℤ) - (G₂.level b : ℤ) := by omega
        rw [hsub]
        exact natAbs_level_sub_le_one_of_adj hab
  | parallel G₀, _, _, ⟨n, a, b, rfl, rfl, hab⟩ => by
      change ((level (parallel G₀) (parallelBranchHom G₀ n a) : ℤ) -
          (level (parallel G₀) (parallelBranchHom G₀ n b) : ℤ)).natAbs ≤ 1
      rw [level_parallelBranchHom, level_parallelBranchHom]
      exact natAbs_level_sub_le_one_of_adj hab

private lemma natAbs_level_sub_le_walk_length {G : BundleGraph} {u v : G.Vert}
    (w : G.toSimpleGraph.Walk u v) :
    ((G.level u : ℤ) - (G.level v : ℤ)).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
      have hstep := natAbs_level_sub_le_one_of_adj hab
      have heq : (G.level a : ℤ) - (G.level c : ℤ) =
          ((G.level a : ℤ) - (G.level b : ℤ)) + ((G.level b : ℤ) - (G.level c : ℤ)) := by omega
      have htri := heq ▸ Int.natAbs_add_le ((G.level a : ℤ) - (G.level b : ℤ))
        ((G.level b : ℤ) - (G.level c : ℤ))
      rw [Walk.length_cons]; omega

/-- Canonical geodesic walk from `G.bot` to `G.top` of exact length `G.height`. -/
def poleWalk : (G : BundleGraph) → G.toSimpleGraph.Walk G.bot G.top
  | edge => Walk.cons adj_edge_bot_top Walk.nil
  | series G₁ G₂ =>
      ((G₁.poleWalk.map (seriesLeftHom G₁ G₂)).copy (seriesLeftHom_bot G₁ G₂)
        (seriesLeftHom_top G₁ G₂)).append
        ((G₂.poleWalk.map (seriesRightHom G₁ G₂)).copy (seriesRightHom_bot G₁ G₂)
          (seriesRightHom_top G₁ G₂))
  | parallel G₀ =>
      (G₀.poleWalk.map (parallelBranchHom G₀ 0)).copy
        (parallelBranchHom_bot G₀ 0) (parallelBranchHom_top G₀ 0)

@[simp]
theorem length_poleWalk : (G : BundleGraph) → G.poleWalk.length = G.height
  | edge => by rfl
  | series G₁ G₂ => by
      rw [poleWalk, Walk.length_append, Walk.length_copy, Walk.length_copy,
        Walk.length_map, Walk.length_map, length_poleWalk G₁, length_poleWalk G₂, height_series]
  | parallel G₀ => by
      rw [poleWalk, Walk.length_copy, Walk.length_map, length_poleWalk G₀, height_parallel]

private lemma natAbs_level_sub_getVert_le {G : BundleGraph} :
    ∀ {a b : G.Vert} (w : G.toSimpleGraph.Walk a b) (m : ℕ),
      ((G.level (w.getVert m) : ℤ) - (G.level a : ℤ)).natAbs ≤ m
  | _, _, .nil, _ => by simp
  | a, _, @Walk.cons _ _ _ b c hab w', 0 => by simp
  | a, _, @Walk.cons _ _ _ b c hab w', m + 1 => by
      have hstep := natAbs_level_sub_le_one_of_adj hab
      have ih := natAbs_level_sub_getVert_le w' m
      rw [Walk.getVert_cons_succ]
      omega

private lemma natAbs_end_sub_getVert_le {G : BundleGraph} :
    ∀ {a b : G.Vert} (w : G.toSimpleGraph.Walk a b) (m : ℕ),
      m ≤ w.length → ((G.level b : ℤ) - (G.level (w.getVert m) : ℤ)).natAbs ≤ w.length - m
  | _, _, .nil, _, hm => by
      simp only [Walk.length_nil, Nat.le_zero] at hm
      subst hm
      simp
  | a, b, @Walk.cons _ _ _ c _ hab w', 0, _ => by
      rw [Walk.getVert_zero, Nat.sub_zero, ← Int.natAbs_neg, neg_sub]
      exact natAbs_level_sub_le_walk_length (Walk.cons hab w')
  | a, b, @Walk.cons _ _ _ c _ hab w', m + 1, hm => by
      rw [Walk.length_cons] at hm
      rw [Walk.getVert_cons_succ, Walk.length_cons]
      have ih := natAbs_end_sub_getVert_le w' m (by omega)
      omega

/-- The `m`-th vertex along the canonical geodesic walk `G.poleWalk` lies at level `m`
whenever `m ≤ G.height`. -/
theorem level_poleWalk_getVert (G : BundleGraph) {m : ℕ} (hm : m ≤ G.height) :
    G.level (G.poleWalk.getVert m) = m := by
  have h1 := natAbs_level_sub_getVert_le G.poleWalk m
  have h2 := natAbs_end_sub_getVert_le G.poleWalk m (G.length_poleWalk.symm ▸ hm)
  rw [level_bot] at h1
  rw [level_top, length_poleWalk] at h2
  omega

private lemma exists_walks_bot_and_top :
    (G : BundleGraph) → (u : G.Vert) →
      (∃ w₁ : G.toSimpleGraph.Walk G.bot u, w₁.length = G.level u) ∧
        (∃ w₂ : G.toSimpleGraph.Walk u G.top, w₂.length = G.height - G.level u)
  | edge, .bot => ⟨⟨Walk.nil, by rfl⟩, ⟨edge.poleWalk, by rfl⟩⟩
  | edge, .top => ⟨⟨edge.poleWalk, by rfl⟩, ⟨Walk.nil, by rfl⟩⟩
  | edge, .intern x => Empty.elim x
  | series G₁ G₂, u => by
      rcases series_vert_cases G₁ G₂ u with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · rcases exists_walks_bot_and_top G₁ x with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
        have hx := level_le_height G₁ x
        refine ⟨⟨(w₁.map (seriesLeftHom G₁ G₂)).copy (seriesLeftHom_bot G₁ G₂) rfl,
            by rw [Walk.length_copy, Walk.length_map, hw₁, level_seriesLeftHom]⟩,
          ⟨((w₂.map (seriesLeftHom G₁ G₂)).copy rfl (seriesLeftHom_top G₁ G₂)).append
            ((G₂.poleWalk.map (seriesRightHom G₁ G₂)).copy (seriesRightHom_bot G₁ G₂)
              (seriesRightHom_top G₁ G₂)), ?_⟩⟩
        rw [Walk.length_append, Walk.length_copy, Walk.length_copy, Walk.length_map,
          Walk.length_map, hw₂, length_poleWalk, level_seriesLeftHom, height_series]
        omega
      · rcases exists_walks_bot_and_top G₂ y with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
        have hy := level_le_height G₂ y
        refine ⟨⟨((G₁.poleWalk.map (seriesLeftHom G₁ G₂)).copy (seriesLeftHom_bot G₁ G₂)
            (seriesLeftHom_top G₁ G₂)).append
            ((w₁.map (seriesRightHom G₁ G₂)).copy (seriesRightHom_bot G₁ G₂) rfl), ?_⟩,
          ⟨(w₂.map (seriesRightHom G₁ G₂)).copy rfl (seriesRightHom_top G₁ G₂), ?_⟩⟩
        · rw [Walk.length_append, Walk.length_copy, Walk.length_copy, Walk.length_map,
            Walk.length_map, length_poleWalk, hw₁, level_seriesRightHom]
        · rw [Walk.length_copy, Walk.length_map, hw₂, level_seriesRightHom, height_series]
          omega
  | parallel G₀, u => by
      rcases parallel_vert_exists G₀ u with ⟨n, x, rfl⟩
      rcases exists_walks_bot_and_top G₀ x with ⟨⟨w₁, hw₁⟩, ⟨w₂, hw₂⟩⟩
      exact ⟨⟨(w₁.map (parallelBranchHom G₀ n)).copy (parallelBranchHom_bot G₀ n) rfl,
          by rw [Walk.length_copy, Walk.length_map, hw₁, level_parallelBranchHom]⟩,
        ⟨(w₂.map (parallelBranchHom G₀ n)).copy rfl (parallelBranchHom_top G₀ n),
          by rw [Walk.length_copy, Walk.length_map, hw₂, level_parallelBranchHom,
            height_parallel]⟩⟩

/-- Every countably branching bundle graph is connected. -/
theorem connected (G : BundleGraph) : G.toSimpleGraph.Connected where
  preconnected u v := by
    rcases (exists_walks_bot_and_top G u).1 with ⟨wu, _⟩
    rcases (exists_walks_bot_and_top G v).1 with ⟨wv, _⟩
    exact ⟨wu.reverse.append wv⟩
  nonempty := inferInstance

/-- Shortest-path metric space structure on the vertices of a bundle graph `G`, with real-valued
distance `(G.toSimpleGraph.dist u v : ℝ)`. -/
noncomputable instance instMetricSpaceVert (G : BundleGraph) : MetricSpace G.Vert where
  dist u v := (G.toSimpleGraph.dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by exact_mod_cast G.connected.dist_triangle (v := v)
  edist_dist u v := ENNReal.coe_nnreal_eq _
  eq_of_dist_eq_zero {u v} h :=
    (G.connected.dist_eq_zero_iff).mp (Nat.cast_eq_zero.mp h)

theorem dist_eq (G : BundleGraph) (u v : G.Vert) :
    Dist.dist u v = (G.toSimpleGraph.dist u v : ℝ) := by rfl

/-- Distinct vertices in a bundle graph lie at shortest-path distance at least `1`. -/
theorem dist_ge_one_of_ne {G : BundleGraph} {u v : G.Vert} (h : u ≠ v) :
    1 ≤ Dist.dist u v := by
  rw [dist_eq]
  exact_mod_cast G.connected.pos_dist_of_ne h

private lemma natAbs_level_sub_le_simpleGraph_dist (G : BundleGraph) (u v : G.Vert) :
    ((G.level u : ℤ) - (G.level v : ℤ)).natAbs ≤ G.toSimpleGraph.dist u v := by
  rcases G.connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
  exact hw ▸ natAbs_level_sub_le_walk_length w

@[simp, grind =]
theorem simpleGraph_dist_bot_right (G : BundleGraph) (u : G.Vert) :
    G.toSimpleGraph.dist G.bot u = G.level u := by
  apply le_antisymm
  · rcases (exists_walks_bot_and_top G u).1 with ⟨w, hw⟩
    exact hw ▸ SimpleGraph.dist_le w
  · have h := natAbs_level_sub_le_simpleGraph_dist G G.bot u
    rw [level_bot] at h; omega

@[simp, grind =]
theorem simpleGraph_dist_top_left (G : BundleGraph) (u : G.Vert) :
    G.toSimpleGraph.dist u G.top = G.height - G.level u := by
  apply le_antisymm
  · rcases (exists_walks_bot_and_top G u).2 with ⟨w, hw⟩
    exact hw ▸ SimpleGraph.dist_le w
  · have h := natAbs_level_sub_le_simpleGraph_dist G u G.top
    have hle := level_le_height G u
    rw [level_top] at h; omega

@[grind =]
theorem simpleGraph_dist_bot_top (G : BundleGraph) :
    G.toSimpleGraph.dist G.bot G.top = G.height := by
  rw [simpleGraph_dist_bot_right, level_top]

@[simp, grind =]
theorem dist_bot_right (G : BundleGraph) (u : G.Vert) :
    Dist.dist G.bot u = (G.level u : ℝ) := by
  rw [dist_eq, simpleGraph_dist_bot_right]

/-- The shortest-path distance between `G.bot` and `G.top` equals `G.height`. -/
@[grind =]
theorem dist_bot_top (G : BundleGraph) : Dist.dist G.bot G.top = (G.height : ℝ) := by
  rw [dist_eq, simpleGraph_dist_bot_top]

/-- Every vertex `u` in `G` lies on a geodesic between `G.bot` and `G.top`. -/
theorem dist_bot_add_dist_top (G : BundleGraph) (u : G.Vert) :
    Dist.dist G.bot u + Dist.dist u G.top = (G.height : ℝ) := by
  rw [dist_bot_right, dist_eq, simpleGraph_dist_top_left]
  exact_mod_cast Nat.add_sub_of_le (level_le_height G u)

theorem simpleGraph_dist_le_height (G : BundleGraph) (u v : G.Vert) :
    G.toSimpleGraph.dist u v ≤ G.height := by
  have hbot : G.toSimpleGraph.dist u v ≤
      G.toSimpleGraph.dist u G.bot + G.toSimpleGraph.dist G.bot v :=
    G.connected.dist_triangle (v := G.bot)
  have htop : G.toSimpleGraph.dist u v ≤
      G.toSimpleGraph.dist u G.top + G.toSimpleGraph.dist G.top v :=
    G.connected.dist_triangle (v := G.top)
  rw [@SimpleGraph.dist_comm _ G.toSimpleGraph u G.bot, simpleGraph_dist_bot_right,
    simpleGraph_dist_bot_right] at hbot
  rw [@SimpleGraph.dist_comm _ G.toSimpleGraph G.top v, simpleGraph_dist_top_left,
    simpleGraph_dist_top_left] at htop
  have hu := level_le_height G u; have hv := level_le_height G v
  omega

/-- Every pair of vertices in `G` has distance bounded by `G.height` (so the metric diameter of
`G.Vert` is `G.height`). -/
theorem dist_le_height (G : BundleGraph) (u v : G.Vert) : Dist.dist u v ≤ (G.height : ℝ) := by
  rw [dist_eq]; exact_mod_cast simpleGraph_dist_le_height G u v

/-! #### Isometric Structural Embeddings -/

private lemma dist_retract_le_of_step {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hconn : H.Connected) (r : V → W) (hstep : ∀ {a b : V}, G.Adj a b → H.dist (r a) (r b) ≤ 1)
    {u v : V} (w : G.Walk u v) : H.dist (r u) (r v) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab _ ih =>
      have htri : H.dist (r a) (r c) ≤ H.dist (r a) (r b) + H.dist (r b) (r c) :=
        hconn.dist_triangle
      have h1 := hstep hab; rw [Walk.length_cons]; omega

private lemma isometry_of_hom_retract {G H : BundleGraph}
    (f : G.toSimpleGraph →g H.toSimpleGraph) (r : H.Vert → G.Vert)
    (hleft : ∀ u : G.Vert, r (f u) = u)
    (hstep : ∀ {a b : H.Vert}, H.toSimpleGraph.Adj a b → G.toSimpleGraph.dist (r a) (r b) ≤ 1) :
    Isometry f := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rw [dist_eq, dist_eq]; congr 1
  apply le_antisymm (f.dist_le (G.connected u v))
  rcases H.connected.exists_walk_length_eq_dist (f u) (f v) with ⟨w, hw⟩
  have h := dist_retract_le_of_step G.connected r hstep w
  rwa [hleft u, hleft v, hw] at h

private def seriesLeftRetract (G₁ G₂ : BundleGraph) : (series G₁ G₂).Vert → G₁.Vert
  | .bot => G₁.bot | .top => G₁.top | .intern (Sum.inl x) => .intern x
  | .intern (Sum.inr (Sum.inl ())) => G₁.top | .intern (Sum.inr (Sum.inr _)) => G₁.top

private def seriesRightRetract (G₁ G₂ : BundleGraph) : (series G₁ G₂).Vert → G₂.Vert
  | .bot => G₂.bot | .top => G₂.top | .intern (Sum.inl _) => G₂.bot
  | .intern (Sum.inr (Sum.inl ())) => G₂.bot | .intern (Sum.inr (Sum.inr y)) => .intern y

/-- The bottom-half embedding `seriesLeftHom G₁ G₂` is a metric isometry. -/
theorem isometry_seriesLeftHom (G₁ G₂ : BundleGraph) : Isometry (seriesLeftHom G₁ G₂) := by
  refine isometry_of_hom_retract (seriesLeftHom G₁ G₂) (seriesLeftRetract G₁ G₂)
    (fun u ↦ by cases u <;> rfl) ?_
  intro u v huv
  rcases huv with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, _⟩
  · have ha : seriesLeftRetract G₁ G₂ (seriesLeftVert G₁ G₂ a) = a := by cases a <;> rfl
    have hb : seriesLeftRetract G₁ G₂ (seriesLeftVert G₁ G₂ b) = b := by cases b <;> rfl
    have hadj : G₁.toSimpleGraph.Adj a b := hab
    rw [ha, hb, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
  · have ha : seriesLeftRetract G₁ G₂ (seriesRightVert G₁ G₂ a) = G₁.top := by cases a <;> rfl
    have hb : seriesLeftRetract G₁ G₂ (seriesRightVert G₁ G₂ b) = G₁.top := by cases b <;> rfl
    rw [ha, hb, SimpleGraph.dist_self]; exact Nat.zero_le 1

/-- The top-half embedding `seriesRightHom G₁ G₂` is a metric isometry. -/
theorem isometry_seriesRightHom (G₁ G₂ : BundleGraph) : Isometry (seriesRightHom G₁ G₂) := by
  refine isometry_of_hom_retract (seriesRightHom G₁ G₂) (seriesRightRetract G₁ G₂)
    (fun u ↦ by cases u <;> rfl) ?_
  intro u v huv
  rcases huv with ⟨a, b, rfl, rfl, _⟩ | ⟨a, b, rfl, rfl, hab⟩
  · have ha : seriesRightRetract G₁ G₂ (seriesLeftVert G₁ G₂ a) = G₂.bot := by cases a <;> rfl
    have hb : seriesRightRetract G₁ G₂ (seriesLeftVert G₁ G₂ b) = G₂.bot := by cases b <;> rfl
    rw [ha, hb, SimpleGraph.dist_self]; exact Nat.zero_le 1
  · have ha : seriesRightRetract G₁ G₂ (seriesRightVert G₁ G₂ a) = a := by cases a <;> rfl
    have hb : seriesRightRetract G₁ G₂ (seriesRightVert G₁ G₂ b) = b := by cases b <;> rfl
    have hadj : G₂.toSimpleGraph.Adj a b := hab
    rw [ha, hb, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]

private lemma adj_or_eq_getVert_succ {V : Type*} {H : SimpleGraph V} {u v : V}
    (w : H.Walk u v) (i : ℕ) :
    H.Adj (w.getVert i) (w.getVert (i + 1)) ∨ w.getVert i = w.getVert (i + 1) := by
  induction w generalizing i with
  | nil => exact Or.inr rfl
  | @cons _ _ _ hab _ ih =>
      cases i with
      | zero =>
          rw [Walk.getVert_zero, Walk.getVert_cons_succ, Walk.getVert_zero]
          exact Or.inl hab
      | succ j => rw [Walk.getVert_cons_succ, Walk.getVert_cons_succ]; exact ih j

private lemma dist_getVert_le_one {V : Type*} {H : SimpleGraph V} {u v : V}
    (w : H.Walk u v) {i j : ℕ} (hij : ((i : ℤ) - (j : ℤ)).natAbs ≤ 1) :
    H.dist (w.getVert i) (w.getVert j) ≤ 1 := by
  have hcases : i = j ∨ j = i + 1 ∨ i = j + 1 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp
  · rcases adj_or_eq_getVert_succ w i with hadj | heq
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · rw [heq, SimpleGraph.dist_self]; exact Nat.zero_le 1
  · rw [SimpleGraph.dist_comm]
    rcases adj_or_eq_getVert_succ w j with hadj | heq
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · rw [heq, SimpleGraph.dist_self]; exact Nat.zero_le 1

private def parallelBranchRetract (G : BundleGraph) (n : ℕ) : (parallel G).Vert → G.Vert
  | .bot => G.bot | .top => G.top
  | .intern (m, x) => if m = n then .intern x else G.poleWalk.getVert (G.level (.intern x))

private lemma parallelBranchRetract_branch (G : BundleGraph) (n m : ℕ) (a : G.Vert) :
    parallelBranchRetract G n (parallelBranchVert G m a) =
      if m = n then a else G.poleWalk.getVert (G.level a) := by
  cases a with
  | bot =>
      change G.bot = if m = n then G.bot else G.poleWalk.getVert (G.level G.bot)
      rw [level_bot, Walk.getVert_zero, ite_self]
  | top =>
      change G.top = if m = n then G.top else G.poleWalk.getVert (G.level G.top)
      rw [level_top, ← length_poleWalk G, Walk.getVert_length, ite_self]
  | intern _ => rfl

/-- Every branch embedding `parallelBranchHom G n` into `parallel G` is a metric isometry. -/
theorem isometry_parallelBranchHom (G : BundleGraph) (n : ℕ) :
    Isometry (parallelBranchHom G n) := by
  refine isometry_of_hom_retract (parallelBranchHom G n) (parallelBranchRetract G n)
    (fun u ↦ ?_) ?_
  · change parallelBranchRetract G n (parallelBranchVert G n u) = u
    rw [parallelBranchRetract_branch]; simp
  · intro u v huv
    rcases huv with ⟨m, a, b, rfl, rfl, hab⟩
    rw [parallelBranchRetract_branch, parallelBranchRetract_branch]
    split_ifs with hmn
    · have hadj : G.toSimpleGraph.Adj a b := hab
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
    · exact dist_getVert_le_one G.poleWalk (natAbs_level_sub_le_one_of_adj hab)

/-- The level difference between any two vertices of `G` is bounded above by their shortest-path
distance. -/
theorem abs_level_sub_le_dist (G : BundleGraph) (u v : G.Vert) :
    |(G.level u : ℝ) - (G.level v : ℝ)| ≤ Dist.dist u v := by
  have h1 : (G.level u : ℝ) - (G.level v : ℝ) ≤ Dist.dist u v := by
    have h := dist_triangle G.bot v u
    rw [dist_bot_right, dist_bot_right, _root_.dist_comm v u] at h
    linarith
  have h2 : (G.level v : ℝ) - (G.level u : ℝ) ≤ Dist.dist u v := by
    have h := dist_triangle G.bot u v
    rw [dist_bot_right, dist_bot_right] at h
    linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

/-- Across a series composition `series A B`, the shortest-path distance from a left-half vertex to
a right-half vertex equals their level difference. -/
theorem dist_series_left_right (A B : BundleGraph) (x : A.Vert) (y : B.Vert) :
    Dist.dist (seriesLeftHom A B x) (seriesRightHom A B y) =
      |((series A B).level (seriesLeftHom A B x) : ℝ) -
        ((series A B).level (seriesRightHom A B y) : ℝ)| := by
  have hlevL : (series A B).level (seriesLeftHom A B x) = A.level x := level_seriesLeftHom A B x
  have hlevR : (series A B).level (seriesRightHom A B y) = A.height + B.level y :=
    level_seriesRightHom A B y
  have htri := dist_triangle (seriesLeftHom A B x) (mid A B) (seriesRightHom A B y)
  have h1 : Dist.dist (seriesLeftHom A B x) (mid A B) = (A.height : ℝ) - (A.level x : ℝ) := by
    rw [← seriesLeftHom_top A B, (isometry_seriesLeftHom A B).dist_eq, dist_eq,
      simpleGraph_dist_top_left, Nat.cast_sub (level_le_height A x)]
  have h2 : Dist.dist (mid A B) (seriesRightHom A B y) = (B.level y : ℝ) := by
    rw [← seriesRightHom_bot A B, (isometry_seriesRightHom A B).dist_eq, dist_bot_right]
  have hlo := abs_level_sub_le_dist (series A B) (seriesLeftHom A B x) (seriesRightHom A B y)
  have hx : A.level x ≤ A.height := level_le_height A x
  have hy : (0 : ℝ) ≤ (B.level y : ℝ) := Nat.cast_nonneg _
  rw [hlevL, hlevR, Nat.cast_add]
  have hnonpos : (A.level x : ℝ) - ((A.height : ℝ) + (B.level y : ℝ)) ≤ 0 := by
    have : (A.level x : ℝ) ≤ (A.height : ℝ) := by exact_mod_cast hx
    linarith
  rw [abs_of_nonpos hnonpos]
  rw [hlevL, hlevR, Nat.cast_add, abs_of_nonpos hnonpos] at hlo
  linarith

private lemma walk_parallel_intern_ne_dist_le (G₀ : BundleGraph) (k₁ k₂ : ℕ) (hk : k₁ ≠ k₂) :
    ∀ {u v : (parallel G₀).Vert} (w : (parallel G₀).toSimpleGraph.Walk u v),
      (∃ x : G₀.InternalVert, u = .intern (k₁, x)) →
      (∃ y : G₀.InternalVert, v = .intern (k₂, y)) →
      ∃ p : (parallel G₀).Vert,
        (p = (parallel G₀).bot ∨ p = (parallel G₀).top) ∧
          (parallel G₀).toSimpleGraph.dist u p +
            (parallel G₀).toSimpleGraph.dist p v ≤ w.length
  | _, _, .nil, ⟨x, hu⟩, ⟨y, hv⟩ => by
      have hne : (k₁, x) ≠ (k₂, y) := fun h ↦ hk (congrArg Prod.fst h)
      have heq : PoleOrInternal.intern (k₁, x) = PoleOrInternal.intern (k₂, y) := hu.symm.trans hv
      cases heq
      exact absurd rfl hne
  | u, v, @Walk.cons _ _ _ r _ hadj w', ⟨x, hu⟩, ⟨y, hv⟩ => by
      have hlen : (@Walk.cons _ (parallel G₀).toSimpleGraph u r v hadj w').length =
          w'.length + 1 := Walk.length_cons hadj w'
      have hstep : (parallel G₀).toSimpleGraph.dist u r ≤ 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      rcases hadj with ⟨n, a, b, ha, hb, _⟩
      have hn : n = k₁ := by
        cases a with
        | bot =>
            have h1 : parallelBranchVert G₀ n (.bot : G₀.Vert) = .bot := rfl
            rw [h1, hu] at ha; cases ha
        | top =>
            have h1 : parallelBranchVert G₀ n (.top : G₀.Vert) = .top := rfl
            rw [h1, hu] at ha; cases ha
        | intern a' =>
            have h1 : parallelBranchVert G₀ n (.intern a') = .intern (n, a') := rfl
            rw [h1, hu] at ha; cases ha; rfl
      subst hn
      cases b with
      | bot =>
          have hbot : r = (parallel G₀).bot := hb.symm
          refine ⟨(parallel G₀).bot, Or.inl rfl, ?_⟩
          have hw' : (parallel G₀).toSimpleGraph.dist (parallel G₀).bot v ≤ w'.length := by
            rw [← hbot]; exact SimpleGraph.dist_le w'
          rw [hbot] at hstep
          rw [hlen]; omega
      | top =>
          have htop : r = (parallel G₀).top := hb.symm
          refine ⟨(parallel G₀).top, Or.inr rfl, ?_⟩
          have hw' : (parallel G₀).toSimpleGraph.dist (parallel G₀).top v ≤ w'.length := by
            rw [← htop]; exact SimpleGraph.dist_le w'
          rw [htop] at hstep
          rw [hlen]; omega
      | intern b' =>
          have hb' : r = .intern (n, b') := hb.symm
          rcases walk_parallel_intern_ne_dist_le G₀ n k₂ hk w' ⟨b', hb'⟩ ⟨y, hv⟩ with
            ⟨p, hp, hdist⟩
          refine ⟨p, hp, ?_⟩
          have htri := (parallel G₀).connected.dist_triangle (u := u) (v := r) (w := p)
          rw [hlen]; omega

/-- Exact shortest-path distance between internal vertices on distinct branches `k₁ ≠ k₂` of a
parallel composition `parallel G₀`. -/
theorem dist_parallel_intern_ne (G₀ : BundleGraph) (k₁ k₂ : ℕ) (hk : k₁ ≠ k₂)
    (x y : G₀.InternalVert) :
    Dist.dist (parallelBranchHom G₀ k₁ (.intern x)) (parallelBranchHom G₀ k₂ (.intern y)) =
      ((min (G₀.level (.intern x) + G₀.level (.intern y))
        ((G₀.height - G₀.level (.intern x)) + (G₀.height - G₀.level (.intern y))) : ℕ) : ℝ) := by
  let u : (parallel G₀).Vert := parallelBranchHom G₀ k₁ (.intern x)
  let v : (parallel G₀).Vert := parallelBranchHom G₀ k₂ (.intern y)
  have hu : (parallel G₀).level u = G₀.level (.intern x) :=
    level_parallelBranchHom G₀ k₁ (.intern x)
  have hv : (parallel G₀).level v = G₀.level (.intern y) :=
    level_parallelBranchHom G₀ k₂ (.intern y)
  have hle_bot : (parallel G₀).toSimpleGraph.dist u v ≤
      G₀.level (.intern x) + G₀.level (.intern y) := by
    have htri := (parallel G₀).connected.dist_triangle (u := u) (v := (parallel G₀).bot) (w := v)
    rw [@SimpleGraph.dist_comm _ (parallel G₀).toSimpleGraph u (parallel G₀).bot,
      simpleGraph_dist_bot_right, simpleGraph_dist_bot_right, hu, hv] at htri
    exact htri
  have hle_top : (parallel G₀).toSimpleGraph.dist u v ≤
      (G₀.height - G₀.level (.intern x)) + (G₀.height - G₀.level (.intern y)) := by
    have htri := (parallel G₀).connected.dist_triangle (u := u) (v := (parallel G₀).top) (w := v)
    rw [@SimpleGraph.dist_comm _ (parallel G₀).toSimpleGraph (parallel G₀).top v,
      simpleGraph_dist_top_left, simpleGraph_dist_top_left, height_parallel, hu, hv] at htri
    exact htri
  have hge : min (G₀.level (.intern x) + G₀.level (.intern y))
      ((G₀.height - G₀.level (.intern x)) + (G₀.height - G₀.level (.intern y))) ≤
      (parallel G₀).toSimpleGraph.dist u v := by
    rcases (parallel G₀).connected.exists_walk_length_eq_dist u v with ⟨w, hw⟩
    rcases walk_parallel_intern_ne_dist_le G₀ k₁ k₂ hk w
        ⟨x, (parallelBranchHom_intern G₀ k₁ x).symm⟩
        ⟨y, (parallelBranchHom_intern G₀ k₂ y).symm⟩ with ⟨p, rfl | rfl, hp⟩
    · rw [@SimpleGraph.dist_comm _ (parallel G₀).toSimpleGraph u (parallel G₀).bot,
        simpleGraph_dist_bot_right, simpleGraph_dist_bot_right, hu, hv, hw] at hp
      exact le_trans (min_le_left _ _) hp
    · rw [@SimpleGraph.dist_comm _ (parallel G₀).toSimpleGraph (parallel G₀).top v,
        simpleGraph_dist_top_left, simpleGraph_dist_top_left, height_parallel, hu, hv, hw] at hp
      exact le_trans (min_le_right _ _) hp
  rw [dist_eq]
  exact_mod_cast le_antisymm (le_min hle_bot hle_top) hge

/-! ### 3. Non-Triviality Criterion and Parallel Single-Edge Degeneracy -/

/-- A countably branching bundle graph is non-trivial if its vertex set is infinite
(Baudier–Gartland–Schlumprecht 2020). -/
def IsNonTrivial (G : BundleGraph) : Prop := Infinite G.Vert

theorem isNonTrivial_def (G : BundleGraph) : G.IsNonTrivial = Infinite G.Vert := by rfl

theorem isNonTrivial_iff_infinite (G : BundleGraph) : G.IsNonTrivial ↔ Infinite G.Vert := by rfl

/-- Syntactic criterion for internal branching: `G` contains a `parallel G₀` sub-term whose
branch `G₀` has height at least `2` (equivalently, has at least one internal vertex). -/
def HasInternalBranching : BundleGraph → Prop
  | edge => False
  | series G₁ G₂ => G₁.HasInternalBranching ∨ G₂.HasInternalBranching
  | parallel G₀ => 2 ≤ G₀.height ∨ G₀.HasInternalBranching

@[simp] theorem not_hasInternalBranching_edge : ¬ edge.HasInternalBranching := by exact id

@[simp, grind =] theorem hasInternalBranching_series (G₁ G₂ : BundleGraph) :
    (series G₁ G₂).HasInternalBranching ↔
      G₁.HasInternalBranching ∨ G₂.HasInternalBranching := by rfl

private lemma two_le_height_of_hasInternalBranching :
    {G : BundleGraph} → G.HasInternalBranching → 2 ≤ G.height
  | edge, h => False.elim h
  | series G₁ G₂, _ => by
      have h₁ := G₁.one_le_height; have h₂ := G₂.one_le_height
      rw [height_series]; omega
  | parallel G₀, h => by
      rw [height_parallel]
      exact h.elim id two_le_height_of_hasInternalBranching

@[simp, grind =]
theorem hasInternalBranching_parallel (G₀ : BundleGraph) :
    (parallel G₀).HasInternalBranching ↔ 2 ≤ G₀.height :=
  ⟨fun h ↦ h.elim id two_le_height_of_hasInternalBranching, Or.inl⟩

private lemma nonempty_internalVert_iff_two_le_height :
    (G : BundleGraph) → (Nonempty G.InternalVert ↔ 2 ≤ G.height)
  | edge => ⟨fun ⟨x⟩ ↦ Empty.elim x, fun h ↦ by rw [height_edge] at h; omega⟩
  | series G₁ G₂ => by
      have h₁ := G₁.one_le_height; have h₂ := G₂.one_le_height
      exact ⟨fun _ ↦ by rw [height_series]; omega, fun _ ↦ ⟨Sum.inr (Sum.inl ())⟩⟩
  | parallel G₀ => by
      rw [InternalVert, height_parallel, ← nonempty_internalVert_iff_two_le_height G₀]
      exact ⟨fun ⟨⟨_, x⟩⟩ ↦ ⟨x⟩, fun ⟨x⟩ ↦ ⟨(0, x)⟩⟩

private lemma infinite_vert_iff_infinite_internalVert (G : BundleGraph) :
    Infinite G.Vert ↔ Infinite G.InternalVert := by
  change Infinite (PoleOrInternal G.InternalVert) ↔ Infinite G.InternalVert
  rw [poleOrInternalEquivOption.infinite_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ Infinite.of_injective (fun x ↦ some (some x))
    (fun _ _ h ↦ Option.some_injective _ (Option.some_injective _ h))⟩
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  cases nonempty_fintype G.InternalVert
  have : Finite (Option (Option G.InternalVert)) := inferInstance
  exact not_infinite_iff_finite.mpr this h

private lemma infinite_internalVert_iff_hasInternalBranching :
    (G : BundleGraph) → (Infinite G.InternalVert ↔ G.HasInternalBranching)
  | edge => ⟨fun h ↦ Empty.elim h.nonempty.some, False.elim⟩
  | series G₁ G₂ => by
      rw [InternalVert, hasInternalBranching_series,
        ← infinite_internalVert_iff_hasInternalBranching G₁,
        ← infinite_internalVert_iff_hasInternalBranching G₂]
      refine ⟨fun h ↦ ?_, ?_⟩
      · by_contra hboth
        push Not at hboth
        rcases hboth with ⟨h₁, h₂⟩
        cases nonempty_fintype G₁.InternalVert
        cases nonempty_fintype G₂.InternalVert
        have : Finite (G₁.InternalVert ⊕ Unit ⊕ G₂.InternalVert) := inferInstance
        exact not_infinite_iff_finite.mpr this h
      · rintro (h₁ | h₂)
        · exact Infinite.of_injective Sum.inl Sum.inl_injective
        · exact Infinite.of_injective (fun y ↦ Sum.inr (Sum.inr y))
            (fun _ _ h ↦ Sum.inr_injective (Sum.inr_injective h))
  | parallel G₀ => by
      rw [InternalVert, hasInternalBranching_parallel,
        ← nonempty_internalVert_iff_two_le_height G₀]
      exact ⟨fun h ↦ ⟨h.nonempty.some.2⟩,
        fun ⟨x⟩ ↦ Infinite.of_injective (fun n : ℕ ↦ (n, x)) (fun _ _ h ↦ (Prod.mk.inj h).1)⟩

/-- A bundle graph is non-trivial (`Infinite G.Vert`) if and only if it satisfies the syntactic
branching criterion `G.HasInternalBranching`. -/
@[simp, grind =]
theorem isNonTrivial_iff_hasInternalBranching {G : BundleGraph} :
    G.IsNonTrivial ↔ G.HasInternalBranching := by
  rw [isNonTrivial_iff_infinite, infinite_vert_iff_infinite_internalVert,
    infinite_internalVert_iff_hasInternalBranching]

/-- Every non-trivial bundle graph has height at least `2`. -/
theorem two_le_height_of_isNonTrivial {G : BundleGraph} (h : G.IsNonTrivial) : 2 ≤ G.height :=
  two_le_height_of_hasInternalBranching (isNonTrivial_iff_hasInternalBranching.mp h)

/-- Graph isomorphism between the degenerate countable parallel gluing `parallel edge` and the
single-edge graph `edge`. -/
def parallelEdgeIsoEdge : (parallel edge).toSimpleGraph ≃g edge.toSimpleGraph where
  toFun | .bot => .bot | .top => .top | .intern ⟨_, x⟩ => Empty.elim x
  invFun := parallelBranchVert edge 0
  left_inv u := by rcases u with _ | _ | ⟨_, x⟩ <;> first | rfl | exact Empty.elim x
  right_inv u := by rcases u with _ | _ | x <;> first | rfl | exact Empty.elim x
  map_rel_iff' {u v} := by
    rcases u with _ | _ | ⟨_, x⟩
    · rcases v with _ | _ | ⟨_, y⟩
      · exact iff_of_false (edge.toSimpleGraph.loopless.irrefl _)
          ((parallel edge).toSimpleGraph.loopless.irrefl _)
      · exact iff_of_true adj_edge_bot_top ((parallelBranchHom edge 0).map_adj adj_edge_bot_top)
      · exact Empty.elim y
    · rcases v with _ | _ | ⟨_, y⟩
      · exact iff_of_true adj_edge_top_bot ((parallelBranchHom edge 0).map_adj adj_edge_top_bot)
      · exact iff_of_false (edge.toSimpleGraph.loopless.irrefl _)
          ((parallel edge).toSimpleGraph.loopless.irrefl _)
      · exact Empty.elim y
    · exact Empty.elim x

/-- Metric isometry equivalence between `(parallel edge).Vert` and `edge.Vert`. -/
def parallelEdgeIsometryEquiv : (parallel edge).Vert ≃ᵢ edge.Vert where
  toEquiv := parallelEdgeIsoEdge.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq, dist_eq]
    exact congrArg Nat.cast (parallelEdgeIsoEdge.dist_eq u v)

/-- The degenerate parallel gluing `parallel edge` has a finite (two-element) vertex set. -/
theorem fintype_vert_parallel_edge : Finite (parallel edge).Vert := by
  have : IsEmpty (parallel edge).InternalVert := ⟨fun ⟨_, x⟩ ↦ Empty.elim x⟩
  exact Finite.of_equiv (Option (Option (parallel edge).InternalVert))
    poleOrInternalEquivOption.symm

/-- The parallel gluing `parallel edge` of single edges is not non-trivial. -/
theorem not_isNonTrivial_parallel_edge : ¬ (parallel edge).IsNonTrivial := by simp

/-! ### 4. Edge Replacement, Iterated Bundle Graphs, and the Countably Branching Diamond -/

/-- Edge replacement $G_1 \oslash G_2$: replaces every edge of `G₁` by a copy of `G₂`. -/
def replace : BundleGraph → BundleGraph → BundleGraph
  | edge, G₂ => G₂
  | series A B, G₂ => series (A.replace G₂) (B.replace G₂)
  | parallel A, G₂ => parallel (A.replace G₂)

@[simp, grind =] theorem edge_replace (G : BundleGraph) : edge.replace G = G := by rfl

@[simp, grind =] theorem series_replace (A B G : BundleGraph) :
    (series A B).replace G = series (A.replace G) (B.replace G) := by rfl

@[simp, grind =] theorem parallel_replace (A G : BundleGraph) :
    (parallel A).replace G = parallel (A.replace G) := by rfl

/-- Right-identity monoid law $G \oslash P_1 = G$ for edge replacement. -/
@[simp, grind =]
theorem replace_edge : (G : BundleGraph) → G.replace edge = G
  | edge => by rfl
  | series A B => by simp [replace_edge A, replace_edge B]
  | parallel A => by simp [replace_edge A]

/-- Associativity $(G_1 \oslash G_2) \oslash G_3 = G_1 \oslash (G_2 \oslash G_3)$ of edge
replacement. -/
theorem replace_assoc :
    (G₁ G₂ G₃ : BundleGraph) → (G₁.replace G₂).replace G₃ = G₁.replace (G₂.replace G₃)
  | edge, _, _ => by rfl
  | series A B, G₂, G₃ => by simp [replace_assoc A G₂ G₃, replace_assoc B G₂ G₃]
  | parallel A, G₂, G₃ => by simp [replace_assoc A G₂ G₃]

/-- Sequence of iterated bundle graphs $(G^{\oslash (n+1)})_{n \in \mathbb{N}}$, with
`G.iterated 0 = G` and `G.iterated (n + 1) = G.replace (G.iterated n)`. -/
def iterated (G : BundleGraph) : ℕ → BundleGraph
  | 0 => G
  | n + 1 => G.replace (G.iterated n)

@[simp, grind =] theorem iterated_zero (G : BundleGraph) : G.iterated 0 = G := by rfl

@[simp, grind =] theorem iterated_succ (G : BundleGraph) (n : ℕ) :
    G.iterated (n + 1) = G.replace (G.iterated n) := by rfl

/-- Commuted recursion `G.iterated (n + 1) = (G.iterated n).replace G` from associativity. -/
theorem iterated_succ' (G : BundleGraph) :
    (n : ℕ) → G.iterated (n + 1) = (G.iterated n).replace G
  | 0 => by simp
  | n + 1 =>
      calc G.iterated (n + 2)
          = G.replace (G.iterated (n + 1)) := iterated_succ G (n + 1)
        _ = G.replace ((G.iterated n).replace G) := by rw [iterated_succ' G n]
        _ = (G.replace (G.iterated n)).replace G := (replace_assoc G (G.iterated n) G).symm
        _ = (G.iterated (n + 1)).replace G := by rw [← iterated_succ]

/-- Edge replacement multiplies heights: $(G_1 \oslash G_2).\mathrm{height} =
G_1.\mathrm{height} \cdot G_2.\mathrm{height}$. -/
@[simp, grind =]
theorem height_replace :
    (G₁ G₂ : BundleGraph) → (G₁.replace G₂).height = G₁.height * G₂.height
  | edge, _ => by simp
  | series A B, G₂ => by simp [height_replace A G₂, height_replace B G₂, Nat.add_mul]
  | parallel A, G₂ => by simp [height_replace A G₂]

/-- Iterated bundle graphs have exponential height `G.height ^ (n + 1)`. -/
@[simp, grind =]
theorem height_iterated (G : BundleGraph) :
    (n : ℕ) → (G.iterated n).height = G.height ^ (n + 1)
  | 0 => by simp
  | n + 1 => by rw [iterated_succ, height_replace, height_iterated G n, ← pow_succ']

/-- Canonical structural graph homomorphism embedding `G₂` as a replaced edge inside
`G₁.replace G₂`. -/
def replaceRightHom :
    (G₁ G₂ : BundleGraph) → G₂.toSimpleGraph →g (G₁.replace G₂).toSimpleGraph
  | edge, _ => SimpleGraph.Hom.id
  | series A B, G₂ => (seriesLeftHom (A.replace G₂) (B.replace G₂)).comp (replaceRightHom A G₂)
  | parallel A, G₂ => (parallelBranchHom (A.replace G₂) 0).comp (replaceRightHom A G₂)

/-- The canonical edge-copy embedding `replaceRightHom G₁ G₂` is a metric isometry. -/
theorem isometry_replaceRightHom :
    (G₁ G₂ : BundleGraph) → Isometry (replaceRightHom G₁ G₂)
  | edge, _ => isometry_id
  | series A B, G₂ =>
      (isometry_seriesLeftHom (A.replace G₂) (B.replace G₂)).comp (isometry_replaceRightHom A G₂)
  | parallel A, G₂ =>
      (isometry_parallelBranchHom (A.replace G₂) 0).comp (isometry_replaceRightHom A G₂)

/-- Replacing the edges of any bundle graph `G₁` by a non-trivial bundle graph `G₂` yields a
non-trivial bundle graph. -/
theorem IsNonTrivial.replace_right {G₁ G₂ : BundleGraph} (h : G₂.IsNonTrivial) :
    (G₁.replace G₂).IsNonTrivial := by
  induction G₁ with
  | edge => exact h
  | series A B ihA _ =>
      rw [series_replace, isNonTrivial_iff_hasInternalBranching, hasInternalBranching_series]
      exact Or.inl (isNonTrivial_iff_hasInternalBranching.mp ihA)
  | parallel A ihA =>
      rw [parallel_replace, isNonTrivial_iff_hasInternalBranching, hasInternalBranching_parallel]
      exact two_le_height_of_isNonTrivial ihA

/-- Replacing every edge of a non-trivial bundle graph `G₁` by an arbitrary bundle graph `G₂`
preserves non-triviality. -/
theorem IsNonTrivial.replace_left {G₁ G₂ : BundleGraph} (h : G₁.IsNonTrivial) :
    (G₁.replace G₂).IsNonTrivial := by
  induction G₁ with
  | edge => simp at h
  | series A B ihA ihB =>
      rw [isNonTrivial_iff_hasInternalBranching, hasInternalBranching_series] at h
      rw [series_replace, isNonTrivial_iff_hasInternalBranching, hasInternalBranching_series]
      exact h.elim
        (fun hA ↦ Or.inl (isNonTrivial_iff_hasInternalBranching.mp
          (ihA (isNonTrivial_iff_hasInternalBranching.mpr hA))))
        (fun hB ↦ Or.inr (isNonTrivial_iff_hasInternalBranching.mp
          (ihB (isNonTrivial_iff_hasInternalBranching.mpr hB))))
  | parallel A _ =>
      rw [isNonTrivial_iff_hasInternalBranching, hasInternalBranching_parallel] at h
      rw [parallel_replace, isNonTrivial_iff_hasInternalBranching, hasInternalBranching_parallel,
        height_replace]
      exact le_trans h (Nat.le_mul_of_pos_right _ G₂.height_pos)

/-- Every iterate `G.iterated n` of a non-trivial bundle graph `G` is non-trivial. -/
theorem IsNonTrivial.iterated {G : BundleGraph} (h : G.IsNonTrivial) :
    (n : ℕ) → (G.iterated n).IsNonTrivial
  | 0 => h
  | n + 1 => (h.iterated n).replace_right

/-- Every iterate `G.iterated n` of a non-trivial bundle graph `G` has height at least
`2 ^ (n + 1)`. -/
theorem two_pow_le_height_iterated {G : BundleGraph} (h : G.IsNonTrivial) (n : ℕ) :
    2 ^ (n + 1) ≤ (G.iterated n).height := by
  rw [height_iterated]
  exact Nat.pow_le_pow_left (two_le_height_of_isNonTrivial h) (n + 1)

/-- The countably branching diamond graph $D_1 = \mathrm{parallel}(\mathrm{series}(P_1, P_1))$
consisting of countably infinitely many length-$2$ paths glued at their bottoms and tops. -/
def diamondGraph : BundleGraph := parallel (series edge edge)

theorem diamondGraph_def : diamondGraph = parallel (series edge edge) := by rfl

/-- The countably branching diamond graph has height `2`. -/
@[simp, grind =]
theorem height_diamondGraph : diamondGraph.height = 2 := by simp [diamondGraph]

/-- The countably branching diamond graph is non-trivial (`Infinite diamondGraph.Vert`). -/
theorem isNonTrivial_diamondGraph : diamondGraph.IsNonTrivial := by simp [diamondGraph]

end BundleGraph

end SimpleGraph
