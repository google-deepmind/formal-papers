module

public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases

/-!
# Modular-Width of Simple Graphs

This module develops the modular-width invariant of simple graphs (Gajarský–Lampis–Ordyniak
2013) over canonical `SimpleGraph` carriers using standard Lean axioms:

1. **Modular expressions (`def:sd_mw_expr`)**: `ModularExpr`, `ModularExpr.Vertex`,
   `ModularExpr.graph`, `ModularExpr.width`, `ModularExpr.size`, and `ModularExpr.compl`.
2. **Bounded width & infimum (`def:sd_mw_width`, `prop:sd_mw_basic`)**: `HasModularWidth`,
   `modularWidth`, monotonicity, isomorphism invariance, subsingleton/cardinality bounds,
   closure under `⊕g`, `join`, `subst`, `ᶜ`, `induce` / `↪g`, and exact `⊕g`, `join`, `ᶜ` laws.
3. **Cographs & partitions (`thm:sd_mw_cograph_partition`)**: `modularWidth = 0` iff `IsCograph`
   via `IsCotree`, and `HasModularWidth.exists_isModularPartition_of_connected`.
4. **Prime graphs & witnesses (`thm:sd_mw_prime_and_witnesses`)**:
   `IsPrimeGraph.modularWidth_eq_card` and exact values on `⊥`, `⊤`, `cycleGraph 4`,
   `pathGraph 4`, non-cographs, and `cycleGraph n` (`5 ≤ n`).

## Source correspondence

* — `SimpleGraph.ModularExpr`, `SimpleGraph.ModularExpr.Vertex`,
  `SimpleGraph.instFintypeModularExprVertex`, `SimpleGraph.instDecidableEqModularExprVertex`,
  `SimpleGraph.instNonemptyModularExprVertex`, `SimpleGraph.ModularExpr.graph`,
  `SimpleGraph.ModularExpr.width`, `SimpleGraph.ModularExpr.width_vertex`,
  `SimpleGraph.ModularExpr.width_disjointUnion`, `SimpleGraph.ModularExpr.width_join`,
  `SimpleGraph.ModularExpr.width_subst`, `SimpleGraph.ModularExpr.size`,
  `SimpleGraph.ModularExpr.size_vertex`, `SimpleGraph.ModularExpr.size_disjointUnion`,
  `SimpleGraph.ModularExpr.size_join`, `SimpleGraph.ModularExpr.size_subst`,
  `SimpleGraph.ModularExpr.one_le_size`, `SimpleGraph.ModularExpr.size_lt_subst`,
  `SimpleGraph.ModularExpr.compl`, `SimpleGraph.ModularExpr.compl_vertex`,
  `SimpleGraph.ModularExpr.compl_disjointUnion`, `SimpleGraph.ModularExpr.compl_join`,
  `SimpleGraph.ModularExpr.compl_subst`, `SimpleGraph.ModularExpr.width_compl`.
* — `SimpleGraph.HasModularWidth`, `SimpleGraph.hasModularWidth_def`,
  `SimpleGraph.hasModularWidth_iff`, `SimpleGraph.modularWidth`, `SimpleGraph.modularWidth_def`.
* — `SimpleGraph.HasModularWidth.mono`,
  `SimpleGraph.Iso.hasModularWidth_iff`, `SimpleGraph.hasModularWidth_of_subsingleton`,
  `SimpleGraph.hasModularWidth_card`, `SimpleGraph.HasModularWidth.disjointUnion`,
  `SimpleGraph.HasModularWidth.disjointUnion_max`, `SimpleGraph.HasModularWidth.join`,
  `SimpleGraph.HasModularWidth.join_max`, `SimpleGraph.HasModularWidth.subst`,
  `SimpleGraph.HasModularWidth.compl`, `SimpleGraph.hasModularWidth_compl`,
  `SimpleGraph.HasModularWidth.induce`, `SimpleGraph.Embedding.hasModularWidth`,
  `SimpleGraph.hasModularWidth_sum_iff`, `SimpleGraph.hasModularWidth_join_iff`,
  `SimpleGraph.HasModularWidth.modularWidth_le`, `SimpleGraph.hasModularWidth_modularWidth`,
  `SimpleGraph.modularWidth_le_iff`, `SimpleGraph.exists_modularExpr_modularWidth`,
  `SimpleGraph.modularWidth_le_card`, `SimpleGraph.Iso.modularWidth_eq`,
  `SimpleGraph.modularWidth_of_subsingleton`, `SimpleGraph.modularWidth_compl`,
  `SimpleGraph.modularWidth_induce_le`, `SimpleGraph.Embedding.modularWidth_le`,
  `SimpleGraph.modularWidth_sum`, `SimpleGraph.modularWidth_join`.
* — `SimpleGraph.HasModularWidth.isCograph`,
  `SimpleGraph.IsCotree.hasModularWidth_zero`, `SimpleGraph.hasModularWidth_zero_iff_isCograph`,
  `SimpleGraph.modularWidth_eq_zero_iff_isCograph`,
  `SimpleGraph.HasModularWidth.exists_isModularPartition_of_nontrivial`,
  `SimpleGraph.HasModularWidth.exists_isModularPartition_of_connected`.
* — `SimpleGraph.IsPrimeGraph.modularWidth_eq_card`,
  `SimpleGraph.modularWidth_bot`, `SimpleGraph.modularWidth_top`,
  `SimpleGraph.modularWidth_cycleGraph_four`, `SimpleGraph.modularWidth_pathGraph_four`,
  `SimpleGraph.one_le_modularWidth_pathGraph_four`,
  `SimpleGraph.four_le_modularWidth_of_not_isCograph`,
  `SimpleGraph.modularWidth_cycleGraph_of_five_le`.

## References

* Michal Dvořák, Dušan Knop, Michal Opler, Jan Pokorný, Ondřej Suchý, et al., *Density of
  Traceable Graphs*, arXiv:2506.22269 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### Modular expressions, semantics, width, and size -/

section ModularExpr

/-- Algebraic expression trees generating finite nonempty simple graphs from single vertices via
disjoint unions, complete joins, and `p`-ary graph substitutions (`0 < p`). -/
inductive ModularExpr : Type
  | vertex : ModularExpr
  | disjointUnion (e₁ e₂ : ModularExpr) : ModularExpr
  | join (e₁ e₂ : ModularExpr) : ModularExpr
  | subst (p : ℕ) (hp : 0 < p) (Q : SimpleGraph (Fin p)) (children : Fin p → ModularExpr) :
      ModularExpr

/-- The vertex type realized by a modular expression `e : ModularExpr`. -/
@[expose] def ModularExpr.Vertex : ModularExpr → Type
  | .vertex => Unit
  | .disjointUnion e₁ e₂ | .join e₁ e₂ => e₁.Vertex ⊕ e₂.Vertex
  | .subst p _ _ children => Σ i : Fin p, (children i).Vertex

/-- Finite type structure on `e.Vertex` for every modular expression `e`. -/
instance instFintypeModularExprVertex : (e : ModularExpr) → Fintype e.Vertex
  | .vertex => inferInstanceAs (Fintype Unit)
  | .disjointUnion e₁ e₂ | .join e₁ e₂ =>
    let _ := instFintypeModularExprVertex e₁; let _ := instFintypeModularExprVertex e₂
    inferInstanceAs (Fintype (e₁.Vertex ⊕ e₂.Vertex))
  | .subst p _ _ children =>
    let _ := fun i ↦ instFintypeModularExprVertex (children i)
    inferInstanceAs (Fintype (Σ i : Fin p, (children i).Vertex))

/-- Decidable vertex equality on `e.Vertex` for every modular expression `e`. -/
instance instDecidableEqModularExprVertex : (e : ModularExpr) → DecidableEq e.Vertex
  | .vertex => inferInstanceAs (DecidableEq Unit)
  | .disjointUnion e₁ e₂ | .join e₁ e₂ =>
    let _ := instDecidableEqModularExprVertex e₁; let _ := instDecidableEqModularExprVertex e₂
    inferInstanceAs (DecidableEq (e₁.Vertex ⊕ e₂.Vertex))
  | .subst p _ _ children =>
    let _ := fun i ↦ instDecidableEqModularExprVertex (children i)
    inferInstanceAs (DecidableEq (Σ i : Fin p, (children i).Vertex))

/-- Every modular expression `e : ModularExpr` realizes a nonempty vertex type `e.Vertex`. -/
instance instNonemptyModularExprVertex : (e : ModularExpr) → Nonempty e.Vertex
  | .vertex => ⟨()⟩
  | .disjointUnion e₁ _ | .join e₁ _ =>
    let ⟨v⟩ := instNonemptyModularExprVertex e₁; ⟨.inl v⟩
  | .subst _ hp _ children =>
    let ⟨v⟩ := instNonemptyModularExprVertex (children ⟨0, hp⟩); ⟨⟨⟨0, hp⟩, v⟩⟩

/-- The simple graph `e.graph : SimpleGraph e.Vertex` realized by a modular expression `e`. -/
@[expose] def ModularExpr.graph : (e : ModularExpr) → SimpleGraph e.Vertex
  | .vertex => ⊥
  | .disjointUnion e₁ e₂ => e₁.graph ⊕g e₂.graph
  | .join e₁ e₂ => e₁.graph.join e₂.graph
  | .subst _ _ Q children => Q.subst (fun i ↦ (children i).graph)

/-- The modular-width `e.width` of a modular expression `e`: maximum quotient size `p` over all
`subst` nodes (`0` on `vertex`, `disjointUnion`, `join`). -/
def ModularExpr.width : ModularExpr → ℕ
  | .vertex => 0
  | .disjointUnion e₁ e₂ | .join e₁ e₂ => max e₁.width e₂.width
  | .subst p _ _ children => max p (Finset.univ.sup fun i ↦ (children i).width)

@[simp] theorem ModularExpr.width_vertex : ModularExpr.vertex.width = 0 := (rfl)

@[simp] theorem ModularExpr.width_disjointUnion (e₁ e₂ : ModularExpr) :
    (ModularExpr.disjointUnion e₁ e₂).width = max e₁.width e₂.width := (rfl)

@[simp] theorem ModularExpr.width_join (e₁ e₂ : ModularExpr) :
    (ModularExpr.join e₁ e₂).width = max e₁.width e₂.width := (rfl)

@[simp] theorem ModularExpr.width_subst (p : ℕ) (hp : 0 < p) (Q : SimpleGraph (Fin p))
    (children : Fin p → ModularExpr) : (ModularExpr.subst p hp Q children).width =
      max p (Finset.univ.sup fun i ↦ (children i).width) := (rfl)

/-- The node-count size `e.size` of a modular expression `e` (always at least `1`). -/
def ModularExpr.size : ModularExpr → ℕ
  | .vertex => 1
  | .disjointUnion e₁ e₂ | .join e₁ e₂ => e₁.size + e₂.size + 1
  | .subst _ _ _ children => (∑ i, (children i).size) + 1

@[simp] theorem ModularExpr.size_vertex : ModularExpr.size .vertex = 1 := (rfl)

@[simp] theorem ModularExpr.size_disjointUnion (e₁ e₂ : ModularExpr) :
    (ModularExpr.disjointUnion e₁ e₂).size = e₁.size + e₂.size + 1 := (rfl)

@[simp] theorem ModularExpr.size_join (e₁ e₂ : ModularExpr) :
    (ModularExpr.join e₁ e₂).size = e₁.size + e₂.size + 1 := (rfl)

@[simp] theorem ModularExpr.size_subst (p : ℕ) (hp : 0 < p) (Q : SimpleGraph (Fin p))
    (children : Fin p → ModularExpr) :
    (ModularExpr.subst p hp Q children).size = (∑ i, (children i).size) + 1 := (rfl)

/-- Every modular expression has positive size at least `1`. -/
theorem ModularExpr.one_le_size (e : ModularExpr) : 1 ≤ e.size := by cases e <;> simp

/-- Every child of a `subst` expression has strictly smaller size than the parent expression. -/
theorem ModularExpr.size_lt_subst (p : ℕ) (hp : 0 < p) (Q : SimpleGraph (Fin p))
    (children : Fin p → ModularExpr) (i : Fin p) :
    (children i).size < (ModularExpr.subst p hp Q children).size := by
  rw [ModularExpr.size_subst]
  have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((children j).size)) (Finset.mem_univ i)
  omega

/-- The De Morgan dual modular expression `e.compl`, swapping `disjointUnion` and `join` and
complementing every `subst` pattern graph. -/
def ModularExpr.compl : ModularExpr → ModularExpr
  | .vertex => .vertex
  | .disjointUnion e₁ e₂ => .join e₁.compl e₂.compl
  | .join e₁ e₂ => .disjointUnion e₁.compl e₂.compl
  | .subst p hp Q children => .subst p hp Qᶜ (fun i ↦ (children i).compl)

@[simp] theorem ModularExpr.compl_vertex : ModularExpr.vertex.compl = .vertex := (rfl)

@[simp] theorem ModularExpr.compl_disjointUnion (e₁ e₂ : ModularExpr) :
    (ModularExpr.disjointUnion e₁ e₂).compl = .join e₁.compl e₂.compl := (rfl)

@[simp] theorem ModularExpr.compl_join (e₁ e₂ : ModularExpr) :
    (ModularExpr.join e₁ e₂).compl = .disjointUnion e₁.compl e₂.compl := (rfl)

@[simp] theorem ModularExpr.compl_subst (p : ℕ) (hp : 0 < p) (Q : SimpleGraph (Fin p))
    (children : Fin p → ModularExpr) : (ModularExpr.subst p hp Q children).compl =
      .subst p hp Qᶜ (fun i ↦ (children i).compl) := (rfl)

/-- Dualizing a modular expression preserves its width. -/
@[simp] theorem ModularExpr.width_compl (e : ModularExpr) : e.compl.width = e.width := by
  induction e with
  | vertex => rfl
  | disjointUnion _ _ ih₁ ih₂ | join _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | subst p _ _ _ ih =>
    simp only [compl_subst, width_subst]
    exact congrArg (max p) (Finset.sup_congr rfl fun i _ ↦ ih i)

private def sumCongrIso {V₁ V₂ W₁ W₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ ≃g H₁) (g : G₂ ≃g H₂) :
    (G₁ ⊕g G₂) ≃g (H₁ ⊕g H₂) :=
  ⟨f.toEquiv.sumCongr g.toEquiv, by rintro (u | u) (v | v) <;> simp [f.map_adj_iff, g.map_adj_iff]⟩

private def substCongrFiberIso {I : Type*} (Q : SimpleGraph I) {W₁ W₂ : I → Type*}
    {H₁ : ∀ i : I, SimpleGraph (W₁ i)} {H₂ : ∀ i : I, SimpleGraph (W₂ i)}
    (f : ∀ i : I, H₁ i ≃g H₂ i) : Q.subst H₁ ≃g Q.subst H₂ :=
  ⟨Equiv.sigmaCongrRight (fun i ↦ (f i).toEquiv), by
    rintro ⟨i, u⟩ ⟨j, v⟩; rcases eq_or_ne i j with rfl | hij <;> simp [*, (f _).map_adj_iff]⟩

private def substReindexIso {I J : Type*} {W : I → Type*} (e : J ≃ I) (Q : SimpleGraph I)
    (H : ∀ i : I, SimpleGraph (W i)) : (Q.comap e).subst (fun j ↦ H (e j)) ≃g Q.subst H :=
  ⟨Equiv.sigmaCongr e (fun _ ↦ Equiv.refl _), by
    rintro ⟨j₁, u₁⟩ ⟨j₂, u₂⟩; rcases eq_or_ne j₁ j₂ with rfl | hj
    · simp [Equiv.sigmaCongr, Equiv.sigmaCongrLeft]
    · change (Q.subst H).Adj ⟨e j₁, u₁⟩ ⟨e j₂, u₂⟩ ↔
        ((Q.comap e).subst (fun j ↦ H (e j))).Adj ⟨j₁, u₁⟩ ⟨j₂, u₂⟩
      rw [subst_adj_mk_of_ne (e.injective.ne hj), subst_adj_mk_of_ne hj]; rfl⟩

private lemma ModularExpr.nonempty_complIso (e : ModularExpr) :
    Nonempty (e.compl.graph ≃g e.graphᶜ) := by
  induction e with
  | vertex => exact ⟨⟨Equiv.refl Unit, fun {a b} ↦ by
      have h : a = b := Unit.ext a b; subst h; simp [ModularExpr.graph]⟩⟩
  | disjointUnion e₁ e₂ ih₁ ih₂ =>
    obtain ⟨φ₁⟩ := ih₁; obtain ⟨φ₂⟩ := ih₂
    exact ⟨(Iso.joinCongr φ₁ φ₂).trans ⟨Equiv.refl _, fun {x y} ↦
      (compl_sum_eq_join_compl e₁.graph e₂.graph ▸ Iff.rfl :
        (e₁.graph ⊕g e₂.graph)ᶜ.Adj x y ↔ _)⟩⟩
  | join e₁ e₂ ih₁ ih₂ =>
    obtain ⟨φ₁⟩ := ih₁; obtain ⟨φ₂⟩ := ih₂
    exact ⟨(sumCongrIso φ₁ φ₂).trans ⟨Equiv.refl _, fun {x y} ↦
      (compl_join_eq_sum_compl e₁.graph e₂.graph ▸ Iff.rfl :
        (e₁.graph.join e₂.graph)ᶜ.Adj x y ↔ _)⟩⟩
  | subst p hp Q children ih =>
    let φ : ∀ i : Fin p, (children i).compl.graph ≃g (children i).graphᶜ := fun i ↦ (ih i).some
    refine ⟨⟨Equiv.sigmaCongrRight (fun i ↦ (φ i).toEquiv), ?_⟩⟩
    rintro ⟨i, u⟩ ⟨j, v⟩; rcases eq_or_ne i j with rfl | hij
    · change (Q.subst fun k ↦ (children k).graph)ᶜ.Adj ⟨i, φ i u⟩ ⟨i, φ i v⟩ ↔
        (Qᶜ.subst fun k ↦ (children k).compl.graph).Adj ⟨i, u⟩ ⟨i, v⟩
      rw [compl_adj, subst_adj_mk_same, subst_adj_mk_same]
      have hne : (⟨i, φ i u⟩ : Σ k, (children k).Vertex) ≠ ⟨i, φ i v⟩ ↔ φ i u ≠ φ i v := by simp
      rw [hne, ← compl_adj]; exact (φ i).map_adj_iff
    · have hne' : (⟨i, φ i u⟩ : Σ k, (children k).Vertex) ≠ ⟨j, φ j v⟩ :=
        fun h ↦ hij (congrArg Sigma.fst h)
      change (Q.subst fun k ↦ (children k).graph)ᶜ.Adj ⟨i, φ i u⟩ ⟨j, φ j v⟩ ↔
        (Qᶜ.subst fun k ↦ (children k).compl.graph).Adj ⟨i, u⟩ ⟨j, v⟩
      rw [compl_adj, subst_adj_mk_of_ne hij, subst_adj_mk_of_ne hij, compl_adj]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨hij, h⟩, fun ⟨_, h⟩ ↦ ⟨hne', h⟩⟩

end ModularExpr

/-! ### Bounded modular-width and `SimpleGraph.modularWidth` -/

section ModularWidthDefs

variable {V W : Type*}

/-- A simple graph `G : SimpleGraph V` *has modular-width at most `m`* if there exists a modular
expression `e : ModularExpr` of width `e.width ≤ m` realizing a graph isomorphic to `G`. -/
def HasModularWidth (G : SimpleGraph V) (m : ℕ) : Prop :=
  ∃ e : ModularExpr, e.width ≤ m ∧ Nonempty (G ≃g e.graph)

/-- Definitional unfolding of `SimpleGraph.HasModularWidth`. -/
lemma hasModularWidth_def (G : SimpleGraph V) (m : ℕ) :
    G.HasModularWidth m = ∃ e : ModularExpr, e.width ≤ m ∧ Nonempty (G ≃g e.graph) := (rfl)

/-- Equivalence unfolding `SimpleGraph.HasModularWidth`. -/
@[grind =] theorem hasModularWidth_iff {G : SimpleGraph V} {m : ℕ} :
    G.HasModularWidth m ↔ ∃ e : ModularExpr, e.width ≤ m ∧ Nonempty (G ≃g e.graph) := Iff.rfl

/-- The *modular-width* `G.modularWidth` of a simple graph `G` is the infimum of all `m : ℕ`
such that `G.HasModularWidth m`. -/
noncomputable def modularWidth (G : SimpleGraph V) : ℕ := sInf {m : ℕ | G.HasModularWidth m}

/-- Definitional unfolding of `SimpleGraph.modularWidth`. -/
lemma modularWidth_def (G : SimpleGraph V) :
    G.modularWidth = sInf {m : ℕ | G.HasModularWidth m} := (rfl)

/-- Width monotonicity of `SimpleGraph.HasModularWidth`. -/
theorem HasModularWidth.mono {G : SimpleGraph V} {m n : ℕ} (h : G.HasModularWidth m)
    (hmn : m ≤ n) : G.HasModularWidth n :=
  let ⟨e, hew, iso⟩ := h; ⟨e, hew.trans hmn, iso⟩

/-- Graph isomorphism invariance of `SimpleGraph.HasModularWidth`. -/
theorem Iso.hasModularWidth_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {m : ℕ} :
    G.HasModularWidth m ↔ H.HasModularWidth m :=
  ⟨fun ⟨expr, hw, ⟨φ⟩⟩ ↦ ⟨expr, hw, ⟨e.symm.trans φ⟩⟩,
   fun ⟨expr, hw, ⟨φ⟩⟩ ↦ ⟨expr, hw, ⟨e.trans φ⟩⟩⟩

/-- Every nonempty simple graph on a subsingleton vertex type has modular-width at most `m`. -/
theorem hasModularWidth_of_subsingleton [Subsingleton V] [Nonempty V] (G : SimpleGraph V)
    (m : ℕ) : G.HasModularWidth m :=
  ⟨.vertex, Nat.zero_le m, ⟨⟨⟨fun _ ↦ (), fun _ ↦ Classical.arbitrary V,
    fun _ ↦ Subsingleton.elim _ _, fun x ↦ Unit.ext () x⟩, fun {u v} ↦ by
      have h : u = v := Subsingleton.elim u v; subst h; simp [ModularExpr.graph]⟩⟩⟩

/-- Every finite nonempty simple graph `G : SimpleGraph V` has modular-width at most `Nat.card V`.
-/
theorem hasModularWidth_card [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.HasModularWidth (Nat.card V) := by
  let _ : Fintype V := Fintype.ofFinite V
  let p := Fintype.card V; let eV : V ≃ Fin p := Fintype.equivFin V
  let Q : SimpleGraph (Fin p) := G.comap eV.symm
  refine ⟨.subst p Fintype.card_pos Q (fun _ ↦ .vertex), by simp [p],
    ⟨⟨⟨fun v ↦ ⟨eV v, ()⟩, fun x ↦ eV.symm x.1, eV.symm_apply_apply,
      fun ⟨i, ()⟩ ↦ Sigma.ext (eV.apply_symm_apply i) (heq_of_eq rfl)⟩, fun {u v} ↦ ?_⟩⟩⟩
  rcases eq_or_ne (eV u) (eV v) with huv | huv
  · have h : u = v := eV.injective huv; subst h; simp [SimpleGraph.irrefl]
  · change (Q.subst (fun _ ↦ (⊥ : SimpleGraph Unit))).Adj ⟨eV u, ()⟩ ⟨eV v, ()⟩ ↔ G.Adj u v
    rw [subst_adj_mk_of_ne huv]; simp [Q, eV.symm_apply_apply]

/-- Disjoint union of graphs of width `≤ m₁` and `≤ m₂` has width `≤ max m₁ m₂`. -/
theorem HasModularWidth.disjointUnion_max {G : SimpleGraph V} {H : SimpleGraph W} {m₁ m₂ : ℕ}
    (hG : G.HasModularWidth m₁) (hH : H.HasModularWidth m₂) :
    (G ⊕g H).HasModularWidth (max m₁ m₂) :=
  let ⟨e₁, hw₁, ⟨φ₁⟩⟩ := hG; let ⟨e₂, hw₂, ⟨φ₂⟩⟩ := hH
  ⟨.disjointUnion e₁ e₂, max_le_max hw₁ hw₂, ⟨sumCongrIso φ₁ φ₂⟩⟩

/-- Disjoint union preserves bounded modular-width `m`. -/
theorem HasModularWidth.disjointUnion {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hG : G.HasModularWidth m) (hH : H.HasModularWidth m) : (G ⊕g H).HasModularWidth m :=
  max_self m ▸ hG.disjointUnion_max hH

/-- Complete join of graphs of width `≤ m₁` and `≤ m₂` has width `≤ max m₁ m₂`. -/
theorem HasModularWidth.join_max {G : SimpleGraph V} {H : SimpleGraph W} {m₁ m₂ : ℕ}
    (hG : G.HasModularWidth m₁) (hH : H.HasModularWidth m₂) :
    (G.join H).HasModularWidth (max m₁ m₂) :=
  let ⟨e₁, hw₁, ⟨φ₁⟩⟩ := hG; let ⟨e₂, hw₂, ⟨φ₂⟩⟩ := hH
  ⟨.join e₁ e₂, max_le_max hw₁ hw₂, ⟨Iso.joinCongr φ₁ φ₂⟩⟩

/-- Complete join preserves bounded modular-width `m`. -/
theorem HasModularWidth.join {G : SimpleGraph V} {H : SimpleGraph W} {m : ℕ}
    (hG : G.HasModularWidth m) (hH : H.HasModularWidth m) : (G.join H).HasModularWidth m :=
  max_self m ▸ hG.join_max hH

/-- Graph substitution `Q.subst H` of fiber graphs `(H i)` of modular-width at most `m` into a
`p`-vertex base graph `Q` (`0 < p`) has modular-width at most `max p m`. -/
theorem HasModularWidth.subst {p : ℕ} (hp : 0 < p) (Q : SimpleGraph (Fin p))
    {W : Fin p → Type*} (H : ∀ i : Fin p, SimpleGraph (W i)) {m : ℕ}
    (hH : ∀ i : Fin p, (H i).HasModularWidth m) : (Q.subst H).HasModularWidth (max p m) := by
  classical
  choose c hcw hφ using hH
  refine ⟨.subst p hp Q c, ?_, ⟨substCongrFiberIso Q (fun i ↦ (hφ i).some)⟩⟩
  rw [ModularExpr.width_subst]; exact max_le_max le_rfl (Finset.sup_le fun i _ ↦ hcw i)

/-- Graph complementation preserves `HasModularWidth m`. -/
theorem HasModularWidth.compl {G : SimpleGraph V} {m : ℕ} (hG : G.HasModularWidth m) :
    Gᶜ.HasModularWidth m := by
  obtain ⟨e, hew, ⟨φ⟩⟩ := hG; obtain ⟨ψ⟩ := e.nonempty_complIso
  exact ⟨e.compl, e.width_compl.symm ▸ hew, ⟨φ.compl.trans ψ.symm⟩⟩

/-- A simple graph's complement `Gᶜ` has modular-width at most `m` iff `G` does. -/
@[simp] theorem hasModularWidth_compl {G : SimpleGraph V} {m : ℕ} :
    Gᶜ.HasModularWidth m ↔ G.HasModularWidth m :=
  ⟨fun h ↦ compl_compl G ▸ h.compl, HasModularWidth.compl⟩

private def induceSumSplitEquiv {V₁ V₂ : Type*} (S : Set (V₁ ⊕ V₂)) :
    S ≃ (Sum.inl ⁻¹' S) ⊕ (Sum.inr ⁻¹' S) :=
  ⟨fun | ⟨.inl u, hu⟩ => .inl ⟨u, hu⟩ | ⟨.inr v, hv⟩ => .inr ⟨v, hv⟩,
   fun | .inl u => ⟨.inl u.val, u.property⟩ | .inr v => ⟨.inr v.val, v.property⟩,
   by rintro ⟨u | v, _⟩ <;> rfl, by rintro (u | v) <;> rfl⟩

private def induceSumSideIso {V₁ V₂ A : Type*} {G₁ : SimpleGraph A} (K : SimpleGraph (V₁ ⊕ V₂))
    {S : Set (V₁ ⊕ V₂)} (ι : A → V₁ ⊕ V₂) (eSide : S ≃ (ι ⁻¹' S))
    (hK : ∀ u v, K.Adj (ι u) (ι v) ↔ G₁.Adj u v) (hι : ∀ x : S, ι (eSide x).val = x.val) :
    K.induce S ≃g G₁.induce (ι ⁻¹' S) :=
  ⟨eSide, fun {x y} ↦ by
    change G₁.Adj (eSide x).val (eSide y).val ↔ K.Adj x.val y.val
    rw [← hK (eSide x).val (eSide y).val, hι x, hι y]⟩

private lemma exists_induce_sum_like {e₁ e₂ : ModularExpr}
    {K : SimpleGraph (e₁.Vertex ⊕ e₂.Vertex)} {S : Set (e₁.Vertex ⊕ e₂.Vertex)} (hS : S.Nonempty)
    (ih₁ : ∀ {S₁ : Set e₁.Vertex}, S₁.Nonempty →
      ∃ e₁' : ModularExpr, e₁'.width ≤ e₁.width ∧ Nonempty (e₁.graph.induce S₁ ≃g e₁'.graph))
    (ih₂ : ∀ {S₂ : Set e₂.Vertex}, S₂.Nonempty →
      ∃ e₂' : ModularExpr, e₂'.width ≤ e₂.width ∧ Nonempty (e₂.graph.induce S₂ ≃g e₂'.graph))
    (hL : ∀ u v, K.Adj (.inl u) (.inl v) ↔ e₁.graph.Adj u v)
    (hR : ∀ u v, K.Adj (.inr u) (.inr v) ↔ e₂.graph.Adj u v)
    (hboth : (Sum.inl ⁻¹' S).Nonempty → (Sum.inr ⁻¹' S).Nonempty →
      ∃ e' : ModularExpr, e'.width ≤ max e₁.width e₂.width ∧ Nonempty (K.induce S ≃g e'.graph)) :
    ∃ e' : ModularExpr, e'.width ≤ max e₁.width e₂.width ∧ Nonempty (K.induce S ≃g e'.graph) := by
  by_cases h₁ : (Sum.inl ⁻¹' S).Nonempty <;> by_cases h₂ : (Sum.inr ⁻¹' S).Nonempty
  · exact hboth h₁ h₂
  · obtain ⟨e₁', hw₁, ⟨ψ₁⟩⟩ := ih₁ h₁
    let eSide : S ≃ (Sum.inl ⁻¹' S) :=
      ⟨fun | ⟨.inl u, hu⟩ => ⟨u, hu⟩ | ⟨.inr v, hv⟩ => (h₂ ⟨v, hv⟩).elim,
       fun u ↦ ⟨.inl u.val, u.property⟩, by rintro ⟨u | v, hx⟩ <;> [rfl; exact (h₂ ⟨v, hx⟩).elim],
       fun _ ↦ rfl⟩
    exact ⟨e₁', hw₁.trans (le_max_left _ _), ⟨(induceSumSideIso K Sum.inl eSide hL
      (by rintro ⟨u | v, hx⟩ <;> [rfl; exact (h₂ ⟨v, hx⟩).elim])).trans ψ₁⟩⟩
  · obtain ⟨e₂', hw₂, ⟨ψ₂⟩⟩ := ih₂ h₂
    let eSide : S ≃ (Sum.inr ⁻¹' S) :=
      ⟨fun | ⟨.inl u, hu⟩ => (h₁ ⟨u, hu⟩).elim | ⟨.inr v, hv⟩ => ⟨v, hv⟩,
       fun v ↦ ⟨.inr v.val, v.property⟩, by rintro ⟨u | v, hx⟩ <;> [exact (h₁ ⟨u, hx⟩).elim; rfl],
       fun _ ↦ rfl⟩
    exact ⟨e₂', hw₂.trans (le_max_right _ _), ⟨(induceSumSideIso K Sum.inr eSide hR
      (by rintro ⟨u | v, hx⟩ <;> [exact (h₁ ⟨u, hx⟩).elim; rfl])).trans ψ₂⟩⟩
  · rcases hS with ⟨u | v, huv⟩ <;> [exact (h₁ ⟨u, huv⟩).elim; exact (h₂ ⟨v, huv⟩).elim]

private lemma ModularExpr.exists_induce (e : ModularExpr) :
    ∀ {S : Set e.Vertex}, S.Nonempty →
      ∃ e' : ModularExpr, e'.width ≤ e.width ∧ Nonempty (e.graph.induce S ≃g e'.graph) := by
  induction e with
  | vertex =>
    intro S hS
    exact ⟨.vertex, le_rfl, ⟨⟨⟨fun _ ↦ (), fun _ ↦ ⟨hS.some, hS.some_mem⟩,
      fun x ↦ Subtype.ext (Unit.ext x.val hS.some), fun x ↦ Unit.ext () x⟩, fun {u v} ↦ by
        have h : u = v := Subtype.ext (Unit.ext u.val v.val); subst h; simp [ModularExpr.graph]⟩⟩⟩
  | disjointUnion e₁ e₂ ih₁ ih₂ =>
    intro S hS
    refine exists_induce_sum_like hS ih₁ ih₂ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) fun h₁ h₂ ↦ ?_
    obtain ⟨e₁', hw₁, ⟨ψ₁⟩⟩ := ih₁ h₁; obtain ⟨e₂', hw₂, ⟨ψ₂⟩⟩ := ih₂ h₂
    exact ⟨.disjointUnion e₁' e₂', max_le_max hw₁ hw₂, ⟨(⟨induceSumSplitEquiv S,
      by rintro ⟨u | v, _⟩ ⟨u' | v', _⟩ <;> rfl⟩ :
        (e₁.graph ⊕g e₂.graph).induce S ≃g _).trans (sumCongrIso ψ₁ ψ₂)⟩⟩
  | join e₁ e₂ ih₁ ih₂ =>
    intro S hS
    refine exists_induce_sum_like hS ih₁ ih₂ (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) fun h₁ h₂ ↦ ?_
    obtain ⟨e₁', hw₁, ⟨ψ₁⟩⟩ := ih₁ h₁; obtain ⟨e₂', hw₂, ⟨ψ₂⟩⟩ := ih₂ h₂
    exact ⟨.join e₁' e₂', max_le_max hw₁ hw₂, ⟨(⟨induceSumSplitEquiv S,
      by rintro ⟨u | v, _⟩ ⟨u' | v', _⟩ <;> rfl⟩ :
        (e₁.graph.join e₂.graph).induce S ≃g _).trans (Iso.joinCongr ψ₁ ψ₂)⟩⟩
  | subst p hp Q children ih =>
    intro S hS
    classical
    let S' : Set (Σ i : Fin p, (children i).Vertex) := S
    let T : Finset (Fin p) := Finset.univ.filter fun i ↦ ∃ v, ⟨i, v⟩ ∈ S'
    have hT : T.Nonempty := by
      obtain ⟨⟨i₀, v₀⟩, hv₀⟩ := hS; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v₀, hv₀⟩⟩
    let eT : Fin T.card ≃ T := T.equivFin.symm
    have hsub : ∀ j : Fin T.card, ∃ c' : ModularExpr, c'.width ≤ (children (eT j).val).width ∧
        Nonempty ((children (eT j).val).graph.induce (Sigma.mk (eT j).val ⁻¹' S') ≃g c'.graph) :=
      fun j ↦ ih (eT j).val (Finset.mem_filter.mp (eT j).property).2
    choose c' hc'w hc'iso using hsub
    refine ⟨.subst T.card hT.card_pos (Q.comap fun j ↦ (eT j).val) c', ?_, ⟨?_⟩⟩
    · rw [ModularExpr.width_subst, ModularExpr.width_subst]
      exact max_le_max (T.card_le_univ.trans_eq (Fintype.card_fin p))
        (Finset.sup_le fun j _ ↦ (hc'w j).trans
          (Finset.le_sup (f := fun i ↦ (children i).width) (Finset.mem_univ (eT j).val)))
    · let F (t : T) := (children t.val).graph.induce (Sigma.mk t.val ⁻¹' S')
      let iso₁ : (Q.subst fun i ↦ (children i).graph).induce S' ≃g (Q.comap Subtype.val).subst F :=
        ⟨⟨fun ⟨⟨i, u⟩, hu⟩ ↦ ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu⟩⟩, ⟨u, hu⟩⟩,
          fun ⟨t, ⟨u, hu⟩⟩ ↦ ⟨⟨t.val, u⟩, hu⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
          by rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl⟩,
         fun {x y} ↦ by
            rcases x with ⟨⟨i, u⟩, hu⟩; rcases y with ⟨⟨j, v⟩, hv⟩; dsimp only
            rcases eq_or_ne i j with rfl | hij
            · simp [F]
            · have hne : (⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu⟩⟩ : T) ≠
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv⟩⟩ :=
                fun h ↦ hij (congrArg Subtype.val h)
              change ((Q.comap Subtype.val).subst F).Adj
                  ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu⟩⟩, ⟨u, hu⟩⟩
                  ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv⟩⟩, ⟨v, hv⟩⟩ ↔
                (Q.subst fun k ↦ (children k).graph).Adj ⟨i, u⟩ ⟨j, v⟩
              rw [subst_adj_mk_of_ne hne, subst_adj_mk_of_ne hij]; rfl⟩
      exact (iso₁.trans (substReindexIso eT (Q.comap Subtype.val) F).symm).trans
        (substCongrFiberIso _ (fun j ↦ (hc'iso j).some))

/-- Hereditary closure of bounded modular-width for nonempty induced subgraphs `G.induce S`. -/
theorem HasModularWidth.induce {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) {m : ℕ}
    (hG : G.HasModularWidth m) : (G.induce S).HasModularWidth m := by
  obtain ⟨e, hew, ⟨φ⟩⟩ := hG
  let φind : G.induce S ≃g e.graph.induce (φ '' S) :=
    ⟨⟨fun u ↦ ⟨φ u.val, ⟨u.val, u.property, rfl⟩⟩,
      fun v ↦ ⟨φ.symm v.val, by obtain ⟨_, hu, heq⟩ := v.property; rwa [← heq, φ.symm_apply_apply]⟩,
      fun u ↦ Subtype.ext (φ.symm_apply_apply u.val), fun v ↦ Subtype.ext
          (φ.apply_symm_apply v.val)⟩,
     fun {_ _} ↦ φ.map_adj_iff⟩
  obtain ⟨e', he'w, ⟨ψ⟩⟩ := e.exists_induce (hS.image φ)
  exact ⟨e', he'w.trans hew, ⟨φind.trans ψ⟩⟩

/-- Induced graph embeddings preserve bounded modular-width from nonempty vertex types. -/
theorem Embedding.hasModularWidth [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) {m : ℕ} (hH : H.HasModularWidth m) : G.HasModularWidth m :=
  (f.isoInduceRange.hasModularWidth_iff).mpr (hH.induce (Set.range_nonempty f))

/-- On nonempty vertex types, `G ⊕g H` has modular-width at most `m` iff both `G` and `H` do. -/
theorem hasModularWidth_sum_iff [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {m : ℕ} :
    (G ⊕g H).HasModularWidth m ↔ G.HasModularWidth m ∧ H.HasModularWidth m :=
  ⟨fun h ↦ ⟨Embedding.sumInl.hasModularWidth h, Embedding.sumInr.hasModularWidth h⟩,
   fun ⟨hG, hH⟩ ↦ hG.disjointUnion hH⟩

/-- On nonempty vertex types, `G.join H` has modular-width at most `m` iff both `G` and `H` do. -/
theorem hasModularWidth_join_iff [Nonempty V] [Nonempty W] {G : SimpleGraph V}
    {H : SimpleGraph W} {m : ℕ} :
    (G.join H).HasModularWidth m ↔ G.HasModularWidth m ∧ H.HasModularWidth m :=
  ⟨fun h ↦ ⟨Embedding.joinInl.hasModularWidth h, Embedding.joinInr.hasModularWidth h⟩,
   fun ⟨hG, hH⟩ ↦ hG.join hH⟩

/-- Upper bound on `G.modularWidth` from a `HasModularWidth` witness. -/
theorem HasModularWidth.modularWidth_le {G : SimpleGraph V} {m : ℕ} (h : G.HasModularWidth m) :
    G.modularWidth ≤ m := Nat.sInf_le h

/-- Every finite nonempty simple graph `G` achieves `G.HasModularWidth G.modularWidth`. -/
theorem hasModularWidth_modularWidth [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.HasModularWidth G.modularWidth :=
  Nat.sInf_mem (s := {m : ℕ | G.HasModularWidth m}) ⟨Nat.card V, G.hasModularWidth_card⟩

/-- On a finite nonempty vertex type, `G.modularWidth ≤ m` iff `G.HasModularWidth m`. -/
@[simp, grind =] theorem modularWidth_le_iff [Finite V] [Nonempty V] {G : SimpleGraph V} {m : ℕ} :
    G.modularWidth ≤ m ↔ G.HasModularWidth m :=
  ⟨G.hasModularWidth_modularWidth.mono, HasModularWidth.modularWidth_le⟩

/-- Every finite nonempty simple graph admits a modular expression of width `G.modularWidth`. -/
theorem exists_modularExpr_modularWidth [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ e : ModularExpr, e.width = G.modularWidth ∧ Nonempty (G ≃g e.graph) := by
  obtain ⟨e, hew, iso⟩ := G.hasModularWidth_modularWidth
  exact ⟨e, le_antisymm hew (HasModularWidth.modularWidth_le ⟨e, le_rfl, iso⟩), iso⟩

/-- Every finite nonempty simple graph `G : SimpleGraph V` has `G.modularWidth ≤ Nat.card V`. -/
theorem modularWidth_le_card [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.modularWidth ≤ Nat.card V := G.hasModularWidth_card.modularWidth_le

/-- Graph isomorphism invariance of `SimpleGraph.modularWidth`. -/
theorem Iso.modularWidth_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.modularWidth = H.modularWidth :=
  congrArg sInf (Set.ext fun _ ↦ e.hasModularWidth_iff)

/-- Every nonempty simple graph on a subsingleton vertex type has modular-width `0`. -/
theorem modularWidth_of_subsingleton [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    G.modularWidth = 0 :=
  Nat.le_zero.mp (G.hasModularWidth_of_subsingleton 0).modularWidth_le

/-- Graph complementation preserves `SimpleGraph.modularWidth`. -/
@[simp] theorem modularWidth_compl (G : SimpleGraph V) : Gᶜ.modularWidth = G.modularWidth :=
  congrArg sInf (Set.ext fun _ ↦ hasModularWidth_compl)

/-- Induced-subgraph monotonicity of `SimpleGraph.modularWidth` for nonempty subsets. -/
theorem modularWidth_induce_le [Finite V] {G : SimpleGraph V} {S : Set V} (hS : S.Nonempty) :
    (G.induce S).modularWidth ≤ G.modularWidth := by
  have : Nonempty V := ⟨hS.some⟩; exact (G.hasModularWidth_modularWidth.induce hS).modularWidth_le

/-- Induced embeddings from nonempty vertex types into finite graphs do not increase width. -/
theorem Embedding.modularWidth_le [Nonempty V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (f : G ↪g H) : G.modularWidth ≤ H.modularWidth :=
  (f.isoInduceRange.modularWidth_eq).trans_le (modularWidth_induce_le (Set.range_nonempty f))

/-- Modular-width of a disjoint sum of finite nonempty graphs equals `max` of their widths. -/
@[simp] theorem modularWidth_sum [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).modularWidth = max G.modularWidth H.modularWidth :=
  le_antisymm ((G.hasModularWidth_modularWidth.disjointUnion_max
      H.hasModularWidth_modularWidth).modularWidth_le)
    (max_le Embedding.sumInl.modularWidth_le Embedding.sumInr.modularWidth_le)

/-- Modular-width of a complete join of finite nonempty graphs equals `max` of their widths. -/
@[simp] theorem modularWidth_join [Finite V] [Nonempty V] [Finite W] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.join H).modularWidth = max G.modularWidth H.modularWidth :=
  le_antisymm ((G.hasModularWidth_modularWidth.join_max
      H.hasModularWidth_modularWidth).modularWidth_le)
    (max_le Embedding.joinInl.modularWidth_le Embedding.joinInr.modularWidth_le)

end ModularWidthDefs

/-! ### Cograph characterization and connected modular-partition extraction -/

section CographsAndPartitions

variable {V : Type*} {G : SimpleGraph V}

private lemma ModularExpr.isCotree_of_width_eq_zero (e : ModularExpr) (hw : e.width = 0) :
    e.graph.IsCotree := by
  induction e with
  | vertex => exact .of_subsingleton (V := Unit) _
  | disjointUnion _ _ ih₁ ih₂ =>
    rw [ModularExpr.width_disjointUnion, Nat.max_eq_zero_iff] at hw
    exact .sum (ih₁ hw.1) (ih₂ hw.2)
  | join _ _ ih₁ ih₂ =>
    rw [ModularExpr.width_join, Nat.max_eq_zero_iff] at hw; exact .join (ih₁ hw.1) (ih₂ hw.2)
  | subst => rw [ModularExpr.width_subst, Nat.max_eq_zero_iff] at hw; omega

/-- Every simple graph `G` satisfying `G.HasModularWidth 0` is a cograph (`P₄`-free). -/
theorem HasModularWidth.isCograph (h : G.HasModularWidth 0) : G.IsCograph := by
  obtain ⟨e, hew, ⟨φ⟩⟩ := h
  exact φ.isCograph_iff.mpr (e.isCotree_of_width_eq_zero (Nat.le_zero.mp hew)).isCograph

private lemma hasModularWidth_zero_of_sum_like {W₁ W₂ : Type*} {G₁ : SimpleGraph W₁}
    {G₂ : SimpleGraph W₂} (K : SimpleGraph (W₁ ⊕ W₂)) (hne : Nonempty (W₁ ⊕ W₂))
    (hboth : Nonempty W₁ → Nonempty W₂ → K.HasModularWidth 0)
    (hL : ∀ u v, K.Adj (.inl u) (.inl v) ↔ G₁.Adj u v)
    (hR : ∀ u v, K.Adj (.inr u) (.inr v) ↔ G₂.Adj u v)
    (ih₁ : Nonempty W₁ → G₁.HasModularWidth 0) (ih₂ : Nonempty W₂ → G₂.HasModularWidth 0) :
    K.HasModularWidth 0 := by
  by_cases h₁ : Nonempty W₁ <;> by_cases h₂ : Nonempty W₂
  · exact hboth h₁ h₂
  · have _ := not_nonempty_iff.mp h₂
    refine (Iso.hasModularWidth_iff (G := K) (H := G₁) ⟨Equiv.sumEmpty W₁ W₂, ?_⟩).mpr (ih₁ h₁)
    rintro (u | v) (u' | v')
    exacts [(hL u u').symm, isEmptyElim v', isEmptyElim v, isEmptyElim v]
  · have _ := not_nonempty_iff.mp h₁
    refine (Iso.hasModularWidth_iff (G := K) (H := G₂) ⟨Equiv.emptySum W₁ W₂, ?_⟩).mpr (ih₂ h₂)
    rintro (u | v) (u' | v')
    exacts [isEmptyElim u, isEmptyElim u, isEmptyElim u', (hR v v').symm]
  · rcases hne with ⟨u | v⟩ <;> [exact (h₁ ⟨u⟩).elim; exact (h₂ ⟨v⟩).elim]

private lemma isCotree_hasModularWidth_zero_aux {W : Type*} {H : SimpleGraph W}
    (h : H.IsCotree) : Nonempty W → H.HasModularWidth 0 := by
  induction h with
  | of_subsingleton K => exact fun _ ↦ K.hasModularWidth_of_subsingleton 0
  | sum _ _ ih₁ ih₂ =>
    exact fun hne ↦ hasModularWidth_zero_of_sum_like _ hne
      (fun h₁ h₂ ↦ (ih₁ h₁).disjointUnion (ih₂ h₂)) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) ih₁ ih₂
  | join _ _ ih₁ ih₂ =>
    exact fun hne ↦ hasModularWidth_zero_of_sum_like _ hne
      (fun h₁ h₂ ↦ (ih₁ h₁).join (ih₂ h₂)) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) ih₁ ih₂
  | of_iso e _ ih => exact fun hne ↦ e.hasModularWidth_iff.mp (ih ⟨e.symm hne.some⟩)

/-- Every nonempty cotree-generated graph has modular-width `0` (`HasModularWidth 0`). -/
theorem IsCotree.hasModularWidth_zero [Nonempty V] (h : G.IsCotree) : G.HasModularWidth 0 :=
  isCotree_hasModularWidth_zero_aux h inferInstance

/-- On a finite nonempty vertex type `V`, `G.HasModularWidth 0 ↔ G.IsCograph`. -/
theorem hasModularWidth_zero_iff_isCograph [Finite V] [Nonempty V] :
    G.HasModularWidth 0 ↔ G.IsCograph :=
  ⟨HasModularWidth.isCograph, fun hG ↦ hG.isCotree.hasModularWidth_zero⟩

/-- On a finite nonempty vertex type `V`, `G.modularWidth = 0 ↔ G.IsCograph`. -/
theorem modularWidth_eq_zero_iff_isCograph [Finite V] [Nonempty V] :
    G.modularWidth = 0 ↔ G.IsCograph := by
  rw [← Nat.le_zero, modularWidth_le_iff, hasModularWidth_zero_iff_isCograph]

private lemma HasModularWidth.exists_min_size {m : ℕ} (hm : G.HasModularWidth m) :
    ∃ e : ModularExpr, e.width ≤ m ∧ Nonempty (G ≃g e.graph) ∧
      ∀ e' : ModularExpr, e'.width ≤ m → Nonempty (G ≃g e'.graph) → e.size ≤ e'.size := by
  classical
  obtain ⟨e₀, hw₀, iso₀⟩ := hm
  let P : ℕ → Prop := fun k ↦ ∃ e : ModularExpr, e.width ≤ m ∧ Nonempty (G ≃g e.graph) ∧ e.size = k
  obtain ⟨e, hew, hiso, hesz⟩ := Nat.find_spec (p := P) ⟨e₀.size, e₀, hw₀, iso₀, rfl⟩
  exact ⟨e, hew, hiso, fun e' he'w he'iso ↦ hesz ▸ Nat.find_min' _ ⟨e', he'w, he'iso, rfl⟩⟩

private def substIsoOfUnique {I : Type*} [Unique I] {W : I → Type*} (Q : SimpleGraph I)
    (H : ∀ i : I, SimpleGraph (W i)) : Q.subst H ≃g H default :=
  ⟨⟨fun x ↦ (Unique.eq_default x.1) ▸ x.2, fun u ↦ ⟨default, u⟩,
    fun ⟨i, _⟩ ↦ by cases Unique.eq_default i; rfl, fun _ ↦ rfl⟩,
   fun {x y} ↦ by
    rcases x with ⟨i, _⟩; rcases y with ⟨j, _⟩
    cases Unique.eq_default i; cases Unique.eq_default j; simp⟩

private lemma isModularPartition_image {V W I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {P : I → Set V} (hP : G.IsModularPartition P) :
    H.IsModularPartition (fun i ↦ φ '' P i) :=
  ⟨fun i ↦ (hP.nonempty i).image φ,
   fun _ _ hij ↦ Set.disjoint_image_of_injective φ.injective (hP.disjoint hij),
   by rw [← Set.image_iUnion, hP.iUnion_eq_univ, Set.image_univ, φ.surjective.range_eq],
   fun i ↦ φ.isModule_image_iff.mpr (hP.isModule i)⟩

/-- Every connected graph `G` of modular-width at most `m` on a nontrivial vertex type admits a
modular partition `P : Fin p → Set V` into `2 ≤ p ≤ max m 2` parts. -/
theorem HasModularWidth.exists_isModularPartition_of_nontrivial [Nontrivial V] (hc : G.Connected)
    {m : ℕ} (hm : G.HasModularWidth m) :
    ∃ (p : ℕ) (P : Fin p → Set V), 2 ≤ p ∧ p ≤ max m 2 ∧ G.IsModularPartition P := by
  obtain ⟨e, hew, ⟨φ₀⟩, hmin⟩ := hm.exists_min_size
  let φ : e.graph ≃g G := φ₀.symm
  cases e with
  | vertex =>
    have : Subsingleton V := φ.toEquiv.symm.injective.subsingleton (α := V) (β := Unit)
    exact (false_of_nontrivial_of_subsingleton V).elim
  | disjointUnion e₁ e₂ =>
    exfalso
    let ⟨u₁⟩ := instNonemptyModularExprVertex e₁; let ⟨u₂⟩ := instNonemptyModularExprVertex e₂
    have hr := (hc.preconnected (φ (.inl u₁)) (φ (.inr u₂))).map φ.symm.toHom
    have h1 : φ.symm (φ (.inl u₁)) = (.inl u₁ : e₁.Vertex ⊕ e₂.Vertex) := φ.symm_apply_apply _
    have h2 : φ.symm (φ (.inr u₂)) = (.inr u₂ : e₁.Vertex ⊕ e₂.Vertex) := φ.symm_apply_apply _
    exact not_reachable_sum_inl_inr u₁ u₂ (h1 ▸ h2 ▸ hr)
  | join e₁ e₂ =>
    let Q : Fin 2 → Set (e₁.Vertex ⊕ e₂.Vertex) | 0 => Set.range .inl | 1 => Set.range .inr
    have hQ : (e₁.graph.join e₂.graph).IsModularPartition Q := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, Set.eq_univ_iff_forall.mpr fun
          | .inl u => Set.mem_iUnion.mpr ⟨0, u, rfl⟩ | .inr v => Set.mem_iUnion.mpr ⟨1, v, rfl⟩,
        fun i ↦ ?_⟩
      · fin_cases i
        exacts [let ⟨u⟩ := instNonemptyModularExprVertex e₁; ⟨.inl u, u, rfl⟩,
          let ⟨u⟩ := instNonemptyModularExprVertex e₂; ⟨.inr u, u, rfl⟩]
      · fin_cases i <;> fin_cases j <;> dsimp only [Q]
        exacts [(hij rfl).elim, Set.disjoint_left.mpr (by rintro _ ⟨u, rfl⟩ ⟨v, h⟩; cases h),
          Set.disjoint_left.mpr (by rintro _ ⟨v, rfl⟩ ⟨u, h⟩; cases h), (hij rfl).elim]
      · fin_cases i
        exacts [isModule_join_range_inl e₁.graph e₂.graph,
          isModule_join_range_inr e₁.graph e₂.graph]
    exact ⟨2, fun i ↦ φ '' Q i, le_rfl, le_max_right m 2, isModularPartition_image φ hQ⟩
  | subst p hp Q children =>
    have hp2 : 2 ≤ p := by
      by_contra hlt; have hp1 : p = 1 := by omega
      subst hp1
      have he₀w : (children 0).width ≤ m :=
        (Finset.le_sup (f := fun i : Fin 1 ↦ (children i).width) (Finset.mem_univ 0)).trans
          ((le_max_right 1 _).trans hew)
      have hle := hmin (children 0) he₀w ⟨φ₀.trans (substIsoOfUnique Q fun i ↦ (children i).graph)⟩
      have hlt_sz := ModularExpr.size_lt_subst 1 hp Q children 0
      omega
    refine ⟨p, fun i ↦ φ '' Set.range (Sigma.mk i), hp2,
      ((le_max_left p _).trans hew).trans (le_max_left m 2), isModularPartition_image φ
        ⟨fun i ↦ let ⟨u⟩ := instNonemptyModularExprVertex (children i); ⟨⟨i, u⟩, u, rfl⟩,
         fun i j hij ↦ Set.disjoint_left.mpr (by
           rintro _ ⟨u, rfl⟩ ⟨v, h⟩; exact hij (congrArg Sigma.fst h).symm),
         Set.eq_univ_iff_forall.mpr fun ⟨i, u⟩ ↦ Set.mem_iUnion.mpr ⟨i, u, rfl⟩,
         fun i ↦ isModule_subst_fiber Q (fun j ↦ (children j).graph) i⟩⟩

/-- Every finite connected graph `G` on at least `2` vertices satisfying `G.HasModularWidth m`
admits a modular partition into `2 ≤ p ≤ max m 2` parts. -/
theorem HasModularWidth.exists_isModularPartition_of_connected [Finite V] (hn : 2 ≤ Nat.card V)
    (hc : G.Connected) {m : ℕ} (hm : G.HasModularWidth m) :
    ∃ (p : ℕ) (P : Fin p → Set V), 2 ≤ p ∧ p ≤ max m 2 ∧ G.IsModularPartition P := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact hm.exists_isModularPartition_of_nontrivial hc

end CographsAndPartitions

/-! ### Prime graphs and concrete witnesses -/

section PrimeAndWitnesses

variable {V : Type*} {G : SimpleGraph V}

private lemma connected_of_isPrimeGraph [Finite V] (hn : 3 ≤ Nat.card V)
    (hp : G.IsPrimeGraph) : G.Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hn
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_contra hdisc; have hnprec : ¬ G.Preconnected := fun h ↦ hdisc ⟨h⟩
  by_cases hbot : G = ⊥
  · subst hbot; have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hlt : ({u, v} : Finset V).card < Fintype.card V :=
      (Finset.card_le_two).trans_lt (by omega)
    obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rcases hp (isModule_bot ({u, v} : Set V)) with huniv | hsub
    · exact (huniv ▸ Set.mem_univ w : w ∈ ({u, v} : Set V)).elim hw.1 hw.2
    · exact huv (hsub (by simp) (by simp))
  · obtain ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
      by_contra! hall; exact hbot (SimpleGraph.ext
        (funext₂ fun x y ↦ propext ⟨fun h ↦ (hall x y h).elim, False.elim⟩))
    rcases hp (G.connectedComponentMk u).isModule_supp with huniv | hsub
    · exact hnprec fun x y ↦ ConnectedComponent.exact
        ((huniv.symm ▸ Set.mem_univ x).trans (huniv.symm ▸ Set.mem_univ y).symm)
    · exact hadj.ne (hsub rfl (ConnectedComponent.sound hadj.symm.reachable))

/-- Every prime simple graph `G` on `3 ≤ Nat.card V` vertices has modular-width `Nat.card V`. -/
theorem IsPrimeGraph.modularWidth_eq_card [Finite V] (hn : 3 ≤ Nat.card V)
    (hp : G.IsPrimeGraph) : G.modularWidth = Nat.card V := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : Nonempty V := by
    rw [Nat.card_eq_fintype_card] at hn; exact Fintype.card_pos_iff.mp (by omega)
  refine le_antisymm G.modularWidth_le_card ?_
  obtain ⟨p, P, hp2, hpm, hP⟩ :=
    G.hasModularWidth_modularWidth.exists_isModularPartition_of_connected (by omega)
      (connected_of_isPrimeGraph hn hp)
  have hsub : ∀ i : Fin p, (P i).Subsingleton := fun i ↦ by
    rcases hp (hP.isModule i) with huniv | hsub
    · have : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp2
      obtain ⟨j, hji⟩ := exists_ne i; obtain ⟨v, hv⟩ := hP.nonempty j
      exact (Set.disjoint_left.mp (hP.disjoint hji) hv (huniv ▸ Set.mem_univ v)).elim
    · exact hsub
  have heq_card : p = Nat.card V := by
    choose r hr using hP.nonempty
    have hinj : Function.Injective r := fun i j hij ↦ hP.eq_of_mem (hr i) (hij ▸ hr j)
    have hsurj : Function.Surjective r := fun v ↦
      let ⟨i, hi, _⟩ := hP.exists_unique_mem v; ⟨i, (hsub i) (hr i) hi⟩
    rw [Nat.card_eq_fintype_card, ← Fintype.card_fin p]
    exact Fintype.card_of_bijective ⟨hinj, hsurj⟩
  omega

/-- Every finite nonempty edgeless graph has modular-width `0`. -/
@[simp] theorem modularWidth_bot [Finite V] [Nonempty V] : (⊥ : SimpleGraph V).modularWidth = 0 :=
  modularWidth_eq_zero_iff_isCograph.mpr isCograph_bot

/-- Every finite nonempty complete graph has modular-width `0`. -/
@[simp] theorem modularWidth_top [Finite V] [Nonempty V] : (⊤ : SimpleGraph V).modularWidth = 0 :=
  modularWidth_eq_zero_iff_isCograph.mpr isCograph_top

/-- The `4`-cycle `cycleGraph 4` has modular-width `0`. -/
theorem modularWidth_cycleGraph_four : (cycleGraph 4).modularWidth = 0 :=
  modularWidth_eq_zero_iff_isCograph.mpr isCograph_cycleGraph_four

/-- The `4`-vertex path `pathGraph 4` has modular-width `4`. -/
theorem modularWidth_pathGraph_four : (pathGraph 4).modularWidth = 4 := by
  simpa using isPrimeGraph_pathGraph_four.modularWidth_eq_card (by simp)

/-- Non-trivial lower bound `1 ≤ (pathGraph 4).modularWidth`. -/
theorem one_le_modularWidth_pathGraph_four : 1 ≤ (pathGraph 4).modularWidth := by
  rw [modularWidth_pathGraph_four]; omega

/-- Every finite non-cograph has modular-width at least `4`. -/
theorem four_le_modularWidth_of_not_isCograph [Finite V] (hG : ¬ G.IsCograph) :
    4 ≤ G.modularWidth := by
  obtain ⟨e⟩ := not_isCograph_iff.mp hG; exact modularWidth_pathGraph_four ▸ e.modularWidth_le

/-- Every cycle graph `cycleGraph n` of length `5 ≤ n` has modular-width `n`. -/
theorem modularWidth_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n).modularWidth = n := by
  have : NeZero n := ⟨by omega⟩
  simpa using (isPrimeGraph_cycleGraph_of_five_le hn).modularWidth_eq_card (by simp; omega)

end PrimeAndWitnesses

end SimpleGraph
