module

public import Mathlib.ModelTheory.Graph

/-!
# Hodges's Gadget Vertices and First-Order Graph Formulas

This module defines the first-order formulas in the language of graphs expressing pairwise
distinctness, adjacency, minimum and exact finite vertex degree, and triangle membership, together
with the finite-language symbol encodings and gadget vertex hierarchy (`FunWitness`, `RelWitness`,
`CoreVertex`, `NonElemVertex`, `StructureCodingVertex`) underlying Hodges's structure-coding simple
graph.

## Main declarations

- `FirstOrder.Language.pairwiseDistinctFormula`, `FirstOrder.Language.graphAdjFormula`,
  `FirstOrder.Language.graphAdjVar`, `FirstOrder.Language.graphHasAtLeastNeighborsFormula`,
  `FirstOrder.Language.graphHasExactNeighborsFormula`,
  `FirstOrder.Language.graphHasTriangleFormula`: first-order formulas for pairwise distinctness,
  adjacency, degree bounds, exact degree, and triangles in `FirstOrder.Language.graph`.
- `FirstOrder.Language.realize_pairwiseDistinctFormula_iff`,
  `FirstOrder.Language.realize_graphAdjFormula_iff`,
  `FirstOrder.Language.realize_graphHasAtLeastNeighborsFormula_iff`,
  `FirstOrder.Language.realize_graphHasExactNeighborsFormula_iff`,
  `FirstOrder.Language.realize_graphHasTriangleFormula_iff`: semantic characterizations in
  `SimpleGraph.structure`.
- `FirstOrder.Language.funSymCode`, `FirstOrder.Language.relSymCode`,
  `FirstOrder.Language.RawFunEntry`, `FirstOrder.Language.RawRelEntry`,
  `FirstOrder.Language.FunWitness`, `FirstOrder.Language.RelWitness`: finite-language symbol codes
  and atomic function-graph and relation witnesses.
- `FirstOrder.Language.CoreVertex`, `FirstOrder.Language.coreLeafCount`,
  `FirstOrder.Language.NonElemVertex`, `FirstOrder.Language.StructureCodingVertex`: gadget vertex
  hierarchy of Hodges's structure-coding graph.

## References

* Amitayu Banerjee, Zalán Molnár, Alexa Gopaulsingh, *Distinguishing colorings, proper
  colorings, and covering properties without the Axiom of Choice*, arXiv:2309.06116 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section GraphFormulas

/- Explicit universe parameters `u u₁ u₂` allow `pairwiseDistinctFormula` to apply over any
language `L : Language.{u₁, u₂}` and carrier `M : Type u`. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

/-- First-order `L`-formula asserting that the variables `f i` (`i : Fin n`) are pairwise
distinct: $\bigwedge_{i \ne j} \neg(x_{f(i)} = x_{f(j)})$. -/
noncomputable def pairwiseDistinctFormula (L : Language.{u₁, u₂}) {α : Type*} (n : ℕ)
    (f : Fin n → α) : L.Formula α :=
  Formula.iInf fun p : {q : Fin n × Fin n // q.1 ≠ q.2} ↦
    ∼(Term.equal (Term.var (f p.val.1)) (Term.var (f p.val.2)))

/-- Definitional expansion of `pairwiseDistinctFormula`. -/
theorem pairwiseDistinctFormula_def (L : Language.{u₁, u₂}) {α : Type*} (n : ℕ)
    (f : Fin n → α) :
    pairwiseDistinctFormula L n f =
      Formula.iInf fun p : {q : Fin n × Fin n // q.1 ≠ q.2} ↦
        ∼(Term.equal (Term.var (f p.val.1)) (Term.var (f p.val.2))) :=
  rfl

/-- Under an assignment `v : α → M`, `pairwiseDistinctFormula L n f` holds if and only if `v ∘ f`
is injective. -/
@[simp, grind =]
theorem realize_pairwiseDistinctFormula_iff {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
    {α : Type*} (n : ℕ) (f : Fin n → α) (v : α → M) :
    (pairwiseDistinctFormula L n f).Realize v ↔ Function.Injective (v ∘ f) := by
  simp only [pairwiseDistinctFormula, Formula.realize_iInf, Formula.realize_not,
    Formula.realize_equal, Term.realize_var, Subtype.forall, Prod.forall]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne hij,
    fun h i j hne hij ↦ hne (h hij)⟩

/-- The partitioned atomic adjacency formula `adj(x₀, y₀)` in `Language.graph`. -/
def graphAdjFormula : Language.graph.Formula (Fin 1 ⊕ Fin 1) :=
  Relations.formula₂ Language.adj (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0))

/-- Definitional expansion of `graphAdjFormula`. -/
theorem graphAdjFormula_def :
    graphAdjFormula =
      Relations.formula₂ Language.adj (Term.var (Sum.inl 0)) (Term.var (Sum.inr 0)) :=
  rfl

/-- Realization of `graphAdjFormula` in `Γ.structure` is adjacency in `Γ`. -/
@[simp]
theorem realize_graphAdjFormula_iff {V : Type*} (Γ : SimpleGraph V) (x y : Fin 1 → V) :
    @Formula.Realize Language.graph V Γ.structure _ graphAdjFormula (Sum.elim x y) ↔
      Γ.Adj (x 0) (y 0) := by
  let _ := Γ.structure
  simp only [graphAdjFormula, Formula.realize_rel₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Atomic `Language.graph` formula `adj(a, b)` on two variable positions `a b : α`. -/
def graphAdjVar {α : Type*} (a b : α) : Language.graph.Formula α :=
  Relations.formula₂ Language.adj (Term.var a) (Term.var b)

/-- Definitional expansion of `graphAdjVar`. -/
theorem graphAdjVar_def {α : Type*} (a b : α) :
    graphAdjVar a b = Relations.formula₂ Language.adj (Term.var a) (Term.var b) :=
  rfl

/-- Realization of `graphAdjVar a b` in `Γ.structure` under `v : α → V` is `Γ.Adj (v a) (v b)`. -/
@[simp]
theorem realize_graphAdjVar {V : Type*} (Γ : SimpleGraph V) {α : Type*} (a b : α) (v : α → V) :
    @Formula.Realize Language.graph V Γ.structure α (graphAdjVar a b) v ↔ Γ.Adj (v a) (v b) := by
  let _ := Γ.structure
  simp only [graphAdjVar, Formula.realize_rel₂, Term.realize_var]
  rfl

/-- Unary `Language.graph` formula asserting that vertex `x₀` has at least `n` pairwise distinct
neighbors. -/
noncomputable def graphHasAtLeastNeighborsFormula (n : ℕ) : Language.graph.Formula (Fin 1) :=
  Formula.iExs (Fin n)
    (pairwiseDistinctFormula Language.graph n Sum.inr ⊓
      (Formula.iInf fun i : Fin n ↦ graphAdjVar (Sum.inl 0) (Sum.inr i)))

/-- Definitional expansion of `graphHasAtLeastNeighborsFormula`. -/
theorem graphHasAtLeastNeighborsFormula_def (n : ℕ) :
    graphHasAtLeastNeighborsFormula n =
      Formula.iExs (Fin n)
        (pairwiseDistinctFormula Language.graph n Sum.inr ⊓
          (Formula.iInf fun i : Fin n ↦ graphAdjVar (Sum.inl 0) (Sum.inr i))) :=
  rfl

/-- Relabeling of `graphHasAtLeastNeighborsFormula n` to variable `a : α`. -/
noncomputable def graphHasAtLeastNeighborsVar {α : Type*} (n : ℕ) (a : α) :
    Language.graph.Formula α :=
  (graphHasAtLeastNeighborsFormula n).relabel (fun _ ↦ a)

/-- Definitional expansion of `graphHasAtLeastNeighborsVar`. -/
theorem graphHasAtLeastNeighborsVar_def {α : Type*} (n : ℕ) (a : α) :
    graphHasAtLeastNeighborsVar n a = (graphHasAtLeastNeighborsFormula n).relabel (fun _ ↦ a) :=
  rfl

/-- Realization of `graphHasAtLeastNeighborsVar n a` under `v : α → V` reduces to realization of
`graphHasAtLeastNeighborsFormula n` at `fun _ ↦ v a`. -/
@[simp]
theorem realize_graphHasAtLeastNeighborsVar {V : Type*} (Γ : SimpleGraph V) {α : Type*} (n : ℕ)
    (a : α) (v : α → V) :
    @Formula.Realize Language.graph V Γ.structure α (graphHasAtLeastNeighborsVar n a) v ↔
      @Formula.Realize Language.graph V Γ.structure (Fin 1)
        (graphHasAtLeastNeighborsFormula n) (fun _ ↦ v a) := by
  let _ := Γ.structure
  rw [graphHasAtLeastNeighborsVar, Formula.realize_relabel]
  rfl

/-- A unary assignment `x : Fin 1 → V` realizes `graphHasAtLeastNeighborsFormula n` in
`Γ.structure` if and only if there is an injection from `Fin n` into `{w : V // Γ.Adj (x 0) w}`. -/
theorem realize_graphHasAtLeastNeighborsFormula_iff {V : Type*} (Γ : SimpleGraph V) (n : ℕ)
    (x : Fin 1 → V) :
    @Formula.Realize Language.graph V Γ.structure _ (graphHasAtLeastNeighborsFormula n) x ↔
      ∃ u : Fin n → {w : V // Γ.Adj (x 0) w}, Function.Injective u := by
  let _ := Γ.structure
  rw [graphHasAtLeastNeighborsFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, realize_pairwiseDistinctFormula_iff, Formula.realize_iInf,
    realize_graphAdjVar, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨w, hne, hadj⟩ ↦ ⟨fun i ↦ ⟨w i, hadj i⟩,
      fun i j hij ↦ hne (congrArg Subtype.val hij)⟩,
    fun ⟨u, hu⟩ ↦ ⟨fun i ↦ (u i).val, fun i j h ↦ hu (Subtype.ext h), fun i ↦ (u i).property⟩⟩

/-- Unary `Language.graph` formula asserting that vertex `x₀` has finite degree at least `n` and
less than `n + 1` (hence degree exactly `n`). -/
noncomputable def graphHasExactNeighborsFormula (n : ℕ) : Language.graph.Formula (Fin 1) :=
  graphHasAtLeastNeighborsFormula n ⊓ ∼(graphHasAtLeastNeighborsFormula (n + 1))

/-- Definitional expansion of `graphHasExactNeighborsFormula`. -/
theorem graphHasExactNeighborsFormula_def (n : ℕ) :
    graphHasExactNeighborsFormula n =
      graphHasAtLeastNeighborsFormula n ⊓ ∼(graphHasAtLeastNeighborsFormula (n + 1)) :=
  rfl

/-- Relabeling of `graphHasExactNeighborsFormula n` to variable `a : α`. -/
noncomputable def graphHasExactNeighborsVar {α : Type*} (n : ℕ) (a : α) :
    Language.graph.Formula α :=
  (graphHasExactNeighborsFormula n).relabel (fun _ ↦ a)

/-- Definitional expansion of `graphHasExactNeighborsVar`. -/
theorem graphHasExactNeighborsVar_def {α : Type*} (n : ℕ) (a : α) :
    graphHasExactNeighborsVar n a = (graphHasExactNeighborsFormula n).relabel (fun _ ↦ a) :=
  rfl

/-- Realization of `graphHasExactNeighborsVar n a` under `v : α → V` reduces to realization of
`graphHasExactNeighborsFormula n` at `fun _ ↦ v a`. -/
@[simp]
theorem realize_graphHasExactNeighborsVar {V : Type*} (Γ : SimpleGraph V) {α : Type*} (n : ℕ)
    (a : α) (v : α → V) :
    @Formula.Realize Language.graph V Γ.structure α (graphHasExactNeighborsVar n a) v ↔
      @Formula.Realize Language.graph V Γ.structure (Fin 1)
        (graphHasExactNeighborsFormula n) (fun _ ↦ v a) := by
  let _ := Γ.structure
  rw [graphHasExactNeighborsVar, Formula.realize_relabel]
  rfl

/-- A unary assignment `x : Fin 1 → V` realizes `graphHasExactNeighborsFormula n` in `Γ.structure`
if and only if `{w : V // Γ.Adj (x 0) w}` admits an injection from `Fin n` and admits no injection
from `Fin (n + 1)`. -/
theorem realize_graphHasExactNeighborsFormula_iff {V : Type*} (Γ : SimpleGraph V) (n : ℕ)
    (x : Fin 1 → V) :
    @Formula.Realize Language.graph V Γ.structure _ (graphHasExactNeighborsFormula n) x ↔
      (∃ u : Fin n → {w : V // Γ.Adj (x 0) w}, Function.Injective u) ∧
        ¬ ∃ u : Fin (n + 1) → {w : V // Γ.Adj (x 0) w}, Function.Injective u := by
  let _ := Γ.structure
  rw [graphHasExactNeighborsFormula_def]
  simp only [Formula.realize_inf, Formula.realize_not, realize_graphHasAtLeastNeighborsFormula_iff]

/-- Unary `Language.graph` formula asserting that vertex `x₀` lies in a triangle ($3$-cycle). -/
noncomputable def graphHasTriangleFormula : Language.graph.Formula (Fin 1) :=
  Formula.iExs (Fin 2)
    (graphAdjVar (Sum.inl 0) (Sum.inr 0) ⊓
      (graphAdjVar (Sum.inl 0) (Sum.inr 1) ⊓ graphAdjVar (Sum.inr 0) (Sum.inr 1)))

/-- Definitional expansion of `graphHasTriangleFormula`. -/
theorem graphHasTriangleFormula_def :
    graphHasTriangleFormula =
      Formula.iExs (Fin 2)
        (graphAdjVar (Sum.inl 0) (Sum.inr 0) ⊓
          (graphAdjVar (Sum.inl 0) (Sum.inr 1) ⊓ graphAdjVar (Sum.inr 0) (Sum.inr 1))) :=
  rfl

/-- A unary assignment `x : Fin 1 → V` realizes `graphHasTriangleFormula` in `Γ.structure` if and
only if `x 0` forms a $3$-cycle with some `w₀ w₁ : V`. -/
theorem realize_graphHasTriangleFormula_iff {V : Type*} (Γ : SimpleGraph V) (x : Fin 1 → V) :
    @Formula.Realize Language.graph V Γ.structure _ graphHasTriangleFormula x ↔
      ∃ w₀ w₁ : V, Γ.Adj (x 0) w₀ ∧ Γ.Adj (x 0) w₁ ∧ Γ.Adj w₀ w₁ := by
  let _ := Γ.structure
  rw [graphHasTriangleFormula, Formula.realize_iExs]
  simp only [Formula.realize_inf, realize_graphAdjVar, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun ⟨w, h0, h1, h01⟩ ↦ ⟨w 0, w 1, h0, h1, h01⟩,
    fun ⟨w₀, w₁, h0, h1, h01⟩ ↦ ⟨![w₀, w₁], h0, h1, h01⟩⟩

/-- In the complete graph `⊤ : SimpleGraph (Fin 3)`, vertex `0` realizes
`graphHasTriangleFormula`. -/
theorem realize_graphHasTriangleFormula_top_fin_three :
    @Formula.Realize Language.graph (Fin 3) (⊤ : SimpleGraph (Fin 3)).structure _
      graphHasTriangleFormula (fun _ ↦ 0) := by
  rw [realize_graphHasTriangleFormula_iff]
  exact ⟨1, 2, by decide, by decide, by decide⟩

/-- In the empty graph `⊥ : SimpleGraph (Fin 3)`, vertex `0` does not realize
`graphHasTriangleFormula`. -/
theorem not_realize_graphHasTriangleFormula_bot_fin_three :
    ¬ @Formula.Realize Language.graph (Fin 3) (⊥ : SimpleGraph (Fin 3)).structure _
        graphHasTriangleFormula (fun _ ↦ 0) := by
  rw [realize_graphHasTriangleFormula_iff]
  rintro ⟨_, _, h, _, _⟩
  exact SimpleGraph.bot_adj _ _ |>.mp h

/-- In the complete graph `⊤ : SimpleGraph (Fin 2)` ($K_2$), vertex `0` does not realize
`graphHasTriangleFormula`. -/
theorem not_realize_graphHasTriangleFormula_top_fin_two :
    ¬ @Formula.Realize Language.graph (Fin 2) (⊤ : SimpleGraph (Fin 2)).structure _
        graphHasTriangleFormula (fun _ ↦ 0) := by
  rw [realize_graphHasTriangleFormula_iff]
  rintro ⟨w₀, w₁, h0, h1, h01⟩
  simp only [SimpleGraph.top_adj] at h0 h1 h01
  revert w₀ w₁ h0 h1 h01
  decide

/-- In the complete graph `⊤ : SimpleGraph (Fin 3)`, vertex `0` realizes
`graphHasExactNeighborsFormula 2` and does not realize `graphHasExactNeighborsFormula 1`. -/
theorem realize_graphHasExactNeighborsFormula_top_fin_three :
    @Formula.Realize Language.graph (Fin 3) (⊤ : SimpleGraph (Fin 3)).structure _
        (graphHasExactNeighborsFormula 2) (fun _ ↦ 0) ∧
      ¬ @Formula.Realize Language.graph (Fin 3) (⊤ : SimpleGraph (Fin 3)).structure _
          (graphHasExactNeighborsFormula 1) (fun _ ↦ 0) := by
  have h2 : ∃ u : Fin 2 → {w : Fin 3 // (⊤ : SimpleGraph (Fin 3)).Adj 0 w},
      Function.Injective u := by
    refine ⟨![⟨1, by decide⟩, ⟨2, by decide⟩], fun i j hij ↦ ?_⟩
    have hval : (![(1 : Fin 3), 2] i) = (![(1 : Fin 3), 2] j) := by
      rcases i with ⟨_ | _ | _, hi⟩ <;> rcases j with ⟨_ | _ | _, hj⟩ <;>
        first | exact congrArg Subtype.val hij | omega
    revert i j hval
    decide
  have hnot3 : ¬ ∃ u : Fin 3 → {w : Fin 3 // (⊤ : SimpleGraph (Fin 3)).Adj 0 w},
      Function.Injective u := by
    rintro ⟨u, hu⟩
    have hval_inj : Function.Injective (fun i : Fin 3 ↦ (u i).val) :=
      fun i j h ↦ hu (Subtype.ext h)
    obtain ⟨i, hi⟩ := Finite.surjective_of_injective hval_inj 0
    exact (SimpleGraph.top_adj 0 (u i).val).mp (u i).property hi.symm
  rw [realize_graphHasExactNeighborsFormula_iff, realize_graphHasExactNeighborsFormula_iff]
  exact ⟨⟨h2, hnot3⟩, fun h ↦ h.2 h2⟩

end FirstOrder.Language

end GraphFormulas

section StructureCodingVertices

/- Explicit universe parameters `u u₁ u₂` allow the coding vertex carrier
`StructureCodingVertex L M : Type u` to inhabit the same universe `u` as `M : Type u` while keeping
the finite language `L : Language.{u₁, u₂}` polymorphic across `u₁, u₂`. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

/-- Injection from the finite sigma type `Σ l, L.Functions l` of function symbols of `L` into
`ℕ`. -/
noncomputable def funSymCode (L : Language.{u₁, u₂}) [Finite (Σ l, L.Functions l)] :
    (Σ l, L.Functions l) ↪ ℕ :=
  ⟨(exists_injective_nat (Σ l, L.Functions l)).choose,
   (exists_injective_nat (Σ l, L.Functions l)).choose_spec⟩

/-- Injection from the finite sigma type `Σ l, L.Relations l` of relation symbols of `L` into
`ℕ`. -/
noncomputable def relSymCode (L : Language.{u₁, u₂}) [Finite (Σ l, L.Relations l)] :
    (Σ l, L.Relations l) ↪ ℕ :=
  ⟨(exists_injective_nat (Σ l, L.Relations l)).choose,
   (exists_injective_nat (Σ l, L.Relations l)).choose_spec⟩

/-- Raw function-graph entry `(c, l, (a, b))` in a carrier `M`, consisting of a symbol code
`c : ℕ`, arity `l : ℕ`, input arguments `a : Fin l → M`, and output element `b : M`. -/
abbrev RawFunEntry (M : Type u) : Type u :=
  Σ (_ : ℕ) (l : ℕ), (Fin l → M) × M

/-- Raw relation entry `(c, l, a)` in a carrier `M`, consisting of a symbol code `c : ℕ`, arity
`l : ℕ`, and argument assignment `a : Fin l → M`. -/
abbrev RawRelEntry (M : Type u) : Type u :=
  Σ (_ : ℕ) (l : ℕ), (Fin l → M)

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]

variable (L M) in
/-- Subtype of valid atomic function-graph entries `(c, l, (a, b))` in `M` witnessing
`Structure.funMap f a = b` for the function symbol `f : L.Functions l` with code `c`. -/
abbrev FunWitness [Finite (Σ l, L.Functions l)] : Type u :=
  {t : RawFunEntry M //
    ∃ f : L.Functions t.2.1, t.1 = funSymCode L ⟨t.2.1, f⟩ ∧
      Structure.funMap f t.2.2.1 = t.2.2.2}

variable (L M) in
/-- Subtype of valid atomic relation entries `(c, l, a)` in `M` witnessing `Structure.RelMap R a`
for the relation symbol `R : L.Relations l` with code `c`. -/
abbrev RelWitness [Finite (Σ l, L.Relations l)] : Type u :=
  {t : RawRelEntry M //
    ∃ R : L.Relations t.2.1, t.1 = relSymCode L ⟨t.2.1, R⟩ ∧ Structure.RelMap R t.2.2}

variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

variable (L M) in
/-- Core non-element gadget vertices for Hodges's structure-coding graph of `(L, M)`, comprising
triangle markers for domain elements and hub, symbol-tag, and slot-connector vertices for each
valid function and relation witness. -/
inductive CoreVertex : Type u
  /-- First triangle helper vertex attached to domain element `a : M`. -/
  | elemTri₁ (a : M) : CoreVertex
  /-- Second triangle helper vertex attached to domain element `a : M`. -/
  | elemTri₂ (a : M) : CoreVertex
  /-- Central hub vertex for a function-graph witness `t`. -/
  | funHub (t : FunWitness L M) : CoreVertex
  /-- Symbol-tag vertex encoding the function symbol code of `t`. -/
  | funSymTag (t : FunWitness L M) : CoreVertex
  /-- Output-slot connector vertex for a function-graph witness `t`. -/
  | funOutConn (t : FunWitness L M) : CoreVertex
  /-- `i`-th input-slot connector vertex for a function-graph witness `t`. -/
  | funInConn (t : FunWitness L M) (i : Fin t.val.2.1) : CoreVertex
  /-- Central hub vertex for a relation witness `t`. -/
  | relHub (t : RelWitness L M) : CoreVertex
  /-- Degree-calibrating hub-padding vertex for a relation witness `t`. -/
  | relHubPad (t : RelWitness L M) : CoreVertex
  /-- Symbol-tag vertex encoding the relation symbol code of `t`. -/
  | relSymTag (t : RelWitness L M) : CoreVertex
  /-- `i`-th argument-slot connector vertex for a relation witness `t`. -/
  | relConn (t : RelWitness L M) (i : Fin t.val.2.1) : CoreVertex

/-- Number of dedicated pendant leaves attached to each `CoreVertex L M` so that symbol-tag and
argument-connector vertices are uniquely identified by their degrees. -/
@[reducible]
def coreLeafCount : CoreVertex L M → ℕ
  | .elemTri₁ _ => 0
  | .elemTri₂ _ => 0
  | .funHub _ => 0
  | .funSymTag t => 4 * t.val.1 + 4
  | .funOutConn _ => 2
  | .funInConn _ i => 2 * i.val + 4
  | .relHub _ => 0
  | .relHubPad _ => 1
  | .relSymTag t => 4 * t.val.1 + 6
  | .relConn _ i => 2 * i.val + 4

/-- Dedicated core leaf count of `.elemTri₁ a` is `0`. -/
theorem coreLeafCount_elemTri₁ (a : M) : coreLeafCount (L := L) (.elemTri₁ a) = 0 := rfl

/-- Dedicated core leaf count of `.elemTri₂ a` is `0`. -/
theorem coreLeafCount_elemTri₂ (a : M) : coreLeafCount (L := L) (.elemTri₂ a) = 0 := rfl

/-- Dedicated core leaf count of `.funHub t` is `0`. -/
theorem coreLeafCount_funHub (t : FunWitness L M) : coreLeafCount (.funHub t) = 0 := rfl

/-- Dedicated core leaf count of `.funSymTag t` is `4 * t.1.1 + 4`. -/
theorem coreLeafCount_funSymTag (t : FunWitness L M) :
    coreLeafCount (.funSymTag t) = 4 * t.val.1 + 4 := rfl

/-- Dedicated core leaf count of `.funOutConn t` is `2`. -/
theorem coreLeafCount_funOutConn (t : FunWitness L M) : coreLeafCount (.funOutConn t) = 2 := rfl

/-- Dedicated core leaf count of `.funInConn t i` is `2 * i.1 + 4`. -/
theorem coreLeafCount_funInConn (t : FunWitness L M) (i : Fin t.val.2.1) :
    coreLeafCount (.funInConn t i) = 2 * i.val + 4 := rfl

/-- Dedicated core leaf count of `.relHub t` is `0`. -/
theorem coreLeafCount_relHub (t : RelWitness L M) : coreLeafCount (.relHub t) = 0 := rfl

/-- Dedicated core leaf count of `.relHubPad t` is `1`. -/
theorem coreLeafCount_relHubPad (t : RelWitness L M) : coreLeafCount (.relHubPad t) = 1 := rfl

/-- Dedicated core leaf count of `.relSymTag t` is `4 * t.1.1 + 6`. -/
theorem coreLeafCount_relSymTag (t : RelWitness L M) :
    coreLeafCount (.relSymTag t) = 4 * t.val.1 + 6 := rfl

/-- Dedicated core leaf count of `.relConn t i` is `2 * i.1 + 4`. -/
theorem coreLeafCount_relConn (t : RelWitness L M) (i : Fin t.val.2.1) :
    coreLeafCount (.relConn t i) = 2 * i.val + 4 := rfl

variable (L M) in
/-- Non-element vertices in Hodges's structure-coding graph of `(L, M)`, consisting of core gadget
vertices, pendant leaves on domain and core vertices, and countably many isolated padding
vertices. -/
inductive NonElemVertex : Type u
  /-- Core gadget vertex. -/
  | core (v : CoreVertex L M) : NonElemVertex
  /-- Pendant leaf vertex attached to domain element `a : M`. -/
  | elemLeaf (a : M) : NonElemVertex
  /-- `j`-th dedicated pendant leaf attached to core gadget vertex `v`. -/
  | coreLeaf (v : CoreVertex L M) (j : Fin (coreLeafCount v)) : NonElemVertex
  /-- `n`-th isolated padding vertex ensuring an infinite vertex carrier. -/
  | pad (n : ℕ) : NonElemVertex

variable (L M) in
/-- Vertex carrier of Hodges's structure-coding graph for an `L`-structure `M`, separating domain
element vertices `.elem a` from gadget vertices `.nonElem v`. -/
inductive StructureCodingVertex : Type u
  /-- Vertex representing a domain element `a : M`. -/
  | elem (a : M) : StructureCodingVertex
  /-- Non-element gadget, pendant-leaf, or padding vertex. -/
  | nonElem (v : NonElemVertex L M) : StructureCodingVertex

/-- Whenever `M` is countable, the coding vertex carrier `StructureCodingVertex L M` is
countable. -/
instance instCountableStructureCodingVertex [Countable M] :
    Countable (StructureCodingVertex L M) := by
  have : Countable (FunWitness L M) := Subtype.countable
  have : Countable (RelWitness L M) := Subtype.countable
  have : Countable (CoreVertex L M) := by
    refine Function.Injective.countable
      (β := ((M ⊕ M) ⊕ (FunWitness L M ⊕ (FunWitness L M ⊕ FunWitness L M))) ⊕
        ((Σ t : FunWitness L M, Fin t.val.2.1) ⊕
          ((RelWitness L M ⊕ (RelWitness L M ⊕ RelWitness L M)) ⊕
            (Σ t : RelWitness L M, Fin t.val.2.1))))
      (f := fun v : CoreVertex L M ↦
        match v with
        | .elemTri₁ a => Sum.inl (Sum.inl (Sum.inl a))
        | .elemTri₂ a => Sum.inl (Sum.inl (Sum.inr a))
        | .funHub t => Sum.inl (Sum.inr (Sum.inl t))
        | .funSymTag t => Sum.inl (Sum.inr (Sum.inr (Sum.inl t)))
        | .funOutConn t => Sum.inl (Sum.inr (Sum.inr (Sum.inr t)))
        | .funInConn t i => Sum.inr (Sum.inl ⟨t, i⟩)
        | .relHub t => Sum.inr (Sum.inr (Sum.inl (Sum.inl t)))
        | .relHubPad t => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inl t))))
        | .relSymTag t => Sum.inr (Sum.inr (Sum.inl (Sum.inr (Sum.inr t))))
        | .relConn t i => Sum.inr (Sum.inr (Sum.inr ⟨t, i⟩))) ?_
    intro x y h
    cases x <;> cases y <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq] at h <;>
      try (subst h; rfl)
    all_goals
      rcases h with ⟨rfl, h2⟩
      rw [heq_eq_eq] at h2
      subst h2
      rfl
  have : Countable (NonElemVertex L M) := by
    refine Function.Injective.countable
      (β := (CoreVertex L M ⊕ M) ⊕ ((Σ c : CoreVertex L M, Fin (coreLeafCount c)) ⊕ ℕ))
      (f := fun v : NonElemVertex L M ↦
        match v with
        | .core c => Sum.inl (Sum.inl c)
        | .elemLeaf a => Sum.inl (Sum.inr a)
        | .coreLeaf c j => Sum.inr (Sum.inl ⟨c, j⟩)
        | .pad n => Sum.inr (Sum.inr n)) ?_
    intro x y h
    cases x <;> cases y <;>
      simp only [Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq] at h <;>
      try (subst h; rfl)
    rcases h with ⟨rfl, h2⟩
    rw [heq_eq_eq] at h2
    subst h2
    rfl
  refine Function.Injective.countable
    (β := M ⊕ NonElemVertex L M)
    (f := fun x : StructureCodingVertex L M ↦
      match x with
      | .elem a => Sum.inl a
      | .nonElem v => Sum.inr v) ?_
  intro x y h
  cases x <;> cases y <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;> subst h <;> rfl

/-- The coding vertex carrier `StructureCodingVertex L M` is infinite for every `L`-structure
`M`. -/
instance instInfiniteStructureCodingVertex : Infinite (StructureCodingVertex L M) :=
  Infinite.of_injective (fun n : ℕ ↦ StructureCodingVertex.nonElem (.pad n))
    (fun _ _ h ↦ by injection h with h; injection h)

end FirstOrder.Language

end StructureCodingVertices
