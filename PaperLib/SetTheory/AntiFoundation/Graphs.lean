module

public import PaperLib.SetTheory.AntiFoundation.Ordinals.WellFounded

/-!
# Accessible Pointed Graphs, Descendant Subgraphs, and Graph Isomorphisms

This module develops internal accessible pointed directed graphs (APGs) inside any first-order
model `(V : Type u) [Language.set.Structure V]` of `FirstOrder.Language.zfcMinusTheory` (valid
without the Axiom of Foundation and in arbitrary, possibly $\omega$-nonstandard models):

1. **Directed pointed graphs, children, and internal paths**: `mkGraph`, `IsDirectedGraph`,
   `graphVert`, `graphEdge`, `graphPoint`, `graphChildren`, `HasParent`, `HasParentlessPoint`,
   `IsGraphPath`, `ReachableInGraph`.
2. **Universe-free syntactic graph formulas**: `BoundedFormula` builders (`memOmegaSetB`,
   `isTransitiveSetB1`, `eqTrclB`, `eqGraphVertB`, `eqGraphEdgeB`, `eqGraphPointB`,
   `isDirectedGraphB`, `eqGraphChildrenB`, `hasParentB`, `isGraphPathB`, `reachableInGraphB`,
   `isAPGB`, `eqDescSubgraphB`).
3. **APGs and descendant subgraphs**: `IsAPG`, `descSubgraph` ($G[a]$), `isAPG_descSubgraph`,
   `descSubgraph_point`, `descSubgraph_descSubgraph`, `descSubgraph_inj`, and `descSubgraphSet`
   ($G[G]$).
4. **Graph isomorphisms**: `IsGraphIsoFun`, `IsGraphIso` ($G \cong G'$), `isGraphIso_refl`,
   `isGraphIso_symm`, `isGraphIso_trans`, and `isGraphIso_descSubgraph`.
5. **Concrete `ZFSet` witnesses**: positive and negative sanity checks on
   `ZFSet.model_zfcMinusTheory`.

## Main declarations

* `FirstOrder.Language.mkGraph`, `IsDirectedGraph`, `graphVert`, `graphEdge`, `graphPoint`,
  `graphChildren`, `HasParent`, `HasParentlessPoint`, `IsGraphPath`, `ReachableInGraph`, `IsAPG`.
* `FirstOrder.Language.descSubgraph`, `isAPG_descSubgraph`, `descSubgraph_point`,
  `descSubgraph_descSubgraph`, `descSubgraph_inj`, `descSubgraphSet`.
* `FirstOrder.Language.IsGraphIsoFun`, `IsGraphIso`, `isGraphIso_refl`, `isGraphIso_symm`,
  `isGraphIso_trans`, `isGraphIso_descSubgraph`.
* `FirstOrder.Language.BoundedFormula.isAPGB`, `eqDescSubgraphB`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 1. Directed pointed graphs, children, and internal paths -/

section GraphBasics

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Encode a pointed directed graph `(V_G, E_G, p_G)` as `((V_G, E_G), p_G)`. -/
noncomputable def mkGraph (vert edge pt : V) : V :=
  kuratowskiPair hV (kuratowskiPair hV vert edge) pt

/-- Definitional equation for `mkGraph`. -/
theorem mkGraph_def (vert edge pt : V) :
    mkGraph hV vert edge pt = kuratowskiPair hV (kuratowskiPair hV vert edge) pt :=
  rfl

/-- Injectivity of `mkGraph`. -/
@[simp]
theorem mkGraph_inj {v₁ e₁ p₁ v₂ e₂ p₂ : V} :
    mkGraph hV v₁ e₁ p₁ = mkGraph hV v₂ e₂ p₂ ↔ v₁ = v₂ ∧ e₁ = e₂ ∧ p₁ = p₂ := by
  simp only [mkGraph_def, kuratowskiPair_inj hV, and_assoc]

/-- Predicate asserting `g` encodes a pointed directed graph `(V_G, E_G, p_G)` with
`E_G ⊆ V_G × V_G` and `p_G ∈ V_G`. -/
def IsDirectedGraph (g : V) : Prop :=
  ∃ vert edge pt : V, g = mkGraph hV vert edge pt ∧ IsRelOn hV edge vert ∧ pt ∈ₛ vert

/-- Characterization of `IsDirectedGraph`. -/
theorem isDirectedGraph_iff {g : V} :
    IsDirectedGraph hV g ↔
      ∃ vert edge pt : V, g = mkGraph hV vert edge pt ∧ IsRelOn hV edge vert ∧ pt ∈ₛ vert :=
  Iff.rfl

/-- Construction lemma for `IsDirectedGraph`. -/
theorem isDirectedGraph_mkGraph {vert edge pt : V} (he : IsRelOn hV edge vert)
    (hp : pt ∈ₛ vert) : IsDirectedGraph hV (mkGraph hV vert edge pt) :=
  ⟨vert, edge, pt, rfl, he, hp⟩

/-- Vertex set `V_G` decoded from a triple `g = ((V_G, E_G), p_G)` (or `∅^V`). -/
noncomputable def graphVert (g : V) : V := by
  classical
  exact if h : ∃ v e p : V, g = mkGraph hV v e p then h.choose else emptySet hV

/-- Edge relation `E_G` decoded from a triple `g = ((V_G, E_G), p_G)` (or `∅^V`). -/
noncomputable def graphEdge (g : V) : V := by
  classical
  exact if h : ∃ v e p : V, g = mkGraph hV v e p then h.choose_spec.choose else emptySet hV

/-- Distinguished point `p_G` decoded from a triple `g = ((V_G, E_G), p_G)` (or `∅^V`). -/
noncomputable def graphPoint (g : V) : V := by
  classical
  exact if h : ∃ v e p : V, g = mkGraph hV v e p then h.choose_spec.choose_spec.choose
    else emptySet hV

/-- Extracting `graphVert` from `mkGraph hV v e p` returns `v`. -/
@[simp]
theorem graphVert_mkGraph (v e p : V) : graphVert hV (mkGraph hV v e p) = v := by
  classical
  have h : ∃ v₀ e₀ p₀ : V, mkGraph hV v e p = mkGraph hV v₀ e₀ p₀ := ⟨v, e, p, rfl⟩
  rw [graphVert]; split_ifs
  exact ((mkGraph_inj hV).mp h.choose_spec.choose_spec.choose_spec).1.symm

/-- Extracting `graphEdge` from `mkGraph hV v e p` returns `e`. -/
@[simp]
theorem graphEdge_mkGraph (v e p : V) : graphEdge hV (mkGraph hV v e p) = e := by
  classical
  have h : ∃ v₀ e₀ p₀ : V, mkGraph hV v e p = mkGraph hV v₀ e₀ p₀ := ⟨v, e, p, rfl⟩
  rw [graphEdge]; split_ifs
  exact ((mkGraph_inj hV).mp h.choose_spec.choose_spec.choose_spec).2.1.symm

/-- Extracting `graphPoint` from `mkGraph hV v e p` returns `p`. -/
@[simp]
theorem graphPoint_mkGraph (v e p : V) : graphPoint hV (mkGraph hV v e p) = p := by
  classical
  have h : ∃ v₀ e₀ p₀ : V, mkGraph hV v e p = mkGraph hV v₀ e₀ p₀ := ⟨v, e, p, rfl⟩
  rw [graphPoint]; split_ifs
  exact ((mkGraph_inj hV).mp h.choose_spec.choose_spec.choose_spec).2.2.symm

/-- `graphVert hV g` defaults to `emptySet hV` when `g` is not a `mkGraph` triple. -/
theorem graphVert_eq_empty_of_not_triple {g : V}
    (h : ¬ ∃ v e p : V, g = mkGraph hV v e p) : graphVert hV g = emptySet hV := by
  classical
  rw [graphVert]; split_ifs; rfl

/-- `graphEdge hV g` defaults to `emptySet hV` when `g` is not a `mkGraph` triple. -/
theorem graphEdge_eq_empty_of_not_triple {g : V}
    (h : ¬ ∃ v e p : V, g = mkGraph hV v e p) : graphEdge hV g = emptySet hV := by
  classical
  rw [graphEdge]; split_ifs; rfl

/-- `graphPoint hV g` defaults to `emptySet hV` when `g` is not a `mkGraph` triple. -/
theorem graphPoint_eq_empty_of_not_triple {g : V}
    (h : ¬ ∃ v e p : V, g = mkGraph hV v e p) : graphPoint hV g = emptySet hV := by
  classical
  rw [graphPoint]; split_ifs; rfl

/-- Every directed graph `g` is reconstructed by `mkGraph` from its vertex, edge, and point. -/
theorem IsDirectedGraph.mkGraph_eq {hV : V ⊨ zfcMinusTheory} {g : V}
    (hg : IsDirectedGraph hV g) :
    mkGraph hV (graphVert hV g) (graphEdge hV g) (graphPoint hV g) = g := by
  obtain ⟨v, e, p, rfl, -⟩ := hg; simp

/-- The edge set of a directed graph `g` is a relation on `graphVert hV g`. -/
theorem IsDirectedGraph.edge_isRelOn {hV : V ⊨ zfcMinusTheory} {g : V}
    (hg : IsDirectedGraph hV g) : IsRelOn hV (graphEdge hV g) (graphVert hV g) := by
  obtain ⟨v, e, p, rfl, he, -⟩ := hg; simpa

/-- The distinguished point of a directed graph `g` belongs to `graphVert hV g`. -/
theorem IsDirectedGraph.point_mem {hV : V ⊨ zfcMinusTheory} {g : V}
    (hg : IsDirectedGraph hV g) : graphPoint hV g ∈ₛ graphVert hV g := by
  obtain ⟨v, e, p, rfl, -, hp⟩ := hg; simpa

/-- Both endpoints of an edge in a directed graph `g` belong to `graphVert hV g`. -/
theorem IsDirectedGraph.edge_mem {hV : V ⊨ zfcMinusTheory} {g a b : V}
    (hg : IsDirectedGraph hV g) (hab : kuratowskiPair hV a b ∈ₛ graphEdge hV g) :
    a ∈ₛ graphVert hV g ∧ b ∈ₛ graphVert hV g := by
  obtain ⟨x, y, hx, hy, heq⟩ := ((isRelOn_iff hV).mp hg.edge_isRelOn) _ hab
  obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
  exact ⟨hx, hy⟩

/-- Set of children `C_G(a) := {b ∈ V_G | (a, b) ∈ E_G}` of `a` in `g`. -/
noncomputable def graphChildren (g a : V) : V :=
  let φ : Language.set.BoundedFormula Empty 4 := BoundedFormula.isAppliedB 0 1 3
  sepFormulaSet hV φ ![graphEdge hV g, a] (graphVert hV g)

/-- Membership in `graphChildren hV g a`. -/
@[simp]
theorem setMem_graphChildren_iff {g a b : V} :
    b ∈ₛ graphChildren hV g a ↔
      b ∈ₛ graphVert hV g ∧ kuratowskiPair hV a b ∈ₛ graphEdge hV g := by
  dsimp only [graphChildren]
  rw [setMem_sepFormulaSet_iff]
  simp [BoundedFormula.realize_isAppliedB, isKuratowskiPair_iff_eq hV]

/-- `a` has a parent in `g` if some `u ∈ V_G` satisfies `(u, a) ∈ E_G`. -/
def HasParent (g a : V) : Prop :=
  ∃ u : V, u ∈ₛ graphVert hV g ∧ kuratowskiPair hV u a ∈ₛ graphEdge hV g

/-- Characterization of `HasParent`. -/
theorem hasParent_iff {g a : V} :
    HasParent hV g a ↔
      ∃ u : V, u ∈ₛ graphVert hV g ∧ kuratowskiPair hV u a ∈ₛ graphEdge hV g :=
  Iff.rfl

/-- `g` has a point with no parents in `g`. -/
def HasParentlessPoint (g : V) : Prop :=
  ¬ HasParent hV g (graphPoint hV g)

/-- Characterization of `HasParentlessPoint`. -/
theorem hasParentlessPoint_iff {g : V} :
    HasParentlessPoint hV g ↔ ¬ HasParent hV g (graphPoint hV g) :=
  Iff.rfl

/-- An internal finite directed path `v : S(n) → V_G` (`n ∈ ω^V`) from `a` to `b` in `g`. -/
def IsGraphPath (g n a b v : V) : Prop :=
  n ∈ₛ omegaSet hV ∧ IsMapInto hV v (succSet hV n) (graphVert hV g) ∧
    fnApp hV v (emptySet hV) = a ∧ fnApp hV v n = b ∧
    ∀ k : V, k ∈ₛ n →
      kuratowskiPair hV (fnApp hV v k) (fnApp hV v (succSet hV k)) ∈ₛ graphEdge hV g

/-- Characterization of `IsGraphPath`. -/
theorem isGraphPath_iff {g n a b v : V} :
    IsGraphPath hV g n a b v ↔
      n ∈ₛ omegaSet hV ∧ IsMapInto hV v (succSet hV n) (graphVert hV g) ∧
      fnApp hV v (emptySet hV) = a ∧ fnApp hV v n = b ∧
      ∀ k : V, k ∈ₛ n →
        kuratowskiPair hV (fnApp hV v k) (fnApp hV v (succSet hV k)) ∈ₛ graphEdge hV g :=
  Iff.rfl

/-- Reachability of `b` from `a` via an internal finite directed path in `g`. -/
def ReachableInGraph (g a b : V) : Prop :=
  ∃ n v : V, IsGraphPath hV g n a b v

/-- Characterization of `ReachableInGraph`. -/
theorem reachableInGraph_iff {g a b : V} :
    ReachableInGraph hV g a b ↔ ∃ n v : V, IsGraphPath hV g n a b v :=
  Iff.rfl

/-- For `x ∈ₛ omegaSet hV`, `emptySet hV ∈ₛ succSet hV x`. -/
lemma omegaSet_zero_mem_succ {x : V} (hx : x ∈ₛ omegaSet hV) :
    emptySet hV ∈ₛ succSet hV x := by
  rcases mem_omegaSet_trichotomy hV (emptySet_mem_omegaSet hV) hx with h | h | h
  · exact (setMem_succSet_iff hV).mpr (Or.inl h)
  · exact (setMem_succSet_iff hV).mpr (Or.inr h)
  · exact (not_setMem_emptySet hV x h).elim

/-- For `k ∈ₛ n ∈ₛ omegaSet hV`, either `succSet hV k ∈ₛ n` or `succSet hV k = n`. -/
lemma omegaSet_succ_mem_or_eq {k n : V} (hn : n ∈ₛ omegaSet hV) (hkn : k ∈ₛ n) :
    succSet hV k ∈ₛ n ∨ succSet hV k = n := by
  have hk : k ∈ₛ omegaSet hV := isTransitiveSet_omegaSet hV n hn k hkn
  have hsk : succSet hV k ∈ₛ omegaSet hV := succSet_mem_omegaSet hV hk
  rcases mem_omegaSet_trichotomy hV hsk hn with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · rcases (setMem_succSet_iff hV).mp h with hnk | rfl
    · exact (mem_omegaSet_notMem_self hV hn (mem_omegaSet_isTransitiveSet hV hn k hkn n hnk)).elim
    · exact (mem_omegaSet_notMem_self hV hn hkn).elim

end GraphBasics

/-! ### 2. Universe-free syntactic formulas for basic graph notions -/

namespace BoundedFormula

/-- Universe-free formula asserting `IsInductiveSet hV (xs 0)`. -/
def isInductiveSetB1 : Language.set.BoundedFormula Empty 1 :=
  bdExB 0 (isEmptyB (Fin.last 1)) ⊓
    bdAllB 0 (bdExB (0 : Fin 1).castSucc (isSuccB (Fin.last 2) (Fin.last 1).castSucc))

private lemma realize_isInductiveSetB1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 1 → V) :
    isInductiveSetB1.Realize v xs ↔ IsInductiveSet hV (xs 0) := by
  simp only [isInductiveSetB1, realize_inf, realize_bdExB, realize_bdAllB, realize_isEmptyB,
    realize_isSuccB, Fin.snoc_last, Fin.snoc_castSucc, isInductiveSet_iff]
  constructor
  · rintro ⟨⟨e, he, he0⟩, hstep⟩
    have he_eq : e = emptySet hV := ext_of_model hV fun z ↦
      ⟨fun hz ↦ (he0 z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    refine ⟨he_eq ▸ he, fun y hy ↦ ?_⟩
    obtain ⟨s, hs, hsy⟩ := hstep y hy
    have hs_eq : s = succSet hV y := ext_of_model hV fun z ↦
      (hsy z).trans (setMem_succSet_iff hV).symm
    exact hs_eq ▸ hs
  · rintro ⟨he, hstep⟩
    refine ⟨⟨emptySet hV, he, fun z ↦ not_setMem_emptySet hV z⟩, fun y hy ↦ ?_⟩
    exact ⟨succSet hV y, hstep y hy, fun z ↦ setMem_succSet_iff hV⟩

/-- Universe-free formula asserting `k ∈ₛ omegaSet hV`. -/
def memOmegaSetB {n : ℕ} (k : Fin n) : Language.set.BoundedFormula Empty n :=
  ((plug1 isInductiveSetB1 (Fin.last n)).imp (bmem k.castSucc (Fin.last n))).all

/-- Realization equivalence for `memOmegaSetB`. -/
@[simp]
theorem realize_memOmegaSetB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (k : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (memOmegaSetB k).Realize v xs ↔ xs k ∈ₛ omegaSet hV := by
  have hv : v = Empty.elim := Subsingleton.elim _ _; subst hv
  simp only [memOmegaSetB, realize_all, realize_imp, realize_plug1, realize_bmem, Fin.snoc_last,
    Fin.snoc_castSucc, realize_isInductiveSetB1 hV, Matrix.cons_val_zero, mem_omegaSet_iff hV]

/-- Universe-free formula asserting `IsTransitiveSet (xs 0)`. -/
def isTransitiveSetB1 : Language.set.BoundedFormula Empty 1 :=
  bdAllB 0 (bdAllB (Fin.last 1) (bmem (Fin.last 2) (0 : Fin 1).castSucc.castSucc))

/-- Realization equivalence for `isTransitiveSetB1`. -/
@[simp]
theorem realize_isTransitiveSetB1 {V : Type u} [Language.set.Structure V] (v : Empty → V)
    (xs : Fin 1 → V) : isTransitiveSetB1.Realize v xs ↔ IsTransitiveSet (xs 0) := by
  simp only [isTransitiveSetB1, realize_bdAllB, realize_bmem, isTransitiveSet_iff]
  dsimp only [Fin.snoc]
  rfl

/-- Universe-free formula asserting `xs 0 = trcl hV (xs 1)`. -/
def eqTrclB2 : Language.set.BoundedFormula Empty 2 :=
  plug1 isTransitiveSetB1 0 ⊓ isSubsetB 1 0 ⊓
    ((plug1 isTransitiveSetB1 (Fin.last 2)).imp
      ((isSubsetB (1 : Fin 2).castSucc (Fin.last 2)).imp
        (isSubsetB (0 : Fin 2).castSucc (Fin.last 2)))).all

/-- Universe-free formula asserting `t = trcl hV x` in context `Fin n`. -/
def eqTrclB {n : ℕ} (t x : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 eqTrclB2 t x

/-- Realization equivalence for `eqTrclB`. -/
@[simp]
theorem realize_eqTrclB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (t x : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqTrclB t x).Realize v xs ↔ xs t = trcl hV (xs x) := by
  simp only [eqTrclB, realize_plug2, eqTrclB2, realize_inf, realize_plug1,
    realize_isTransitiveSetB1, realize_isSubsetB, realize_all, realize_imp, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨fun ⟨⟨ht, hxt⟩, hmin⟩ ↦ ext_of_model hV fun z ↦
      ⟨fun hzt ↦ hmin (trcl hV (xs x)) (isTransitiveSet_trcl hV (xs x))
        (subset_trcl hV (xs x)) z hzt,
      fun hzt ↦ trcl_min_of_isTransitiveSet hV ht hxt z hzt⟩,
    fun h ↦ ?_⟩
  rw [h]
  exact ⟨⟨isTransitiveSet_trcl hV (xs x), subset_trcl hV (xs x)⟩,
    fun s hs hxs ↦ trcl_min_of_isTransitiveSet hV hs hxs⟩

/-- Universe-free formula asserting `∃ v e p, xs 0 = mkGraph hV v e p`. -/
def hasTripleB1 : Language.set.BoundedFormula Empty 1 :=
  (((isTripleB (0 : Fin 1).castSucc.castSucc.castSucc
    (Fin.last 1).castSucc.castSucc (Fin.last 2).castSucc (Fin.last 3)).ex).ex).ex

private lemma realize_hasTripleB1 {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) (v : Empty → V) (xs : Fin 1 → V) :
    hasTripleB1.Realize v xs ↔ ∃ a b c : V, xs 0 = mkGraph hV a b c := by
  simp only [hasTripleB1, realize_ex, realize_isTripleB, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, mkGraph_def]
  constructor
  · rintro ⟨a, b, c, p, rfl, heq⟩; exact ⟨a, b, c, heq⟩
  · rintro ⟨a, b, c, heq⟩; exact ⟨a, b, c, kuratowskiPair hV a b, rfl, heq⟩

/-- Universe-free formula asserting `v = graphVert hV g`. -/
def eqGraphVertB {n : ℕ} (v g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (((isTripleB (1 : Fin 2).castSucc.castSucc (0 : Fin 2).castSucc.castSucc
      (Fin.last 2).castSucc (Fin.last 3)).ex).ex ⊔
    ((plug1 hasTripleB1 1).not ⊓ isEmptyB 0)) v g

/-- Universe-free formula asserting `e = graphEdge hV g`. -/
def eqGraphEdgeB {n : ℕ} (e g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (((isTripleB (1 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc
      (0 : Fin 2).castSucc.castSucc (Fin.last 3)).ex).ex ⊔
    ((plug1 hasTripleB1 1).not ⊓ isEmptyB 0)) e g

/-- Universe-free formula asserting `p = graphPoint hV g`. -/
def eqGraphPointB {n : ℕ} (p g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (((isTripleB (1 : Fin 2).castSucc.castSucc (Fin.last 2).castSucc
      (Fin.last 3) (0 : Fin 2).castSucc.castSucc).ex).ex ⊔
    ((plug1 hasTripleB1 1).not ⊓ isEmptyB 0)) p g

/-- Realization equivalence for `eqGraphVertB`. -/
@[simp]
theorem realize_eqGraphVertB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (u g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqGraphVertB u g).Realize v xs ↔ xs u = graphVert hV (xs g) := by
  simp only [eqGraphVertB, realize_plug2, realize_sup, realize_ex, realize_isTripleB,
    realize_inf, realize_not, realize_plug1, realize_hasTripleB1 hV, realize_isEmptyB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hg : ∃ a b c : V, xs g = mkGraph hV a b c
  · obtain ⟨a, b, c, hge⟩ := hg
    rw [hge, graphVert_mkGraph]
    constructor
    · rintro (⟨e, p, q, rfl, heq⟩ | ⟨hn, -⟩)
      · exact ((mkGraph_inj hV).mp heq).1.symm
      · exact (hn ⟨a, b, c, rfl⟩).elim
    · rintro rfl; exact Or.inl ⟨b, c, kuratowskiPair hV (xs u) b, rfl, rfl⟩
  · rw [graphVert_eq_empty_of_not_triple hV hg]
    constructor
    · rintro (⟨e, p, q, rfl, heq⟩ | ⟨-, he⟩)
      · exact (hg ⟨xs u, e, p, heq⟩).elim
      · exact ext_of_model hV fun z ↦
          ⟨fun hz ↦ (he z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    · intro h; rw [h]; exact Or.inr ⟨hg, fun z ↦ not_setMem_emptySet hV z⟩

/-- Realization equivalence for `eqGraphEdgeB`. -/
@[simp]
theorem realize_eqGraphEdgeB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (e g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqGraphEdgeB e g).Realize v xs ↔ xs e = graphEdge hV (xs g) := by
  simp only [eqGraphEdgeB, realize_plug2, realize_sup, realize_ex, realize_isTripleB,
    realize_inf, realize_not, realize_plug1, realize_hasTripleB1 hV, realize_isEmptyB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hg : ∃ a b c : V, xs g = mkGraph hV a b c
  · obtain ⟨a, b, c, hge⟩ := hg
    rw [hge, graphEdge_mkGraph]
    constructor
    · rintro (⟨v₀, p, q, rfl, heq⟩ | ⟨hn, -⟩)
      · exact ((mkGraph_inj hV).mp heq).2.1.symm
      · exact (hn ⟨a, b, c, rfl⟩).elim
    · rintro rfl; exact Or.inl ⟨a, c, kuratowskiPair hV a (xs e), rfl, rfl⟩
  · rw [graphEdge_eq_empty_of_not_triple hV hg]
    constructor
    · rintro (⟨v₀, p, q, rfl, heq⟩ | ⟨-, he⟩)
      · exact (hg ⟨v₀, xs e, p, heq⟩).elim
      · exact ext_of_model hV fun z ↦
          ⟨fun hz ↦ (he z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    · intro h; rw [h]; exact Or.inr ⟨hg, fun z ↦ not_setMem_emptySet hV z⟩

/-- Realization equivalence for `eqGraphPointB`. -/
@[simp]
theorem realize_eqGraphPointB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (p g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqGraphPointB p g).Realize v xs ↔ xs p = graphPoint hV (xs g) := by
  simp only [eqGraphPointB, realize_plug2, realize_sup, realize_ex, realize_isTripleB,
    realize_inf, realize_not, realize_plug1, realize_hasTripleB1 hV, realize_isEmptyB,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hg : ∃ a b c : V, xs g = mkGraph hV a b c
  · obtain ⟨a, b, c, hge⟩ := hg
    rw [hge, graphPoint_mkGraph]
    constructor
    · rintro (⟨v₀, e, q, rfl, heq⟩ | ⟨hn, -⟩)
      · exact ((mkGraph_inj hV).mp heq).2.2.symm
      · exact (hn ⟨a, b, c, rfl⟩).elim
    · rintro rfl; exact Or.inl ⟨a, b, kuratowskiPair hV a b, rfl, rfl⟩
  · rw [graphPoint_eq_empty_of_not_triple hV hg]
    constructor
    · rintro (⟨v₀, e, q, rfl, heq⟩ | ⟨-, he⟩)
      · exact (hg ⟨v₀, e, xs p, heq⟩).elim
      · exact ext_of_model hV fun z ↦
          ⟨fun hz ↦ (he z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    · intro h; rw [h]; exact Or.inr ⟨hg, fun z ↦ not_setMem_emptySet hV z⟩

/-- Universe-free formula asserting `IsDirectedGraph hV g`. -/
def isDirectedGraphB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug1 ((((isTripleB (0 : Fin 1).castSucc.castSucc.castSucc (Fin.last 1).castSucc.castSucc
      (Fin.last 2).castSucc (Fin.last 3) ⊓
    isRelOnB (Fin.last 2).castSucc (Fin.last 1).castSucc.castSucc ⊓
    bmem (Fin.last 3) (Fin.last 1).castSucc.castSucc).ex).ex).ex) g

/-- Realization equivalence for `isDirectedGraphB`. -/
@[simp]
theorem realize_isDirectedGraphB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isDirectedGraphB g).Realize v xs ↔ IsDirectedGraph hV (xs g) := by
  simp only [isDirectedGraphB, realize_plug1, realize_ex, realize_inf, realize_isTripleB,
    realize_isRelOnB hV, realize_bmem, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, isDirectedGraph_iff]
  constructor
  · rintro ⟨a, b, c, ⟨⟨p, rfl, heq⟩, hrel⟩, hmem⟩
    exact ⟨a, b, c, heq, hrel, hmem⟩
  · rintro ⟨a, b, c, heq, hrel, hmem⟩
    exact ⟨a, b, c, ⟨⟨kuratowskiPair hV a b, rfl, heq⟩, hrel⟩, hmem⟩

/-- Universe-free formula asserting `c = graphChildren hV g a`. -/
def eqGraphChildrenB {n : ℕ} (c g a : Fin n) : Language.set.BoundedFormula Empty n :=
  plug3 (letExistsB (eqGraphVertB (Fin.last 3) (1 : Fin 3).castSucc)
    (letExistsB (eqGraphEdgeB (Fin.last 4) (1 : Fin 3).castSucc.castSucc)
      (((bmem (Fin.last 5) (0 : Fin 3).castSucc.castSucc.castSucc).iff
        (bmem (Fin.last 5) (Fin.last 3).castSucc.castSucc ⊓
         isAppliedB (Fin.last 4).castSucc (2 : Fin 3).castSucc.castSucc.castSucc
           (Fin.last 5))).all))) c g a

/-- Realization equivalence for `eqGraphChildrenB`. -/
@[simp]
theorem realize_eqGraphChildrenB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (c g a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqGraphChildrenB c g a).Realize v xs ↔ xs c = graphChildren hV (xs g) (xs a) := by
  simp only [eqGraphChildrenB, realize_plug3, realize_letExistsB, realize_eqGraphVertB hV,
    realize_eqGraphEdgeB hV, realize_all, realize_iff, realize_bmem, realize_inf,
    realize_isAppliedB, isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  constructor
  · rintro ⟨vg, hvg, eg, heg, h⟩
    refine ext_of_model hV fun b ↦ (h b).trans ?_
    rw [setMem_graphChildren_iff, ← hvg, ← heg]
    exact ⟨fun ⟨hb, _, hp, he⟩ ↦ ⟨hb, he ▸ hp⟩, fun ⟨hb, hp⟩ ↦ ⟨hb, _, hp, rfl⟩⟩
  · intro heq
    refine ⟨graphVert hV (xs g), rfl, graphEdge hV (xs g), rfl, fun b ↦ ?_⟩
    rw [heq, setMem_graphChildren_iff]
    exact ⟨fun ⟨hb, hp⟩ ↦ ⟨hb, _, hp, rfl⟩, fun ⟨hb, _, hp, he⟩ ↦ ⟨hb, he ▸ hp⟩⟩

/-- Universe-free formula asserting `HasParent hV g a`. -/
def hasParentB {n : ℕ} (g a : Fin n) : Language.set.BoundedFormula Empty n :=
  plug2 (letExistsB (eqGraphVertB (Fin.last 2) (0 : Fin 2).castSucc)
    (letExistsB (eqGraphEdgeB (Fin.last 3) (0 : Fin 2).castSucc.castSucc)
      (bdExB (Fin.last 2).castSucc
        (isAppliedB (Fin.last 3).castSucc (Fin.last 4) (1 : Fin 2).castSucc.castSucc.castSucc))))
    g a

/-- Realization equivalence for `hasParentB`. -/
@[simp]
theorem realize_hasParentB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (hasParentB g a).Realize v xs ↔ HasParent hV (xs g) (xs a) := by
  simp only [hasParentB, realize_plug2, realize_letExistsB, realize_eqGraphVertB hV,
    realize_eqGraphEdgeB hV, realize_bdExB, realize_isAppliedB, isKuratowskiPair_iff_eq hV,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, hasParent_iff]
  constructor
  · rintro ⟨vg, hvg, eg, heg, u, hu, _, hp, he⟩; exact ⟨u, hvg ▸ hu, heg ▸ he ▸ hp⟩
  · rintro ⟨u, hu, hp⟩
    exact ⟨graphVert hV (xs g), rfl, graphEdge hV (xs g), rfl, u, hu, _, hp, rfl⟩

/-- Universe-free formula asserting `IsGraphPath hV (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)`. -/
def isGraphPathB5 : Language.set.BoundedFormula Empty 5 :=
  let g5 : Fin 5 := 0; let m5 : Fin 5 := 1; let a5 : Fin 5 := 2
  let b5 : Fin 5 := 3; let w5 : Fin 5 := 4
  let stepBody : Language.set.BoundedFormula Empty 9 :=
    let eg9 : Fin 9 := (Fin.last 6).castSucc.castSucc
    let m9 : Fin 9 := m5.castSucc.castSucc.castSucc.castSucc
    let w9 : Fin 9 := w5.castSucc.castSucc.castSucc.castSucc
    let sm9 : Fin 9 := (Fin.last 7).castSucc
    let vg9 : Fin 9 := (Fin.last 5).castSucc.castSucc.castSucc
    let ez9 : Fin 9 := Fin.last 8
    let a9 : Fin 9 := a5.castSucc.castSucc.castSucc.castSucc
    let b9 : Fin 9 := b5.castSucc.castSucc.castSucc.castSucc
    isMapIntoB w9 sm9 vg9 ⊓ isAppliedB w9 ez9 a9 ⊓ isAppliedB w9 m9 b9 ⊓
    bdAllB m9 (letExistsB (isSuccB (Fin.last 10) (Fin.last 9).castSucc)
      ((isAppliedB w9.castSucc.castSucc.castSucc.castSucc (Fin.last 9).castSucc.castSucc.castSucc
          (Fin.last 11).castSucc ⟹
        isAppliedB w9.castSucc.castSucc.castSucc.castSucc (Fin.last 10).castSucc.castSucc
          (Fin.last 12) ⟹
        isAppliedB eg9.castSucc.castSucc.castSucc.castSucc
          (Fin.last 11).castSucc (Fin.last 12)).all.all))
  memOmegaSetB m5 ⊓
  letExistsB (eqGraphVertB (Fin.last 5) g5.castSucc)
    (letExistsB (eqGraphEdgeB (Fin.last 6) g5.castSucc.castSucc)
      (letExistsB (isSuccB (Fin.last 7) m5.castSucc.castSucc.castSucc)
        (letExistsB (isEmptyB (Fin.last 8)) stepBody)))

/-- Realization equivalence for `isGraphPathB5`. -/
@[simp]
theorem realize_isGraphPathB5 {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (v : Empty → V) (xs : Fin 5 → V) :
    isGraphPathB5.Realize v xs ↔ IsGraphPath hV (xs 0) (xs 1) (xs 2) (xs 3) (xs 4) := by
  simp only [isGraphPathB5, realize_inf, realize_memOmegaSetB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_eqGraphEdgeB hV, realize_isSuccB, realize_isEmptyB,
    realize_isMapIntoB hV, realize_isAppliedB, realize_bdAllB, realize_all, realize_imp,
    isKuratowskiPair_iff_eq hV, Fin.snoc_last, Fin.snoc_castSucc]
  rw [isGraphPath_iff]
  constructor
  · rintro ⟨hm, vg, hvg, eg, heg, sm, hsm, ez, hez,
        ⟨⟨⟨hwMap, ⟨p0, hp0, he0⟩⟩, ⟨pm, hpm, hem⟩⟩, hedge⟩⟩
    have hsm_eq : sm = succSet hV (xs 1) :=
      ext_of_model hV fun z ↦ (hsm z).trans (setMem_succSet_iff hV).symm
    have hez_eq : ez = emptySet hV := ext_of_model hV fun z ↦
      ⟨fun hz ↦ (hez z hz).elim, fun hz ↦ (not_setMem_emptySet hV z hz).elim⟩
    rw [hsm_eq, hvg] at hwMap; rw [hez_eq] at he0
    have hwFn := isMapInto_isFn hV hwMap
    refine ⟨hm, hwMap, fnApp_eq_of_mem hV hwFn (he0 ▸ hp0), fnApp_eq_of_mem hV hwFn (hem ▸ hpm),
      fun k hk ↦ ?_⟩
    obtain ⟨sk, hsk, hsteps⟩ := hedge k hk
    have hsk_eq : sk = succSet hV k :=
      ext_of_model hV fun z ↦ (hsk z).trans (setMem_succSet_iff hV).symm
    have hk_dom : k ∈ₛ succSet hV (xs 1) := (setMem_succSet_iff hV).mpr (Or.inl hk)
    have hsk_dom : succSet hV k ∈ₛ succSet hV (xs 1) := by
      rcases omegaSet_succ_mem_or_eq hV hm hk with h | h
      · exact (setMem_succSet_iff hV).mpr (Or.inl h)
      · exact (setMem_succSet_iff hV).mpr (Or.inr h)
    have hp1 := (fnApp_mem_of_isMapInto hV hwMap hk_dom).1
    have hp2 := (fnApp_mem_of_isMapInto hV hwMap hsk_dom).1
    obtain ⟨q, hq, hqeq⟩ := hsteps (fnApp hV (xs 4) k) (fnApp hV (xs 4) (succSet hV k))
      ⟨_, hp1, rfl⟩ ⟨_, hp2, hsk_eq ▸ rfl⟩
    exact heg ▸ hqeq ▸ hq
  · rintro ⟨hm, hwMap, hw0, hwm, hedge⟩
    refine ⟨hm, graphVert hV (xs 0), rfl, graphEdge hV (xs 0), rfl,
      succSet hV (xs 1), fun z ↦ setMem_succSet_iff hV, emptySet hV,
      fun z ↦ not_setMem_emptySet hV z, ⟨⟨⟨hwMap, ?_⟩, ?_⟩, ?_⟩⟩
    · have h0 := (fnApp_mem_of_isMapInto hV hwMap (omegaSet_zero_mem_succ hV hm)).1
      exact ⟨_, hw0 ▸ h0, rfl⟩
    · have hm' := (fnApp_mem_of_isMapInto hV hwMap
        ((setMem_succSet_iff hV).mpr (Or.inr rfl))).1
      exact ⟨_, hwm ▸ hm', rfl⟩
    · intro k hk
      refine ⟨succSet hV k, fun z ↦ setMem_succSet_iff hV, fun y₁ y₂ h1 h2 ↦ ?_⟩
      obtain ⟨q1, hq1, hq1eq⟩ := h1
      obtain ⟨q2, hq2, hq2eq⟩ := h2
      have hwFn := isMapInto_isFn hV hwMap
      have hy1 : y₁ = fnApp hV (xs 4) k := (fnApp_eq_of_mem hV hwFn (hq1eq ▸ hq1)).symm
      have hy2 : y₂ = fnApp hV (xs 4) (succSet hV k) :=
        (fnApp_eq_of_mem hV hwFn (hq2eq ▸ hq2)).symm
      subst hy1; subst hy2
      exact ⟨_, hedge k hk, rfl⟩

/-- Universe-free formula asserting `IsGraphPath hV g m a b v` in context `Fin n`. -/
def isGraphPathB {n : ℕ} (g m a b v : Fin n) : Language.set.BoundedFormula Empty n :=
  isGraphPathB5.reindexBound ![g, m, a, b, v]

/-- Realization equivalence for `isGraphPathB`. -/
@[simp]
theorem realize_isGraphPathB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g m a b v : Fin n) (val : Empty → V) (xs : Fin n → V) :
    (isGraphPathB g m a b v).Realize val xs ↔
      IsGraphPath hV (xs g) (xs m) (xs a) (xs b) (xs v) := by
  have hhv : val = Empty.elim := Subsingleton.elim _ _; subst hhv
  rw [isGraphPathB, realize_reindexBound, realize_isGraphPathB5 hV]
  rfl

/-- Universe-free formula asserting `ReachableInGraph hV g a b`. -/
def reachableInGraphB {n : ℕ} (g a b : Fin n) : Language.set.BoundedFormula Empty n :=
  plug3 (((isGraphPathB (0 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc
    (1 : Fin 3).castSucc.castSucc (2 : Fin 3).castSucc.castSucc (Fin.last 4)).ex).ex) g a b

/-- Realization equivalence for `reachableInGraphB`. -/
@[simp]
theorem realize_reachableInGraphB {V : Type u} [Language.set.Structure V]
    (hV : V ⊨ zfcMinusTheory) {n : ℕ} (g a b : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (reachableInGraphB g a b).Realize v xs ↔ ReachableInGraph hV (xs g) (xs a) (xs b) := by
  simp [reachableInGraphB, realize_plug3, realize_ex, realize_isGraphPathB hV,
    reachableInGraph_iff]

/-- Universe-free formula asserting `IsAPG hV (xs 0)` (in `Fin 1`). -/
def isAPGB1 : Language.set.BoundedFormula Empty 1 :=
  isDirectedGraphB 0 ⊓ letExistsB (eqGraphVertB (Fin.last 1) 0)
    (letExistsB (eqGraphPointB (Fin.last 2) (0 : Fin 1).castSucc.castSucc)
      (bdAllB (Fin.last 1).castSucc
        (reachableInGraphB (0 : Fin 1).castSucc.castSucc.castSucc (Fin.last 2).castSucc
          (Fin.last 3))))

/-- Universe-free formula asserting `IsAPG hV g` in context `Fin n`. -/
def isAPGB {n : ℕ} (g : Fin n) : Language.set.BoundedFormula Empty n :=
  plug1 isAPGB1 g

end BoundedFormula

/-! ### 3. Reachability, APGs, descendant subgraphs, and isomorphisms -/

section APGAndSubgraphs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Reflexivity of reachability on `V_G`. -/
theorem reachableInGraph_self {g a : V} (ha : a ∈ₛ graphVert hV g) :
    ReachableInGraph hV g a a := by
  let v := singletonSet hV (kuratowskiPair hV (emptySet hV) a)
  have hsucc0 : ∀ k : V, k ∈ₛ succSet hV (emptySet hV) ↔ k = emptySet hV := fun k ↦ by
    rw [setMem_succSet_iff, or_iff_right_of_imp fun hk ↦ (not_setMem_emptySet hV k hk).elim]
  have hv : IsMapInto hV v (succSet hV (emptySet hV)) (graphVert hV g) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦ ?_⟩
    · rw [setMem_singletonSet_iff] at hp
      exact ⟨emptySet hV, a, (hsucc0 _).mpr rfl, ha, hp⟩
    · rw [hsucc0] at hk; subst hk
      refine ⟨a, (setMem_singletonSet_iff hV).mpr rfl, fun y hy ↦ ?_⟩
      dsimp only at hy; rw [setMem_singletonSet_iff] at hy
      exact ((kuratowskiPair_inj hV).mp hy).2
  have hv0 : fnApp hV v (emptySet hV) = a :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hv) ((setMem_singletonSet_iff hV).mpr rfl)
  exact ⟨emptySet hV, v, emptySet_mem_omegaSet hV, hv, hv0, hv0,
    fun k hk ↦ (not_setMem_emptySet hV k hk).elim⟩

/-- One-step extension of a reachable vertex along an edge `(b, c) ∈ E_G`. -/
theorem reachableInGraph_step {g a b c : V} (hab : ReachableInGraph hV g a b)
    (hc : c ∈ₛ graphVert hV g) (hbc : kuratowskiPair hV b c ∈ₛ graphEdge hV g) :
    ReachableInGraph hV g a c := by
  obtain ⟨n, v, hn, hvMap, hv0, hvn, hvEdge⟩ := hab
  let n' := succSet hV n
  let v' := insertSet hV (kuratowskiPair hV n' c) v
  have hn'_mem : n' ∈ₛ omegaSet hV := succSet_mem_omegaSet hV hn
  have hn'_not : ¬ (n' ∈ₛ n') := mem_omegaSet_notMem_self hV hn'_mem
  have hv'Map : IsMapInto hV v' (succSet hV n') (graphVert hV g) := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦ ?_⟩
    · rcases (setMem_insertSet_iff hV).mp hp with rfl | hpv
      · exact ⟨n', c, (setMem_succSet_iff hV).mpr (Or.inr rfl), hc, rfl⟩
      · obtain ⟨x, y, hx, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hpv
        exact ⟨x, y, (setMem_succSet_iff hV).mpr (Or.inl hx), hy, rfl⟩
    · rcases (setMem_succSet_iff hV).mp hk with hkn' | rfl
      · obtain ⟨y, hy, huniq⟩ := ((isMapInto_iff hV).mp hvMap).2 k hkn'
        refine ⟨y, (setMem_insertSet_iff hV).mpr (Or.inr hy), fun y' hy' ↦ ?_⟩
        rcases (setMem_insertSet_iff hV).mp hy' with h1 | h2
        · exact False.elim (hn'_not (((kuratowskiPair_inj hV).mp h1).1 ▸ hkn'))
        · exact huniq y' h2
      · refine ⟨c, (setMem_insertSet_iff hV).mpr (Or.inl rfl), fun y' hy' ↦ ?_⟩
        rcases (setMem_insertSet_iff hV).mp hy' with h1 | h2
        · exact ((kuratowskiPair_inj hV).mp h1).2
        · obtain ⟨x, _, hx, -, heq⟩ := ((isMapInto_iff hV).mp hvMap).1 _ h2
          have hx_eq : x = n' := ((kuratowskiPair_inj hV).mp heq).1.symm
          have hx' : x ∈ₛ n' := hx
          rw [hx_eq] at hx'
          exact False.elim (hn'_not hx')
  have happ_old : ∀ k : V, k ∈ₛ n' → fnApp hV v' k = fnApp hV v k := fun k hk ↦ by
    obtain ⟨hm, -⟩ := fnApp_mem_of_isMapInto hV hvMap hk
    exact fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map)
      ((setMem_insertSet_iff hV).mpr (Or.inr hm))
  have hv'0 : fnApp hV v' (emptySet hV) = a := by
    rw [happ_old (emptySet hV) (omegaSet_zero_mem_succ hV hn)]; exact hv0
  have hv'n' : fnApp hV v' n' = c :=
    fnApp_eq_of_mem hV (isMapInto_isFn hV hv'Map) ((setMem_insertSet_iff hV).mpr (Or.inl rfl))
  refine ⟨n', v', hn'_mem, hv'Map, hv'0, hv'n', fun k hk ↦ ?_⟩
  rcases (setMem_succSet_iff hV).mp hk with hkn | hkeq
  · have hkn' : k ∈ₛ n' := (setMem_succSet_iff hV).mpr (Or.inl hkn)
    have hsk_n' : succSet hV k ∈ₛ n' := by
      rcases omegaSet_succ_mem_or_eq hV hn hkn with h | h
      · exact (setMem_succSet_iff hV).mpr (Or.inl h)
      · exact (setMem_succSet_iff hV).mpr (Or.inr h)
    rw [happ_old k hkn', happ_old (succSet hV k) hsk_n']
    exact hvEdge k hkn
  · rw [hkeq, happ_old n ((setMem_succSet_iff hV).mpr (Or.inr rfl)), hvn, hv'n']
    exact hbc

/-- Single-edge reachability. -/
theorem reachableInGraph_of_edge {g a b : V} (ha : a ∈ₛ graphVert hV g)
    (hb : b ∈ₛ graphVert hV g) (hab : kuratowskiPair hV a b ∈ₛ graphEdge hV g) :
    ReachableInGraph hV g a b :=
  reachableInGraph_step hV (reachableInGraph_self hV ha) hb hab

private lemma reachableInGraph_of_path_mem_from {g n a₀ a b v k : V}
    (hstart : ReachableInGraph hV g a₀ a) (hp : IsGraphPath hV g n a b v)
    (hk : k ∈ₛ succSet hV n) : ReachableInGraph hV g a₀ (fnApp hV v k) := by
  obtain ⟨hn, hvMap, hv0, -, hvEdge⟩ := hp
  have hP : FODefOn V (fun xs : Fin 5 → V ↦
      xs 4 ∈ₛ succSet hV (xs 1) →
        ∃ y : V, kuratowskiPair hV (xs 4) y ∈ₛ xs 3 ∧ ReachableInGraph hV (xs 0) (xs 2) y) := by
    have h1 : FODefOn V (fun xs : Fin 5 → V ↦ xs 4 ∈ₛ succSet hV (xs 1)) :=
      (FODefOn.letUnique₁ (fun xs ↦ succSet hV (xs 1)) (FODefOn.eq_succSet hV 5 1)
        (FODefOn.of_mem (4 : Fin 5).castSucc (Fin.last 5))).congr fun xs ↦ by
        rw [Fin.snoc_castSucc, Fin.snoc_last]
    have h2 : FODefOn V (fun xs : Fin 5 → V ↦
        ∃ y : V, kuratowskiPair hV (xs 4) y ∈ₛ xs 3 ∧ ReachableInGraph hV (xs 0) (xs 2) y) :=
      FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 3 4 5).and
        ((FODefOn.of_formula (BoundedFormula.reachableInGraphB 0 2 5)).congr fun _ ↦
          BoundedFormula.realize_reachableInGraphB hV _ _ _ _ _))
    exact h1.imp h2
  have hInd := omegaSet_induction hV hP ![g, n, a₀, v] (fun _ ↦ by
    change ∃ y : V, kuratowskiPair hV (emptySet hV) y ∈ₛ v ∧ ReachableInGraph hV g a₀ y
    exact ⟨a, hv0 ▸ (fnApp_mem_of_isMapInto hV hvMap (omegaSet_zero_mem_succ hV hn)).1, hstart⟩)
    (fun j hj ih hj1 ↦ by
      change succSet hV j ∈ₛ succSet hV n at hj1
      change j ∈ₛ succSet hV n → _ at ih
      change ∃ y : V, kuratowskiPair hV (succSet hV j) y ∈ₛ v ∧
        ReachableInGraph hV g a₀ y
      have hj_n : j ∈ₛ n := by
        rcases (setMem_succSet_iff hV).mp hj1 with hsn | heq
        · exact mem_omegaSet_isTransitiveSet hV hn _ hsn _
            ((setMem_succSet_iff hV).mpr (Or.inr rfl))
        · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
      obtain ⟨y, hy, hreach⟩ := ih ((setMem_succSet_iff hV).mpr (Or.inl hj_n))
      have hy_eq : y = fnApp hV v j := (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy).symm
      have hsj := fnApp_mem_of_isMapInto hV hvMap hj1
      exact ⟨fnApp hV v (succSet hV j), hsj.1,
        reachableInGraph_step hV hreach hsj.2 (hy_eq ▸ hvEdge j hj_n)⟩)
    k (isTransitiveSet_omegaSet hV (succSet hV n) (succSet_mem_omegaSet hV hn) k hk)
  change (k ∈ₛ succSet hV n →
    ∃ y : V, kuratowskiPair hV k y ∈ₛ v ∧ ReachableInGraph hV g a₀ y) at hInd
  obtain ⟨y, hy, hreach⟩ := hInd hk
  rwa [fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hy]

/-- Every vertex along a finite path in `g` is reachable from the start vertex. -/
theorem reachableInGraph_of_path_mem {g n a b v k : V} (hp : IsGraphPath hV g n a b v)
    (hk : k ∈ₛ succSet hV n) : ReachableInGraph hV g a (fnApp hV v k) :=
  reachableInGraph_of_path_mem_from hV
    (reachableInGraph_self hV (hp.2.2.1 ▸
      (fnApp_mem_of_isMapInto hV hp.2.1 (omegaSet_zero_mem_succ hV hp.1)).2))
    hp hk

/-- Transitivity of reachability in `g`. -/
theorem reachableInGraph_trans {g a b c : V} (hab : ReachableInGraph hV g a b)
    (hbc : ReachableInGraph hV g b c) : ReachableInGraph hV g a c := by
  obtain ⟨n, v, hp⟩ := hbc
  have h := reachableInGraph_of_path_mem_from hV hab hp ((setMem_succSet_iff hV).mpr (Or.inr rfl))
  rwa [hp.2.2.2.1] at h

/-- Predicate asserting `g` is an accessible pointed directed graph (APG). -/
def IsAPG (g : V) : Prop :=
  IsDirectedGraph hV g ∧
    ∀ a : V, a ∈ₛ graphVert hV g → ReachableInGraph hV g (graphPoint hV g) a

/-- Characterization of `IsAPG`. -/
theorem isAPG_iff {g : V} :
    IsAPG hV g ↔ IsDirectedGraph hV g ∧
      ∀ a : V, a ∈ₛ graphVert hV g → ReachableInGraph hV g (graphPoint hV g) a :=
  Iff.rfl

/-- Construction helper for `IsAPG` from a triple `(vert, edge, pt)`. -/
theorem isAPG_mkGraph {vert edge pt : V} (he : IsRelOn hV edge vert) (hp : pt ∈ₛ vert)
    (hacc : ∀ a : V, a ∈ₛ vert → ReachableInGraph hV (mkGraph hV vert edge pt) pt a) :
    IsAPG hV (mkGraph hV vert edge pt) :=
  ⟨isDirectedGraph_mkGraph hV he hp, fun a ha ↦ by
    rw [graphVert_mkGraph] at ha; rw [graphPoint_mkGraph]; exact hacc a ha⟩

/-- Every APG is a directed graph. -/
theorem IsAPG.isDirectedGraph {hV : V ⊨ zfcMinusTheory} {g : V} (hg : IsAPG hV g) :
    IsDirectedGraph hV g := hg.1

/-- The edge set of an APG `g` is a relation on `graphVert hV g`. -/
theorem IsAPG.edge_isRelOn {hV : V ⊨ zfcMinusTheory} {g : V} (hg : IsAPG hV g) :
    IsRelOn hV (graphEdge hV g) (graphVert hV g) := hg.1.edge_isRelOn

/-- The distinguished point of an APG `g` belongs to `graphVert hV g`. -/
theorem IsAPG.point_mem {hV : V ⊨ zfcMinusTheory} {g : V} (hg : IsAPG hV g) :
    graphPoint hV g ∈ₛ graphVert hV g := hg.1.point_mem

/-- Both endpoints of an edge in an APG `g` belong to `graphVert hV g`. -/
theorem IsAPG.edge_mem {hV : V ⊨ zfcMinusTheory} {g a b : V} (hg : IsAPG hV g)
    (hab : kuratowskiPair hV a b ∈ₛ graphEdge hV g) :
    a ∈ₛ graphVert hV g ∧ b ∈ₛ graphVert hV g := hg.1.edge_mem hab

/-- Every vertex of an APG `g` is reachable from `graphPoint hV g`. -/
theorem IsAPG.reachable {hV : V ⊨ zfcMinusTheory} {g a : V} (hg : IsAPG hV g)
    (ha : a ∈ₛ graphVert hV g) : ReachableInGraph hV g (graphPoint hV g) a := hg.2 a ha

end APGAndSubgraphs

namespace BoundedFormula

/-- Realization equivalence for `isAPGB1`. -/
@[simp]
theorem realize_isAPGB1 {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    (v : Empty → V) (xs : Fin 1 → V) :
    isAPGB1.Realize v xs ↔ IsAPG hV (xs 0) := by
  simp only [isAPGB1, realize_inf, realize_isDirectedGraphB hV, realize_letExistsB,
    realize_eqGraphVertB hV, realize_eqGraphPointB hV, realize_bdAllB,
    realize_reachableInGraphB hV, Fin.snoc_last, Fin.snoc_castSucc, isAPG_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨vg, hvg, pg, hpg, hall⟩ a ha ↦ ?_, fun hall ↦ ?_⟩
  · exact hpg ▸ hall a (hvg.symm ▸ ha)
  · exact ⟨graphVert hV (xs 0), rfl, graphPoint hV (xs 0), rfl, hall⟩

/-- Realization equivalence for `isAPGB`. -/
@[simp]
theorem realize_isAPGB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (g : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (isAPGB g).Realize v xs ↔ IsAPG hV (xs g) := by
  simp only [isAPGB, realize_plug1, realize_isAPGB1 hV, Matrix.cons_val_zero]

end BoundedFormula

/-- `IsAPG hV (xs g)` is `UniformFODef`. -/
theorem UniformFODef.isAPG {n : ℕ} (g : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsAPG hV (xs g)) :=
  (UniformFODef.of_formula (BoundedFormula.isAPGB g)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_isAPGB hV g _ _

section DescSubgraphs

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The descendant subgraph $G[a]$ of `g` below vertex `a`. -/
noncomputable def descSubgraph (g a : V) : V :=
  let vert := sepFormulaSet hV (BoundedFormula.reachableInGraphB 0 1 3) ![g, a] (graphVert hV g)
  let edge := interSet hV (graphEdge hV g) (cartProd hV vert vert)
  mkGraph hV vert edge a

/-- Definitional equation for `descSubgraph`. -/
theorem descSubgraph_def (g a : V) :
    descSubgraph hV g a =
      let vert := sepFormulaSet hV (BoundedFormula.reachableInGraphB 0 1 3) ![g, a]
        (graphVert hV g)
      let edge := interSet hV (graphEdge hV g) (cartProd hV vert vert)
      mkGraph hV vert edge a :=
  rfl

/-- The distinguished point of `descSubgraph hV g a` is `a`. -/
@[simp]
theorem graphPoint_descSubgraph (g a : V) : graphPoint hV (descSubgraph hV g a) = a := by
  dsimp only [descSubgraph]; exact graphPoint_mkGraph hV _ _ a

/-- Membership in `graphVert hV (descSubgraph hV g a)`. -/
@[simp]
theorem setMem_graphVert_descSubgraph_iff {g a b : V} :
    b ∈ₛ graphVert hV (descSubgraph hV g a) ↔
      b ∈ₛ graphVert hV g ∧ ReachableInGraph hV g a b := by
  dsimp only [descSubgraph]
  rw [graphVert_mkGraph, setMem_sepFormulaSet_iff]
  simp only [BoundedFormula.realize_reachableInGraphB hV]
  exact and_congr_right fun _ ↦ Iff.rfl

/-- Ordered-pair membership in `graphEdge hV (descSubgraph hV g a)`. -/
@[simp]
theorem kuratowskiPair_mem_graphEdge_descSubgraph_iff {g a u w : V} :
    kuratowskiPair hV u w ∈ₛ graphEdge hV (descSubgraph hV g a) ↔
      kuratowskiPair hV u w ∈ₛ graphEdge hV g ∧
        u ∈ₛ graphVert hV (descSubgraph hV g a) ∧
        w ∈ₛ graphVert hV (descSubgraph hV g a) := by
  conv_lhs => rw [descSubgraph_def, graphEdge_mkGraph, setMem_interSet_iff, setMem_cartProd_iff]
  constructor
  · rintro ⟨hed, u', w', hu', hw', heq⟩
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp heq
    rw [setMem_sepFormulaSet_iff] at hu' hw'
    simp only [BoundedFormula.realize_reachableInGraphB hV] at hu' hw'
    exact ⟨hed, (setMem_graphVert_descSubgraph_iff hV).mpr hu',
      (setMem_graphVert_descSubgraph_iff hV).mpr hw'⟩
  · rintro ⟨hed, hu, hw⟩
    rw [setMem_graphVert_descSubgraph_iff] at hu hw
    refine ⟨hed, u, w, ?_, ?_, rfl⟩
    · rw [setMem_sepFormulaSet_iff]
      simp only [BoundedFormula.realize_reachableInGraphB hV]
      exact hu
    · rw [setMem_sepFormulaSet_iff]
      simp only [BoundedFormula.realize_reachableInGraphB hV]
      exact hw

/-- Edges of `g` leaving `graphVert hV (descSubgraph hV g a)` belong to `descSubgraph hV g a`. -/
theorem descSubgraph_edge_mem_of_src {g a u w : V}
    (hg : IsDirectedGraph hV g) (hu : u ∈ₛ graphVert hV (descSubgraph hV g a))
    (huw : kuratowskiPair hV u w ∈ₛ graphEdge hV g) :
    kuratowskiPair hV u w ∈ₛ graphEdge hV (descSubgraph hV g a) := by
  rw [kuratowskiPair_mem_graphEdge_descSubgraph_iff]
  obtain ⟨_, hreach⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hu
  have hw := (hg.edge_mem huw).2
  exact ⟨huw, hu, (setMem_graphVert_descSubgraph_iff hV).mpr
    ⟨hw, reachableInGraph_step hV hreach hw huw⟩⟩

/-- `descSubgraph hV g a` is a directed graph whenever `a ∈ₛ graphVert hV g`. -/
theorem isDirectedGraph_descSubgraph {g a : V} (_hg : IsDirectedGraph hV g)
    (ha : a ∈ₛ graphVert hV g) : IsDirectedGraph hV (descSubgraph hV g a) := by
  dsimp only [descSubgraph]
  refine isDirectedGraph_mkGraph hV ((isRelOn_iff hV).mpr fun p hp ↦ ?_) ?_
  · rw [setMem_interSet_iff, setMem_cartProd_iff] at hp
    exact hp.2
  · rw [setMem_sepFormulaSet_iff]
    simp only [BoundedFormula.realize_reachableInGraphB hV]
    exact ⟨ha, reachableInGraph_self hV ha⟩

/-- Paths starting in `descSubgraph hV g a` coincide with paths in `g`. -/
theorem isGraphPath_descSubgraph_iff {g a n b c v : V} (hg : IsDirectedGraph hV g)
    (hb : b ∈ₛ graphVert hV (descSubgraph hV g a)) :
    IsGraphPath hV (descSubgraph hV g a) n b c v ↔ IsGraphPath hV g n b c v := by
  constructor
  · rintro ⟨hn, hvMap, hv0, hvn, hvEdge⟩
    refine ⟨hn, (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, ((isMapInto_iff hV).mp hvMap).2⟩,
        hv0, hvn, fun k hk ↦ ?_⟩
    · obtain ⟨x, y, hx, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hp
      exact ⟨x, y, hx, ((setMem_graphVert_descSubgraph_iff hV).mp hy).1, rfl⟩
    · exact ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp (hvEdge k hk)).1
  · intro hp
    have ⟨hn, hvMap, hv0, hvn, hvEdge⟩ := hp
    have hreach_v : ∀ k : V, k ∈ₛ succSet hV n →
        fnApp hV v k ∈ₛ graphVert hV (descSubgraph hV g a) := fun k hk ↦ by
      have hvk_v : fnApp hV v k ∈ₛ graphVert hV g := (fnApp_mem_of_isMapInto hV hvMap hk).2
      have hbc_reach : ReachableInGraph hV g b (fnApp hV v k) :=
        reachableInGraph_of_path_mem hV hp hk
      have hab_reach : ReachableInGraph hV g a b :=
        ((setMem_graphVert_descSubgraph_iff hV).mp hb).2
      exact (setMem_graphVert_descSubgraph_iff hV).mpr
        ⟨hvk_v, reachableInGraph_trans hV hab_reach hbc_reach⟩
    refine ⟨hn, (isMapInto_iff hV).mpr ⟨fun p hp' ↦ ?_, ((isMapInto_iff hV).mp hvMap).2⟩,
        hv0, hvn, fun k hk ↦ ?_⟩
    · obtain ⟨k, y, hk, hy, rfl⟩ := ((isMapInto_iff hV).mp hvMap).1 p hp'
      have hy_eq : y = fnApp hV v k :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hvMap) hp').symm
      exact ⟨k, y, hk, hy_eq ▸ hreach_v k hk, rfl⟩
    · have hk' : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hk)
      exact descSubgraph_edge_mem_of_src hV hg (hreach_v k hk') (hvEdge k hk)

/-- Reachability from a vertex of `descSubgraph hV g a` coincides with reachability in `g`. -/
theorem reachableInGraph_descSubgraph_iff {g a b c : V} (hg : IsDirectedGraph hV g)
    (hb : b ∈ₛ graphVert hV (descSubgraph hV g a)) :
    ReachableInGraph hV (descSubgraph hV g a) b c ↔ ReachableInGraph hV g b c := by
  simp only [reachableInGraph_iff, isGraphPath_descSubgraph_iff hV hg hb]

/-- For every `a ∈ V_g`, `descSubgraph hV g a` is an APG. -/
theorem isAPG_descSubgraph {g a : V} (hg : IsDirectedGraph hV g) (ha : a ∈ₛ graphVert hV g) :
    IsAPG hV (descSubgraph hV g a) := by
  refine ⟨isDirectedGraph_descSubgraph hV hg ha, fun b hb ↦ ?_⟩
  rw [graphPoint_descSubgraph]
  have ha_sub : a ∈ₛ graphVert hV (descSubgraph hV g a) :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  rw [reachableInGraph_descSubgraph_iff hV hg ha_sub]
  exact ((setMem_graphVert_descSubgraph_iff hV).mp hb).2

/-- If `g` is an APG, then `g[p_g] = g`. -/
theorem descSubgraph_point {g : V} (hg : IsAPG hV g) :
    descSubgraph hV g (graphPoint hV g) = g := by
  have hvert : graphVert hV (descSubgraph hV g (graphPoint hV g)) = graphVert hV g :=
    ext_of_model hV fun b ↦ by
      rw [setMem_graphVert_descSubgraph_iff]
      exact ⟨fun h ↦ h.1, fun hb ↦ ⟨hb, hg.reachable hb⟩⟩
  have hedge : graphEdge hV (descSubgraph hV g (graphPoint hV g)) = graphEdge hV g :=
    ext_of_model hV fun p ↦ by
      rw [descSubgraph_def, graphEdge_mkGraph, setMem_interSet_iff, setMem_cartProd_iff]
      refine ⟨fun h ↦ h.1, fun hp ↦ ⟨hp, ?_⟩⟩
      obtain ⟨x, y, hx, hy, rfl⟩ := ((isRelOn_iff hV).mp hg.edge_isRelOn) p hp
      have hx' : x ∈ₛ graphVert hV (descSubgraph hV g (graphPoint hV g)) := hvert ▸ hx
      have hy' : y ∈ₛ graphVert hV (descSubgraph hV g (graphPoint hV g)) := hvert ▸ hy
      rw [descSubgraph_def, graphVert_mkGraph] at hx' hy'
      exact ⟨x, y, hx', hy', rfl⟩
  have hsub := isDirectedGraph_descSubgraph hV hg.isDirectedGraph hg.point_mem
  calc descSubgraph hV g (graphPoint hV g)
      = mkGraph hV (graphVert hV (descSubgraph hV g (graphPoint hV g)))
          (graphEdge hV (descSubgraph hV g (graphPoint hV g)))
          (graphPoint hV (descSubgraph hV g (graphPoint hV g))) := hsub.mkGraph_eq.symm
    _ = mkGraph hV (graphVert hV g) (graphEdge hV g) (graphPoint hV g) := by
        rw [hvert, hedge, graphPoint_descSubgraph]
    _ = g := hg.isDirectedGraph.mkGraph_eq

/-- Transitivity of descendant subgraphs: `(g[a])[b] = g[b]` for `b ∈ V_{g[a]}`. -/
theorem descSubgraph_descSubgraph {g a b : V} (hg : IsDirectedGraph hV g)
    (ha : a ∈ₛ graphVert hV g) (hb : b ∈ₛ graphVert hV (descSubgraph hV g a)) :
    descSubgraph hV (descSubgraph hV g a) b = descSubgraph hV g b := by
  have hb_g : b ∈ₛ graphVert hV g := ((setMem_graphVert_descSubgraph_iff hV).mp hb).1
  have hab : ReachableInGraph hV g a b := ((setMem_graphVert_descSubgraph_iff hV).mp hb).2
  have hvert : graphVert hV (descSubgraph hV (descSubgraph hV g a) b) =
      graphVert hV (descSubgraph hV g b) := by
    refine ext_of_model hV fun c ↦ ?_
    simp only [setMem_graphVert_descSubgraph_iff, reachableInGraph_descSubgraph_iff hV hg hb]
    exact ⟨fun ⟨⟨hc, _⟩, hbc⟩ ↦ ⟨hc, hbc⟩,
      fun ⟨hc, hbc⟩ ↦ ⟨⟨hc, reachableInGraph_trans hV hab hbc⟩, hbc⟩⟩
  have hedge : graphEdge hV (descSubgraph hV (descSubgraph hV g a) b) =
      graphEdge hV (descSubgraph hV g b) := by
    refine ext_of_model hV fun p ↦ ?_
    constructor
    · intro hp
      have hp' := hp
      rw [descSubgraph_def, graphEdge_mkGraph, setMem_interSet_iff, setMem_cartProd_iff] at hp'
      obtain ⟨_, u, w, hu, hw, rfl⟩ := hp'
      have hu' : u ∈ₛ graphVert hV (descSubgraph hV (descSubgraph hV g a) b) := by
        rw [descSubgraph_def, graphVert_mkGraph]; exact hu
      have hw' : w ∈ₛ graphVert hV (descSubgraph hV (descSubgraph hV g a) b) := by
        rw [descSubgraph_def, graphVert_mkGraph]; exact hw
      rw [hvert] at hu' hw'
      have hed1 := ((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hp).1
      exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
        ⟨((kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mp hed1).1, hu', hw'⟩
    · intro hp
      have hp' := hp
      rw [descSubgraph_def, graphEdge_mkGraph, setMem_interSet_iff, setMem_cartProd_iff] at hp'
      obtain ⟨hped, u, w, hu, hw, rfl⟩ := hp'
      have hu' : u ∈ₛ graphVert hV (descSubgraph hV g b) := by
        rw [descSubgraph_def, graphVert_mkGraph]; exact hu
      have hw' : w ∈ₛ graphVert hV (descSubgraph hV g b) := by
        rw [descSubgraph_def, graphVert_mkGraph]; exact hw
      have hu'' : u ∈ₛ graphVert hV (descSubgraph hV (descSubgraph hV g a) b) := hvert.symm ▸ hu'
      have hw'' : w ∈ₛ graphVert hV (descSubgraph hV (descSubgraph hV g a) b) := hvert.symm ▸ hw'
      have hu_ga : u ∈ₛ graphVert hV (descSubgraph hV g a) :=
        (setMem_graphVert_descSubgraph_iff hV).mpr
          ⟨((setMem_graphVert_descSubgraph_iff hV).mp hu').1,
           reachableInGraph_trans hV hab ((setMem_graphVert_descSubgraph_iff hV).mp hu').2⟩
      exact (kuratowskiPair_mem_graphEdge_descSubgraph_iff hV).mpr
        ⟨descSubgraph_edge_mem_of_src hV hg hu_ga hped, hu'', hw''⟩
  have hg1 := isDirectedGraph_descSubgraph hV (isDirectedGraph_descSubgraph hV hg ha) hb
  have hg2 := isDirectedGraph_descSubgraph hV hg hb_g
  rw [← hg1.mkGraph_eq, ← hg2.mkGraph_eq, hvert, hedge,
    graphPoint_descSubgraph, graphPoint_descSubgraph]

/-- Injectivity of `a ↦ g[a]` via equality of distinguished points. -/
theorem descSubgraph_inj {g a₁ a₂ : V} (h : descSubgraph hV g a₁ = descSubgraph hV g a₂) :
    a₁ = a₂ := by
  have h1 := congrArg (graphPoint hV) h
  simpa using h1

/-- Children in `descSubgraph hV g a` coincide with children in `g` for every `b ∈ V_{g[a]}`. -/
theorem graphChildren_descSubgraph {g a b : V}
    (hb : b ∈ₛ graphVert hV (descSubgraph hV g a)) :
    graphChildren hV (descSubgraph hV g a) b = graphChildren hV g b := by
  refine ext_of_model hV fun c ↦ ?_
  rw [setMem_graphChildren_iff, setMem_graphChildren_iff,
    kuratowskiPair_mem_graphEdge_descSubgraph_iff]
  constructor
  · rintro ⟨hc, hed, -, -⟩
    exact ⟨((setMem_graphVert_descSubgraph_iff hV).mp hc).1, hed⟩
  · rintro ⟨hc, hed⟩
    obtain ⟨_, hab⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hb
    have hca : c ∈ₛ graphVert hV (descSubgraph hV g a) :=
      (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hc, reachableInGraph_step hV hab hc hed⟩
    exact ⟨hca, hed, hb, hca⟩

end DescSubgraphs

namespace BoundedFormula

/-- Universe-free formula asserting `d = descSubgraph hV g a`. -/
def eqDescSubgraphB {n : ℕ} (d g a : Fin n) : Language.set.BoundedFormula Empty n :=
  -- 0:d, 1:g, 2:a, 3:vg, 4:eg, 5:vert, 6:cp, 7:edge
  let edgeBody : Language.set.BoundedFormula Empty 8 :=
    isInterSetB (Fin.last 7) (Fin.last 4).castSucc.castSucc.castSucc (Fin.last 6).castSucc ⊓
    isTripleB (0 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc
      (Fin.last 5).castSucc.castSucc (Fin.last 7)
      (2 : Fin 3).castSucc.castSucc.castSucc.castSucc.castSucc
  let vertSpec : Language.set.BoundedFormula Empty 6 :=
    ((bmem (Fin.last 6) (Fin.last 5).castSucc).iff
      (bmem (Fin.last 6) (Fin.last 3).castSucc.castSucc.castSucc ⊓
       reachableInGraphB (1 : Fin 3).castSucc.castSucc.castSucc.castSucc
         (2 : Fin 3).castSucc.castSucc.castSucc.castSucc (Fin.last 6))).all
  plug3 (letExistsB (eqGraphVertB (Fin.last 3) (1 : Fin 3).castSucc)
    (letExistsB (eqGraphEdgeB (Fin.last 4) (1 : Fin 3).castSucc.castSucc)
      (letExistsB vertSpec
        (letExistsB (isCartProdB (Fin.last 6) (Fin.last 5).castSucc (Fin.last 5).castSucc)
          edgeBody.ex)))) d g a

/-- Realization equivalence for `eqDescSubgraphB`. -/
@[simp]
theorem realize_eqDescSubgraphB {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)
    {n : ℕ} (d g a : Fin n) (v : Empty → V) (xs : Fin n → V) :
    (eqDescSubgraphB d g a).Realize v xs ↔ xs d = descSubgraph hV (xs g) (xs a) := by
  simp only [eqDescSubgraphB, realize_plug3, realize_letExistsB, realize_eqGraphVertB hV,
    realize_eqGraphEdgeB hV, realize_all, realize_iff, realize_bmem, realize_inf,
    realize_reachableInGraphB hV, realize_isCartProdB hV, realize_ex,
    realize_isInterSetB hV, realize_isTripleB, isKuratowskiPair_iff_eq hV, Fin.snoc_last,
    Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  dsimp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  rw [show (![xs g, xs a] : Fin 2 → V) (Fin.succ 0) = xs a from rfl]
  constructor
  · rintro ⟨vg, rfl, eg, rfl, vert, hvert, cp, rfl, edge, hed, p, rfl, htr⟩
    have hvert_eq : vert = sepFormulaSet hV (BoundedFormula.reachableInGraphB 0 1 3)
        ![xs g, xs a] (graphVert hV (xs g)) :=
      ext_of_model hV fun z ↦ (hvert z).trans (by
        rw [setMem_sepFormulaSet_iff]
        simp only [BoundedFormula.realize_reachableInGraphB hV]
        exact Iff.rfl)
    rw [descSubgraph_def, ← hvert_eq, mkGraph_def, ← hed, htr]
  · intro hd
    let vert := sepFormulaSet hV (BoundedFormula.reachableInGraphB 0 1 3)
      ![xs g, xs a] (graphVert hV (xs g))
    let cp := cartProd hV vert vert
    let edge := interSet hV (graphEdge hV (xs g)) cp
    refine ⟨graphVert hV (xs g), rfl, graphEdge hV (xs g), rfl, vert, fun z ↦ ?_, cp, rfl,
      edge, rfl, kuratowskiPair hV vert edge, rfl, ?_⟩
    · rw [setMem_sepFormulaSet_iff]
      simp only [BoundedFormula.realize_reachableInGraphB hV]
      exact Iff.rfl
    · rw [hd, descSubgraph_def, mkGraph_def]

end BoundedFormula

/-- `xs d = descSubgraph hV (xs g) (xs a)` is `UniformFODef`. -/
theorem UniformFODef.eq_descSubgraph {n : ℕ} (d g a : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs d = descSubgraph hV (xs g) (xs a)) :=
  (UniformFODef.of_formula (BoundedFormula.eqDescSubgraphB d g a)).congr
    fun _ _ hV _ ↦ BoundedFormula.realize_eqDescSubgraphB hV d g a _ _

/-! ### 4. Descendant graph set and graph isomorphisms -/

section GraphIsoSection

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- The internal set $G[G] := \{G[a] \mid a \in V_G\}$ of descendant subgraphs of `g`. -/
noncomputable def descSubgraphSet (g : V) : V :=
  FODefOn.imageSet hV ((UniformFODef.eq_descSubgraph 2 0 1).foDefOn V hV) ![g] (graphVert hV g)
    (fun a _ d₁ d₂ h1 h2 ↦ by
      change d₁ = descSubgraph hV g a at h1; change d₂ = descSubgraph hV g a at h2
      exact h1.trans h2.symm)

/-- Membership in `descSubgraphSet hV g`. -/
@[simp]
theorem setMem_descSubgraphSet_iff {g h : V} :
    h ∈ₛ descSubgraphSet hV g ↔ ∃ a : V, a ∈ₛ graphVert hV g ∧ h = descSubgraph hV g a := by
  dsimp only [descSubgraphSet]; rw [FODefOn.setMem_imageSet_iff]
  exact exists_congr fun a ↦ and_congr_right fun _ ↦ Iff.rfl

/-- Predicate asserting `f` is an internal graph isomorphism from `g` to `g'`. -/
def IsGraphIsoFun (f g g' : V) : Prop :=
  IsBijInto hV f (graphVert hV g) (graphVert hV g') ∧
    fnApp hV f (graphPoint hV g) = graphPoint hV g' ∧
    ∀ a b : V, a ∈ₛ graphVert hV g → b ∈ₛ graphVert hV g →
      (kuratowskiPair hV a b ∈ₛ graphEdge hV g ↔
        kuratowskiPair hV (fnApp hV f a) (fnApp hV f b) ∈ₛ graphEdge hV g')

/-- Characterization of `IsGraphIsoFun`. -/
theorem isGraphIsoFun_iff {f g g' : V} :
    IsGraphIsoFun hV f g g' ↔
      IsBijInto hV f (graphVert hV g) (graphVert hV g') ∧
        fnApp hV f (graphPoint hV g) = graphPoint hV g' ∧
        ∀ a b : V, a ∈ₛ graphVert hV g → b ∈ₛ graphVert hV g →
          (kuratowskiPair hV a b ∈ₛ graphEdge hV g ↔
            kuratowskiPair hV (fnApp hV f a) (fnApp hV f b) ∈ₛ graphEdge hV g') :=
  Iff.rfl

/-- Graph isomorphism relation $G \cong G'$ between APGs. -/
def IsGraphIso (g g' : V) : Prop :=
  IsAPG hV g ∧ IsAPG hV g' ∧ ∃ f : V, IsGraphIsoFun hV f g g'

/-- Characterization of `IsGraphIso`. -/
theorem isGraphIso_iff {g g' : V} :
    IsGraphIso hV g g' ↔ IsAPG hV g ∧ IsAPG hV g' ∧ ∃ f : V, IsGraphIsoFun hV f g g' :=
  Iff.rfl

/-- The source of a graph isomorphism `IsGraphIso hV g g'` is an APG. -/
theorem IsGraphIso.isAPG_left {hV : V ⊨ zfcMinusTheory} {g g' : V} (h : IsGraphIso hV g g') :
    IsAPG hV g := h.1

/-- The target of a graph isomorphism `IsGraphIso hV g g'` is an APG. -/
theorem IsGraphIso.isAPG_right {hV : V ⊨ zfcMinusTheory} {g g' : V} (h : IsGraphIso hV g g') :
    IsAPG hV g' := h.2.1

/-- Internal identity function `{(x, x) | x ∈ a}` on set `a`. -/
noncomputable def idFn (a : V) : V :=
  FODefOn.imageSet hV (FODefOn.eq_kuratowskiPair hV 1 0 0) ![] a (fun x _ p₁ p₂ h1 h2 ↦ by
    change p₁ = kuratowskiPair hV x x at h1; change p₂ = kuratowskiPair hV x x at h2
    exact h1.trans h2.symm)

/-- Membership in `idFn hV a`. -/
@[simp]
theorem setMem_idFn_iff {a p : V} :
    p ∈ₛ idFn hV a ↔ ∃ x : V, x ∈ₛ a ∧ p = kuratowskiPair hV x x := by
  dsimp only [idFn]; rw [FODefOn.setMem_imageSet_iff]
  exact exists_congr fun x ↦ and_congr_right fun _ ↦ Iff.rfl

/-- `idFn hV a` is an internal bijection from `a` to `a`. -/
theorem idFn_isBijInto (a : V) : IsBijInto hV (idFn hV a) a a := by
  refine (isBijInto_iff hV).mpr ⟨(isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩,
      fun x₁ x₂ y _ _ h1 h2 ↦ ?_, fun y hy ↦ ⟨y, hy, (setMem_idFn_iff hV).mpr ⟨y, hy, rfl⟩⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (setMem_idFn_iff hV).mp hp; exact ⟨x, x, hx, hx, rfl⟩
  · refine ⟨x, (setMem_idFn_iff hV).mpr ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
    obtain ⟨z, _, heq⟩ := (setMem_idFn_iff hV).mp hy
    obtain ⟨hx_eq, hy_eq⟩ := (kuratowskiPair_inj hV).mp heq
    exact hy_eq.trans hx_eq.symm
  · obtain ⟨z₁, _, h1'⟩ := (setMem_idFn_iff hV).mp h1
    obtain ⟨z₂, _, h2'⟩ := (setMem_idFn_iff hV).mp h2
    obtain ⟨rfl, rfl⟩ := (kuratowskiPair_inj hV).mp h1'
    obtain ⟨hx2, hy2⟩ := (kuratowskiPair_inj hV).mp h2'
    exact hy2.trans hx2.symm

/-- Evaluating `idFn hV a` at `x ∈ₛ a` returns `x`. -/
@[simp]
theorem fnApp_idFn {a x : V} (hx : x ∈ₛ a) : fnApp hV (idFn hV a) x = x :=
  fnApp_eq_of_mem hV (isMapInto_isFn hV (idFn_isBijInto hV a).isMapInto)
    ((setMem_idFn_iff hV).mpr ⟨x, hx, rfl⟩)

/-- Composition `compFn hV g f a` maps `a` into `c` when `f : a → b` and `g : b → c`. -/
theorem compFn_isMapInto {f g a b c : V} (hf : IsMapInto hV f a b) (hg : IsMapInto hV g b c) :
    IsMapInto hV (compFn hV g f a) a c := by
  refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨x, z, hx, ⟨y, -, hyz⟩, rfl⟩ := (setMem_compFn_iff hV).mp hp
    obtain ⟨_, z', -, hz', heq⟩ := ((isMapInto_iff hV).mp hg).1 _ hyz
    exact ⟨x, z, hx, ((kuratowskiPair_inj hV).mp heq).2 ▸ hz', rfl⟩
  · have hfx := fnApp_mem_of_isMapInto hV hf hx
    have hgfx := fnApp_mem_of_isMapInto hV hg hfx.2
    refine ⟨fnApp hV g (fnApp hV f x),
      (setMem_compFn_iff hV).mpr ⟨x, _, hx, ⟨_, hfx.1, hgfx.1⟩, rfl⟩, fun z hz ↦ ?_⟩
    obtain ⟨x', _, -, ⟨y', hy', hz'⟩, heq⟩ := (setMem_compFn_iff hV).mp hz
    obtain ⟨hx_eq, hz_eq⟩ := (kuratowskiPair_inj hV).mp heq
    have hy_eq : y' = fnApp hV f x := (isMapInto_isFn hV hf).2 x y' _ (hx_eq ▸ hy') hfx.1
    exact (isMapInto_isFn hV hg).2 _ z _ (hy_eq ▸ hz_eq ▸ hz') hgfx.1

/-- Application formula `fnApp hV (compFn hV g f a) x = fnApp hV g (fnApp hV f x)`. -/
theorem fnApp_compFn {f g a b c x : V} (hf : IsMapInto hV f a b) (hg : IsMapInto hV g b c)
    (hx : x ∈ₛ a) : fnApp hV (compFn hV g f a) x = fnApp hV g (fnApp hV f x) :=
  fnApp_eq_of_mem hV (isMapInto_isFn hV (compFn_isMapInto hV hf hg))
    ((setMem_compFn_iff hV).mpr ⟨x, _, hx, ⟨_, (fnApp_mem_of_isMapInto hV hf hx).1,
      (fnApp_mem_of_isMapInto hV hg (fnApp_mem_of_isMapInto hV hf hx).2).1⟩, rfl⟩)

/-- Composition `compFn hV g f a` of internal bijections is an internal bijection. -/
theorem compFn_isBijInto {f g a b c : V} (hf : IsBijInto hV f a b) (hg : IsBijInto hV g b c) :
    IsBijInto hV (compFn hV g f a) a c := by
  have hmap := compFn_isMapInto hV hf.isMapInto hg.isMapInto
  refine (isBijInto_iff_fnApp hV).mpr ⟨hmap, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun z hz ↦ ?_⟩
  · rw [fnApp_compFn hV hf.isMapInto hg.isMapInto hx₁,
      fnApp_compFn hV hf.isMapInto hg.isMapInto hx₂] at heq
    have hgy := (isInjOn_iff_fnApp hV hg.isMapInto).mp hg.isInjOn _ _
      (fnApp_mem_of_isMapInto hV hf.isMapInto hx₁).2
      (fnApp_mem_of_isMapInto hV hf.isMapInto hx₂).2 heq
    exact (isInjOn_iff_fnApp hV hf.isMapInto).mp hf.isInjOn x₁ x₂ hx₁ hx₂ hgy
  · obtain ⟨y, hy, hgy⟩ := (isSurjOnto_iff_fnApp hV hg.isMapInto).mp hg.isSurjOnto z hz
    obtain ⟨x, hx, hfx⟩ := (isSurjOnto_iff_fnApp hV hf.isMapInto).mp hf.isSurjOnto y hy
    exact ⟨x, hx, by rw [fnApp_compFn hV hf.isMapInto hg.isMapInto hx, hfx, hgy]⟩

/-- `idFn hV (graphVert hV g)` is a graph isomorphism from `g` to `g`. -/
theorem isGraphIsoFun_id {g : V} (hg : IsDirectedGraph hV g) :
    IsGraphIsoFun hV (idFn hV (graphVert hV g)) g g := by
  refine ⟨idFn_isBijInto hV (graphVert hV g), fnApp_idFn hV hg.point_mem, fun a b ha hb ↦ ?_⟩
  rw [fnApp_idFn hV ha, fnApp_idFn hV hb]

/-- Reflexivity of `IsGraphIso` on APGs. -/
theorem isGraphIso_refl {g : V} (hg : IsAPG hV g) : IsGraphIso hV g g :=
  ⟨hg, hg, idFn hV (graphVert hV g), isGraphIsoFun_id hV hg.isDirectedGraph⟩

/-- The inverse `invFn` of a graph isomorphism `f : g → g'` is a graph isomorphism `g' → g`. -/
theorem isGraphIsoFun_inv {f g g' : V} (hp : graphPoint hV g ∈ₛ graphVert hV g)
    (hf : IsGraphIsoFun hV f g g') :
    IsGraphIsoFun hV (invFn hV f (graphVert hV g) (graphVert hV g')) g' g := by
  let inv := invFn hV f (graphVert hV g) (graphVert hV g')
  refine ⟨invFn_isBijInto hV hf.1, ?_, fun a' b' ha' hb' ↦ ?_⟩
  · rw [← hf.2.1]; exact fnApp_invFn_left hV hf.1 hp
  · have hinvMap := (invFn_isBijInto hV hf.1).isMapInto
    have ha : fnApp hV inv a' ∈ₛ graphVert hV g := (fnApp_mem_of_isMapInto hV hinvMap ha').2
    have hb : fnApp hV inv b' ∈ₛ graphVert hV g := (fnApp_mem_of_isMapInto hV hinvMap hb').2
    have hfa : fnApp hV f (fnApp hV inv a') = a' := fnApp_invFn_right hV hf.1 ha'
    have hfb : fnApp hV f (fnApp hV inv b') = b' := fnApp_invFn_right hV hf.1 hb'
    have hiff := hf.2.2 (fnApp hV inv a') (fnApp hV inv b') ha hb
    rw [hfa, hfb] at hiff
    exact hiff.symm

/-- Symmetry of `IsGraphIso`. -/
theorem isGraphIso_symm {g g' : V} (h : IsGraphIso hV g g') : IsGraphIso hV g' g := by
  obtain ⟨hg, hg', f, hf⟩ := h
  exact ⟨hg', hg, _, isGraphIsoFun_inv hV hg.point_mem hf⟩

/-- Composition `compFn` of graph isomorphisms is a graph isomorphism. -/
theorem isGraphIsoFun_comp {f₁ f₂ g₁ g₂ g₃ : V} (hp : graphPoint hV g₁ ∈ₛ graphVert hV g₁)
    (hf₁ : IsGraphIsoFun hV f₁ g₁ g₂) (hf₂ : IsGraphIsoFun hV f₂ g₂ g₃) :
    IsGraphIsoFun hV (compFn hV f₂ f₁ (graphVert hV g₁)) g₁ g₃ := by
  refine ⟨compFn_isBijInto hV hf₁.1 hf₂.1, ?_, fun a b ha hb ↦ ?_⟩
  · rw [fnApp_compFn hV hf₁.1.isMapInto hf₂.1.isMapInto hp, hf₁.2.1, hf₂.2.1]
  · rw [fnApp_compFn hV hf₁.1.isMapInto hf₂.1.isMapInto ha,
      fnApp_compFn hV hf₁.1.isMapInto hf₂.1.isMapInto hb]
    have ha₂ := (fnApp_mem_of_isMapInto hV hf₁.1.isMapInto ha).2
    have hb₂ := (fnApp_mem_of_isMapInto hV hf₁.1.isMapInto hb).2
    exact (hf₁.2.2 a b ha hb).trans (hf₂.2.2 _ _ ha₂ hb₂)

/-- Transitivity of `IsGraphIso`. -/
theorem isGraphIso_trans {g₁ g₂ g₃ : V} (h₁ : IsGraphIso hV g₁ g₂) (h₂ : IsGraphIso hV g₂ g₃) :
    IsGraphIso hV g₁ g₃ := by
  obtain ⟨hg₁, _, f₁, hf₁⟩ := h₁
  obtain ⟨_, hg₃, f₂, hf₂⟩ := h₂
  exact ⟨hg₁, hg₃, _, isGraphIsoFun_comp hV hg₁.point_mem hf₁ hf₂⟩

/-- A graph isomorphism pushes finite paths in `g` forward to finite paths in `g'`. -/
theorem isGraphIsoFun_isGraphPath {f g g' n a b v : V} (hf : IsGraphIsoFun hV f g g')
    (hp : IsGraphPath hV g n a b v) :
    IsGraphPath hV g' n (fnApp hV f a) (fnApp hV f b) (compFn hV f v (succSet hV n)) := by
  obtain ⟨hn, hvMap, hv0, hvn, hvEdge⟩ := hp
  refine ⟨hn, compFn_isMapInto hV hvMap hf.1.isMapInto, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [fnApp_compFn hV hvMap hf.1.isMapInto (omegaSet_zero_mem_succ hV hn), hv0]
  · rw [fnApp_compFn hV hvMap hf.1.isMapInto ((setMem_succSet_iff hV).mpr (Or.inr rfl)), hvn]
  · have hk' : k ∈ₛ succSet hV n := (setMem_succSet_iff hV).mpr (Or.inl hk)
    have hsk' : succSet hV k ∈ₛ succSet hV n := by
      rcases omegaSet_succ_mem_or_eq hV hn hk with h | h
      · exact (setMem_succSet_iff hV).mpr (Or.inl h)
      · exact (setMem_succSet_iff hV).mpr (Or.inr h)
    rw [fnApp_compFn hV hvMap hf.1.isMapInto hk', fnApp_compFn hV hvMap hf.1.isMapInto hsk']
    exact (hf.2.2 _ _ (fnApp_mem_of_isMapInto hV hvMap hk').2
      (fnApp_mem_of_isMapInto hV hvMap hsk').2).mp (hvEdge k hk)

/-- A graph isomorphism preserves and reflects reachability between vertices of `g`. -/
theorem isGraphIsoFun_reachable_iff {f g g' a b : V} (hpt : graphPoint hV g ∈ₛ graphVert hV g)
    (hf : IsGraphIsoFun hV f g g') (ha : a ∈ₛ graphVert hV g) (hb : b ∈ₛ graphVert hV g) :
    ReachableInGraph hV g a b ↔ ReachableInGraph hV g' (fnApp hV f a) (fnApp hV f b) := by
  constructor
  · rintro ⟨n, v, hp⟩; exact ⟨n, _, isGraphIsoFun_isGraphPath hV hf hp⟩
  · rintro ⟨n, v', hp'⟩
    have ha' := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2
    have hb' := (fnApp_mem_of_isMapInto hV hf.1.isMapInto hb).2
    have hinv := isGraphIsoFun_inv hV hpt hf
    have h := isGraphIsoFun_isGraphPath hV hinv hp'
    rw [fnApp_invFn_left hV hf.1 ha, fnApp_invFn_left hV hf.1 hb] at h
    exact ⟨n, _, h⟩

/-- Restricting a graph isomorphism `f : g → g'` to `V_{g[a]}` yields `g[a] ≃ g'[f(a)]`. -/
theorem isGraphIsoFun_descSubgraph {f g g' a : V} (hpt : graphPoint hV g ∈ₛ graphVert hV g)
    (hf : IsGraphIsoFun hV f g g') (ha : a ∈ₛ graphVert hV g) :
    IsGraphIsoFun hV (restrictFn hV f (graphVert hV (descSubgraph hV g a)))
      (descSubgraph hV g a) (descSubgraph hV g' (fnApp hV f a)) := by
  let va := graphVert hV (descSubgraph hV g a)
  let va' := graphVert hV (descSubgraph hV g' (fnApp hV f a))
  let rf := restrictFn hV f va
  have ha' : fnApp hV f a ∈ₛ graphVert hV g' := (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2
  have hrf_map : IsMapInto hV rf va va' := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨hpf, x, y, hx, rfl⟩ := (setMem_restrictFn_iff hV).mp hp
      have hy_eq : y = fnApp hV f x :=
        (fnApp_eq_of_mem hV (isMapInto_isFn hV hf.1.isMapInto) hpf).symm
      obtain ⟨hx_g, hax⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hx
      have hy_g' : fnApp hV f x ∈ₛ graphVert hV g' :=
        (fnApp_mem_of_isMapInto hV hf.1.isMapInto hx_g).2
      have hreach' := (isGraphIsoFun_reachable_iff hV hpt hf ha hx_g).mp hax
      exact ⟨x, y, hx, hy_eq ▸ (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hy_g', hreach'⟩, rfl⟩
    · have hx_g : x ∈ₛ graphVert hV g := ((setMem_graphVert_descSubgraph_iff hV).mp hx).1
      obtain ⟨hmem, -⟩ := fnApp_mem_of_isMapInto hV hf.1.isMapInto hx_g
      refine ⟨fnApp hV f x, (setMem_restrictFn_iff hV).mpr ⟨hmem, x, _, hx, rfl⟩, fun y hy ↦ ?_⟩
      exact (isMapInto_isFn hV hf.1.isMapInto).2 x y _ ((setMem_restrictFn_iff hV).mp hy).1 hmem
  have hrf_app : ∀ x : V, x ∈ₛ va → fnApp hV rf x = fnApp hV f x := fun x hx ↦
    fnApp_eq_of_mem hV (isMapInto_isFn hV hrf_map)
      ((setMem_restrictFn_iff hV).mpr
        ⟨(fnApp_mem_of_isMapInto hV hf.1.isMapInto
          ((setMem_graphVert_descSubgraph_iff hV).mp hx).1).1, x, _, hx, rfl⟩)
  have hrf_bij : IsBijInto hV rf va va' := by
    refine (isBijInto_iff_fnApp hV).mpr ⟨hrf_map, fun x₁ x₂ hx₁ hx₂ heq ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hrf_app x₁ hx₁, hrf_app x₂ hx₂] at heq
      exact (isInjOn_iff_fnApp hV hf.1.isMapInto).mp hf.1.isInjOn x₁ x₂
        ((setMem_graphVert_descSubgraph_iff hV).mp hx₁).1
        ((setMem_graphVert_descSubgraph_iff hV).mp hx₂).1 heq
    · obtain ⟨hy_g', hreach'⟩ := (setMem_graphVert_descSubgraph_iff hV).mp hy
      obtain ⟨x, hx_g, hfx⟩ := (isSurjOnto_iff_fnApp hV hf.1.isMapInto).mp hf.1.isSurjOnto y hy_g'
      have hax : ReachableInGraph hV g a x :=
        (isGraphIsoFun_reachable_iff hV hpt hf ha hx_g).mpr (hfx ▸ hreach')
      have hx_va : x ∈ₛ va := (setMem_graphVert_descSubgraph_iff hV).mpr ⟨hx_g, hax⟩
      exact ⟨x, hx_va, by rw [hrf_app x hx_va, hfx]⟩
  have ha_va : a ∈ₛ va :=
    (setMem_graphVert_descSubgraph_iff hV).mpr ⟨ha, reachableInGraph_self hV ha⟩
  refine ⟨hrf_bij, ?_, fun u w hu hw ↦ ?_⟩
  · rw [graphPoint_descSubgraph, graphPoint_descSubgraph, hrf_app a ha_va]
  · rw [hrf_app u hu, hrf_app w hw, kuratowskiPair_mem_graphEdge_descSubgraph_iff,
      kuratowskiPair_mem_graphEdge_descSubgraph_iff]
    have hu_g := ((setMem_graphVert_descSubgraph_iff hV).mp hu).1
    have hw_g := ((setMem_graphVert_descSubgraph_iff hV).mp hw).1
    have hfu_va' := (fnApp_mem_of_isMapInto hV hrf_bij.isMapInto hu).2
    have hfw_va' := (fnApp_mem_of_isMapInto hV hrf_bij.isMapInto hw).2
    rw [hrf_app u hu] at hfu_va'; rw [hrf_app w hw] at hfw_va'
    constructor
    · rintro ⟨hed, -, -⟩; exact ⟨(hf.2.2 u w hu_g hw_g).mp hed, hfu_va', hfw_va'⟩
    · rintro ⟨hed, -, -⟩; exact ⟨(hf.2.2 u w hu_g hw_g).mpr hed, hu, hw⟩

/-- If `f` is a graph isomorphism `g → g'` and `a ∈ₛ V_g`, then `g[a] ≅ g'[f(a)]`. -/
theorem isGraphIso_descSubgraph {g g' f a : V} (hg : IsAPG hV g) (hg' : IsAPG hV g')
    (hf : IsGraphIsoFun hV f g g') (ha : a ∈ₛ graphVert hV g) :
    IsGraphIso hV (descSubgraph hV g a) (descSubgraph hV g' (fnApp hV f a)) :=
  ⟨isAPG_descSubgraph hV hg.isDirectedGraph ha,
   isAPG_descSubgraph hV hg'.isDirectedGraph (fnApp_mem_of_isMapInto hV hf.1.isMapInto ha).2,
   _, isGraphIsoFun_descSubgraph hV hg.point_mem hf ha⟩

end GraphIsoSection

/-! ### 5. Concrete `ZFSet` witnesses -/

/-- Concrete positive and negative `ZFSet` witnesses for APGs, descendant subgraphs, and
isomorphisms. -/
theorem zfset_graphs_witnesses :
    let hZF : ZFSet.{u} ⊨ zfcMinusTheory := ZFSet.model_zfcMinusTheory
    let v0 := singletonSet hZF (emptySet hZF)
    let q1 := mkGraph hZF v0 (singletonSet hZF (kuratowskiPair hZF (emptySet hZF) (emptySet hZF)))
      (emptySet hZF)
    let g0 := mkGraph hZF v0 (emptySet hZF) (emptySet hZF)
    IsAPG hZF g0 ∧ IsAPG hZF q1 ∧ ¬ HasParent hZF g0 (emptySet hZF) ∧
      HasParent hZF q1 (emptySet hZF) ∧ descSubgraph hZF q1 (emptySet hZF) = q1 ∧
      IsGraphIso hZF q1 q1 ∧ ¬ IsGraphIso hZF g0 q1 := by
  intro hZF v0 q1 g0
  have he0 : emptySet hZF ∈ₛ v0 := (setMem_singletonSet_iff hZF).mpr rfl
  have hg0_apg : IsAPG hZF g0 := isAPG_mkGraph hZF
    ((isRelOn_iff hZF).mpr fun p hp ↦ (not_setMem_emptySet hZF p hp).elim) he0 fun a ha ↦ by
      rw [setMem_singletonSet_iff] at ha; subst ha
      exact reachableInGraph_self hZF (by rw [graphVert_mkGraph]; exact he0)
  have hq1_apg : IsAPG hZF q1 := isAPG_mkGraph hZF
    ((isRelOn_iff hZF).mpr fun p hp ↦ by
      rw [setMem_singletonSet_iff] at hp; rw [hp]; exact ⟨_, _, he0, he0, rfl⟩)
    he0 fun a ha ↦ by
      rw [setMem_singletonSet_iff] at ha; subst ha
      exact reachableInGraph_self hZF (by rw [graphVert_mkGraph]; exact he0)
  refine ⟨hg0_apg, hq1_apg, ?_, ?_, ?_, isGraphIso_refl hZF hq1_apg, ?_⟩
  · rintro ⟨u, -, hed⟩
    rw [graphEdge_mkGraph] at hed
    exact not_setMem_emptySet hZF _ hed
  · exact ⟨emptySet hZF, by rw [graphVert_mkGraph]; exact he0,
      by rw [graphEdge_mkGraph, setMem_singletonSet_iff]⟩
  · have hpt : graphPoint hZF q1 = emptySet hZF := graphPoint_mkGraph hZF _ _ _
    simpa [← hpt] using descSubgraph_point hZF hq1_apg
  · rintro ⟨-, -, f, hf⟩
    have hev : emptySet hZF ∈ₛ graphVert hZF g0 := by rw [graphVert_mkGraph]; exact he0
    have hfpt : fnApp hZF f (emptySet hZF) = emptySet hZF := by
      have h := hf.2.1; dsimp only [g0, q1] at h; simpa [graphPoint_mkGraph] using h
    have hiff := hf.2.2 (emptySet hZF) (emptySet hZF) hev hev
    rw [hfpt, graphEdge_mkGraph, graphEdge_mkGraph] at hiff
    have hed : kuratowskiPair hZF (emptySet hZF) (emptySet hZF) ∈ₛ
        singletonSet hZF (kuratowskiPair hZF (emptySet hZF) (emptySet hZF)) :=
      (setMem_singletonSet_iff hZF).mpr rfl
    exact not_setMem_emptySet hZF _ (hiff.mpr hed)

end FirstOrder.Language
