module

public import PaperLib.ModelTheory.Encoding.BorelCompleteness.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.ModelTheory.Graph
import Mathlib.Tactic.FinCases

/-!
# Borel Completeness of Countable Simple Graphs (Friedman–Stanley)

This module formalizes the Polish coding spaces of countable simple graphs on carrier `ℕ` and
Friedman and Stanley's theorem that countable simple graph isomorphism is Borel complete.

We develop both canonical Polish models of countable simple graphs on `ℕ`:
- `PaperLib.FirstOrder.Language.countableGraphSet` inside
  `PaperLib.FirstOrder.Language.StructureCode FirstOrder.Language.graph ℕ`, proved closed,
  $G_\delta$, Borel-measurable, and isomorphism-invariant; and
- `PaperLib.SimpleGraph.CountableGraphSpace` inside `ℕ × ℕ → Bool`, equipped with
  `PaperLib.SimpleGraph.CountableGraphSpace.toSimpleGraph`,
  `PaperLib.SimpleGraph.CountableGraphSpace.ofSimpleGraph`,
  `PaperLib.SimpleGraph.CountableGraphSpace.equivSimpleGraph`, and the explicit homeomorphism
  `PaperLib.SimpleGraph.CountableGraphSpace.homeomorphCountableGraphSet` intertwining
  `PaperLib.SimpleGraph.countableGraphIsoSetoid` with
  `PaperLib.FirstOrder.Language.classIsoSetoid PaperLib.FirstOrder.Language.countableGraphSet`.

For every countable relational signature `L : FirstOrder.Language.{0, 0}`, we construct a
continuous fixed-vertex gadget
`PaperLib.FirstOrder.Language.StructureCode L ℕ → PaperLib.SimpleGraph.CountableGraphSpace`
encoding domain elements by degree-$\ge 3$ triangle hubs, tuple coordinates by degree-tagged
connectors, and atomic relation truth values by parity-shifting toggle leaves, establishing
`PaperLib.FirstOrder.Language.borelReducible_countableGraphIsoSetoid`,
`PaperLib.FirstOrder.Language.isBorelCompleteClass_countableGraphSet`, and
`PaperLib.SimpleGraph.isBorelComplete_countableGraphIsoSetoid`.

## Main definitions

- `PaperLib.FirstOrder.Language.countableGraphSet`,
  `PaperLib.SimpleGraph.countableGraphMatrixSet`,
  `PaperLib.SimpleGraph.CountableGraphSpace`,
  `PaperLib.SimpleGraph.CountableGraphSpace.toSimpleGraph`,
  `PaperLib.SimpleGraph.CountableGraphSpace.ofSimpleGraph`,
  `PaperLib.SimpleGraph.CountableGraphSpace.equivSimpleGraph`,
  `PaperLib.SimpleGraph.CountableGraphSpace.homeomorphCountableGraphSet`,
  `PaperLib.SimpleGraph.countableGraphIsoSetoid`.

## Main results

- `PaperLib.FirstOrder.Language.isClosed_countableGraphSet`,
  `PaperLib.FirstOrder.Language.isGδ_countableGraphSet`,
  `PaperLib.FirstOrder.Language.isIsoInvariantSet_countableGraphSet`.
- `PaperLib.SimpleGraph.classIsoSetoid_homeomorphCountableGraphSet_iff`,
  `PaperLib.SimpleGraph.borelBireducible_countableGraphIsoSetoid_countableGraphSet`.
- `PaperLib.FirstOrder.Language.borelReducible_countableGraphIsoSetoid`,
  `PaperLib.FirstOrder.Language.isBorelCompleteClass_countableGraphSet`,
  `PaperLib.SimpleGraph.isBorelComplete_countableGraphIsoSetoid`,
  `PaperLib.SimpleGraph.isBorelCompleteForStructures_countableGraphIsoSetoid`.

## References

- Harvey Friedman and Lee Stanley, *A Borel reductibility theory for classes of countable
  structures*, Journal of Symbolic Logic 54 (1989), no. 3, 894–914 (DOI: `10.2307/2274750`).
- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics,
  vol. 156, Springer-Verlag, New York, 1995 (DOI: `10.1007/978-1-4612-4190-4`,
  ISBN `0-387-94374-9`).
- Howard Becker and Alexander S. Kechris, *The Descriptive Set Theory of Polish Group Actions*,
  Cambridge University Press, 1996 (DOI: `10.1017/cbo9780511735264`).
- Su Gao, *Invariant Descriptive Set Theory*, Chapman & Hall/CRC, 2008
  (DOI: `10.1201/9781584887942`).
* Su Gao, Feng Li, *On the Isomorphism Relation for Omnigenous Locally Finite Groups*,
  arXiv:2507.03907 (2025) (source licensed under CC BY 4.0).
-/

public section

open Function MeasureTheory Set TopologicalSpace

/-! ### The Polish space of countable simple graphs -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

/-- Every arity of `Language.graph.Functions` is empty and hence countable. -/
scoped instance instCountableFunctionsGraph (n : ℕ) : Countable (Language.graph.Functions n) :=
  inferInstanceAs (Countable Empty)

/-- Every arity of `Language.graph.Relations` is subsingleton and hence countable. -/
scoped instance instCountableRelationsGraph (n : ℕ) : Countable (Language.graph.Relations n) :=
  inferInstance

/-- Closed locus in `StructureCode Language.graph ℕ` coding countable simple graphs on `ℕ`. -/
def countableGraphSet : Set (StructureCode Language.graph ℕ) :=
  {x | ∀ n m : ℕ, x.relCode 2 Language.adj ![n, n] = false ∧
    (x.relCode 2 Language.adj ![n, m] = true → x.relCode 2 Language.adj ![m, n] = true)}

@[grind =] theorem mem_countableGraphSet_iff {x : StructureCode Language.graph ℕ} :
    x ∈ countableGraphSet ↔
      ∀ n m : ℕ, x.relCode 2 Language.adj ![n, n] = false ∧
        (x.relCode 2 Language.adj ![n, m] = true → x.relCode 2 Language.adj ![m, n] = true) :=
  Iff.rfl

/-- `countableGraphSet` is closed in `StructureCode Language.graph ℕ`. -/
theorem isClosed_countableGraphSet : IsClosed countableGraphSet := by
  have heq : countableGraphSet =
      (⋂ n : ℕ, {x : StructureCode Language.graph ℕ |
        x.relCode 2 Language.adj ![n, n] = false}) ∩
      (⋂ (n : ℕ) (m : ℕ), {x : StructureCode Language.graph ℕ |
        x.relCode 2 Language.adj ![n, m] = x.relCode 2 Language.adj ![m, n]}) := by
    ext x; simp only [mem_countableGraphSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun n ↦ (h n n).1, fun n m ↦ Bool.eq_iff_iff.2 ⟨(h n m).2, (h m n).2⟩⟩,
      fun ⟨h1, h2⟩ n m ↦ ⟨h1 n, fun hnm ↦ (h2 n m).symm.trans hnm⟩⟩
  rw [heq]
  exact (isClosed_iInter fun n ↦
      (StructureCode.isClopen_setOf_relCode_eq 2 Language.adj ![n, n] false).isClosed).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦ isClosed_eq
      (StructureCode.continuous_relCode_apply 2 Language.adj ![n, m])
      (StructureCode.continuous_relCode_apply 2 Language.adj ![m, n]))

/-- `countableGraphSet` is a $G_\delta$ subset of `StructureCode Language.graph ℕ`. -/
theorem isGδ_countableGraphSet : IsGδ countableGraphSet := isClosed_countableGraphSet.isGδ

/-- `countableGraphSet` is Borel-measurable in `StructureCode Language.graph ℕ`. -/
theorem measurableSet_countableGraphSet : MeasurableSet countableGraphSet :=
  isClosed_countableGraphSet.measurableSet

/-- `countableGraphSet` is closed under `Language.graph`-isomorphism on carrier `ℕ`. -/
theorem isIsoInvariantSet_countableGraphSet : IsIsoInvariantSet countableGraphSet := by
  rw [isIsoInvariantSet_iff_forall_perm_smul]; intro σ x hx n m
  have hpair (a b : ℕ) : (σ.symm ∘ ![a, b] : Fin 2 → ℕ) = ![σ.symm a, σ.symm b] := by
    ext i; fin_cases i <;> rfl
  simp only [StructureCode.relCode_perm_smul, hpair]
  exact ⟨(hx (σ.symm n) (σ.symm n)).1, (hx (σ.symm n) (σ.symm m)).2⟩

/-- `countableGraphSet` is a Polish space in the subspace topology. -/
instance instPolishSpaceCountableGraphSet : PolishSpace countableGraphSet :=
  isClosed_countableGraphSet.polishSpace

end PaperLib.FirstOrder.Language

namespace PaperLib.SimpleGraph

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language _root_.SimpleGraph

private theorem continuous_bool_or {X : Type*} [TopologicalSpace X] {f g : X → Bool}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x ↦ f x || g x :=
  (continuous_of_discreteTopology (f := fun q : Bool × Bool ↦ q.1 || q.2)).comp (hf.prodMk hg)

/-- Closed locus $\mathcal{P} \subseteq \{0, 1\}^{\mathbb{N} \times \mathbb{N}}$ of irreflexive
symmetric Boolean adjacency matrices on `ℕ`. -/
def countableGraphMatrixSet : Set (ℕ × ℕ → Bool) :=
  {f | ∀ n m : ℕ, f (n, n) = false ∧ (f (n, m) = true → f (m, n) = true)}

@[grind =] theorem mem_countableGraphMatrixSet_iff {f : ℕ × ℕ → Bool} :
    f ∈ countableGraphMatrixSet ↔
      ∀ n m : ℕ, f (n, n) = false ∧ (f (n, m) = true → f (m, n) = true) := Iff.rfl

/-- `countableGraphMatrixSet` is closed in `ℕ × ℕ → Bool`. -/
theorem isClosed_countableGraphMatrixSet : IsClosed countableGraphMatrixSet := by
  have heq : countableGraphMatrixSet =
      (⋂ n : ℕ, {f : ℕ × ℕ → Bool | f (n, n) = false}) ∩
      (⋂ (n : ℕ) (m : ℕ), {f : ℕ × ℕ → Bool | f (n, m) = f (m, n)}) := by
    ext f; simp only [mem_countableGraphMatrixSet_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨fun n ↦ (h n n).1, fun n m ↦ Bool.eq_iff_iff.2 ⟨(h n m).2, (h m n).2⟩⟩,
      fun ⟨h1, h2⟩ n m ↦ ⟨h1 n, fun hnm ↦ (h2 n m).symm.trans hnm⟩⟩
  rw [heq]
  exact (isClosed_iInter fun n ↦ isClosed_eq (continuous_apply (n, n)) continuous_const).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun m ↦
      isClosed_eq (continuous_apply (n, m)) (continuous_apply (m, n)))

/-- `countableGraphMatrixSet` is a $G_\delta$ subset of `ℕ × ℕ → Bool`. -/
theorem isGδ_countableGraphMatrixSet : IsGδ countableGraphMatrixSet :=
  isClosed_countableGraphMatrixSet.isGδ

/-- The Polish coding space $\mathcal{P}$ of countable simple graphs on vertex set `ℕ`. -/
abbrev CountableGraphSpace : Type := ↥countableGraphMatrixSet

/-- `CountableGraphSpace` is a Polish space in the subspace topology. -/
instance instPolishSpaceCountableGraphSpace : PolishSpace CountableGraphSpace :=
  isClosed_countableGraphMatrixSet.polishSpace

namespace CountableGraphSpace

/-- Symmetry `x.1 (n, m) = x.1 (m, n)` for `x : CountableGraphSpace`. -/
theorem val_symm (x : CountableGraphSpace) (n m : ℕ) : x.val (n, m) = x.val (m, n) :=
  Bool.eq_iff_iff.2 ⟨(x.property n m).2, (x.property m n).2⟩

/-- Irreflexivity `x.1 (n, n) = false` for `x : CountableGraphSpace`. -/
@[simp] theorem val_diag (x : CountableGraphSpace) (n : ℕ) : x.val (n, n) = false :=
    (x.property n n).1

/-- Decode `x : CountableGraphSpace` to a `SimpleGraph ℕ`. -/
def toSimpleGraph (x : CountableGraphSpace) : _root_.SimpleGraph ℕ where
  Adj u v := x.val (u, v) = true
  symm := ⟨fun u v h ↦ (x.property u v).2 h⟩
  loopless := ⟨fun u h ↦ by rw [x.val_diag] at h; cases h⟩

@[simp, grind =] theorem toSimpleGraph_adj {x : CountableGraphSpace} {u v : ℕ} :
    x.toSimpleGraph.Adj u v ↔ x.val (u, v) = true := Iff.rfl

/-- Encode a `SimpleGraph ℕ` as a point of `CountableGraphSpace`. -/
noncomputable def ofSimpleGraph (G : _root_.SimpleGraph ℕ) : CountableGraphSpace :=
  ⟨fun p ↦ @decide (G.Adj p.1 p.2) (Classical.propDecidable _), fun n m ↦ by
    classical
    exact ⟨decide_eq_false (G.loopless.irrefl n), fun h ↦
      decide_eq_true_iff.2 (decide_eq_true_iff.1 h).symm⟩⟩

@[simp, grind =] theorem ofSimpleGraph_val_eq_true (G : _root_.SimpleGraph ℕ) (u v : ℕ) :
    (ofSimpleGraph G).val (u, v) = true ↔ G.Adj u v := by
  dsimp [ofSimpleGraph]; exact @decide_eq_true_iff _ (Classical.propDecidable _)

@[simp] theorem ofSimpleGraph_toSimpleGraph (x : CountableGraphSpace) :
    ofSimpleGraph x.toSimpleGraph = x := by
  ext ⟨u, v⟩; rw [Bool.eq_iff_iff, ofSimpleGraph_val_eq_true, toSimpleGraph_adj]

@[simp] theorem toSimpleGraph_ofSimpleGraph (G : _root_.SimpleGraph ℕ) :
    (ofSimpleGraph G).toSimpleGraph = G := by ext u v; simp

/-- Canonical bijection between `CountableGraphSpace` and `SimpleGraph ℕ`. -/
noncomputable def equivSimpleGraph : CountableGraphSpace ≃ _root_.SimpleGraph ℕ :=
  ⟨toSimpleGraph, ofSimpleGraph, ofSimpleGraph_toSimpleGraph, toSimpleGraph_ofSimpleGraph⟩

@[simp, grind =] theorem equivSimpleGraph_apply (x : CountableGraphSpace) :
    equivSimpleGraph x = x.toSimpleGraph := (rfl)

@[simp, grind =] theorem equivSimpleGraph_symm_apply (G : _root_.SimpleGraph ℕ) :
    equivSimpleGraph.symm G = ofSimpleGraph G := (rfl)

/-- Explicit homeomorphism identifying `CountableGraphSpace` with `countableGraphSet`. -/
def homeomorphCountableGraphSet : CountableGraphSpace ≃ₜ countableGraphSet where
  toFun x := ⟨{ funCode := fun _ f ↦ Empty.elim f
                relCode := fun | 2, .adj, a => x.val (a 0, a 1) },
    fun n m ↦ ⟨x.val_diag n, (x.property n m).2⟩⟩
  invFun y := ⟨fun p ↦ y.val.relCode 2 Language.adj ![p.1, p.2],
    fun n m ↦ ⟨(y.property n m).1, (y.property n m).2⟩⟩
  left_inv x := by ext ⟨u, v⟩; rfl
  right_inv y := by
    ext n s a; · exact Empty.elim s
    · match n, s with
      | 2, .adj =>
        have ha : (![a 0, a 1] : Fin 2 → ℕ) = a := by ext i; fin_cases i <;> rfl
        change y.val.relCode 2 Language.adj ![a 0, a 1] = y.val.relCode 2 Language.adj a; rw [ha]
  continuous_toFun := by
    refine Continuous.subtype_mk (StructureCode.continuous_iff.2 ⟨fun _ f ↦ Empty.elim f, ?_⟩) _
    intro n R a; match n, R with
    | 2, .adj => exact (continuous_apply (a 0, a 1)).comp continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun p : ℕ × ℕ ↦
    (StructureCode.continuous_relCode_apply 2 Language.adj ![p.1, p.2]).comp
      continuous_subtypeVal) _

@[simp, grind =] theorem homeomorphCountableGraphSet_relCode (x : CountableGraphSpace)
    (a : Fin 2 → ℕ) :
    (homeomorphCountableGraphSet x).val.relCode 2 Language.adj a = x.val (a 0, a 1) := by
  simp [homeomorphCountableGraphSet]

@[simp, grind =] theorem homeomorphCountableGraphSet_symm_val (y : countableGraphSet) (u v : ℕ) :
    (homeomorphCountableGraphSet.symm y).val (u, v) = y.val.relCode 2 Language.adj ![u, v] := by
  simp [homeomorphCountableGraphSet]

end CountableGraphSpace

/-- Graph isomorphism setoid on `CountableGraphSpace`. -/
def countableGraphIsoSetoid : _root_.Setoid CountableGraphSpace where
  r x y := Nonempty (x.toSimpleGraph ≃g y.toSimpleGraph)
  iseqv := { refl _ := ⟨_root_.SimpleGraph.Iso.refl⟩, symm := fun ⟨e⟩ ↦ ⟨e.symm⟩,
             trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

@[simp, grind =] theorem countableGraphIsoSetoid_rel_iff {x y : CountableGraphSpace} :
    countableGraphIsoSetoid x y ↔ Nonempty (x.toSimpleGraph ≃g y.toSimpleGraph) := Iff.rfl

/-- `homeomorphCountableGraphSet` intertwines `countableGraphIsoSetoid` with `classIsoSetoid`. -/
theorem classIsoSetoid_homeomorphCountableGraphSet_iff {x y : CountableGraphSpace} :
    classIsoSetoid countableGraphSet (CountableGraphSpace.homeomorphCountableGraphSet x)
      (CountableGraphSpace.homeomorphCountableGraphSet y) ↔
      countableGraphIsoSetoid x y := by
  rw [classIsoSetoid_rel_iff, structureCodeIsoSetoid_rel_iff, countableGraphIsoSetoid_rel_iff]
  let Sx := (CountableGraphSpace.homeomorphCountableGraphSet x).val.toStructure
  let Sy := (CountableGraphSpace.homeomorphCountableGraphSet y).val.toStructure
  constructor
  · rintro ⟨φ⟩
    refine ⟨{ toEquiv := @Language.Equiv.toEquiv _ ℕ ℕ Sx Sy φ, map_rel_iff' := ?_ }⟩
    intro u v
    have h := @Language.Equiv.map_rel _ ℕ ℕ Sx Sy φ 2 Language.adj ![u, v]
    have hpair : ((@DFunLike.coe _ _ _ _ φ) ∘ ![u, v] : Fin 2 → ℕ) = ![φ u, φ v] := by
      ext i; fin_cases i <;> rfl
    rw [hpair, StructureCode.toStructure_relMap, StructureCode.toStructure_relMap,
      CountableGraphSpace.homeomorphCountableGraphSet_relCode,
      CountableGraphSpace.homeomorphCountableGraphSet_relCode] at h; exact h
  · rintro ⟨e⟩
    refine ⟨@Language.Equiv.mk Language.graph ℕ ℕ Sx Sy e.toEquiv (fun f ↦ Empty.elim f) ?_⟩
    intro n r a; cases r with
    | adj =>
      change @Language.Structure.RelMap Language.graph ℕ Sy 2 Language.adj (e.toFun ∘ a) ↔
        @Language.Structure.RelMap Language.graph ℕ Sx 2 Language.adj a
      rw [StructureCode.toStructure_relMap, StructureCode.toStructure_relMap,
        CountableGraphSpace.homeomorphCountableGraphSet_relCode,
        CountableGraphSpace.homeomorphCountableGraphSet_relCode]; exact e.map_adj_iff

/-- `countableGraphIsoSetoid` is Borel bireducible with `classIsoSetoid countableGraphSet`. -/
theorem borelBireducible_countableGraphIsoSetoid_countableGraphSet :
    countableGraphIsoSetoid.BorelBireducible (classIsoSetoid countableGraphSet) :=
  _root_.Setoid.borelBireducible_iff.2
    ⟨_root_.Setoid.borelReducible_iff.2 ⟨CountableGraphSpace.homeomorphCountableGraphSet,
        CountableGraphSpace.homeomorphCountableGraphSet.continuous.measurable,
        fun _ _ ↦ classIsoSetoid_homeomorphCountableGraphSet_iff.symm⟩,
      _root_.Setoid.borelReducible_iff.2 ⟨CountableGraphSpace.homeomorphCountableGraphSet.symm,
        CountableGraphSpace.homeomorphCountableGraphSet.symm.continuous.measurable, fun x y ↦ by
          simpa using @classIsoSetoid_homeomorphCountableGraphSet_iff
            (CountableGraphSpace.homeomorphCountableGraphSet.symm x)
            (CountableGraphSpace.homeomorphCountableGraphSet.symm y)⟩⟩

private def HasAtLeastNeighbors {V : Type*} (k : ℕ) (G : _root_.SimpleGraph V) (w : V) : Prop :=
  ∃ f : Fin k → V, Injective f ∧ ∀ i, G.Adj w (f i)

private theorem hasAtLeastNeighbors_iff_of_iso {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (π : G ≃g H) {k : ℕ} {w : V} :
    HasAtLeastNeighbors k G w ↔ HasAtLeastNeighbors k H (π w) :=
  ⟨fun ⟨f, hf, hadj⟩ ↦ ⟨π ∘ f, π.injective.comp hf, fun i ↦ π.map_adj_iff.2 (hadj i)⟩,
    fun ⟨f, hf, hadj⟩ ↦ ⟨π.symm ∘ f, π.symm.injective.comp hf,
      fun i ↦ by simpa using π.symm.map_adj_iff.2 (hadj i)⟩⟩

private theorem not_hasAtLeastNeighbors_of_cover {V : Type*} {G : _root_.SimpleGraph V} {w : V}
    {m k : ℕ} (hmk : m < k) (g : Fin m → V) (hcov : ∀ z, G.Adj w z → ∃ j : Fin m, g j = z) :
    ¬ HasAtLeastNeighbors k G w := by
  rintro ⟨f, hf, hadj⟩
  choose idx hidx using fun i ↦ hcov (f i) (hadj i)
  have hle := Fintype.card_le_of_injective idx fun i j h ↦ hf (by rw [← hidx i, ← hidx j, h])
  simp only [Fintype.card_fin] at hle; omega

end PaperLib.SimpleGraph

/-! ### Friedman–Stanley Borel completeness of countable simple graphs -/

namespace PaperLib.FirstOrder.Language

open _root_.FirstOrder _root_.FirstOrder.Language

section FriedmanStanleyGadget

open _root_.SimpleGraph PaperLib.SimpleGraph

private abbrev FSAtom (L : Language.{0, 0}) : Type := Σ n : ℕ, L.Relations n × (Fin n → ℕ)

private inductive FSVertex (L : Language.{0, 0}) (ρ : (Σ n : ℕ, L.Relations n) → ℕ) : Type
  | hub (v : ℕ) | tri (v : ℕ) (i : Fin 2) | anchor (v : ℕ)
  | conn (α : FSAtom L) (i : Fin α.1) | connLeaf (α : FSAtom L) (i : Fin α.1) (j : Fin (i.val + 1))
  | symTag (α : FSAtom L) | symLeaf (α : FSAtom L) (j : Fin (2 * ρ ⟨α.1, α.2.1⟩ + 4))
  | toggle (α : FSAtom L)

private instance instCountableFSVertex (L : Language.{0, 0}) [∀ n, Countable (L.Relations n)]
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) : Countable (FSVertex L ρ) := by
  refine Function.Injective.countable
    (f := fun (w : FSVertex L ρ) ↦ (match w with
      | .hub v => (0, Sum.inl v, 0, 0) | .tri v i => (1, Sum.inl v, i.val, 0)
      | .anchor v => (2, Sum.inl v, 0, 0) | .conn α i => (3, Sum.inr α, i.val, 0)
      | .connLeaf α i j => (4, Sum.inr α, i.val, j.val) | .symTag α => (5, Sum.inr α, 0, 0)
      | .symLeaf α j => (6, Sum.inr α, j.val, 0) | .toggle α => (7, Sum.inr α, 0, 0)
        : ℕ × (ℕ ⊕ FSAtom L) × ℕ × ℕ)) fun w₁ w₂ h ↦ ?_
  cases w₁ <;> cases w₂ <;>
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Nat.reduceEqDiff,
      false_and] at h
  · exact congrArg FSVertex.hub h.2.1
  · exact h.2.1 ▸ congrArg _ (Fin.ext h.2.2.1)
  · exact congrArg FSVertex.anchor h.2.1
  · obtain ⟨_, rfl, hi, _⟩ := h; exact congrArg _ (Fin.ext hi)
  · obtain ⟨_, rfl, hi, hj⟩ := h; cases Fin.ext hi; exact congrArg _ (Fin.ext hj)
  · exact congrArg FSVertex.symTag h.2.1
  · obtain ⟨_, rfl, hj, _⟩ := h; exact congrArg _ (Fin.ext hj)
  · exact congrArg FSVertex.toggle h.2.1

private instance instInfiniteFSVertex (L : Language.{0, 0}) (ρ : (Σ n : ℕ, L.Relations n) → ℕ) :
    Infinite (FSVertex L ρ) := Infinite.of_injective FSVertex.hub fun _ _ h ↦ by cases h; rfl

private noncomputable def fsPreAdj {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) : FSVertex L ρ → FSVertex L ρ → Bool
  | .hub v, .tri v' _ => decide (v = v')
  | .tri v i, .tri v' j => decide (v = v' ∧ i.val = 0 ∧ j.val = 1)
  | .hub v, .anchor v' => decide (v = v')
  | .hub v, .conn α i => decide (v = α.2.2 i)
  | .conn α _, .symTag β => @decide (α = β) (Classical.propDecidable _)
  | .conn α i, .connLeaf β i' _ => @decide (α = β ∧ i.val = i'.val) (Classical.propDecidable _)
  | .symTag α, .symLeaf β _ => @decide (α = β) (Classical.propDecidable _)
  | .symTag α, .toggle β =>
      if @decide (α = β) (Classical.propDecidable _) then x.relCode α.1 α.2.1 α.2.2 else false
  | _, _ => false

private noncomputable def fsAdjBool {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (w₁ w₂ : FSVertex L ρ) : Bool :=
  fsPreAdj ρ x w₁ w₂ || fsPreAdj ρ x w₂ w₁

private theorem fsAdjBool_diag {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (w : FSVertex L ρ) : fsAdjBool ρ x w w = false := by
  cases w with
  | tri v i => fin_cases i <;> simp [fsAdjBool, fsPreAdj]
  | _ => simp [fsAdjBool, fsPreAdj]

private theorem fsAdjBool_symm {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (w₁ w₂ : FSVertex L ρ) :
    fsAdjBool ρ x w₁ w₂ = fsAdjBool ρ x w₂ w₁ := Bool.or_comm _ _

private theorem continuous_fsPreAdj {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (w₁ w₂ : FSVertex L ρ) : Continuous fun x : StructureCode L ℕ ↦ fsPreAdj ρ x w₁ w₂ := by
  cases w₁ <;> cases w₂ <;> try exact continuous_const
  case symTag.toggle α β =>
    by_cases h : α = β
    · have heq : (fun x : StructureCode L ℕ ↦ fsPreAdj ρ x (.symTag α) (.toggle β)) =
          fun x ↦ x.relCode α.1 α.2.1 α.2.2 := by
        ext x; dsimp [fsPreAdj]; rw [@decide_eq_true (α = β) (Classical.propDecidable _) h]; rfl
      rw [heq]; exact StructureCode.continuous_relCode_apply α.1 α.2.1 α.2.2
    · have heq : (fun x : StructureCode L ℕ ↦ fsPreAdj ρ x (.symTag α) (.toggle β)) =
          fun _ ↦ false := by
        ext x; dsimp [fsPreAdj]; rw [@decide_eq_false (α = β) (Classical.propDecidable _) h]; rfl
      rw [heq]; exact continuous_const

private noncomputable def fsSimpleGraph {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) : _root_.SimpleGraph (FSVertex L ρ) where
  Adj w₁ w₂ := fsAdjBool ρ x w₁ w₂ = true
  symm := ⟨fun w₁ w₂ h ↦ by rw [fsAdjBool_symm] at h; exact h⟩
  loopless := ⟨fun w h ↦ by rw [fsAdjBool_diag] at h; cases h⟩

private theorem fsAdj_conn_iff {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) (i : Fin α.1) (u : FSVertex L ρ) :
    (fsSimpleGraph ρ x).Adj (.conn α i) u ↔
      u = .hub (α.2.2 i) ∨ u = .symTag α ∨ ∃ j, u = .connLeaf α i j := by
  cases u with
  | hub v =>
    simp only [fsSimpleGraph, fsAdjBool, fsPreAdj, Bool.false_or, decide_eq_true_eq,
      FSVertex.hub.injEq, reduceCtorEq, exists_false, or_false]
  | symTag β =>
    change (@decide (α = β) (Classical.propDecidable _) || false) = true ↔ _
    simp only [Bool.or_false, @decide_eq_true_iff _ (Classical.propDecidable _), reduceCtorEq,
      FSVertex.symTag.injEq, false_or, exists_false, or_false]; exact eq_comm
  | connLeaf β i' j =>
    change (@decide (α = β ∧ i.val = i'.val) (Classical.propDecidable _) || false) = true ↔ _
    simp only [Bool.or_false, @decide_eq_true_iff _ (Classical.propDecidable _), reduceCtorEq,
      false_or]
    exact ⟨fun ⟨h1, h2⟩ ↦ by subst h1; cases Fin.ext h2; exact ⟨j, rfl⟩,
      fun ⟨j', hj'⟩ ↦ by cases hj'; exact ⟨rfl, rfl⟩⟩
  | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj]

private theorem fsAdj_symTag_iff {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) (u : FSVertex L ρ) :
    (fsSimpleGraph ρ x).Adj (.symTag α) u ↔
      (∃ i, u = .conn α i) ∨ (∃ j, u = .symLeaf α j) ∨
        (u = .toggle α ∧ x.relCode α.1 α.2.1 α.2.2 = true) := by
  cases u with
  | conn β i =>
    change (false || @decide (β = α) (Classical.propDecidable _)) = true ↔ _
    simp only [Bool.false_or, @decide_eq_true_iff _ (Classical.propDecidable _), reduceCtorEq,
      false_and, or_false, exists_false]
    exact ⟨fun h ↦ by subst h; exact ⟨i, rfl⟩, fun ⟨i', hi'⟩ ↦ by cases hi'; rfl⟩
  | symLeaf β j =>
    change (@decide (α = β) (Classical.propDecidable _) || false) = true ↔ _
    simp only [Bool.or_false, @decide_eq_true_iff _ (Classical.propDecidable _), reduceCtorEq,
      false_and, or_false, exists_false, false_or]
    exact ⟨fun h ↦ by subst h; exact ⟨j, rfl⟩, fun ⟨j', hj'⟩ ↦ (FSVertex.symLeaf.inj hj').1.symm⟩
  | toggle β =>
    change ((if @decide (α = β) (Classical.propDecidable _) then x.relCode α.1 α.2.1 α.2.2
      else false) || false) = true ↔ _
    simp only [Bool.or_false, reduceCtorEq, exists_false, false_or, FSVertex.toggle.injEq]
    by_cases h : α = β
    · subst h; rw [@decide_eq_true _ (Classical.propDecidable _) rfl]; simp
    · rw [@decide_eq_false _ (Classical.propDecidable _) h]; simp [Ne.symm h]
  | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj]

private theorem toggle_adj_eq {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) {u : FSVertex L ρ}
    (hu : (fsSimpleGraph ρ x).Adj (.toggle α) u) :
    u = .symTag α ∧ x.relCode α.1 α.2.1 α.2.2 = true := by
  cases u with
  | symTag β =>
    rcases (fsAdj_symTag_iff ρ x β (.toggle α)).1 hu.symm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h1, h2⟩
    · cases h
    · cases h
    · cases h1; exact ⟨rfl, h2⟩
  | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hu

private def InTriangle {V : Type*} (G : _root_.SimpleGraph V) (w : V) : Prop :=
  ∃ u₁ u₂ : V, G.Adj w u₁ ∧ G.Adj w u₂ ∧ G.Adj u₁ u₂

private theorem inTriangle_iff_of_iso {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (π : G ≃g H) {w : V} : InTriangle G w ↔ InTriangle H (π w) :=
  ⟨fun ⟨u₁, u₂, h₁, h₂, h₁₂⟩ ↦ ⟨π u₁, π u₂, π.map_adj_iff.2 h₁, π.map_adj_iff.2 h₂,
      π.map_adj_iff.2 h₁₂⟩,
    fun ⟨u₁, u₂, h₁, h₂, h₁₂⟩ ↦ ⟨π.symm u₁, π.symm u₂,
      by simpa using π.symm.map_adj_iff.2 h₁, by simpa using π.symm.map_adj_iff.2 h₂,
      π.symm.map_adj_iff.2 h₁₂⟩⟩

private def IsFSHub {V : Type*} (G : _root_.SimpleGraph V) (w : V) : Prop :=
  InTriangle G w ∧ HasAtLeastNeighbors 3 G w

private def IsFSSymTag {V : Type*} (G : _root_.SimpleGraph V) (w : V) : Prop :=
  ¬ InTriangle G w ∧ (∀ u, G.Adj w u → ¬ IsFSHub G u) ∧ HasAtLeastNeighbors 2 G w

private theorem isFSHub_iff_of_iso {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (π : G ≃g H) {w : V} : IsFSHub G w ↔ IsFSHub H (π w) :=
  and_congr (inTriangle_iff_of_iso π) (hasAtLeastNeighbors_iff_of_iso π)

private theorem isFSSymTag_iff_of_iso {V W : Type*} {G : _root_.SimpleGraph V}
    {H : _root_.SimpleGraph W} (π : G ≃g H) {w : V} : IsFSSymTag G w ↔ IsFSSymTag H (π w) :=
  and_congr (not_congr (inTriangle_iff_of_iso π))
    (and_congr ⟨fun h u hu hh ↦ h (π.symm u) (by simpa using π.symm.map_adj_iff.2 hu)
        ((isFSHub_iff_of_iso π).2 (by simpa using hh)),
      fun h u hu hh ↦ h (π u) (π.map_adj_iff.2 hu) ((isFSHub_iff_of_iso π).1 hh)⟩
      (hasAtLeastNeighbors_iff_of_iso π))

private theorem not_inTriangle_of_subsingleton {V : Type*} {G : _root_.SimpleGraph V} {w c : V}
    (hcov : ∀ u, G.Adj w u → u = c) : ¬ InTriangle G w := by
  rintro ⟨u₁, u₂, h₁, h₂, h₁₂⟩; rw [hcov u₁ h₁, hcov u₂ h₂] at h₁₂; exact G.loopless.irrefl c h₁₂

private theorem not_inTriangle_conn {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) (i : Fin α.1) :
    ¬ InTriangle (fsSimpleGraph ρ x) (.conn α i) := by
  rintro ⟨u₁, u₂, h₁, h₂, h₁₂⟩
  rcases (fsAdj_conn_iff ρ x α i u₁).1 h₁ with rfl | rfl | ⟨j₁, rfl⟩ <;>
    rcases (fsAdj_conn_iff ρ x α i u₂).1 h₂ with rfl | rfl | ⟨j₂, rfl⟩ <;>
    simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at h₁₂

private theorem not_inTriangle_symTag {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) :
    ¬ InTriangle (fsSimpleGraph ρ x) (.symTag α) := by
  rintro ⟨u₁, u₂, h₁, h₂, h₁₂⟩
  rcases (fsAdj_symTag_iff ρ x α u₁).1 h₁ with ⟨i₁, rfl⟩ | ⟨j₁, rfl⟩ | ⟨rfl, _⟩ <;>
    rcases (fsAdj_symTag_iff ρ x α u₂).1 h₂ with ⟨i₂, rfl⟩ | ⟨j₂, rfl⟩ | ⟨rfl, _⟩ <;>
    simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at h₁₂

private theorem isFSHub_iff_eq_hub {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (w : FSVertex L ρ) :
    IsFSHub (fsSimpleGraph ρ x) w ↔ ∃ v : ℕ, w = .hub v := by
  constructor
  · rintro ⟨htri, h3⟩; cases w with
    | hub v => exact ⟨v, rfl⟩
    | tri v i =>
      refine False.elim (not_hasAtLeastNeighbors_of_cover (by omega) ![.hub v, .tri v (1 - i)]
        (fun z hz ↦ ?_) h3)
      cases z with
      | hub v' =>
        simp only [fsSimpleGraph, fsAdjBool, fsPreAdj, Bool.false_or, decide_eq_true_eq] at hz
        exact ⟨0, by simp [hz]⟩
      | tri v' j =>
        fin_cases i <;> fin_cases j
        · simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hz
        · simp only [fsSimpleGraph, fsAdjBool, fsPreAdj, Bool.or_eq_true, decide_eq_true_eq,
            Nat.reduceEqDiff, and_false, or_false, and_true] at hz; exact ⟨1, by simp [hz]⟩
        · simp only [fsSimpleGraph, fsAdjBool, fsPreAdj, Bool.or_eq_true, decide_eq_true_eq,
            Nat.reduceEqDiff, and_false, false_or, and_true] at hz; exact ⟨1, by simp [hz]⟩
        · simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hz
      | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hz
    | anchor v =>
      refine False.elim (not_inTriangle_of_subsingleton (c := .hub v) (fun u hu ↦ ?_) htri)
      cases u with
      | hub v' =>
        simp only [fsSimpleGraph, fsAdjBool, fsPreAdj, Bool.false_or, decide_eq_true_eq] at hu
        exact congrArg FSVertex.hub hu
      | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hu
    | connLeaf α i j =>
      refine False.elim (not_inTriangle_of_subsingleton (c := .conn α i) (fun u hu ↦ ?_) htri)
      cases u with
      | conn β i' =>
        rcases (fsAdj_conn_iff ρ x β i' (.connLeaf α i j)).1 hu.symm with h | h | ⟨_, h⟩
        · cases h
        · cases h
        · obtain ⟨rfl, rfl, _⟩ := FSVertex.connLeaf.inj h; rfl
      | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hu
    | symLeaf α j =>
      refine False.elim (not_inTriangle_of_subsingleton (c := .symTag α) (fun u hu ↦ ?_) htri)
      cases u with
      | symTag β =>
        rcases (fsAdj_symTag_iff ρ x β (.symLeaf α j)).1 hu.symm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · cases h
        · obtain ⟨rfl, _⟩ := FSVertex.symLeaf.inj h; rfl
        · cases h
      | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hu
    | toggle α =>
      exact False.elim (not_inTriangle_of_subsingleton (c := .symTag α)
        (fun u hu ↦ (toggle_adj_eq ρ x α hu).1) htri)
    | conn α i => exact False.elim (not_inTriangle_conn ρ x α i htri)
    | symTag α => exact False.elim (not_inTriangle_symTag ρ x α htri)
  · rintro ⟨v, rfl⟩
    refine ⟨⟨.tri v 0, .tri v 1, by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
        by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
        by simp [fsSimpleGraph, fsAdjBool, fsPreAdj]⟩, ⟨![.tri v 0, .tri v 1, .anchor v], ?_, ?_⟩⟩
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a; fin_cases a <;> simp [fsSimpleGraph, fsAdjBool, fsPreAdj]

private theorem hasAtLeastNeighbors_two_conn {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (α : FSAtom L) (i : Fin α.1) :
    HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) (.conn α i) := by
  refine ⟨![.hub (α.2.2 i), .symTag α], ?_, ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · intro a; fin_cases a <;> rw [fsAdj_conn_iff]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem not_hasAtLeastNeighbors_two_leaf {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (α : FSAtom L)
    (j : Fin (2 * ρ ⟨α.1, α.2.1⟩ + 4)) :
    ¬ HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) (.symLeaf α j) := by
  refine not_hasAtLeastNeighbors_of_cover (by omega) ![.symTag α] fun z hz ↦ ⟨0, ?_⟩
  cases z with
  | symTag β =>
    rcases (fsAdj_symTag_iff ρ x β (.symLeaf α j)).1 hz.symm with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
    · cases h
    · obtain ⟨rfl, _⟩ := FSVertex.symLeaf.inj h; rfl
    · cases h
  | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hz

private theorem not_hasAtLeastNeighbors_two_toggle {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (α : FSAtom L) :
    ¬ HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) (.toggle α) :=
  not_hasAtLeastNeighbors_of_cover (by omega) ![.symTag α] fun _ hz ↦
    ⟨0, (toggle_adj_eq ρ x α hz).1.symm⟩

private theorem isFSSymTag_iff_eq_symTag {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (w : FSVertex L ρ) :
    IsFSSymTag (fsSimpleGraph ρ x) w ↔ ∃ α : FSAtom L, w = .symTag α := by
  constructor
  · rintro ⟨hntri, hnhub, h2⟩; cases w with
    | symTag α => exact ⟨α, rfl⟩
    | hub v => exact False.elim (hntri ((isFSHub_iff_eq_hub ρ x (.hub v)).2 ⟨v, rfl⟩).1)
    | tri v i =>
      fin_cases i
      · exact False.elim (hntri ⟨.hub v, .tri v 1, by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
          by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
          by simp [fsSimpleGraph, fsAdjBool, fsPreAdj]⟩)
      · exact False.elim (hntri ⟨.hub v, .tri v 0, by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
          by simp [fsSimpleGraph, fsAdjBool, fsPreAdj],
          by simp [fsSimpleGraph, fsAdjBool, fsPreAdj]⟩)
    | anchor v =>
      exact False.elim (hnhub (.hub v) (by simp [fsSimpleGraph, fsAdjBool, fsPreAdj])
        ((isFSHub_iff_eq_hub ρ x (.hub v)).2 ⟨v, rfl⟩))
    | conn α i =>
      exact False.elim (hnhub (.hub (α.2.2 i)) ((fsAdj_conn_iff ρ x α i _).2 (Or.inl rfl))
        ((isFSHub_iff_eq_hub ρ x (.hub (α.2.2 i))).2 ⟨α.2.2 i, rfl⟩))
    | connLeaf α i j =>
      refine False.elim (not_hasAtLeastNeighbors_of_cover (by omega) ![.conn α i]
        (fun z hz ↦ ⟨0, ?_⟩) h2)
      cases z with
      | conn β i' =>
        rcases (fsAdj_conn_iff ρ x β i' (.connLeaf α i j)).1 hz.symm with h | h | ⟨_, h⟩
        · cases h
        · cases h
        · obtain ⟨rfl, rfl, _⟩ := FSVertex.connLeaf.inj h; rfl
      | _ => simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hz
    | symLeaf α j => exact False.elim (not_hasAtLeastNeighbors_two_leaf ρ x α j h2)
    | toggle α => exact False.elim (not_hasAtLeastNeighbors_two_toggle ρ x α h2)
  · rintro ⟨α, rfl⟩
    refine ⟨not_inTriangle_symTag ρ x α, fun u hu hh ↦ ?_,
      ⟨![.symLeaf α ⟨0, by omega⟩, .symLeaf α ⟨1, by omega⟩], ?_, ?_⟩⟩
    · obtain ⟨v, rfl⟩ := (isFSHub_iff_eq_hub ρ x u).1 hh
      simp [fsSimpleGraph, fsAdjBool, fsPreAdj] at hu
    · intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢
    · intro a; fin_cases a <;> exact (fsAdj_symTag_iff ρ x α _).2 (Or.inr (Or.inl ⟨_, rfl⟩))

private theorem exists_conn_of_symTag_adj_two {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (α : FSAtom L)
    {u : FSVertex L ρ} (hu : (fsSimpleGraph ρ x).Adj (.symTag α) u)
    (h2 : HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) u) : ∃ i : Fin α.1, u = .conn α i := by
  rcases (fsAdj_symTag_iff ρ x α u).1 hu with h | ⟨j, rfl⟩ | ⟨rfl, _⟩
  · exact h
  · exact False.elim (not_hasAtLeastNeighbors_two_leaf ρ x α j h2)
  · exact False.elim (not_hasAtLeastNeighbors_two_toggle ρ x α h2)

private noncomputable def connNeighborsEquiv {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (α : FSAtom L) (i : Fin α.1) :
    {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.conn α i) u} ≃ Fin (i.val + 3) := by
  let g : Fin (i.val + 3) → {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.conn α i) u} := fun m ↦
    if hm0 : m.val = 0 then ⟨.hub (α.2.2 i), (fsAdj_conn_iff ρ x α i _).2 (Or.inl rfl)⟩
    else if _hm1 : m.val = 1 then ⟨.symTag α, (fsAdj_conn_iff ρ x α i _).2 (Or.inr (Or.inl rfl))⟩
    else ⟨.connLeaf α i ⟨m.val - 2, by omega⟩,
      (fsAdj_conn_iff ρ x α i _).2 (Or.inr (Or.inr ⟨_, rfl⟩))⟩
  refine (_root_.Equiv.ofBijective g ⟨fun m₁ m₂ h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩).symm
  · have hval := congrArg Subtype.val h
    by_cases h0₁ : m₁.val = 0 <;> by_cases h1₁ : m₁.val = 1 <;>
      by_cases h0₂ : m₂.val = 0 <;> by_cases h1₂ : m₂.val = 1
    all_goals dsimp only [g] at hval; simp only [h0₁, h1₁, h0₂, h1₂, ↓reduceDIte] at hval
    all_goals try exact Fin.ext (by omega)
    all_goals try cases hval
    have hj : m₁.val - 2 = m₂.val - 2 :=
      congrArg (fun w : FSVertex L ρ ↦ match w with | .connLeaf _ _ j => j.val | _ => 0) hval
    exact Fin.ext (by omega)
  · rcases (fsAdj_conn_iff ρ x α i u).1 hu with rfl | rfl | ⟨j, rfl⟩
    · exact ⟨⟨0, by omega⟩, rfl⟩
    · exact ⟨⟨1, by omega⟩, rfl⟩
    · refine ⟨⟨j.val + 2, by omega⟩, Subtype.ext ?_⟩
      have h1 : ¬ j.val + 2 = 1 := by omega
      dsimp only [g]; simp [h1]

private noncomputable def symTagConnEquiv {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) :
    {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.symTag α) u ∧
      HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) u} ≃ Fin α.1 :=
  (_root_.Equiv.ofBijective
    (fun i : Fin α.1 ↦ (⟨.conn α i, (fsAdj_symTag_iff ρ x α _).2 (Or.inl ⟨i, rfl⟩),
      hasAtLeastNeighbors_two_conn ρ x α i⟩ :
        {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.symTag α) u ∧
          HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) u}))
    ⟨fun _ _ h ↦ by cases Subtype.ext_iff.1 h; rfl,
      fun ⟨_, hu, h2⟩ ↦ by
        obtain ⟨i, rfl⟩ := exists_conn_of_symTag_adj_two ρ x α hu h2; exact ⟨i, rfl⟩⟩).symm

private noncomputable def symTagLeafEquiv {L : Language.{0, 0}} (ρ : (Σ n : ℕ, L.Relations n) → ℕ)
    (x : StructureCode L ℕ) (α : FSAtom L) :
    {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.symTag α) u ∧
      ¬ HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) u} ≃
      Fin (2 * ρ ⟨α.1, α.2.1⟩ + 4 + (x.relCode α.1 α.2.1 α.2.2).toNat) := by
  let K := 2 * ρ ⟨α.1, α.2.1⟩ + 4
  let g : Fin (K + (x.relCode α.1 α.2.1 α.2.2).toNat) →
      {u : FSVertex L ρ // (fsSimpleGraph ρ x).Adj (.symTag α) u ∧
        ¬ HasAtLeastNeighbors 2 (fsSimpleGraph ρ x) u} := fun m ↦
    if hm : m.val < K then
      ⟨.symLeaf α ⟨m.val, hm⟩, (fsAdj_symTag_iff ρ x α _).2 (Or.inr (Or.inl ⟨_, rfl⟩)),
        not_hasAtLeastNeighbors_two_leaf ρ x α ⟨m.val, hm⟩⟩
    else
      ⟨.toggle α, (fsAdj_symTag_iff ρ x α _).2 (Or.inr (Or.inr ⟨rfl, by
          have hm2 := m.isLt
          cases hbv : x.relCode α.1 α.2.1 α.2.2 <;> simp [K, hbv] at hm2 hm ⊢; omega⟩)),
        not_hasAtLeastNeighbors_two_toggle ρ x α⟩
  refine (_root_.Equiv.ofBijective g ⟨fun m₁ m₂ h ↦ ?_, fun ⟨u, hu, hn2⟩ ↦ ?_⟩).symm
  · have hval := congrArg Subtype.val h
    by_cases h₁ : m₁.val < K <;> by_cases h₂ : m₂.val < K
    all_goals dsimp only [g] at hval; simp only [h₁, h₂, ↓reduceDIte] at hval
    · exact Fin.ext (congrArg
        (fun w : FSVertex L ρ ↦ match w with | .symLeaf _ j => j.val | _ => 0) hval)
    · cases hval
    · cases hval
    · have _hm₁ := m₁.isLt; have _hm₂ := m₂.isLt
      have hb : (x.relCode α.1 α.2.1 α.2.2).toNat ≤ 1 := Nat.le_of_lt_succ (Bool.toNat_lt _)
      exact Fin.ext (by omega)
  · rcases (fsAdj_symTag_iff ρ x α u).1 hu with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨rfl, hb⟩
    · exact False.elim (hn2 (hasAtLeastNeighbors_two_conn ρ x α i))
    · refine ⟨⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩, Subtype.ext ?_⟩
      have hj : j.val < K := j.isLt; dsimp only [g]; simp [hj]
    · exact ⟨⟨K, by simp [K, hb]⟩, Subtype.ext (by dsimp only [g]; simp [K])⟩

private theorem exists_perm_of_fsSimpleGraph_iso {L : Language.{0, 0}}
    {ρ : (Σ n : ℕ, L.Relations n) → ℕ} (hρ : Injective ρ) {x y : StructureCode L ℕ}
    [L.IsRelational] (π : fsSimpleGraph ρ x ≃g fsSimpleGraph ρ y) :
    ∃ σ : _root_.Equiv.Perm ℕ, σ • x = y := by
  have hhub (v : ℕ) : ∃ v' : ℕ, π (.hub v) = .hub v' :=
    (isFSHub_iff_eq_hub ρ y (π (.hub v))).1
      ((isFSHub_iff_of_iso π).1 ((isFSHub_iff_eq_hub ρ x (.hub v)).2 ⟨v, rfl⟩))
  have hhub' (v' : ℕ) : ∃ v : ℕ, π.symm (.hub v') = .hub v :=
    (isFSHub_iff_eq_hub ρ x (π.symm (.hub v'))).1
      ((isFSHub_iff_of_iso π.symm).1 ((isFSHub_iff_eq_hub ρ y (.hub v')).2 ⟨v', rfl⟩))
  choose σf hσf using hhub; choose σg hσg using hhub'
  let σ : _root_.Equiv.Perm ℕ :=
    { toFun := σf, invFun := σg
      left_inv := fun v ↦ by
        have h := congrArg π.symm (hσf v)
        rw [RelIso.symm_apply_apply, hσg] at h; exact (FSVertex.hub.inj h).symm
      right_inv := fun v' ↦ by
        have h := congrArg π (hσg v')
        rw [RelIso.apply_symm_apply, hσf] at h; exact (FSVertex.hub.inj h).symm }
  refine ⟨σ, ?_⟩
  ext n s a; · exact isEmptyElim s
  · rw [StructureCode.relCode_perm_smul]
    let α : FSAtom L := ⟨n, s, σ.symm ∘ a⟩
    obtain ⟨β, hβ⟩ := (isFSSymTag_iff_eq_symTag ρ y (π (.symTag α))).1
      ((isFSSymTag_iff_of_iso π).1 ((isFSSymTag_iff_eq_symTag ρ x (.symTag α)).2 ⟨α, rfl⟩))
    let eConn : Fin α.1 ≃ Fin β.1 :=
      (symTagConnEquiv ρ x α).symm.trans ((_root_.Equiv.subtypeEquiv π.toEquiv fun u ↦ by
        rw [← π.map_adj_iff, hβ, hasAtLeastNeighbors_iff_of_iso π]; rfl).trans
          (symTagConnEquiv ρ y β))
    have hn : n = β.1 := Fintype.card_fin n ▸ Fintype.card_fin β.1 ▸ Fintype.card_eq.2 ⟨eConn⟩
    let eLeaf := (symTagLeafEquiv ρ x α).symm.trans ((_root_.Equiv.subtypeEquiv π.toEquiv fun u ↦ by
      rw [← π.map_adj_iff, hβ, not_congr (hasAtLeastNeighbors_iff_of_iso π)]; rfl).trans
        (symTagLeafEquiv ρ y β))
    have hcardLeaf :
        2 * ρ ⟨α.1, α.2.1⟩ + 4 + (x.relCode α.1 α.2.1 α.2.2).toNat =
          2 * ρ ⟨β.1, β.2.1⟩ + 4 + (y.relCode β.1 β.2.1 β.2.2).toNat := by
      simpa only [Fintype.card_fin] using Fintype.card_eq.2 ⟨eLeaf⟩
    have hb₁ : (x.relCode α.1 α.2.1 α.2.2).toNat < 2 := Bool.toNat_lt _
    have hb₂ : (y.relCode β.1 β.2.1 β.2.2).toNat < 2 := Bool.toNat_lt _
    have hρEq : ρ ⟨α.1, α.2.1⟩ = ρ ⟨β.1, β.2.1⟩ := by omega
    have hvalEq : (x.relCode α.1 α.2.1 α.2.2).toNat = (y.relCode β.1 β.2.1 β.2.2).toNat := by omega
    have hsymEq : (⟨n, s⟩ : Σ k, L.Relations k) = ⟨β.1, β.2.1⟩ := hρ hρEq
    cases β with | mk m p =>
      rcases p with ⟨βR, βa⟩; dsimp at hn hsymEq hβ hvalEq; subst hn
      have hsEq : s = βR := eq_of_heq (Sigma.mk.inj_iff.1 hsymEq).2; subst hsEq
      have haEq : a = βa := funext fun i ↦ by
        have hc_adj : (fsSimpleGraph ρ y).Adj (.symTag ⟨n, s, βa⟩) (π (.conn α i)) := by
          rw [← hβ]; exact π.map_adj_iff.2 ((fsAdj_symTag_iff ρ x α _).2 (Or.inl ⟨i, rfl⟩))
        have hc_two : HasAtLeastNeighbors 2 (fsSimpleGraph ρ y) (π (.conn α i)) :=
          (hasAtLeastNeighbors_iff_of_iso π).1 (hasAtLeastNeighbors_two_conn ρ x α i)
        obtain ⟨k, hk⟩ := exists_conn_of_symTag_adj_two ρ y ⟨n, s, βa⟩ hc_adj hc_two
        let eDeg : Fin (i.val + 3) ≃ Fin (k.val + 3) :=
          (connNeighborsEquiv ρ x α i).symm.trans ((_root_.Equiv.subtypeEquiv π.toEquiv fun u ↦ by
            rw [← π.map_adj_iff, hk]; rfl).trans (connNeighborsEquiv ρ y ⟨n, s, βa⟩ k))
        have hik : i = k := by
          have hc := Fintype.card_eq.2 ⟨eDeg⟩; simp only [Fintype.card_fin] at hc
          exact Fin.ext (by omega)
        subst hik
        have hhub_adj : (fsSimpleGraph ρ y).Adj (.conn ⟨n, s, βa⟩ i) (π (.hub (α.2.2 i))) := by
          rw [← hk]; exact π.map_adj_iff.2 ((fsAdj_conn_iff ρ x α i _).2 (Or.inl rfl))
        rw [hσf (α.2.2 i), fsAdj_conn_iff] at hhub_adj
        rcases hhub_adj with h1 | h1 | ⟨_, h1⟩
        · exact (σ.apply_symm_apply (a i)).symm.trans (FSVertex.hub.inj h1)
        · cases h1
        · cases h1
      subst haEq
      cases hbx : x.relCode n s (σ.symm ∘ a) <;> cases hby : y.relCode n s a
      all_goals simp [α, hbx, hby] at hvalEq ⊢

private noncomputable def fsSimpleGraphIsoOfPerm {L : Language.{0, 0}}
    (ρ : (Σ n : ℕ, L.Relations n) → ℕ) (x : StructureCode L ℕ) (σ : _root_.Equiv.Perm ℕ) :
    fsSimpleGraph ρ (σ • x) ≃g fsSimpleGraph ρ x := by
  let mapAtom (τ : _root_.Equiv.Perm ℕ) (α : FSAtom L) : FSAtom L := ⟨α.1, α.2.1, τ ∘ α.2.2⟩
  let fwd (τ : _root_.Equiv.Perm ℕ) : FSVertex L ρ → FSVertex L ρ
    | .hub v => .hub (τ v) | .tri v i => .tri (τ v) i | .anchor v => .anchor (τ v)
    | .conn α i => .conn (mapAtom τ α) i | .connLeaf α i j => .connLeaf (mapAtom τ α) i j
    | .symTag α => .symTag (mapAtom τ α) | .symLeaf α j => .symLeaf (mapAtom τ α) j
    | .toggle α => .toggle (mapAtom τ α)
  have hmap_comp (τ₁ τ₂ : _root_.Equiv.Perm ℕ) (α : FSAtom L) :
      mapAtom τ₁ (mapAtom τ₂ α) = mapAtom (τ₁ * τ₂) α := by rcases α with ⟨n, R, a⟩; rfl
  have hfwd_inv (τ : _root_.Equiv.Perm ℕ) (w : FSVertex L ρ) : fwd τ.symm (fwd τ w) = w := by
    cases w <;> simp [fwd, hmap_comp, mapAtom]
  let eV : FSVertex L ρ ≃ FSVertex L ρ :=
    ⟨fwd σ.symm, fwd σ, fun w ↦ by simpa using hfwd_inv σ.symm w, hfwd_inv σ⟩
  have hmap_inj (τ : _root_.Equiv.Perm ℕ) : Injective (mapAtom τ) := by
    rintro ⟨n₁, R₁, a₁⟩ ⟨n₂, R₂, a₂⟩ h; simp only [mapAtom, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h; obtain ⟨rfl, h3⟩ := Prod.mk.inj (eq_of_heq h2)
    have ha : a₁ = a₂ := funext fun i ↦ τ.injective (congr_fun h3 i); subst ha; rfl
  have hpre (w₁ w₂ : FSVertex L ρ) :
      fsPreAdj ρ x (eV w₁) (eV w₂) = fsPreAdj ρ (σ • x) w₁ w₂ := by
    cases w₁ <;> cases w₂ <;> try rfl
    case hub.tri v v' _ => simp [eV, fwd, fsPreAdj, σ.symm.injective.eq_iff]
    case tri.tri v i v' j => simp [eV, fwd, fsPreAdj, σ.symm.injective.eq_iff]
    case hub.anchor v v' => simp [eV, fwd, fsPreAdj, σ.symm.injective.eq_iff]
    case hub.conn v α i =>
      dsimp [eV, fwd, fsPreAdj, mapAtom]; exact Bool.decide_congr σ.symm.injective.eq_iff
    case conn.symTag α _ β =>
      dsimp [eV, fwd, fsPreAdj]
      exact @Bool.decide_congr _ _ (Classical.propDecidable _) (Classical.propDecidable _)
        (hmap_inj σ.symm).eq_iff
    case conn.connLeaf α i β i' _ =>
      dsimp [eV, fwd, fsPreAdj]
      exact @Bool.decide_congr _ _ (Classical.propDecidable _) (Classical.propDecidable _)
        (and_congr (hmap_inj σ.symm).eq_iff Iff.rfl)
    case symTag.symLeaf α β _ =>
      dsimp [eV, fwd, fsPreAdj]
      exact @Bool.decide_congr _ _ (Classical.propDecidable _) (Classical.propDecidable _)
        (hmap_inj σ.symm).eq_iff
    case symTag.toggle α β =>
      dsimp [eV, fwd, fsPreAdj]
      by_cases hEq : α = β
      · subst hEq
        rw [@decide_eq_true (mapAtom σ.symm α = mapAtom σ.symm α) (Classical.propDecidable _) rfl,
          @decide_eq_true (α = α) (Classical.propDecidable _) rfl]
        simp [mapAtom, StructureCode.relCode_perm_smul, Function.comp_def]
      · have hne : mapAtom σ.symm α ≠ mapAtom σ.symm β := fun h ↦ hEq (hmap_inj σ.symm h)
        rw [@decide_eq_false _ (Classical.propDecidable _) hne,
          @decide_eq_false _ (Classical.propDecidable _) hEq]; rfl
  exact { toEquiv := eV, map_rel_iff' := fun {w₁ w₂} ↦ by
            dsimp [eV] at hpre ⊢; simp only [fsSimpleGraph, fsAdjBool, hpre] }

/-- Every countable relational language `L : Language.{0, 0}` has its isomorphism relation on
`StructureCode L ℕ` Borel reducible to `PaperLib.SimpleGraph.countableGraphIsoSetoid`. -/
theorem borelReducible_countableGraphIsoSetoid (L : Language.{0, 0}) [L.IsRelational]
    [∀ n, Countable (L.Relations n)] :
    (structureCodeIsoSetoid L ℕ).BorelReducible PaperLib.SimpleGraph.countableGraphIsoSetoid := by
  obtain ⟨ρ, hρ⟩ := exists_injective_nat (Σ n : ℕ, L.Relations n)
  let β : FSVertex L ρ ≃ ℕ := Classical.choice inferInstance
  let F : StructureCode L ℕ → CountableGraphSpace := fun x ↦
    ⟨fun p ↦ fsAdjBool ρ x (β.symm p.1) (β.symm p.2), fun n m ↦
      ⟨fsAdjBool_diag ρ x (β.symm n), fun h ↦ by dsimp at h ⊢; rwa [fsAdjBool_symm] at h⟩⟩
  have hcont : Continuous F := Continuous.subtype_mk
    (continuous_pi fun p : ℕ × ℕ ↦ PaperLib.SimpleGraph.continuous_bool_or
      (continuous_fsPreAdj ρ (β.symm p.1) (β.symm p.2))
      (continuous_fsPreAdj ρ (β.symm p.2) (β.symm p.1))) _
  refine _root_.Setoid.borelReducible_iff.2 ⟨F, hcont.measurable, fun x y ↦ ?_⟩
  rw [PaperLib.SimpleGraph.countableGraphIsoSetoid_rel_iff,
    structureCodeIsoSetoid_iff_exists_perm_smul_eq]
  let isoToF (z : StructureCode L ℕ) : fsSimpleGraph ρ z ≃g (F z).toSimpleGraph :=
    { toEquiv := β, map_rel_iff' := fun {w₁ w₂} ↦ by
        change (F z).val (β w₁, β w₂) = true ↔ fsAdjBool ρ z w₁ w₂ = true; simp [F] }
  exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨(isoToF x).symm.trans ((hσ ▸ fsSimpleGraphIsoOfPerm ρ x σ).symm.trans
      (isoToF y))⟩,
    fun ⟨π⟩ ↦ exists_perm_of_fsSimpleGraph_iso hρ ((isoToF x).trans (π.trans (isoToF y).symm))⟩

/-- **Friedman–Stanley theorem (class form)**: `countableGraphSet` is a Borel-complete class. -/
theorem isBorelCompleteClass_countableGraphSet : IsBorelCompleteClass countableGraphSet :=
  IsBorelCompleteClass.of_relational_borelReducible measurableSet_countableGraphSet
    isIsoInvariantSet_countableGraphSet fun L _ _ ↦
      (borelReducible_countableGraphIsoSetoid L).trans
        (_root_.Setoid.borelBireducible_iff.1
          PaperLib.SimpleGraph.borelBireducible_countableGraphIsoSetoid_countableGraphSet).1

end FriedmanStanleyGadget
end PaperLib.FirstOrder.Language

namespace PaperLib.SimpleGraph

open _root_.FirstOrder _root_.FirstOrder.Language PaperLib.FirstOrder.Language _root_.SimpleGraph

/-- **Friedman–Stanley theorem**: countable simple graph isomorphism is Borel complete. -/
theorem isBorelComplete_countableGraphIsoSetoid :
    PaperLib.Setoid.IsBorelComplete countableGraphIsoSetoid :=
  isBorelCompleteClass_countableGraphSet.isBorelComplete.of_borelBireducible
    borelBireducible_countableGraphIsoSetoid_countableGraphSet.symm

/-- `countableGraphIsoSetoid` is Borel complete for countable structures. -/
theorem isBorelCompleteForStructures_countableGraphIsoSetoid :
    PaperLib.Setoid.IsBorelCompleteForStructures countableGraphIsoSetoid :=
  isBorelComplete_countableGraphIsoSetoid.isBorelCompleteForStructures

end PaperLib.SimpleGraph
