module

public import PaperLib.Combinatorics.SimpleGraph.LocalAntimagic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Ring

/-!
# Hartsfield–Ringel Conjectures and Arithmetic Antimagic Edge Labelings

This module develops the theory of the **Hartsfield–Ringel (1990) antimagic graph and tree
conjectures** (*Pearls in Graph Theory*, Academic Press, pp. 108–109) together with
**Bodendiek–Walther (1993, 1998) `(a, d)`-antimagic (arithmetic antimagic) edge labelings**
(*Ars Combin.* 35, 1993; *Discrete Math.* 186, 1998) on canonical `SimpleGraph` and
`SimpleGraph.EdgeLabeling` carriers, proved under standard Lean axioms:
1. **Hartsfield–Ringel conjectures**: `SimpleGraph.HartsfieldRingelConnectedConjecture` and
   `SimpleGraph.HartsfieldRingelTreeConjecture`, with `_def`/`@[simp, grind =]` `_iff` APIs,
   universe-polymorphic `[Finite V]` characterizations, and the connected-to-tree specialization
   `SimpleGraph.HartsfieldRingelConnectedConjecture.toTree`.
2. **`(a, d)`-antimagic edge labelings**: `SimpleGraph.IsArithmeticAntimagicLabeling` and
   `SimpleGraph.IsArithmeticAntimagic`, requiring an antimagic `[1, |E(G)|]` edge labeling whose
   induced vertex weight set equals the `|V(G)|`-term arithmetic progression
   `{a + i * d | 0 ≤ i < |V(G)|}`, together with projection and graph-isomorphism invariance
   lemmas.
3. **Degree-sum necessary condition, negative Pell specialization, and double-counting upgrade**:
   the Bodendiek–Walther identity `2 * a * |V| + |V| * (|V| - 1) * d = 2 * |E| * (|E| + 1)`
   (`SimpleGraph.IsArithmeticAntimagicLabeling.two_mul_card_verts_eq`), positivity of `a` (under
   no isolated vertices) and `d` (for `2 ≤ |V|`), the `(1, 1)`-antimagic negative Pell equation
   `(2 * |V| + 1)^2 - 2 * (2 * |E| + 1)^2 = -1`
   (`SimpleGraph.IsArithmeticAntimagic.pell_eq_of_one_one`), and the converse double-counting
   upgrade showing that on graphs without isolated vertices satisfying
   `|V| * (|V| + 1) = 2 * |E| * (|E| + 1)`, every antimagic labeling is `(1, 1)`-antimagic
   (`SimpleGraph.IsAntimagicLabeling.isArithmeticAntimagicLabeling_one_one_of_card_eq`).
4. **Odd paths, odd cycles, and separation witnesses**: explicit Bodendiek–Walther constructions
   establishing `(k, 1)`-antimagicness of odd paths `P_{2k+1}` (`1 ≤ k`) and `(k + 2, 1)`-
   antimagicness of odd cycles `C_{2k+1}` (`1 ≤ k`), concrete `(1, 1)`- and `(3, 1)`-antimagic
   base cases on `P_3` and `C_3`, and strict separation of `IsAntimagic` from arithmetic
   antimagicness on `P_4` (`SimpleGraph.isAntimagic_pathGraph_four` vs.
   `SimpleGraph.not_isArithmeticAntimagic_pathGraph_four`).

## Main declarations

- **Hartsfield–Ringel conjectures**: `SimpleGraph.HartsfieldRingelConnectedConjecture`,
  `SimpleGraph.hartsfieldRingelConnectedConjecture_iff_finite`,
  `SimpleGraph.HartsfieldRingelTreeConjecture`,
  `SimpleGraph.hartsfieldRingelTreeConjecture_iff_finite`,
  `SimpleGraph.HartsfieldRingelConnectedConjecture.toTree`.
- **Arithmetic antimagic labelings**: `SimpleGraph.IsArithmeticAntimagicLabeling`,
  `SimpleGraph.IsArithmeticAntimagic`, `SimpleGraph.IsArithmeticAntimagic.isAntimagic`,
  `SimpleGraph.Iso.isArithmeticAntimagicLabeling_pullback_iff`,
  `SimpleGraph.Iso.isArithmeticAntimagic_iff`.
- **Necessary equations & double-counting upgrade**:
  `SimpleGraph.IsArithmeticAntimagicLabeling.one_le_step_of_two_le_card`,
  `SimpleGraph.IsArithmeticAntimagicLabeling.one_le_first_of_forall_exists_adj`,
  `SimpleGraph.IsArithmeticAntimagicLabeling.two_mul_card_verts_eq`,
  `SimpleGraph.IsArithmeticAntimagic.two_mul_card_verts_eq`,
  `SimpleGraph.IsArithmeticAntimagicLabeling.pell_eq_of_one_one`,
  `SimpleGraph.IsArithmeticAntimagic.pell_eq_of_one_one`,
  `SimpleGraph.IsAntimagicLabeling.isArithmeticAntimagicLabeling_one_one_of_card_eq`,
  `SimpleGraph.IsAntimagic.isArithmeticAntimagic_one_one_of_card_eq`.
- **Odd paths, odd cycles & separation**: `SimpleGraph.isArithmeticAntimagic_pathGraph_odd`,
  `SimpleGraph.isArithmeticAntimagic_cycleGraph_odd`, `SimpleGraph.isAntimagic_pathGraph_odd`,
  `SimpleGraph.isAntimagic_cycleGraph_odd`, `SimpleGraph.isArithmeticAntimagic_pathGraph_three`,
  `SimpleGraph.isArithmeticAntimagic_cycleGraph_three`, `SimpleGraph.isAntimagic_pathGraph_four`,
  `SimpleGraph.not_isArithmeticAntimagic_pathGraph_four`,
  `SimpleGraph.exists_isAntimagic_not_isArithmeticAntimagic`.

## References

* Wei-Tian Li, Po-Wen Yang, *Constructing the antimagic labelings for double stars union paths
  on three vertices*, arXiv:2503.15296 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Hartsfield–Ringel (1990) Antimagic Conjectures -/

section HartsfieldRingel

/-- The **Hartsfield–Ringel (1990) connected antimagic graph conjecture** (*Pearls in Graph
Theory*, Academic Press, p. 109): every finite connected simple graph not isomorphic to `P_2`
(`pathGraph 2`) is antimagic. -/
def HartsfieldRingelConnectedConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
    G.Connected → IsEmpty (G ≃g pathGraph 2) → G.IsAntimagic

theorem hartsfieldRingelConnectedConjecture_def :
    HartsfieldRingelConnectedConjecture =
      (∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g pathGraph 2) → G.IsAntimagic) := by rfl

@[simp, grind =]
theorem hartsfieldRingelConnectedConjecture_iff :
    HartsfieldRingelConnectedConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g pathGraph 2) → G.IsAntimagic := Iff.rfl

/-- Universe-polymorphic characterization of `HartsfieldRingelConnectedConjecture` over arbitrary
`[Finite V]` vertex types in any universe `u`. -/
theorem hartsfieldRingelConnectedConjecture_iff_finite.{u} :
    HartsfieldRingelConnectedConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        G.Connected → IsEmpty (G ≃g pathGraph 2) → G.IsAntimagic := by
  refine ⟨fun h V _ G hconn hne ↦ ?_, fun h V _ G hconn hne ↦ ?_⟩
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hconn' : (G.comap e.symm).Connected := φ.connected_iff.mp hconn
    have hne' : IsEmpty (G.comap e.symm ≃g pathGraph 2) := ⟨fun ψ ↦ hne.false (ψ.comp φ)⟩
    exact φ.isAntimagic_iff.mpr (h (G.comap e.symm) hconn' hne')
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : G ≃g G.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hconn' : (G.comap e.symm).Connected := φ.connected_iff.mp hconn
    have hne' : IsEmpty (G.comap e.symm ≃g pathGraph 2) := ⟨fun ψ ↦ hne.false (ψ.comp φ)⟩
    exact φ.isAntimagic_iff.mpr (h (G.comap e.symm) hconn' hne')

/-- The **Hartsfield–Ringel (1990) antimagic tree conjecture** (*Pearls in Graph Theory*,
Academic Press, p. 108): every finite tree not isomorphic to `P_2` (`pathGraph 2`) is
antimagic. -/
def HartsfieldRingelTreeConjecture : Prop :=
  ∀ ⦃V : Type⦄ [Fintype V] (T : SimpleGraph V),
    T.IsTree → IsEmpty (T ≃g pathGraph 2) → T.IsAntimagic

theorem hartsfieldRingelTreeConjecture_def :
    HartsfieldRingelTreeConjecture =
      (∀ ⦃V : Type⦄ [Fintype V] (T : SimpleGraph V),
        T.IsTree → IsEmpty (T ≃g pathGraph 2) → T.IsAntimagic) := by rfl

@[simp, grind =]
theorem hartsfieldRingelTreeConjecture_iff :
    HartsfieldRingelTreeConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] (T : SimpleGraph V),
        T.IsTree → IsEmpty (T ≃g pathGraph 2) → T.IsAntimagic := Iff.rfl

/-- Universe-polymorphic characterization of `HartsfieldRingelTreeConjecture` over arbitrary
`[Finite V]` vertex types in any universe `u`. -/
theorem hartsfieldRingelTreeConjecture_iff_finite.{u} :
    HartsfieldRingelTreeConjecture ↔
      ∀ ⦃V : Type u⦄ [Finite V] (T : SimpleGraph V),
        T.IsTree → IsEmpty (T ≃g pathGraph 2) → T.IsAntimagic := by
  refine ⟨fun h V _ T hT hne ↦ ?_, fun h V _ T hT hne ↦ ?_⟩
  · let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
    let φ : T ≃g T.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hT' : (T.comap e.symm).IsTree :=
      ⟨φ.connected_iff.mp hT.connected, φ.isAcyclic_iff.mp hT.isAcyclic⟩
    have hne' : IsEmpty (T.comap e.symm ≃g pathGraph 2) := ⟨fun ψ ↦ hne.false (ψ.comp φ)⟩
    exact φ.isAntimagic_iff.mpr (h (T.comap e.symm) hT' hne')
  · let e : V ≃ ULift.{u} V := Equiv.ulift.symm
    let φ : T ≃g T.comap e.symm := { toEquiv := e, map_rel_iff' := by simp }
    have hT' : (T.comap e.symm).IsTree :=
      ⟨φ.connected_iff.mp hT.connected, φ.isAcyclic_iff.mp hT.isAcyclic⟩
    have hne' : IsEmpty (T.comap e.symm ≃g pathGraph 2) := ⟨fun ψ ↦ hne.false (ψ.comp φ)⟩
    exact φ.isAntimagic_iff.mpr (h (T.comap e.symm) hT' hne')

/-- The Hartsfield–Ringel connected graph conjecture implies the Hartsfield–Ringel tree
conjecture. -/
theorem HartsfieldRingelConnectedConjecture.toTree (h : HartsfieldRingelConnectedConjecture) :
    HartsfieldRingelTreeConjecture :=
  fun _ _ T hT hne ↦ h T hT.connected hne

end HartsfieldRingel

/-! ### 2. Bodendiek–Walther `(a, d)`-Antimagic Edge Labelings -/

section ArithmeticAntimagicDefs

/-- Following Bodendiek and Walther (1993, 1998), an edge labeling `f : G.EdgeLabeling ℕ` of a
finite graph `G` is **`(a, d)`-antimagic** (or **arithmetic antimagic** with initial weight `a`
and common difference `d`) if `f` is an antimagic `[1, |E(G)|]` edge labeling whose realized
vertex weight set equals the `|V(G)|`-term arithmetic progression
`{a + i * d | 0 ≤ i < |V(G)|}`. -/
@[nolint unusedArguments]
def IsArithmeticAntimagicLabeling {V : Type*} (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (a d : ℕ) (f : G.EdgeLabeling ℕ) : Prop :=
  G.IsAntimagicLabeling f ∧
    G.weightSet f = Set.range fun i : Fin (Nat.card V) ↦ a + i.val * d

theorem isArithmeticAntimagicLabeling_def {V : Type*} (G : SimpleGraph V) [Finite V]
    [Finite G.edgeSet] (a d : ℕ) (f : G.EdgeLabeling ℕ) :
    G.IsArithmeticAntimagicLabeling a d f =
      (G.IsAntimagicLabeling f ∧
        G.weightSet f = Set.range fun i : Fin (Nat.card V) ↦ a + i.val * d) := by rfl

@[simp, grind =]
theorem isArithmeticAntimagicLabeling_iff {V : Type*} {G : SimpleGraph V} [Finite V]
    [Finite G.edgeSet] {a d : ℕ} {f : G.EdgeLabeling ℕ} :
    G.IsArithmeticAntimagicLabeling a d f ↔
      G.IsAntimagicLabeling f ∧
        G.weightSet f = Set.range fun i : Fin (Nat.card V) ↦ a + i.val * d := Iff.rfl

/-- Every `(a, d)`-antimagic labeling is an antimagic labeling. -/
theorem IsArithmeticAntimagicLabeling.isAntimagicLabeling {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {a d : ℕ} {f : G.EdgeLabeling ℕ}
    (hf : G.IsArithmeticAntimagicLabeling a d f) : G.IsAntimagicLabeling f :=
  hf.1

/-- Weight-set equality projection for an `(a, d)`-antimagic labeling. -/
theorem IsArithmeticAntimagicLabeling.weightSet_eq {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {a d : ℕ} {f : G.EdgeLabeling ℕ}
    (hf : G.IsArithmeticAntimagicLabeling a d f) :
    G.weightSet f = Set.range fun i : Fin (Nat.card V) ↦ a + i.val * d :=
  hf.2

/-- A finite graph `G` is **`(a, d)`-antimagic** if it admits at least one `(a, d)`-antimagic
edge labeling. -/
def IsArithmeticAntimagic {V : Type*} (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (a d : ℕ) : Prop :=
  ∃ f : G.EdgeLabeling ℕ, G.IsArithmeticAntimagicLabeling a d f

theorem isArithmeticAntimagic_def {V : Type*} (G : SimpleGraph V) [Finite V] [Finite G.edgeSet]
    (a d : ℕ) :
    G.IsArithmeticAntimagic a d =
      ∃ f : G.EdgeLabeling ℕ, G.IsArithmeticAntimagicLabeling a d f := by rfl

@[simp, grind =]
theorem isArithmeticAntimagic_iff {V : Type*} {G : SimpleGraph V} [Finite V] [Finite G.edgeSet]
    {a d : ℕ} :
    G.IsArithmeticAntimagic a d ↔
      ∃ f : G.EdgeLabeling ℕ, G.IsArithmeticAntimagicLabeling a d f := Iff.rfl

/-- Every `(a, d)`-antimagic graph is antimagic. -/
theorem IsArithmeticAntimagic.isAntimagic {V : Type*} {G : SimpleGraph V} [Finite V]
    [Finite G.edgeSet] {a d : ℕ} (h : G.IsArithmeticAntimagic a d) : G.IsAntimagic :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isAntimagicLabeling⟩

/-- Pulling back a `ℕ`-edge labeling along a graph isomorphism preserves
`(a, d)`-antimagicness. -/
theorem Iso.isArithmeticAntimagicLabeling_pullback_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} [Finite V] [Finite W] [Finite G.edgeSet] [Finite H.edgeSet]
    (φ : G ≃g H) (a d : ℕ) (f : H.EdgeLabeling ℕ) :
    G.IsArithmeticAntimagicLabeling a d (f.pullback φ.toHom) ↔
      H.IsArithmeticAntimagicLabeling a d f := by
  rw [isArithmeticAntimagicLabeling_iff, isArithmeticAntimagicLabeling_iff,
    φ.isAntimagicLabeling_pullback_iff, φ.weightSet_pullback, Nat.card_congr φ.toEquiv]

/-- Graph isomorphisms preserve `IsArithmeticAntimagic a d`. -/
theorem Iso.isArithmeticAntimagic_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    [Finite V] [Finite W] [Finite G.edgeSet] [Finite H.edgeSet] (φ : G ≃g H) (a d : ℕ) :
    G.IsArithmeticAntimagic a d ↔ H.IsArithmeticAntimagic a d :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.symm.toHom,
      (φ.symm.isArithmeticAntimagicLabeling_pullback_iff a d f).mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f.pullback φ.toHom,
      (φ.isArithmeticAntimagicLabeling_pullback_iff a d f).mpr hf⟩⟩

end ArithmeticAntimagicDefs

/-! ### 3. Degree-Sum Necessary Condition, Negative Pell Equation & Double-Counting Upgrade -/

section NecessaryAndPell

private lemma two_mul_sum_Icc_one (m : ℕ) :
    2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), mul_add, ih]
    ring

private lemma two_mul_sum_bijectiveEdgeLabeling {V : Type*} {G : SimpleGraph V}
    [Fintype G.edgeSet] {f : G.EdgeLabeling ℕ} (hf : G.IsBijectiveEdgeLabeling f) :
    2 * ∑ e : G.edgeSet, f e = G.edgeSet.ncard * (G.edgeSet.ncard + 1) := by
  rw [← two_mul_sum_Icc_one G.edgeSet.ncard]
  congr 1
  exact Finset.sum_bij (fun e _ ↦ f e)
    (fun e _ ↦ Finset.mem_Icc.mpr (hf.mapsTo (Set.mem_univ e)))
    (fun _ _ _ _ h ↦ hf.injective h)
    (fun k hk ↦ let ⟨e, _, he⟩ := hf.surjOn (Finset.mem_Icc.mp hk); ⟨e, Finset.mem_univ e, he⟩)
    (fun _ _ ↦ rfl)

private lemma two_mul_sum_progression (n a d : ℕ) :
    2 * ∑ i : Fin n, (a + i.val * d) = 2 * a * n + n * (n - 1) * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc]
    rw [ih]
    rcases n with _ | n
    · simp
    · simp only [Fin.val_last, Nat.add_sub_cancel]; ring

private lemma one_le_inducedWeight_of_adj {V : Type*} {G : SimpleGraph V} [Finite G.edgeSet]
    {f : G.EdgeLabeling ℕ} (hf : G.IsBijectiveEdgeLabeling f) {v w : V} (hvw : G.Adj v w) :
    1 ≤ G.inducedWeight f v := by
  let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hvw⟩
  have hmem : e ∈ (Set.toFinite {e : G.edgeSet | e.val ∈ G.incidenceSet v}).toFinset := by
    simp [e, G.mem_incidenceSet, hvw]
  exact (hf.one_le e).trans
    (by rw [inducedWeight_def]; exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem)

/-- On any graph with at least `2` vertices, an `(a, d)`-antimagic labeling must have positive
common difference `1 ≤ d`. -/
theorem IsArithmeticAntimagicLabeling.one_le_step_of_two_le_card {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {a d : ℕ} {f : G.EdgeLabeling ℕ}
    (hf : G.IsArithmeticAntimagicLabeling a d f) (hcard : 2 ≤ Nat.card V) : 1 ≤ d := by
  by_contra hd
  have hd0 : d = 0 := by omega
  subst hd0
  have hnc_w : (G.weightSet f).ncard = Nat.card V := by
    rw [weightSet_def, ← Set.image_univ,
      Set.ncard_image_of_injective _ hf.isAntimagicLabeling.injective_inducedWeight,
      Set.ncard_univ]
  have hrange : (Set.range fun i : Fin (Nat.card V) ↦ a + i.val * 0) = {a} := by
    ext x
    simp only [mul_zero, add_zero, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, by omega⟩, h.symm⟩⟩
  rw [hf.weightSet_eq, hrange, Set.ncard_singleton] at hnc_w
  omega

/-- On any graph with at least `2` vertices, `(a, d)`-antimagicness forces `1 ≤ d`. -/
theorem IsArithmeticAntimagic.one_le_step_of_two_le_card {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {a d : ℕ} (h : G.IsArithmeticAntimagic a d)
    (hcard : 2 ≤ Nat.card V) : 1 ≤ d :=
  let ⟨_, hf⟩ := h; hf.one_le_step_of_two_le_card hcard

/-- On a nonempty graph without isolated vertices, an `(a, d)`-antimagic labeling has positive
initial weight `1 ≤ a`. -/
theorem IsArithmeticAntimagicLabeling.one_le_first_of_forall_exists_adj {V : Type*}
    {G : SimpleGraph V} [Finite V] [Finite G.edgeSet] [Nonempty V] {a d : ℕ}
    {f : G.EdgeLabeling ℕ} (hf : G.IsArithmeticAntimagicLabeling a d f)
    (hnoIso : ∀ v : V, ∃ w : V, G.Adj v w) : 1 ≤ a := by
  have hpos : 0 < Nat.card V := Nat.card_pos
  have ha_mem : a ∈ G.weightSet f := by
    rw [hf.weightSet_eq]
    exact ⟨⟨0, hpos⟩, by simp⟩
  obtain ⟨v, hv⟩ := mem_weightSet_iff.mp ha_mem
  obtain ⟨w, hvw⟩ := hnoIso v
  rw [← hv]
  exact one_le_inducedWeight_of_adj hf.isAntimagicLabeling.isBijectiveEdgeLabeling hvw

/-- On a nonempty graph without isolated vertices, `(a, d)`-antimagicness forces `1 ≤ a`. -/
theorem IsArithmeticAntimagic.one_le_first_of_forall_exists_adj {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] [Nonempty V] {a d : ℕ} (h : G.IsArithmeticAntimagic a d)
    (hnoIso : ∀ v : V, ∃ w : V, G.Adj v w) : 1 ≤ a :=
  let ⟨_, hf⟩ := h; hf.one_le_first_of_forall_exists_adj hnoIso

/-- **Bodendiek–Walther (1998) necessary condition** (labeling form): every `(a, d)`-antimagic
edge labeling of a finite graph `G` satisfies
`2 * a * |V(G)| + |V(G)| * (|V(G)| - 1) * d = 2 * |E(G)| * (|E(G)| + 1)`. -/
theorem IsArithmeticAntimagicLabeling.two_mul_card_verts_eq {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {a d : ℕ} {f : G.EdgeLabeling ℕ}
    (hf : G.IsArithmeticAntimagicLabeling a d f) :
    2 * a * Nat.card V + Nat.card V * (Nat.card V - 1) * d =
      2 * G.edgeSet.ncard * (G.edgeSet.ncard + 1) := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.edgeSet
  let n : ℕ := Nat.card V
  let g : Fin n → ℕ := fun i ↦ a + i.val * d
  have hginj : Function.Injective g := by
    intro i j hij
    by_cases hn : 2 ≤ n
    · have hd : 1 ≤ d := hf.one_le_step_of_two_le_card hn
      have hmul : i.val * d = j.val * d := by dsimp [g] at hij; omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega) hmul)
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have himg : Finset.univ.image (G.inducedWeight f) = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ← Set.mem_range]
    rw [← G.weightSet_def f, hf.weightSet_eq]
  have hsum_w : ∑ x ∈ Finset.univ.image (G.inducedWeight f), x = ∑ v : V, G.inducedWeight f v :=
    Finset.sum_image fun _ _ _ _ h ↦ hf.isAntimagicLabeling.injective_inducedWeight h
  have hsum_g : ∑ x ∈ Finset.univ.image g, x = ∑ i : Fin n, g i :=
    Finset.sum_image fun _ _ _ _ h ↦ hginj h
  have hsum_eq : ∑ v : V, G.inducedWeight f v = ∑ i : Fin n, g i := by
    rw [← hsum_w, himg, hsum_g]
  calc 2 * a * n + n * (n - 1) * d
      = 2 * ∑ i : Fin n, g i := (two_mul_sum_progression n a d).symm
    _ = 2 * ∑ v : V, G.inducedWeight f v := by rw [hsum_eq]
    _ = 2 * (2 * ∑ e : G.edgeSet, f e) := by rw [G.sum_inducedWeight f]
    _ = 2 * (G.edgeSet.ncard * (G.edgeSet.ncard + 1)) := by
        rw [two_mul_sum_bijectiveEdgeLabeling hf.isAntimagicLabeling.isBijectiveEdgeLabeling]
    _ = 2 * G.edgeSet.ncard * (G.edgeSet.ncard + 1) := by ring

/-- **Bodendiek–Walther (1998) necessary condition**: if a finite graph `G` is `(a, d)`-antimagic,
then `2 * a * |V(G)| + |V(G)| * (|V(G)| - 1) * d = 2 * |E(G)| * (|E(G)| + 1)`. -/
theorem IsArithmeticAntimagic.two_mul_card_verts_eq {V : Type*} {G : SimpleGraph V} [Finite V]
    [Finite G.edgeSet] {a d : ℕ} (h : G.IsArithmeticAntimagic a d) :
    2 * a * Nat.card V + Nat.card V * (Nat.card V - 1) * d =
      2 * G.edgeSet.ncard * (G.edgeSet.ncard + 1) :=
  let ⟨_, hf⟩ := h; hf.two_mul_card_verts_eq

/-- **Negative Pell equation** for `(1, 1)`-antimagic labelings: if `G` admits a
`(1, 1)`-antimagic labeling, then `(2 * |V(G)| + 1)^2 - 2 * (2 * |E(G)| + 1)^2 = -1` in `ℤ`. -/
theorem IsArithmeticAntimagicLabeling.pell_eq_of_one_one {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsArithmeticAntimagicLabeling 1 1 f) :
    (2 * (Nat.card V : ℤ) + 1) ^ 2 - 2 * (2 * (G.edgeSet.ncard : ℤ) + 1) ^ 2 = -1 := by
  have hnat := hf.two_mul_card_verts_eq
  have hnn : 2 * 1 * Nat.card V + Nat.card V * (Nat.card V - 1) * 1 =
      Nat.card V * (Nat.card V + 1) := by
    rcases Nat.card V with _ | k
    · simp
    · simp; ring
  rw [hnn] at hnat
  have hz : (Nat.card V : ℤ) * ((Nat.card V : ℤ) + 1) =
      2 * (G.edgeSet.ncard : ℤ) * ((G.edgeSet.ncard : ℤ) + 1) := by exact_mod_cast hnat
  calc (2 * (Nat.card V : ℤ) + 1) ^ 2 - 2 * (2 * (G.edgeSet.ncard : ℤ) + 1) ^ 2
      = 4 * ((Nat.card V : ℤ) * ((Nat.card V : ℤ) + 1) -
          2 * (G.edgeSet.ncard : ℤ) * ((G.edgeSet.ncard : ℤ) + 1)) - 1 := by ring
    _ = -1 := by rw [hz]; ring

/-- **Negative Pell equation** for `(1, 1)`-antimagic graphs: every finite `(1, 1)`-antimagic
graph `G` satisfies `(2 * |V(G)| + 1)^2 - 2 * (2 * |E(G)| + 1)^2 = -1` in `ℤ`. -/
theorem IsArithmeticAntimagic.pell_eq_of_one_one {V : Type*} {G : SimpleGraph V} [Finite V]
    [Finite G.edgeSet] (h : G.IsArithmeticAntimagic 1 1) :
    (2 * (Nat.card V : ℤ) + 1) ^ 2 - 2 * (2 * (G.edgeSet.ncard : ℤ) + 1) ^ 2 = -1 :=
  let ⟨_, hf⟩ := h; hf.pell_eq_of_one_one

private lemma finset_eq_Icc_of_card_of_one_le_of_sum_le {W : Finset ℕ} {n : ℕ}
    (hcard : W.card = n) (hone : ∀ x ∈ W, 1 ≤ x)
    (hsum : ∑ x ∈ W, x ≤ ∑ x ∈ Finset.Icc 1 n, x) : W = Finset.Icc 1 n := by
  classical
  let I : Finset ℕ := Finset.Icc 1 n
  change ∑ x ∈ W, x ≤ ∑ x ∈ I, x at hsum
  have hIcard : I.card = n := by simp [I]
  have hcard_inter : (W ∩ I).card + (W \ I).card = (I ∩ W).card + (I \ W).card := by
    rw [Finset.card_inter_add_card_sdiff, Finset.card_inter_add_card_sdiff, hcard, hIcard]
  have hcomm_inter : I ∩ W = W ∩ I := Finset.inter_comm I W
  have hcard_sdiff : (I \ W).card = (W \ I).card := by rw [hcomm_inter] at hcard_inter; omega
  have hlow : (W \ I).card * (n + 1) ≤ ∑ x ∈ W \ I, x := by
    simpa [smul_eq_mul] using
      Finset.card_nsmul_le_sum (W \ I) (fun x ↦ x) (n + 1) fun x hx ↦ by
        obtain ⟨hxW, hxI⟩ := Finset.mem_sdiff.mp hx
        have := hone x hxW
        simp only [I, Finset.mem_Icc] at hxI
        omega
  have hhigh : ∑ x ∈ I \ W, x ≤ (I \ W).card * n := by
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul (I \ W) (fun x ↦ x) n fun x hx ↦
      (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
  have hsplitW : (∑ x ∈ W \ I, x) + ∑ x ∈ W ∩ I, x = ∑ x ∈ W, x := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter W I), Finset.sdiff_union_inter]
  have hsplitI : (∑ x ∈ I \ W, x) + ∑ x ∈ W ∩ I, x = ∑ x ∈ I, x := by
    rw [← hcomm_inter, ← Finset.sum_union (Finset.disjoint_sdiff_inter I W),
      Finset.sdiff_union_inter]
  rw [← hcard_sdiff, mul_add, mul_one] at hlow
  have hzero' : (I \ W).card = 0 := by omega
  have hzero : (W \ I).card = 0 := by omega
  exact Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero))
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero'))

/-- **Double-counting upgrade to `(1, 1)`-antimagicness** (labeling form): on a finite graph `G`
without isolated vertices satisfying `|V(G)| * (|V(G)| + 1) = 2 * |E(G)| * (|E(G)| + 1)`, every
antimagic edge labeling is automatically `(1, 1)`-antimagic. -/
theorem IsAntimagicLabeling.isArithmeticAntimagicLabeling_one_one_of_card_eq {V : Type*}
    {G : SimpleGraph V} [Finite V] [Finite G.edgeSet] {f : G.EdgeLabeling ℕ}
    (hf : G.IsAntimagicLabeling f) (hnoIso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcard : Nat.card V * (Nat.card V + 1) = 2 * G.edgeSet.ncard * (G.edgeSet.ncard + 1)) :
    G.IsArithmeticAntimagicLabeling 1 1 f := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype G.edgeSet
  refine ⟨hf, ?_⟩
  let n : ℕ := Nat.card V
  let W : Finset ℕ := Finset.univ.image (G.inducedWeight f)
  have hWcard : W.card = n := by
    rw [Finset.card_image_of_injective _ hf.injective_inducedWeight, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
  have hWone : ∀ x ∈ W, 1 ≤ x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hvw⟩ := hnoIso v
    exact one_le_inducedWeight_of_adj hf.isBijectiveEdgeLabeling hvw
  have hsum_W : ∑ x ∈ W, x = ∑ v : V, G.inducedWeight f v :=
    Finset.sum_image fun _ _ _ _ h ↦ hf.injective_inducedWeight h
  have hWsum : 2 * ∑ x ∈ W, x = 2 * ∑ x ∈ Finset.Icc 1 n, x := by
    rw [two_mul_sum_Icc_one n, hsum_W, G.sum_inducedWeight f,
      two_mul_sum_bijectiveEdgeLabeling hf.isBijectiveEdgeLabeling]
    dsimp [n]
    rw [mul_assoc] at hcard
    exact hcard.symm
  have hWeq : W = Finset.Icc 1 n :=
    finset_eq_Icc_of_card_of_one_le_of_sum_le hWcard hWone (by omega)
  have hcoe : (W : Set ℕ) = G.weightSet f := by
    ext x; simp [W, mem_weightSet_iff]
  rw [← hcoe, hWeq]
  ext x
  simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_range, mul_one]
  refine ⟨fun ⟨h1, hn⟩ ↦ ⟨⟨x - 1, by omega⟩, by dsimp; omega⟩, ?_⟩
  rintro ⟨i, rfl⟩
  exact ⟨by omega, by have := i.isLt; omega⟩

/-- **Double-counting upgrade to `(1, 1)`-antimagicness**: on a finite antimagic graph `G` without
isolated vertices satisfying `|V(G)| * (|V(G)| + 1) = 2 * |E(G)| * (|E(G)| + 1)`, `G` is
`(1, 1)`-antimagic. -/
theorem IsAntimagic.isArithmeticAntimagic_one_one_of_card_eq {V : Type*} {G : SimpleGraph V}
    [Finite V] [Finite G.edgeSet] (h : G.IsAntimagic) (hnoIso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hcard : Nat.card V * (Nat.card V + 1) = 2 * G.edgeSet.ncard * (G.edgeSet.ncard + 1)) :
    G.IsArithmeticAntimagic 1 1 :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isArithmeticAntimagicLabeling_one_one_of_card_eq hnoIso hcard⟩

end NecessaryAndPell

/-! ### 4. Bodendiek–Walther (1998) Odd Paths, Odd Cycles, and Separation Witnesses -/

section OddPathsAndCycles

private lemma pathGraph_succ_ncard_edges (n : ℕ) :
    (pathGraph (n + 1)).edgeSet.ncard = n := by
  have h : (pathGraph (n + 1)).edgeSet.ncard + 1 = Nat.card (Fin (n + 1)) :=
    (isTree_pathGraph.mpr (Nat.succ_ne_zero n)).ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

private lemma inducedWeight_pathGraph_succ {n : ℕ} (hn : 1 ≤ n)
    (f : (pathGraph (n + 1)).EdgeLabeling ℕ) (v : Fin (n + 1)) :
    (pathGraph (n + 1)).inducedWeight f v =
      if hv0 : v.val = 0 then
        f ⟨s(v, ⟨1, by omega⟩),
          (pathGraph (n + 1)).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl (by simp [hv0])))⟩
      else if hvn : v.val = n then
        f ⟨s(v, ⟨n - 1, by omega⟩),
          (pathGraph (n + 1)).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inr (by simp [hvn]; omega)))⟩
      else
        f ⟨s(v, ⟨v.val - 1, by omega⟩),
            (pathGraph (n + 1)).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inr (by simp; omega)))⟩ +
          f ⟨s(v, ⟨v.val + 1, by have := v.isLt; omega⟩),
            (pathGraph (n + 1)).mem_edgeSet.mpr (pathGraph_adj.mpr (Or.inl (by simp)))⟩ := by
  split_ifs with hv0 hvn
  · let w : Fin (n + 1) := ⟨1, by omega⟩
    have hvw : (pathGraph (n + 1)).Adj v w := pathGraph_adj.mpr (Or.inl (by simp [w, hv0]))
    have hl : (pathGraph (n + 1)).IsLeaf v := ⟨w, hvw, fun u hu ↦ Fin.ext (by
      have := pathGraph_adj.mp hu; simp [w]; omega)⟩
    exact inducedWeight_of_isLeaf f hl hvw
  · let w : Fin (n + 1) := ⟨n - 1, by omega⟩
    have hvw : (pathGraph (n + 1)).Adj v w :=
      pathGraph_adj.mpr (Or.inr (by simp [w, hvn]; omega))
    have hl : (pathGraph (n + 1)).IsLeaf v := ⟨w, hvw, fun u hu ↦ Fin.ext (by
      have := pathGraph_adj.mp hu; have := u.isLt; simp [w]; omega)⟩
    exact inducedWeight_of_isLeaf f hl hvw
  · rw [inducedWeight_def]
    have hv_lt : v.val < n := by have := v.isLt; omega
    let u₁ : Fin (n + 1) := ⟨v.val - 1, by omega⟩
    let u₂ : Fin (n + 1) := ⟨v.val + 1, by omega⟩
    have h1 : (pathGraph (n + 1)).Adj v u₁ := pathGraph_adj.mpr (Or.inr (by simp [u₁]; omega))
    have h2 : (pathGraph (n + 1)).Adj v u₂ := pathGraph_adj.mpr (Or.inl (by simp [u₂]))
    let e1 : (pathGraph (n + 1)).edgeSet := ⟨s(v, u₁), (pathGraph (n + 1)).mem_edgeSet.mpr h1⟩
    let e2 : (pathGraph (n + 1)).edgeSet := ⟨s(v, u₂), (pathGraph (n + 1)).mem_edgeSet.mpr h2⟩
    have he12 : e1 ≠ e2 := fun h ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(v, u₁) = s(v, u₂)) with ⟨_, h'⟩ | ⟨h', _⟩
      · have := congrArg Fin.val h'; simp only [u₁, u₂] at this; omega
      · have := congrArg Fin.val h'; simp only [u₂] at this; omega
    have hset : (Set.toFinite {e : (pathGraph (n + 1)).edgeSet |
        e.val ∈ (pathGraph (n + 1)).incidenceSet v}).toFinset = {e1, e2} := by
      ext e
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
      · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
        have hvw : (pathGraph (n + 1)).Adj v w :=
            (pathGraph (n + 1)).mem_edgeSet.mp (hw ▸ e.property)
        rcases pathGraph_adj.mp hvw with hvw' | hvw'
        · exact Or.inr (Subtype.ext (hw.trans (by congr 1; exact Fin.ext (by simp [u₂]; omega))))
        · exact Or.inl (Subtype.ext (hw.trans (by congr 1; exact Fin.ext (by simp [u₁]; omega))))
      · rcases he with rfl | rfl
        · exact (pathGraph (n + 1)).mk'_mem_incidenceSet_left_iff.mpr h1
        · exact (pathGraph (n + 1)).mk'_mem_incidenceSet_left_iff.mpr h2
    rw [hset]
    exact Finset.sum_pair (f := (f : (pathGraph (n + 1)).edgeSet → ℕ)) he12

private noncomputable def pathMinLabeling (n : ℕ) (g : ℕ → ℕ) :
    (pathGraph (n + 1)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ g (min x.val y.val)) (fun _ _ _ ↦ by simp [min_comm])

private lemma pathMinLabeling_apply {n : ℕ} {g : ℕ → ℕ} {a b : Fin (n + 1)}
    (hab : (pathGraph (n + 1)).Adj a b) :
    pathMinLabeling n g ⟨s(a, b), (pathGraph (n + 1)).mem_edgeSet.mpr hab⟩ =
      g (min a.val b.val) := rfl

private lemma isBijective_pathMinLabeling {n : ℕ} {g : ℕ → ℕ}
    (hmaps : ∀ j < n, 1 ≤ g j ∧ g j ≤ n)
    (hinj : ∀ ⦃i j⦄, i < n → j < n → g i = g j → i = j)
    (hsurj : ∀ c, 1 ≤ c → c ≤ n → ∃ j < n, g j = c) :
    (pathGraph (n + 1)).IsBijectiveEdgeLabeling (pathMinLabeling n g) := by
  rw [isBijectiveEdgeLabeling_iff, pathGraph_succ_ncard_edges n]
  have hval : ∀ {a b : Fin (n + 1)}, (pathGraph (n + 1)).Adj a b →
      min a.val b.val < n ∧ (a.val + 1 = b.val ∨ b.val + 1 = a.val) := fun {a b} hab ↦ by
    have := pathGraph_adj.mp hab; have := a.isLt; have := b.isLt; omega
  refine ⟨fun ⟨e, he⟩ _ ↦ ?_, fun ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq ↦ ?_, fun c hc ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : (pathGraph (n + 1)).Adj a b := (pathGraph (n + 1)).mem_edgeSet.mp he
      rw [pathMinLabeling_apply hab]
      exact hmaps _ (hval hab).1
  · induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hab₁ : (pathGraph (n + 1)).Adj a₁ b₁ :=
          (pathGraph (n + 1)).mem_edgeSet.mp he₁
        have hab₂ : (pathGraph (n + 1)).Adj a₂ b₂ :=
          (pathGraph (n + 1)).mem_edgeSet.mp he₂
        rw [pathMinLabeling_apply hab₁, pathMinLabeling_apply hab₂] at heq
        have hmin : min a₁.val b₁.val = min a₂.val b₂.val :=
          hinj (hval hab₁).1 (hval hab₂).1 heq
        apply Subtype.ext; rw [Sym2.eq_iff]
        rcases (hval hab₁).2 with h1 | h1 <;> rcases (hval hab₂).2 with h2 | h2
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · obtain ⟨j, hj, hjc⟩ := hsurj c hc.1 hc.2
    let a : Fin (n + 1) := ⟨j, by omega⟩
    let b : Fin (n + 1) := ⟨j + 1, by omega⟩
    have hab : (pathGraph (n + 1)).Adj a b := pathGraph_adj.mpr (Or.inl (by simp [a, b]))
    refine ⟨⟨s(a, b), (pathGraph (n + 1)).mem_edgeSet.mpr hab⟩, Set.mem_univ _, ?_⟩
    rw [pathMinLabeling_apply hab, show min a.val b.val = j by simp [a, b], hjc]

private def oddPathVal (k j : ℕ) : ℕ :=
  if j % 2 = 0 then k - j / 2 else 2 * k - j / 2

private noncomputable def oddPathLabeling (k : ℕ) : (pathGraph (2 * k + 1)).EdgeLabeling ℕ :=
  pathMinLabeling (2 * k) (oddPathVal k)

private lemma isBijective_oddPathLabeling {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k + 1)).IsBijectiveEdgeLabeling (oddPathLabeling k) :=
  isBijective_pathMinLabeling
    (fun j hj ↦ by dsimp [oddPathVal]; split_ifs <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj heq ↦ by dsimp [oddPathVal] at heq; split_ifs at heq <;> omega)
    (fun c hc1 hc2k ↦
      ⟨if c ≤ k then 2 * (k - c) else 2 * (2 * k - c) + 1,
       by split_ifs <;> omega,
       by dsimp [oddPathVal]; split_ifs <;> omega⟩)

private lemma inducedWeight_oddPathLabeling {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (pathGraph (2 * k + 1)).inducedWeight (oddPathLabeling k) v =
      if v.val = 0 then k else if v.val = 2 * k then k + 1 else 3 * k + 1 - v.val := by
  rw [inducedWeight_pathGraph_succ (by omega) (oddPathLabeling k) v]
  split_ifs with hv0 hvn
  · change oddPathVal k (min v.val 1) = k
    simp [hv0, oddPathVal]
  · change oddPathVal k (min v.val (2 * k - 1)) = k + 1
    have hmin : min v.val (2 * k - 1) = 2 * k - 1 := by omega
    simp only [hmin, oddPathVal]
    split_ifs <;> omega
  · change oddPathVal k (min v.val (v.val - 1)) + oddPathVal k (min v.val (v.val + 1)) =
      3 * k + 1 - v.val
    have hmin1 : min v.val (v.val - 1) = v.val - 1 := by omega
    have hmin2 : min v.val (v.val + 1) = v.val := by omega
    have hv_lt : v.val < 2 * k := by have := v.isLt; omega
    simp only [hmin1, hmin2, oddPathVal]
    split_ifs <;> omega

/-- **Bodendiek–Walther (1998) odd-path theorem**: every odd-order path graph `P_{2k+1}` with
`1 ≤ k` is `(k, 1)`-antimagic. -/
theorem isArithmeticAntimagic_pathGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (pathGraph (2 * k + 1)).IsArithmeticAntimagic k 1 := by
  refine ⟨oddPathLabeling k, ⟨isBijective_oddPathLabeling hk, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [inducedWeight_oddPathLabeling hk u, inducedWeight_oddPathLabeling hk v] at huv
    have := u.isLt; have := v.isLt
    split_ifs at huv <;> exact Fin.ext (by omega)
  · have hcard : Nat.card (Fin (2 * k + 1)) = 2 * k + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard]
    ext x
    simp only [mem_weightSet_iff, Set.mem_range, mul_one]
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rw [inducedWeight_oddPathLabeling hk v] at hv
      have := v.isLt
      have hbounds : k ≤ x ∧ x ≤ 3 * k := by split_ifs at hv <;> exact ⟨by omega, by omega⟩
      exact ⟨⟨x - k, by omega⟩, by dsimp; omega⟩
    · subst hi
      have hi_lt := i.isLt
      by_cases hi0 : i.val = 0
      · exact ⟨⟨0, by omega⟩, by rw [inducedWeight_oddPathLabeling hk]; simp [hi0]⟩
      · by_cases hi1 : i.val = 1
        · refine ⟨⟨2 * k, by omega⟩, ?_⟩
          rw [inducedWeight_oddPathLabeling hk, hi1]
          dsimp
          split_ifs <;> omega
        · refine ⟨⟨2 * k + 1 - i.val, by omega⟩, ?_⟩
          rw [inducedWeight_oddPathLabeling hk]
          dsimp
          split_ifs <;> omega

/-- Every odd-order path graph `P_{2k+1}` with `1 ≤ k` is antimagic. -/
theorem isAntimagic_pathGraph_odd {k : ℕ} (hk : 1 ≤ k) : (pathGraph (2 * k + 1)).IsAntimagic :=
  (isArithmeticAntimagic_pathGraph_odd hk).isAntimagic

private lemma fin_odd_one_val {k : ℕ} (hk : 1 ≤ k) : (1 : Fin (2 * k + 1)).val = 1 := by
  rw [Fin.val_one']
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_odd_sub_one_val {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (v - 1).val = if v.val = 0 then 2 * k else v.val - 1 := by
  have hcancel : (v - 1) + 1 = v := sub_add_cancel v 1
  have hval := congrArg Fin.val hcancel
  rw [Fin.val_add, fin_odd_one_val hk] at hval
  have hv_lt := v.isLt
  have hsub_lt := (v - 1).isLt
  by_cases htop : (v - 1).val + 1 = 2 * k + 1
  · rw [htop, Nat.mod_self] at hval
    have hv0 : v.val = 0 := hval.symm
    simp [hv0]; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hval
    have hvne : v.val ≠ 0 := by omega
    simp [hvne]; omega

private lemma fin_odd_add_one_val {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (v + 1).val = if v.val = 2 * k then 0 else v.val + 1 := by
  rw [Fin.val_add, fin_odd_one_val hk]
  have hv_lt := v.isLt
  split_ifs with hv2k
  · rw [hv2k, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma cycleGraph_odd_adj_iff {k : ℕ} (hk : 1 ≤ k) {u v : Fin (2 * k + 1)} :
    (cycleGraph (2 * k + 1)).Adj u v ↔ u = v + 1 ∨ v = u + 1 := by
  rw [cycleGraph_adj']
  have h1 : ∀ x y : Fin (2 * k + 1), (x - y).val = 1 ↔ x = y + 1 := fun x y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hxy : x - y = 1 := Fin.ext (h.trans (fin_odd_one_val hk).symm)
      calc x = x - y + y := (sub_add_cancel x y).symm
        _ = 1 + y := by rw [hxy]
        _ = y + 1 := add_comm 1 y
    · subst h; rw [add_sub_cancel_left, fin_odd_one_val hk]
  rw [h1 u v, h1 v u]

private lemma cycleGraph_odd_not_both {k : ℕ} (hk : 1 ≤ k) {u v : Fin (2 * k + 1)}
    (h1 : v = u + 1) (h2 : u = v + 1) : False := by
  have h2u : u = u + 1 + 1 := h2.trans (by rw [h1])
  have hu := u.isLt
  have hv1 := fin_odd_add_one_val hk u
  have hv2 := fin_odd_add_one_val hk (u + 1)
  have heq : (u + 1 + 1).val = u.val := congrArg Fin.val h2u.symm
  rw [hv2, hv1] at heq
  split_ifs at heq <;> omega

private def cycleEdgeIdx {k : ℕ} (x y : Fin (2 * k + 1)) : Fin (2 * k + 1) :=
  if y = x + 1 then x else y

private lemma cycleEdgeIdx_symm {k : ℕ} (hk : 1 ≤ k) {x y : Fin (2 * k + 1)}
    (hxy : (cycleGraph (2 * k + 1)).Adj x y) :
    cycleEdgeIdx y x = cycleEdgeIdx x y := by
  dsimp [cycleEdgeIdx]
  rcases (cycleGraph_odd_adj_iff hk).mp hxy with rfl | rfl
  · have hnot : ¬ (y = y + 1 + 1) := fun h ↦ cycleGraph_odd_not_both hk rfl h
    simp [hnot]
  · have hnot : ¬ (x = x + 1 + 1) := fun h ↦ cycleGraph_odd_not_both hk rfl h
    simp [hnot]

private lemma cycleEdgeIdx_succ {k : ℕ} (_hk : 1 ≤ k) (j : Fin (2 * k + 1)) :
    cycleEdgeIdx j (j + 1) = j := by
  simp [cycleEdgeIdx]

private def oddCycleVal (k j : ℕ) : ℕ :=
  if j % 2 = 0 then j / 2 + 1 else k + 2 + j / 2

private noncomputable def oddCycleLabeling {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).EdgeLabeling ℕ :=
  EdgeLabeling.mk (fun x y _ ↦ oddCycleVal k (cycleEdgeIdx x y).val)
    (fun x y hxy ↦ by rw [cycleEdgeIdx_symm hk hxy])

private lemma oddCycleLabeling_apply {k : ℕ} (hk : 1 ≤ k) {x y : Fin (2 * k + 1)}
    (hxy : (cycleGraph (2 * k + 1)).Adj x y) :
    oddCycleLabeling hk ⟨s(x, y), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr hxy⟩ =
      oddCycleVal k (cycleEdgeIdx x y).val := rfl

private lemma cycleGraph_odd_adj_succ {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).Adj j (j + 1) :=
  (cycleGraph_odd_adj_iff hk).mpr (Or.inr rfl)

private noncomputable def cycleEdgeEquiv {k : ℕ} (hk : 1 ≤ k) :
    Fin (2 * k + 1) ≃ (cycleGraph (2 * k + 1)).edgeSet :=
  Equiv.ofBijective
    (fun j ↦ ⟨s(j, j + 1),
      (cycleGraph (2 * k + 1)).mem_edgeSet.mpr (cycleGraph_odd_adj_succ hk j)⟩)
    ⟨fun i j hij ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val hij : s(i, i + 1) = s(j, j + 1)) with
        ⟨h, _⟩ | ⟨h1, h2⟩
      · exact h
      · exact False.elim (cycleGraph_odd_not_both hk h2.symm h1),
     fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        rcases (cycleGraph_odd_adj_iff hk).mp ((cycleGraph (2 * k + 1)).mem_edgeSet.mp he) with
          rfl | rfl
        · exact ⟨b, Subtype.ext Sym2.eq_swap⟩
        · exact ⟨a, rfl⟩⟩

private lemma cycleGraph_odd_ncard_edges {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).edgeSet.ncard = 2 * k + 1 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (cycleEdgeEquiv hk), Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma isBijective_oddCycleLabeling {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).IsBijectiveEdgeLabeling (oddCycleLabeling hk) := by
  rw [isBijectiveEdgeLabeling_iff, cycleGraph_odd_ncard_edges hk]
  refine ⟨fun ⟨e, he⟩ _ ↦ ?_, fun ⟨e₁, he₁⟩ _ ⟨e₂, he₂⟩ _ heq ↦ ?_, fun c hc ↦ ?_⟩
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : (cycleGraph (2 * k + 1)).Adj a b := (cycleGraph (2 * k + 1)).mem_edgeSet.mp he
      rw [oddCycleLabeling_apply hk hab]
      have hj := (cycleEdgeIdx a b).isLt
      dsimp [oddCycleVal]; split_ifs <;> exact ⟨by omega, by omega⟩
  · induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have hab₁ : (cycleGraph (2 * k + 1)).Adj a₁ b₁ :=
          (cycleGraph (2 * k + 1)).mem_edgeSet.mp he₁
        have hab₂ : (cycleGraph (2 * k + 1)).Adj a₂ b₂ :=
          (cycleGraph (2 * k + 1)).mem_edgeSet.mp he₂
        rw [oddCycleLabeling_apply hk hab₁, oddCycleLabeling_apply hk hab₂] at heq
        have hj₁ := (cycleEdgeIdx a₁ b₁).isLt
        have hj₂ := (cycleEdgeIdx a₂ b₂).isLt
        have hidx : cycleEdgeIdx a₁ b₁ = cycleEdgeIdx a₂ b₂ := by
          apply Fin.ext; dsimp [oddCycleVal] at heq; split_ifs at heq <;> omega
        have hedge : ∀ (x y : Fin (2 * k + 1)), (cycleGraph (2 * k + 1)).Adj x y →
            s(x, y) = s(cycleEdgeIdx x y, cycleEdgeIdx x y + 1) := fun x y hxy ↦ by
          rcases (cycleGraph_odd_adj_iff hk).mp hxy with rfl | rfl
          · rw [cycleEdgeIdx_symm hk hxy.symm, cycleEdgeIdx_succ hk]; exact Sym2.eq_swap
          · rw [cycleEdgeIdx_succ hk]
        exact Subtype.ext ((hedge a₁ b₁ hab₁).trans (by rw [hidx, ← hedge a₂ b₂ hab₂]))
  · obtain ⟨hc1, hc2k⟩ := hc
    let jval : ℕ := if c ≤ k + 1 then 2 * (c - 1) else 2 * (c - k - 2) + 1
    have hj_lt : jval < 2 * k + 1 := by dsimp [jval]; split_ifs <;> omega
    let j : Fin (2 * k + 1) := ⟨jval, hj_lt⟩
    have hadj := cycleGraph_odd_adj_succ hk j
    refine ⟨⟨s(j, j + 1), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr hadj⟩, Set.mem_univ _, ?_⟩
    rw [oddCycleLabeling_apply hk hadj, cycleEdgeIdx_succ hk]
    dsimp [oddCycleVal, j, jval]
    split_ifs <;> omega

private lemma inducedWeight_oddCycleLabeling {k : ℕ} (hk : 1 ≤ k) (v : Fin (2 * k + 1)) :
    (cycleGraph (2 * k + 1)).inducedWeight (oddCycleLabeling hk) v = k + 2 + v.val := by
  rw [inducedWeight_def]
  have h1 : (cycleGraph (2 * k + 1)).Adj (v - 1) v := by
    simpa [sub_add_cancel] using cycleGraph_odd_adj_succ hk (v - 1)
  have h2 : (cycleGraph (2 * k + 1)).Adj v (v + 1) := cycleGraph_odd_adj_succ hk v
  let e1 : (cycleGraph (2 * k + 1)).edgeSet :=
    ⟨s(v - 1, v), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr h1⟩
  let e2 : (cycleGraph (2 * k + 1)).edgeSet :=
    ⟨s(v, v + 1), (cycleGraph (2 * k + 1)).mem_edgeSet.mpr h2⟩
  have he12 : e1 ≠ e2 := fun h ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h : s(v - 1, v) = s(v, v + 1)) with
      ⟨ha, _⟩ | ⟨ha, _⟩
    · have hval := congrArg Fin.val ha
      rw [fin_odd_sub_one_val hk v] at hval
      have := v.isLt; split_ifs at hval <;> omega
    · exact cycleGraph_odd_not_both hk (sub_add_cancel v 1).symm ha
  have hset : (Set.toFinite {e : (cycleGraph (2 * k + 1)).edgeSet |
      e.val ∈ (cycleGraph (2 * k + 1)).incidenceSet v}).toFinset = {e1, e2} := by
    ext e
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp he.2
      have hvw : (cycleGraph (2 * k + 1)).Adj v w :=
        (cycleGraph (2 * k + 1)).mem_edgeSet.mp (hw ▸ e.property)
      rcases (cycleGraph_odd_adj_iff hk).mp hvw with hvw' | hvw'
      · have hw' : w = v - 1 := by rw [hvw', add_sub_cancel_right]
        exact Or.inl (Subtype.ext (hw.trans (by rw [hw', Sym2.eq_swap])))
      · exact Or.inr (Subtype.ext (hw.trans (by rw [hvw'])))
    · rcases he with rfl | rfl
      · exact ⟨e1.property, Sym2.mem_mk_right (v - 1) v⟩
      · exact ⟨e2.property, Sym2.mem_mk_left v (v + 1)⟩
  rw [hset, Finset.sum_pair
    (f := (oddCycleLabeling hk : (cycleGraph (2 * k + 1)).edgeSet → ℕ)) he12]
  change oddCycleLabeling hk e1 + oddCycleLabeling hk e2 = k + 2 + v.val
  rw [oddCycleLabeling_apply hk h1, oddCycleLabeling_apply hk h2]
  have hidx1 : cycleEdgeIdx (v - 1) v = v - 1 := by simp [cycleEdgeIdx, sub_add_cancel]
  have hidx2 : cycleEdgeIdx v (v + 1) = v := cycleEdgeIdx_succ hk v
  rw [hidx1, hidx2, fin_odd_sub_one_val hk v]
  have hv_lt := v.isLt
  dsimp [oddCycleVal]
  split_ifs <;> omega

/-- **Bodendiek–Walther (1998) odd-cycle theorem**: every odd-order cycle graph `C_{2k+1}` with
`1 ≤ k` is `(k + 2, 1)`-antimagic. -/
theorem isArithmeticAntimagic_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).IsArithmeticAntimagic (k + 2) 1 := by
  refine ⟨oddCycleLabeling hk, ⟨isBijective_oddCycleLabeling hk, fun u v huv ↦ ?_⟩, ?_⟩
  · rw [inducedWeight_oddCycleLabeling hk u, inducedWeight_oddCycleLabeling hk v] at huv
    exact Fin.ext (by omega)
  · have hcard : Nat.card (Fin (2 * k + 1)) = 2 * k + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [hcard]
    ext x
    simp only [mem_weightSet_iff, inducedWeight_oddCycleLabeling hk, Set.mem_range, mul_one]

/-- Every odd-order cycle graph `C_{2k+1}` with `1 ≤ k` is antimagic. -/
theorem isAntimagic_cycleGraph_odd {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).IsAntimagic :=
  (isArithmeticAntimagic_cycleGraph_odd hk).isAntimagic

/-- Concrete `(1, 1)`-antimagic witness: `P_3` (`pathGraph 3`) is `(1, 1)`-antimagic. -/
theorem isArithmeticAntimagic_pathGraph_three : (pathGraph 3).IsArithmeticAntimagic 1 1 :=
  isArithmeticAntimagic_pathGraph_odd (k := 1) le_rfl

/-- Concrete `(3, 1)`-antimagic witness: `C_3` (`cycleGraph 3`) is `(3, 1)`-antimagic. -/
theorem isArithmeticAntimagic_cycleGraph_three : (cycleGraph 3).IsArithmeticAntimagic 3 1 :=
  isArithmeticAntimagic_cycleGraph_odd (k := 1) le_rfl

private noncomputable def pathFourAntimagicLabeling : (pathGraph 4).EdgeLabeling ℕ :=
  pathMinLabeling 3 fun j ↦ if j = 0 then 1 else if j = 1 then 3 else 2

private lemma isBijective_pathFourAntimagicLabeling :
    (pathGraph 4).IsBijectiveEdgeLabeling pathFourAntimagicLabeling :=
  isBijective_pathMinLabeling
    (fun j _ ↦ by split_ifs <;> exact ⟨by omega, by omega⟩)
    (fun i j hi hj heq ↦ by split_ifs at heq <;> omega)
    (fun c hc1 hc3 ↦ by
      rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩)

private lemma inducedWeight_pathFourAntimagicLabeling (v : Fin 4) :
    (pathGraph 4).inducedWeight pathFourAntimagicLabeling v =
      if v.val = 0 then 1 else if v.val = 1 then 4 else if v.val = 2 then 5 else 2 := by
  rw [inducedWeight_pathGraph_succ (by decide) pathFourAntimagicLabeling v]
  fin_cases v <;> rfl

/-- The path graph `P_4` (`pathGraph 4`) is antimagic (realized by edge labels `1, 3, 2` along
`0 - 1 - 2 - 3`, giving distinct vertex weights `1, 4, 5, 2`). -/
private theorem isAntimagic_pathGraph_four : (pathGraph 4).IsAntimagic := by
  refine ⟨pathFourAntimagicLabeling, isBijective_pathFourAntimagicLabeling, fun u v huv ↦ ?_⟩
  rw [inducedWeight_pathFourAntimagicLabeling u, inducedWeight_pathFourAntimagicLabeling v] at huv
  fin_cases u <;> fin_cases v <;> first | rfl | (exfalso; revert huv; decide)

/-- **Separation of `IsAntimagic` from arithmetic antimagicness on `P_4`**: for all `a, d : ℕ`,
`pathGraph 4` is not `(a, d)`-antimagic. -/
theorem not_isArithmeticAntimagic_pathGraph_four (a d : ℕ) :
    ¬ (pathGraph 4).IsArithmeticAntimagic a d := by
  intro h
  have hnoIso : ∀ v : Fin 4, ∃ w : Fin 4, (pathGraph 4).Adj v w := by
    intro v; fin_cases v
    · exact ⟨1, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
  have hcard : Nat.card (Fin 4) = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hedges : (pathGraph 4).edgeSet.ncard = 3 := pathGraph_succ_ncard_edges 3
  have ha : 1 ≤ a := h.one_le_first_of_forall_exists_adj hnoIso
  have hd : 1 ≤ d := h.one_le_step_of_two_le_card (by omega)
  have heq := h.two_mul_card_verts_eq
  rw [hcard, hedges] at heq
  omega

/-- Concrete separation witness: there exists a finite antimagic graph (`pathGraph 4`) that is
not `(a, d)`-antimagic for any `a, d : ℕ`. -/
theorem exists_isAntimagic_not_isArithmeticAntimagic :
    ∃ G : SimpleGraph (Fin 4), G.IsAntimagic ∧ ∀ a d : ℕ, ¬ G.IsArithmeticAntimagic a d :=
  ⟨pathGraph 4, isAntimagic_pathGraph_four, not_isArithmeticAntimagic_pathGraph_four⟩

end OddPathsAndCycles

end SimpleGraph
