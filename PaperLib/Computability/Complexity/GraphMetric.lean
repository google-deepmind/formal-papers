module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Graph Connectivity, Universal Vertices, and Metric Invariants

Formalizes deterministic polynomial-time algorithms (`Computability.ComputableInPolyTime`,
`Computability.InP`) on finite simple graphs (`SimpleGraph.FinGraph`, `SimpleGraph.encodeFinGraph`)
by composing `ArrayMachine` combinators (`iterate_unary`, `exists_lt`, `forall_lt`, `count_lt`,
`build_bool_list`, `computableInPolyTime_isqrt_unary`, `computableInPolyTime_list_getD`, etc.):

1. **Basic graph primitives and universal vertices**: polynomial-time vertex-count extraction,
   adjacency-matrix lookup (`Computability.finGraphAdjBool`), graph complementation, and
   universal-vertex detection (`Computability.finGraphHasUniversalBool`) with its `radius = 1`
   equivalence (`Computability.hasUniversal_iff_radius_eq_one` for `2 ≤ I.1`) and
   `ediam = 1 → radius = 1` (`Computability.radius_eq_one_of_ediam_eq_one`).
2. **Connectivity in $\mathrm{P}$**: bounded breadth-first reachability from vertex `0` via
   `Computability.iterUnary` (`Computability.finGraphConnInit`, `Computability.finGraphConnStep`),
   deciding `I.2.Connected` (`Computability.finGraphIsConnectedBool`,
   `Computability.inP_connected_finGraph`).
3. **Diameter $\le 2$ and all-pairs shortest-path metrics in $\mathrm{P}$**: common-neighbor
   characterization of `I.2.ediam ≤ 2` (`Computability.finGraphEdiamLeTwoBool`), exact all-pairs
   bounded reachability matrices (`Computability.finGraphReachMatrix`), polynomial-time
   decidability of `I.2.edist u v ≤ k` (`Computability.finGraphEdistLeBool`), polynomial-time
   computability of `I.2.diam` and `I.2.radius.toNat`, and $\mathrm{P}$ membership for
   self-centeredness (`{I | I.2.radius = I.2.ediam}`), `{I | I.2.ediam = t}`, and
   `{I | I.2.radius = t}`, with concrete witnesses on `K_2`, `⊥ : SimpleGraph (Fin 2)`,
   `SimpleGraph.pathGraph 4`, and `SimpleGraph.cycleGraph 5`.

## Main declarations

- **Graph primitives & universal vertices**:
  `Computability.computableInPolyTime_numVertices_finGraph`, `Computability.finGraphAdjBool`,
  `Computability.finGraphAdjBool_eq_true_iff`, `Computability.computableInPolyTime_adj_finGraph`,
  `Computability.computableInPolyTime_compl_finGraph`, `Computability.finGraphHasUniversalBool`,
  `Computability.finGraphHasUniversalBool_eq_true_iff`,
  `Computability.computableInPolyTime_hasUniversal_finGraph`,
  `Computability.hasUniversal_iff_radius_eq_one`, `Computability.radius_eq_one_of_ediam_eq_one`.
- **Connectivity in $\mathrm{P}$**: `Computability.finGraphConnInit`,
  `Computability.finGraphConnStep`, `Computability.finGraphIsConnectedBool`,
  `Computability.getD_iterUnary_finGraphConnStep_eq_true_iff`,
  `Computability.finGraphIsConnectedBool_eq_true_iff`,
  `Computability.computableInPolyTime_isConnected_finGraph`,
  `Computability.inP_connected_finGraph`.
- **Diameter $\le 2$, APSP matrix, `diam`, and `radius` in $\mathrm{P}$**:
  `Computability.finGraphEdiamLeTwoBool`, `Computability.finGraphEdiamLeTwoBool_eq_true_iff`,
  `Computability.computableInPolyTime_ediam_le_two_finGraph`,
  `Computability.inP_ediam_le_two_finGraph`, `Computability.finGraphReachInit`,
  `Computability.finGraphReachStep`, `Computability.finGraphReachMatrix`,
  `Computability.length_finGraphReachMatrix`, `Computability.getD_finGraphReachMatrix_eq_true_iff`,
  `Computability.computableInPolyTime_reachMatrix_finGraph`, `Computability.finGraphEdistLeBool`,
  `Computability.finGraphEdistLeBool_eq_true_iff`,
  `Computability.computableInPolyTime_edist_le_finGraph`,
  `Computability.finGraphAllPairsWithinBool`, `Computability.finGraphExistsEccentLeBool`,
  `Computability.computableInPolyTime_diam_finGraph`,
  `Computability.computableInPolyTime_radius_finGraph`, `Computability.inP_selfCentered_finGraph`,
  `Computability.inP_ediam_eq_finGraph`, `Computability.inP_radius_eq_finGraph`.
- **Concrete witnesses**: `Computability.topFinTwo_mem_connected`,
  `Computability.botFinTwo_not_mem_connected`, `Computability.topFinTwo_hasUniversal`,
  `Computability.topFinOne_hasUniversal_radius_ne_one`, `Computability.pathGraphFour_mem_connected`,
  `Computability.pathGraphFour_ediam_eq_three`, `Computability.pathGraphFour_radius_eq_two`,
  `Computability.pathGraphFour_not_ediam_le_two`, `Computability.pathGraphFour_not_selfCentered`,
  `Computability.cycleGraphFive_mem_connected`, `Computability.cycleGraphFive_ediam_eq_two`,
  `Computability.cycleGraphFive_radius_eq_two`, `Computability.cycleGraphFive_mem_ediam_le_two`,
  `Computability.cycleGraphFive_mem_selfCentered`, `Computability.cycleGraphFive_not_hasUniversal`,
  `Computability.botFinTwo_not_ediam_le_two`, `Computability.botFinTwo_not_mem_ediam_eq_two`,
  `Computability.botFinTwo_not_mem_radius_eq_two`.

## References

* Subramanian Arumugam, Suresh Manjanath Hegde, Shashanka Kulamarva, *An improved upper bound
  for the domination number of a graph*, arXiv:2401.02765 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Local Combinators and `encodeFinGraph` Indexing Helpers -/

private lemma of_encode_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (i.val * I.1 + j.val) false =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma getD_map_range_lt {n : ℕ} {f : ℕ → Bool} {k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k false = f k := by
  have hlen : k < ((List.range n).map f).length := by simp [hk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
    List.getElem_map, List.getElem_range]

/-! ### Section 2: Basic `FinGraph` Primitives and Universal Vertices -/

/-- Extracting the vertex count `I.1 : ℕ` (in unary) from `I : SimpleGraph.FinGraph` via
`Nat.sqrt` on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Totalized Boolean adjacency test on `I : SimpleGraph.FinGraph` and vertex indices `u v : ℕ`,
returning `true` iff `u < I.1`, `v < I.1`, and `I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩`. -/
noncomputable def finGraphAdjBool (I : SimpleGraph.FinGraph) (u v : ℕ) : Bool :=
  let _ := Classical.decRel I.2.Adj
  if h : u < I.1 ∧ v < I.1 then decide (I.2.Adj ⟨u, h.1⟩ ⟨v, h.2⟩) else false

/-- Definitional unfolding of `Computability.finGraphAdjBool`. -/
lemma finGraphAdjBool_def (I : SimpleGraph.FinGraph) (u v : ℕ) :
    finGraphAdjBool I u v =
      (let _ := Classical.decRel I.2.Adj
       if h : u < I.1 ∧ v < I.1 then decide (I.2.Adj ⟨u, h.1⟩ ⟨v, h.2⟩) else false) := rfl

/-- Exact characterization of `Computability.finGraphAdjBool I u v = true`. -/
@[simp, grind =]
lemma finGraphAdjBool_eq_true_iff (I : SimpleGraph.FinGraph) (u v : ℕ) :
    finGraphAdjBool I u v = true ↔
      ∃ (hu : u < I.1) (hv : v < I.1), I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  dsimp only [finGraphAdjBool]
  split_ifs with h
  · exact ⟨fun hd ↦ ⟨h.1, h.2, of_decide_eq_true hd⟩, fun ⟨_, _, hadj⟩ ↦ decide_eq_true hadj⟩
  · exact ⟨fun hf ↦ False.elim hf, fun ⟨hu, hv, _⟩ ↦ (h ⟨hu, hv⟩).elim⟩

/-- Adjacency lookup `finGraphAdjBool q.1 q.2.1 q.2.2` is computable in polynomial time under
`encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)`. -/
theorem computableInPolyTime_adj_finGraph :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q ↦ finGraphAdjBool q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph (encodeProdList unaryUnit unaryUnit)
  have hG : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2) := psnd.comp psnd
  refine (((plt hu hN).and (plt hv hN)).and (pgetD hG (padd (pmul hu hN) hv))).of_eq
    fun ⟨I, u, v⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, finGraphAdjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨hu', hv'⟩, hget⟩
    have hentry := encodeFinGraph_getD_entry I ⟨u, hu'⟩ ⟨v, hv'⟩
    change (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = _ at hentry
    rw [hentry] at hget
    let _ := Classical.decRel I.2.Adj
    exact ⟨hu', hv', of_decide_eq_true hget⟩
  · rintro ⟨hu', hv', hadj⟩
    have hentry := encodeFinGraph_getD_entry I ⟨u, hu'⟩ ⟨v, hv'⟩
    change (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = _ at hentry
    let _ := Classical.decRel I.2.Adj
    exact ⟨⟨hu', hv'⟩, hentry ▸ decide_eq_true hadj⟩

/-- Graph complementation `I ↦ ⟨I.1, I.2ᶜ⟩` on `SimpleGraph.FinGraph` is computable in
polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_compl_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (fun I ↦ ⟨I.1, I.2ᶜ⟩) := by
  have hN0 := computableInPolyTime_numVertices_finGraph
  have hN := (pfst (eb := unaryUnit)).comp hN0
  have hu := pdiv psnd hN
  have hv := pmod psnd hN
  have hadj := (pfst.prodMk (hu.prodMk hv)).comp computableInPolyTime_adj_finGraph
  refine of_encode_eq ((pmul hN0 hN0).build_bool_list ((peq hu hv).not.and hadj.not)) fun I ↦ ?_
  refine List.ext_getElem
      (by simp only [SimpleGraph.length_encodeFinGraph, List.length_map, List.length_range])
      fun k hk1 _ ↦ ?_
  have hk0 : k < (SimpleGraph.encodeFinGraph ⟨I.1, I.2ᶜ⟩).length := hk1
  rw [SimpleGraph.length_encodeFinGraph] at hk1
  have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hk1
  have hu_lt : k / I.1 < I.1 := Nat.div_lt_of_lt_mul hk1
  have hv_lt : k % I.1 < I.1 := Nat.mod_lt k hpos
  let u : Fin I.1 := ⟨k / I.1, hu_lt⟩
  let v : Fin I.1 := ⟨k % I.1, hv_lt⟩
  have hmul : u.val * I.1 + v.val = k := by
    dsimp only [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget : (SimpleGraph.encodeFinGraph ⟨I.1, I.2ᶜ⟩)[k]'hk0 =
      (SimpleGraph.encodeFinGraph ⟨I.1, I.2ᶜ⟩).getD (u.val * I.1 + v.val) false := by
    rw [hmul, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0, Option.getD_some]
  rw [hget, encodeFinGraph_getD_entry ⟨I.1, I.2ᶜ⟩ u v]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  classical
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    SimpleGraph.compl_adj, ne_eq, Fin.ext_iff, u, v, Function.comp_apply]
  constructor
  · rintro ⟨hne, hnadj⟩
    refine ⟨hne, Bool.eq_false_iff.mpr fun htru ↦ ?_⟩
    obtain ⟨_, _, hadj⟩ := (finGraphAdjBool_eq_true_iff I (k / I.1) (k % I.1)).mp htru
    exact hnadj (by convert hadj)
  · rintro ⟨hne, hfalse⟩
    refine ⟨hne, fun hadj ↦ ?_⟩
    have htru := (finGraphAdjBool_eq_true_iff I (k / I.1) (k % I.1)).mpr ⟨hu_lt, hv_lt, hadj⟩
    exact Bool.noConfusion (hfalse.symm.trans htru)

/-- Boolean decision procedure checking whether `I : SimpleGraph.FinGraph` contains a universal
vertex (`∃ u : Fin I.1, I.2.IsUniversal u`). -/
noncomputable def finGraphHasUniversalBool (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).any fun u ↦
    (List.range I.1).all fun v ↦ decide (u = v) || finGraphAdjBool I u v

/-- Definitional unfolding of `Computability.finGraphHasUniversalBool`. -/
lemma finGraphHasUniversalBool_def (I : SimpleGraph.FinGraph) :
    finGraphHasUniversalBool I =
      (List.range I.1).any fun u ↦
        (List.range I.1).all fun v ↦ decide (u = v) || finGraphAdjBool I u v := rfl

/-- Exact characterization: `finGraphHasUniversalBool I = true` iff `I.2` has a universal vertex. -/
@[simp, grind =]
theorem finGraphHasUniversalBool_eq_true_iff (I : SimpleGraph.FinGraph) :
    finGraphHasUniversalBool I = true ↔ ∃ u : Fin I.1, I.2.IsUniversal u := by
  simp only [finGraphHasUniversalBool, List.any_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq, finGraphAdjBool_eq_true_iff]
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨⟨u, hu⟩, fun v hne ↦ ?_⟩
    rcases hall v.val v.isLt with heq | ⟨_, _, hadj⟩
    · exact (hne (Fin.ext heq)).elim
    · exact hadj
  · rintro ⟨u, hu⟩
    refine ⟨u.val, u.isLt, fun v hv ↦ ?_⟩
    by_cases heq : u.val = v
    · exact Or.inl heq
    · exact Or.inr ⟨u.isLt, hv, hu (fun h ↦ heq (congrArg Fin.val h))⟩

/-- Deciding the existence of a universal vertex in `I : SimpleGraph.FinGraph` is computable in
polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_hasUniversal_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool finGraphHasUniversalBool := by
  let enc2 := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
  have hI2 : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hadj := (hI2.prodMk (hu2.prodMk psnd)).comp computableInPolyTime_adj_finGraph
  have hinner := (pfst.comp computableInPolyTime_numVertices_finGraph).forall_lt
    ((peq hu2 psnd).or hadj)
  exact (computableInPolyTime_numVertices_finGraph.exists_lt hinner).of_eq fun _ ↦ rfl

/-- On any `I : SimpleGraph.FinGraph` with at least two vertices (`2 ≤ I.1`), `I.2.radius = 1`
if and only if `I.2` possesses a universal vertex. -/
theorem hasUniversal_iff_radius_eq_one {I : SimpleGraph.FinGraph} (hI : 2 ≤ I.1) :
    I.2.radius = 1 ↔ ∃ u : Fin I.1, I.2.IsUniversal u := by
  have : Nontrivial (Fin I.1) := Fin.nontrivial_iff_two_le.mpr hI
  constructor
  · intro hr
    obtain ⟨u, hu⟩ := I.2.exists_eccent_eq_radius
    rw [hr, I.2.eccent_eq_one_iff] at hu
    exact ⟨u, fun _ hne ↦ hu _ hne⟩
  · rintro ⟨u, hu⟩
    exact le_antisymm
      (I.2.radius_le_eccent.trans_eq ((I.2.eccent_eq_one_iff u).mpr fun _ hne ↦ hu hne))
      (Order.one_le_iff_ne_zero.mpr I.2.radius_ne_zero_of_nontrivial)

/-- Any `I : SimpleGraph.FinGraph` of extended diameter `1` has extended radius `1`. -/
theorem radius_eq_one_of_ediam_eq_one (I : SimpleGraph.FinGraph) (h : I.2.ediam = 1) :
    I.2.radius = 1 := by
  have : Nontrivial (Fin I.1) :=
    SimpleGraph.nontrivial_of_ediam_ne_zero (h ▸ one_ne_zero)
  exact le_antisymm (I.2.radius_le_ediam.trans_eq h)
    (Order.one_le_iff_ne_zero.mpr I.2.radius_ne_zero_of_nontrivial)

/-! ### Section 3: Walk-Step Metric Helpers (Private) -/

private lemma walk_split_last {V : Type*} {G : SimpleGraph V} {k : ℕ} :
    ∀ {v u : V} (r : G.Walk v u), r.length = k + 1 →
      ∃ w : V, G.edist u w ≤ k ∧ G.Adj w v
  | _, _, .nil, h => by cases h
  | _, _, .cons hadj q, h =>
    ⟨_, q.reverse.edist_le.trans_eq (by
      rw [SimpleGraph.Walk.length_reverse]
      rw [SimpleGraph.Walk.length_cons] at h
      exact_mod_cast (by omega : q.length = k)), hadj.symm⟩

private lemma edist_le_succ_iff {V : Type*} (G : SimpleGraph V) (u v : V) (k : ℕ) :
    G.edist u v ≤ ((k + 1 : ℕ) : ℕ∞) ↔ G.edist u v ≤ k ∨ ∃ w : V, G.edist u w ≤ k ∧ G.Adj w v := by
  constructor
  · intro h
    rcases le_or_gt (G.edist u v) (k : ℕ∞) with hle | hgt
    · exact Or.inl hle
    · have heq : G.edist u v = ((k + 1 : ℕ) : ℕ∞) :=
        le_antisymm h (by simpa using Order.add_one_le_of_lt hgt)
      obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe heq
      exact Or.inr (walk_split_last p.reverse (by simp [hp]))
  · rintro (hle | ⟨w, huw, hwv⟩)
    · exact hle.trans (Nat.cast_le.mpr (Nat.le_succ k))
    · calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
        _ ≤ (k : ℕ∞) + 1 := add_le_add huw (SimpleGraph.edist_eq_one_iff_adj.mpr hwv).le
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma edist_lt_card_of_reachable {V : Type*} [Fintype V] {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) : G.edist u v < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  rw [← hr.coe_dist_eq_edist, ← hlen, Nat.cast_lt]
  exact hp.length_lt

/-! ### Section 4: Graph Connectivity in $\mathrm{P}$ via `iterUnary` -/

/-- Initial reachability state from vertex `0` for `I : SimpleGraph.FinGraph`: a length-`I.1`
Boolean list marking vertex `0` as `true` and all other indices `< I.1` as `false`. -/
def finGraphConnInit (I : SimpleGraph.FinGraph) : List Bool :=
  (List.range I.1).map fun i ↦ decide (i = 0)

/-- Definitional unfolding of `Computability.finGraphConnInit`. -/
lemma finGraphConnInit_def (I : SimpleGraph.FinGraph) :
    finGraphConnInit I = (List.range I.1).map fun i ↦ decide (i = 0) := rfl

@[simp, grind =] lemma length_finGraphConnInit (I : SimpleGraph.FinGraph) :
    (finGraphConnInit I).length = I.1 := by simp [finGraphConnInit]

@[grind =] lemma getD_finGraphConnInit {I : SimpleGraph.FinGraph} {v : ℕ} (hv : v < I.1) :
    (finGraphConnInit I).getD v false = decide (v = 0) := getD_map_range_lt hv

/-- One breadth-first reachability step updating `state : List Bool` on `I : SimpleGraph.FinGraph`:
entry `v < I.1` becomes `state[v] || ∃ u < I.1, state[u] && finGraphAdjBool I u v`. -/
noncomputable def finGraphConnStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : List Bool :=
  (List.range p.1.1.1).map fun v ↦
    p.2.getD v false ||
      (List.range p.1.1.1).any fun u ↦ p.2.getD u false && finGraphAdjBool p.1.1 u v

/-- Definitional unfolding of `Computability.finGraphConnStep`. -/
lemma finGraphConnStep_def (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    finGraphConnStep p =
      (List.range p.1.1.1).map fun v ↦
        p.2.getD v false ||
          (List.range p.1.1.1).any fun u ↦ p.2.getD u false && finGraphAdjBool p.1.1 u v := rfl

@[simp, grind =] lemma length_finGraphConnStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    (finGraphConnStep p).length = p.1.1.1 := by simp [finGraphConnStep]

@[grind =] lemma getD_finGraphConnStep {I : SimpleGraph.FinGraph} (k : ℕ)
    (state : List Bool) {v : ℕ} (hv : v < I.1) :
    (finGraphConnStep ((I, k), state)).getD v false =
      (state.getD v false ||
        (List.range I.1).any fun u ↦ state.getD u false && finGraphAdjBool I u v) :=
  getD_map_range_lt hv

private lemma length_iterUnary_finGraphConnStep (I : SimpleGraph.FinGraph) (k : ℕ) :
    (iterUnary finGraphConnStep finGraphConnInit I k).length = I.1 := by
  cases k with | zero => simp [iterUnary_zero] | succ k => simp [iterUnary_succ]

/-- Exact invariant for breadth-first reachability from vertex `0`: after `k` applications of
`finGraphConnStep`, entry `v < I.1` is `true` iff `I.2.edist ⟨0, hpos⟩ ⟨v, hv⟩ ≤ k`. -/
theorem getD_iterUnary_finGraphConnStep_eq_true_iff (I : SimpleGraph.FinGraph) (hpos : 0 < I.1)
    (k : ℕ) {v : ℕ} (hv : v < I.1) :
    (iterUnary finGraphConnStep finGraphConnInit I k).getD v false = true ↔
      I.2.edist ⟨0, hpos⟩ ⟨v, hv⟩ ≤ k := by
  induction k generalizing v with
  | zero =>
    rw [iterUnary_zero, getD_finGraphConnInit hv, decide_eq_true_eq, Nat.cast_zero,
      nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [iterUnary_succ, getD_finGraphConnStep k _ hv, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true, finGraphAdjBool_eq_true_iff]
    rw [edist_le_succ_iff]
    constructor
    · rintro (hv_k | ⟨u, hu, hu_k, _, _, hadj⟩)
      · exact Or.inl ((ih hv).mp hv_k)
      · exact Or.inr ⟨⟨u, hu⟩, (ih hu).mp hu_k, hadj⟩
    · rintro (hv_k | ⟨u, hu_k, hadj⟩)
      · exact Or.inl ((ih hv).mpr hv_k)
      · exact Or.inr ⟨u.val, u.isLt, (ih u.isLt).mpr hu_k, u.isLt, hv, hadj⟩

/-- Polynomial-time connectedness decider for `I : SimpleGraph.FinGraph`, checking `0 < I.1` and
that `I.1` breadth-first steps from vertex `0` reach every vertex `v < I.1`. -/
noncomputable def finGraphIsConnectedBool (I : SimpleGraph.FinGraph) : Bool :=
  decide (0 < I.1) &&
    (List.range I.1).all fun v ↦
      (iterUnary finGraphConnStep finGraphConnInit I I.1).getD v false

/-- Definitional unfolding of `Computability.finGraphIsConnectedBool`. -/
lemma finGraphIsConnectedBool_def (I : SimpleGraph.FinGraph) :
    finGraphIsConnectedBool I =
      (decide (0 < I.1) &&
        (List.range I.1).all fun v ↦
          (iterUnary finGraphConnStep finGraphConnInit I I.1).getD v false) := rfl

/-- Exact soundness and completeness of `Computability.finGraphIsConnectedBool`. -/
@[simp, grind =]
theorem finGraphIsConnectedBool_eq_true_iff (I : SimpleGraph.FinGraph) :
    finGraphIsConnectedBool I = true ↔ I.2.Connected := by
  simp only [finGraphIsConnectedBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hpos, hall⟩
    have hreach : ∀ v : Fin I.1, I.2.Reachable ⟨0, hpos⟩ v := fun v ↦ by
      have hed := (getD_iterUnary_finGraphConnStep_eq_true_iff I hpos I.1 v.isLt).mp
          (hall v.val v.isLt)
      exact SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
    have : Nonempty (Fin I.1) := ⟨⟨0, hpos⟩⟩
    exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩
  · intro hconn
    obtain ⟨w₀⟩ := hconn.nonempty
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) w₀.isLt
    refine ⟨hpos, fun v hv ↦ (getD_iterUnary_finGraphConnStep_eq_true_iff I hpos I.1 hv).mpr ?_⟩
    exact (edist_lt_card_of_reachable (hconn ⟨0, hpos⟩ ⟨v, hv⟩)).le.trans_eq (by simp)

/-- `finGraphIsConnectedBool` is computable in polynomial time under
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_isConnected_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool finGraphIsConnectedBool := by
  let encS := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
    (id : List Bool → List Bool)
  let encV := encodeProdList encS unaryUnit
  have hN0 := computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      finGraphConnInit :=
    (hN0.build_bool_list (peq psnd (pconst 0))).of_eq fun _ ↦ rfl
  have hI_S : ComputableInPolyTime encS SimpleGraph.encodeFinGraph (fun p ↦ p.1.1) := pfst.comp pfst
  have hN_S : ComputableInPolyTime encS unaryUnit (fun p ↦ p.1.1.1) := hI_S.comp hN0
  have hst_V : ComputableInPolyTime encV (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hadj_U := (((pfst.comp pfst).comp hI_S).prodMk
    ((psnd (ea := encV) (eb := unaryUnit)).prodMk
      (pfst.comp (psnd (ea := encS) (eb := unaryUnit))))).comp computableInPolyTime_adj_finGraph
  have hex_V := (pfst.comp hN_S).exists_lt ((pgetD (pfst.comp hst_V) psnd).and hadj_U)
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) finGraphConnStep :=
    hN_S.build_bool_list ((pgetD hst_V psnd).or hex_V)
  have hbfs := hN0.iterate_unary hinit hstep Polynomial.X fun I j _ ↦ by
    rw [length_iterUnary_finGraphConnStep, Polynomial.eval_X, SimpleGraph.length_encodeFinGraph]
    exact Nat.le_mul_self I.1
  have hpos := ((pconst 0).prodMk hN0).comp computableInPolyTime_lt_unary
  exact (hpos.and (hN0.forall_lt (pgetD (pfst.comp hbfs) psnd))).of_eq fun _ ↦ rfl

/-- Graph connectivity `{I : SimpleGraph.FinGraph | I.2.Connected}` belongs to
`InP SimpleGraph.encodeFinGraph`. -/
theorem inP_connected_finGraph :
    InP SimpleGraph.encodeFinGraph {I | I.2.Connected} :=
  inP_iff.mpr ⟨finGraphIsConnectedBool, fun I ↦ (finGraphIsConnectedBool_eq_true_iff I).symm,
    computableInPolyTime_isConnected_finGraph⟩

/-! ### Section 5: Diameter $\le 2$ and All-Pairs Bounded Reachability Matrix in $\mathrm{P}$ -/

/-- Boolean decider for `I.2.ediam ≤ 2`: verifies that every pair of vertices `u, v < I.1` satisfies
`u = v`, `I.2.Adj u v`, or admits a common neighbor `w < I.1`. -/
noncomputable def finGraphEdiamLeTwoBool (I : SimpleGraph.FinGraph) : Bool :=
  (List.range I.1).all fun u ↦
    (List.range I.1).all fun v ↦
      decide (u = v) || finGraphAdjBool I u v ||
        (List.range I.1).any fun w ↦ finGraphAdjBool I u w && finGraphAdjBool I v w

/-- Definitional unfolding of `Computability.finGraphEdiamLeTwoBool`. -/
lemma finGraphEdiamLeTwoBool_def (I : SimpleGraph.FinGraph) :
    finGraphEdiamLeTwoBool I =
      (List.range I.1).all fun u ↦
        (List.range I.1).all fun v ↦
          decide (u = v) || finGraphAdjBool I u v ||
            (List.range I.1).any fun w ↦ finGraphAdjBool I u w && finGraphAdjBool I v w := rfl

private lemma ediam_le_two_iff_commonNeighbors {V : Type*} (G : SimpleGraph V) :
    G.ediam ≤ 2 ↔ ∀ u v : V, u ≠ v → ¬ G.Adj u v → (G.commonNeighbors u v).Nonempty := by
  rw [SimpleGraph.ediam_le_iff]
  simp only [← not_lt, SimpleGraph.two_lt_edist_iff, ← Set.ne_empty_iff_nonempty]
  exact forall₂_congr fun _ _ ↦ by tauto

/-- Exact soundness and completeness of `Computability.finGraphEdiamLeTwoBool`. -/
@[simp, grind =]
theorem finGraphEdiamLeTwoBool_eq_true_iff (I : SimpleGraph.FinGraph) :
    finGraphEdiamLeTwoBool I = true ↔ I.2.ediam ≤ 2 := by
  rw [ediam_le_two_iff_commonNeighbors]
  simp only [finGraphEdiamLeTwoBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, finGraphAdjBool_eq_true_iff]
  constructor
  · intro hall u v hne hnadj
    rcases hall u.val u.isLt v.val v.isLt with
        (heq | ⟨_, _, hadj⟩) | ⟨w, hw, ⟨_, _, huw⟩, ⟨_, _, hvw⟩⟩
    · exact (hne (Fin.ext heq)).elim
    · exact (hnadj hadj).elim
    · exact ⟨⟨w, hw⟩, (SimpleGraph.mem_commonNeighbors I.2).mpr ⟨huw, hvw⟩⟩
  · intro h u hu v hv
    by_cases heq : u = v
    · exact Or.inl (Or.inl heq)
    · by_cases hadj : I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
      · exact Or.inl (Or.inr ⟨hu, hv, hadj⟩)
      · obtain ⟨w, hw⟩ := h ⟨u, hu⟩ ⟨v, hv⟩ (fun e ↦ heq (congrArg Fin.val e)) hadj
        obtain ⟨huw, hvw⟩ := (SimpleGraph.mem_commonNeighbors I.2).mp hw
        exact Or.inr ⟨w.val, w.isLt, ⟨hu, w.isLt, huw⟩, ⟨hv, w.isLt, hvw⟩⟩

/-- Deciding `I.2.ediam ≤ 2` is computable in polynomial time under
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_ediam_le_two_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool finGraphEdiamLeTwoBool := by
  let enc2 := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
  have hN0 := computableInPolyTime_numVertices_finGraph
  have hI2 : ComputableInPolyTime enc2 SimpleGraph.encodeFinGraph (fun q ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hadjUV := (hI2.prodMk (hu2.prodMk psnd)).comp computableInPolyTime_adj_finGraph
  have hadjUW := ((pfst.comp hI2).prodMk ((pfst.comp hu2).prodMk psnd)).comp
    computableInPolyTime_adj_finGraph
  have hadjVW := ((pfst.comp hI2).prodMk
    ((pfst.comp (psnd (ea := encodeProdList SimpleGraph.encodeFinGraph unaryUnit))).prodMk
      psnd)).comp computableInPolyTime_adj_finGraph
  have hcommon := (hI2.comp hN0).exists_lt (hadjUW.and hadjVW)
  have hinner := (pfst.comp hN0).forall_lt (((peq hu2 psnd).or hadjUV).or hcommon)
  exact (hN0.forall_lt hinner).of_eq fun _ ↦ rfl

/-- The decision language `{I : SimpleGraph.FinGraph | I.2.ediam ≤ 2}` belongs to
`InP SimpleGraph.encodeFinGraph`. -/
theorem inP_ediam_le_two_finGraph :
    InP SimpleGraph.encodeFinGraph {I | I.2.ediam ≤ 2} :=
  inP_iff.mpr ⟨finGraphEdiamLeTwoBool, fun I ↦ (finGraphEdiamLeTwoBool_eq_true_iff I).symm,
    computableInPolyTime_ediam_le_two_finGraph⟩

/-- Initial all-pairs `0`-step reachability matrix for `I : SimpleGraph.FinGraph`: row-major
`I.1 × I.1` Boolean list of the identity relation `u = v`. -/
def finGraphReachInit (I : SimpleGraph.FinGraph) : List Bool :=
  (List.range (I.1 * I.1)).map fun idx ↦ decide (idx / I.1 = idx % I.1)

/-- Definitional unfolding of `Computability.finGraphReachInit`. -/
lemma finGraphReachInit_def (I : SimpleGraph.FinGraph) :
    finGraphReachInit I =
      (List.range (I.1 * I.1)).map fun idx ↦ decide (idx / I.1 = idx % I.1) := rfl

@[simp, grind =] lemma length_finGraphReachInit (I : SimpleGraph.FinGraph) :
    (finGraphReachInit I).length = I.1 * I.1 := by simp [finGraphReachInit]

private lemma getD_finGraphReachInit {I : SimpleGraph.FinGraph} {u v : ℕ}
    (hu : u < I.1) (hv : v < I.1) :
    (finGraphReachInit I).getD (u * I.1 + v) false = decide (u = v) := by
  have hpos : 0 < I.1 := lt_of_le_of_lt (Nat.zero_le _) hu
  have hk : u * I.1 + v < I.1 * I.1 := by nlinarith
  rw [finGraphReachInit, getD_map_range_lt hk, Nat.mul_comm u I.1, Nat.mul_add_div hpos,
    Nat.div_eq_of_lt hv, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]

/-- One step of the all-pairs bounded-reachability matrix update: entry `(u, v)` becomes
`prev(u, v) || ∃ w < I.1, prev(u, w) && finGraphAdjBool I w v`. -/
noncomputable def finGraphReachStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) : List Bool :=
  (List.range (p.1.1.1 * p.1.1.1)).map fun idx ↦
    let I := p.1.1
    let u := idx / I.1
    let v := idx % I.1
    p.2.getD idx false ||
      (List.range I.1).any fun w ↦ p.2.getD (u * I.1 + w) false && finGraphAdjBool I w v

/-- Definitional unfolding of `Computability.finGraphReachStep`. -/
lemma finGraphReachStep_def (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    finGraphReachStep p =
      ((List.range (p.1.1.1 * p.1.1.1)).map fun idx ↦
        let I := p.1.1
        let u := idx / I.1
        let v := idx % I.1
        p.2.getD idx false ||
          (List.range I.1).any fun w ↦ p.2.getD (u * I.1 + w) false && finGraphAdjBool I w v) :=
  rfl

@[simp, grind =] lemma length_finGraphReachStep (p : (SimpleGraph.FinGraph × ℕ) × List Bool) :
    (finGraphReachStep p).length = p.1.1.1 * p.1.1.1 := by simp [finGraphReachStep]

private lemma getD_finGraphReachStep {I : SimpleGraph.FinGraph} (k : ℕ) (state : List Bool)
    {u v : ℕ} (hu : u < I.1) (hv : v < I.1) :
    (finGraphReachStep ((I, k), state)).getD (u * I.1 + v) false =
      (state.getD (u * I.1 + v) false ||
        (List.range I.1).any fun w ↦ state.getD (u * I.1 + w) false && finGraphAdjBool I w v) := by
  have hpos : 0 < I.1 := lt_of_le_of_lt (Nat.zero_le _) hu
  have hk : u * I.1 + v < I.1 * I.1 := by nlinarith
  rw [finGraphReachStep, getD_map_range_lt hk]
  have hdiv : (u * I.1 + v) / I.1 = u := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hv, add_zero]
  have hmod : (u * I.1 + v) % I.1 = v := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
  simp only [hdiv, hmod]

/-- Row-major `I.1 × I.1` Boolean matrix encoding pairs `(u, v)` at extended distance `≤ k` in
`I : SimpleGraph.FinGraph`, computed via `k` steps of `iterUnary finGraphReachStep`. -/
noncomputable def finGraphReachMatrix (I : SimpleGraph.FinGraph) (k : ℕ) : List Bool :=
  iterUnary finGraphReachStep finGraphReachInit I k

/-- Definitional unfolding of `Computability.finGraphReachMatrix`. -/
lemma finGraphReachMatrix_def (I : SimpleGraph.FinGraph) (k : ℕ) :
    finGraphReachMatrix I k = iterUnary finGraphReachStep finGraphReachInit I k := rfl

/-- Length of `Computability.finGraphReachMatrix I k` is always `I.1 * I.1`. -/
@[simp, grind =]
theorem length_finGraphReachMatrix (I : SimpleGraph.FinGraph) (k : ℕ) :
    (finGraphReachMatrix I k).length = I.1 * I.1 := by
  rw [finGraphReachMatrix]
  cases k with | zero => simp [iterUnary_zero] | succ k => simp [iterUnary_succ]

/-- Exact specification of `Computability.finGraphReachMatrix`: for `u, v < I.1`, entry
`u * I.1 + v` is `true` iff `I.2.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k`. -/
@[grind =]
theorem getD_finGraphReachMatrix_eq_true_iff (I : SimpleGraph.FinGraph) (k : ℕ)
    {u v : ℕ} (hu : u < I.1) (hv : v < I.1) :
    (finGraphReachMatrix I k).getD (u * I.1 + v) false = true ↔
      I.2.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k := by
  rw [finGraphReachMatrix]
  induction k generalizing u v with
  | zero =>
    rw [iterUnary_zero, getD_finGraphReachInit hu hv, decide_eq_true_eq, Nat.cast_zero,
      nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Fin.ext_iff]
  | succ k ih =>
    rw [iterUnary_succ, getD_finGraphReachStep k _ hu hv, Bool.or_eq_true, List.any_eq_true]
    simp only [List.mem_range, Bool.and_eq_true, finGraphAdjBool_eq_true_iff]
    rw [edist_le_succ_iff]
    constructor
    · rintro (huv | ⟨w, hw, huw, _, _, hwv⟩)
      · exact Or.inl ((ih hu hv).mp huv)
      · exact Or.inr ⟨⟨w, hw⟩, (ih hu hw).mp huw, hwv⟩
    · rintro (huv | ⟨w, huw, hwv⟩)
      · exact Or.inl ((ih hu hv).mpr huv)
      · exact Or.inr ⟨w.val, w.isLt, (ih hu w.isLt).mpr huw, w.isLt, hv, hwv⟩

/-- Computing the `k`-step all-pairs reachability matrix `finGraphReachMatrix I k` from `(I, k)`
(with `k` in unary) is computable in polynomial time. -/
theorem computableInPolyTime_reachMatrix_finGraph :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ finGraphReachMatrix p.1 p.2) := by
  let ea := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let init : SimpleGraph.FinGraph × ℕ → List Bool := fun p ↦ finGraphReachInit p.1
  let step : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool → List Bool :=
    fun q ↦ finGraphReachStep ((q.1.1.1, q.1.2), q.2)
  have hIterEq : ∀ (p : SimpleGraph.FinGraph × ℕ) (j : ℕ),
      iterUnary step init p j = finGraphReachMatrix p.1 j := fun p j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, finGraphReachMatrix, iterUnary_zero]
    | succ j ih =>
      rw [iterUnary_succ, finGraphReachMatrix, iterUnary_succ, ← finGraphReachMatrix, ih]
  have hn_p : ComputableInPolyTime ea unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    pfst.comp computableInPolyTime_numVertices_finGraph
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    (pmul hn_p hn_p).build_bool_list (peq (pdiv psnd (pfst.comp hn_p)) (pmod psnd (pfst.comp hn_p)))
  let encS := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let encR := encodeProdList encS unaryUnit
  have hI_S : ComputableInPolyTime encS SimpleGraph.encodeFinGraph (fun q ↦ q.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hn_S : ComputableInPolyTime encS unaryUnit (fun q ↦ q.1.1.1.1) :=
    hI_S.comp computableInPolyTime_numVertices_finGraph
  have hst_R : ComputableInPolyTime encR (id : List Bool → List Bool) (fun r ↦ r.1.2) :=
    pfst.comp psnd
  have hn_R : ComputableInPolyTime encR unaryUnit (fun r ↦ r.1.1.1.1.1) := pfst.comp hn_S
  have hu_R := pdiv (psnd (ea := encS) (eb := unaryUnit)) hn_R
  have hv_R := pmod (psnd (ea := encS) (eb := unaryUnit)) hn_R
  have hprev_W := pgetD (pfst.comp hst_R) (padd (pmul (pfst.comp hu_R) (pfst.comp hn_R)) psnd)
  have hadj_W := (((pfst.comp pfst).comp hI_S).prodMk (psnd.prodMk (pfst.comp hv_R))).comp
    computableInPolyTime_adj_finGraph
  have hstep : ComputableInPolyTime encS (id : List Bool → List Bool) step :=
    ((pmul hn_S hn_S).build_bool_list
      ((pgetD hst_R psnd).or (hn_R.exists_lt (hprev_W.and hadj_W)))).of_eq fun _ ↦ rfl
  refine (psnd.iterate_unary hinit hstep Polynomial.X fun ⟨I, k⟩ j _ ↦ ?_).of_eq
    fun p ↦ hIterEq p p.2
  rw [hIterEq (I, k) j, length_finGraphReachMatrix, Polynomial.eval_X, length_encodeProdList,
    SimpleGraph.length_encodeFinGraph]
  exact Nat.le_add_right _ _

/-- Totalized Boolean predicate testing whether `u, v < I.1` and `I.2.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k`. -/
noncomputable def finGraphEdistLeBool (I : SimpleGraph.FinGraph) (u v k : ℕ) : Bool :=
  decide (u < I.1) && decide (v < I.1) &&
    (finGraphReachMatrix I k).getD (u * I.1 + v) false

/-- Definitional unfolding of `Computability.finGraphEdistLeBool`. -/
lemma finGraphEdistLeBool_def (I : SimpleGraph.FinGraph) (u v k : ℕ) :
    finGraphEdistLeBool I u v k =
      (decide (u < I.1) && decide (v < I.1) &&
        (finGraphReachMatrix I k).getD (u * I.1 + v) false) := rfl

/-- Exact characterization of `Computability.finGraphEdistLeBool`. -/
@[simp, grind =]
theorem finGraphEdistLeBool_eq_true_iff (I : SimpleGraph.FinGraph) (u v k : ℕ) :
    finGraphEdistLeBool I u v k = true ↔
      ∃ (hu : u < I.1) (hv : v < I.1), I.2.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k := by
  simp only [finGraphEdistLeBool, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨hu, hv⟩, hget⟩ ↦ ⟨hu, hv, (getD_finGraphReachMatrix_eq_true_iff I k hu hv).mp hget⟩,
    fun ⟨hu, hv, hed⟩ ↦ ⟨⟨hu, hv⟩, (getD_finGraphReachMatrix_eq_true_iff I k hu hv).mpr hed⟩⟩

/-- Deciding bounded extended distance `I.2.edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ k` (with `u, v, k` in unary)
is computable in polynomial time. -/
theorem computableInPolyTime_edist_le_finGraph :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit)))
      encodeBool (fun q ↦ finGraphEdistLeBool q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let enc := encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList unaryUnit (encodeProdList unaryUnit unaryUnit))
  have hG : ComputableInPolyTime enc SimpleGraph.encodeFinGraph (fun q ↦ q.1) := pfst
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1) :=
    hG.comp computableInPolyTime_numVertices_finGraph
  have hu : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.1) := psnd.comp pfst
  have hv : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2.1) := psnd.comp (psnd.comp pfst)
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.2.2.2) := psnd.comp (psnd.comp psnd)
  have hMat := (hG.prodMk hk).comp computableInPolyTime_reachMatrix_finGraph
  exact (((plt hu hN).and (plt hv hN)).and (pgetD hMat (padd (pmul hu hN) hv))).of_eq fun _ ↦ rfl

/-- Boolean test checking whether every pair `(u, v)` in `I : SimpleGraph.FinGraph` has
`I.2.edist u v ≤ k`. -/
noncomputable def finGraphAllPairsWithinBool (I : SimpleGraph.FinGraph) (k : ℕ) : Bool :=
  (List.range (I.1 * I.1)).all fun idx ↦ (finGraphReachMatrix I k).getD idx false

/-- Definitional unfolding of `Computability.finGraphAllPairsWithinBool`. -/
lemma finGraphAllPairsWithinBool_def (I : SimpleGraph.FinGraph) (k : ℕ) :
    finGraphAllPairsWithinBool I k =
      ((List.range (I.1 * I.1)).all fun idx ↦ (finGraphReachMatrix I k).getD idx false) := rfl

private lemma finGraphAllPairsWithinBool_eq_true_iff (I : SimpleGraph.FinGraph) (k : ℕ) :
    finGraphAllPairsWithinBool I k = true ↔ I.2.ediam ≤ k := by
  rw [finGraphAllPairsWithinBool, List.all_eq_true, SimpleGraph.ediam_le_iff]
  simp only [List.mem_range]
  constructor
  · intro hall u v
    exact (getD_finGraphReachMatrix_eq_true_iff I k u.isLt v.isLt).mp (hall _
        (by nlinarith [u.isLt, v.isLt]))
  · intro hed idx hidx
    have hpos : 0 < I.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
    have hu : idx / I.1 < I.1 := Nat.div_lt_of_lt_mul hidx
    have hv : idx % I.1 < I.1 := Nat.mod_lt idx hpos
    have hmul : (idx / I.1) * I.1 + idx % I.1 = idx := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod idx I.1
    rw [← hmul]
    exact (getD_finGraphReachMatrix_eq_true_iff I k hu hv).mpr (hed ⟨idx / I.1, hu⟩ ⟨idx % I.1, hv⟩)

/-- Boolean test checking whether `I : SimpleGraph.FinGraph` has a vertex `u` with
`I.2.eccent u ≤ k`. -/
noncomputable def finGraphExistsEccentLeBool (I : SimpleGraph.FinGraph) (k : ℕ) : Bool :=
  (List.range I.1).any fun u ↦
    (List.range I.1).all fun v ↦ (finGraphReachMatrix I k).getD (u * I.1 + v) false

/-- Definitional unfolding of `Computability.finGraphExistsEccentLeBool`. -/
lemma finGraphExistsEccentLeBool_def (I : SimpleGraph.FinGraph) (k : ℕ) :
    finGraphExistsEccentLeBool I k =
      ((List.range I.1).any fun u ↦
        (List.range I.1).all fun v ↦ (finGraphReachMatrix I k).getD (u * I.1 + v) false) := rfl

private lemma finGraphExistsEccentLeBool_eq_true_iff {I : SimpleGraph.FinGraph} (hpos : 0 < I.1)
    (k : ℕ) : finGraphExistsEccentLeBool I k = true ↔ I.2.radius ≤ k := by
  have hne : Nonempty (Fin I.1) := ⟨⟨0, hpos⟩⟩
  rw [finGraphExistsEccentLeBool, List.any_eq_true]
  simp only [List.mem_range, List.all_eq_true]
  constructor
  · rintro ⟨u, hu, hall⟩
    refine I.2.radius_le_eccent.trans (I.2.eccent_le_iff ⟨u, hu⟩ k |>.mpr fun v ↦ ?_)
    exact (getD_finGraphReachMatrix_eq_true_iff I k hu v.isLt).mp (hall v.val v.isLt)
  · intro hr
    obtain ⟨u, hu⟩ := I.2.exists_eccent_eq_radius
    refine ⟨u.val, u.isLt, fun v hv ↦ (getD_finGraphReachMatrix_eq_true_iff I k u.isLt hv).mpr ?_⟩
    exact (I.2.eccent_le_iff u k |>.mp (hu.trans_le hr)) ⟨v, hv⟩

private lemma count_range_lt_eq (n d : ℕ) (hdn : d ≤ n) :
    ((List.range n).filter (fun k ↦ decide (k < d))).length = d := by
  induction n with
  | zero => simp [show d = 0 by omega]
  | succ n ih =>
    by_cases h : d ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < d) = false by simp; omega]
      simpa using ih h
    · obtain rfl : d = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

private lemma connected_diam_lt {I : SimpleGraph.FinGraph} (hconn : I.2.Connected) :
    I.2.diam < I.1 := by
  have : Nonempty (Fin I.1) := hconn.nonempty
  obtain ⟨u, v, huv⟩ := I.2.exists_dist_eq_diam
  have hlt := edist_lt_card_of_reachable (hconn u v)
  rw [← (hconn u v).coe_dist_eq_edist, huv, Fintype.card_fin, Nat.cast_lt] at hlt
  exact hlt

private lemma diam_eq_count_finGraph (I : SimpleGraph.FinGraph) :
    I.2.diam =
      if finGraphIsConnectedBool I then
        ((List.range I.1).filter fun k ↦ !(finGraphAllPairsWithinBool I k)).length
      else 0 := by
  by_cases hconn : I.2.Connected
  · have htrue : finGraphIsConnectedBool I = true :=
      (finGraphIsConnectedBool_eq_true_iff I).mpr hconn
    simp only [htrue, ↓reduceIte]
    have hed_ne : I.2.ediam ≠ ⊤ :=
      have := hconn.nonempty; I.2.connected_iff_ediam_ne_top.mp hconn
    have hfilt : (List.range I.1).filter (fun k ↦ !(finGraphAllPairsWithinBool I k)) =
        (List.range I.1).filter (fun k ↦ decide (k < I.2.diam)) := by
      refine List.filter_congr fun k _ ↦ Bool.eq_iff_iff.mpr ?_
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, finGraphAllPairsWithinBool_eq_true_iff,
        decide_eq_true_eq, ← I.2.natCast_diam_eq_ediam_iff.mpr hed_ne, Nat.cast_le, not_le]
    rw [hfilt, count_range_lt_eq I.1 I.2.diam (connected_diam_lt hconn).le]
  · have hfalse : finGraphIsConnectedBool I = false :=
      Bool.eq_false_iff.mpr fun h ↦ hconn ((finGraphIsConnectedBool_eq_true_iff I).mp h)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact SimpleGraph.diam_eq_zero_of_not_connected hconn

private lemma toNat_radius_eq_count_finGraph (I : SimpleGraph.FinGraph) :
    I.2.radius.toNat =
      if finGraphIsConnectedBool I then
        ((List.range I.1).filter fun k ↦ !(finGraphExistsEccentLeBool I k)).length
      else 0 := by
  by_cases hconn : I.2.Connected
  · obtain ⟨w₀⟩ := hconn.nonempty
    have hpos : 0 < I.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) w₀.isLt
    have htrue : finGraphIsConnectedBool I = true :=
      (finGraphIsConnectedBool_eq_true_iff I).mpr hconn
    simp only [htrue, ↓reduceIte]
    have hr_ne : I.2.radius ≠ ⊤ :=
      have := hconn.nonempty; I.2.radius_ne_top_iff.mpr hconn
    have hed_ne : I.2.ediam ≠ ⊤ :=
      have := hconn.nonempty; I.2.connected_iff_ediam_ne_top.mp hconn
    have hr_le_d : I.2.radius.toNat ≤ I.2.diam := by
      have : Nonempty (Fin I.1) := hconn.nonempty
      exact ENat.toNat_le_toNat I.2.radius_le_ediam hed_ne
    have hfilt : (List.range I.1).filter (fun k ↦ !(finGraphExistsEccentLeBool I k)) =
        (List.range I.1).filter (fun k ↦ decide (k < I.2.radius.toNat)) := by
      refine List.filter_congr fun k _ ↦ Bool.eq_iff_iff.mpr ?_
      rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        finGraphExistsEccentLeBool_eq_true_iff hpos, decide_eq_true_eq]
      nth_rw 1 [← ENat.natCast_toNat hr_ne]
      rw [Nat.cast_le, not_le]
    rw [hfilt, count_range_lt_eq I.1 I.2.radius.toNat
      (lt_of_le_of_lt hr_le_d (connected_diam_lt hconn)).le]
  · have hfalse : finGraphIsConnectedBool I = false :=
      Bool.eq_false_iff.mpr fun h ↦ hconn ((finGraphIsConnectedBool_eq_true_iff I).mp h)
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [SimpleGraph.radius_eq_top_of_not_connected hconn, ENat.toNat_top]

/-- Computing the diameter `I.2.diam` (in unary; `0` if disconnected or `I.1 ≤ 1`) of
`I : SimpleGraph.FinGraph` is computable in polynomial time under `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_diam_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.2.diam) := by
  have hN0 := computableInPolyTime_numVertices_finGraph
  have hN_K := (pfst (eb := unaryUnit)).comp hN0
  have hM := computableInPolyTime_reachMatrix_finGraph
  have hAll : ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit)
      encodeBool (fun p ↦ finGraphAllPairsWithinBool p.1 p.2) :=
    ((pmul hN_K hN_K).forall_lt (pgetD (pfst.comp hM) psnd)).of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite computableInPolyTime_isConnected_finGraph
    (hN0.count_lt hAll.not) (pconst 0)).of_eq fun I ↦ (diam_eq_count_finGraph I).symm

/-- Computing the truncated radius `I.2.radius.toNat` (in unary; `0` if disconnected or `I.1 = 1`)
of `I : SimpleGraph.FinGraph` is computable in polynomial time under
`SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_radius_finGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.2.radius.toNat) := by
  let encK := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encU := encodeProdList encK unaryUnit
  let encV := encodeProdList encU unaryUnit
  have hN0 := computableInPolyTime_numVertices_finGraph
  have hN_K : ComputableInPolyTime encK unaryUnit (fun p ↦ p.1.1) := pfst.comp hN0
  have hN_U : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.1.1) := pfst.comp hN_K
  have hM_V : ComputableInPolyTime encV (id : List Bool → List Bool)
      (fun r ↦ finGraphReachMatrix r.1.1.1 r.1.1.2) :=
    (pfst.comp pfst).comp computableInPolyTime_reachMatrix_finGraph
  have hallV := hN_U.forall_lt (pgetD hM_V (padd (pmul (pfst.comp psnd) (pfst.comp hN_U)) psnd))
  have hEx : ComputableInPolyTime encK encodeBool
      (fun p ↦ finGraphExistsEccentLeBool p.1 p.2) :=
    (hN_K.exists_lt hallV).of_eq fun _ ↦ rfl
  exact (ComputableInPolyTime.ite computableInPolyTime_isConnected_finGraph
    (hN0.count_lt hEx.not) (pconst 0)).of_eq fun I ↦ (toNat_radius_eq_count_finGraph I).symm

/-- Self-centeredness `{I : SimpleGraph.FinGraph | I.2.radius = I.2.ediam}` (in `ℕ∞`, thus
excluding `I.1 = 0` where `⊤ ≠ 0` and including disconnected nonempty graphs where `⊤ = ⊤`)
belongs to `InP SimpleGraph.encodeFinGraph`. -/
theorem inP_selfCentered_finGraph :
    InP SimpleGraph.encodeFinGraph {I | I.2.radius = I.2.ediam} := by
  let d : SimpleGraph.FinGraph → Bool := fun I ↦
    decide (0 < I.1) && (!(finGraphIsConnectedBool I) || decide (I.2.radius.toNat = I.2.diam))
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool d :=
    (((pconst 0).prodMk computableInPolyTime_numVertices_finGraph).comp
      computableInPolyTime_lt_unary).and
      (computableInPolyTime_isConnected_finGraph.not.or
        ((computableInPolyTime_radius_finGraph.prodMk computableInPolyTime_diam_finGraph).comp
          computableInPolyTime_eq_unary))
  refine inP_iff.mpr ⟨d, fun I ↦ ?_, hd⟩
  simp only [d, Set.mem_ofPred_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Bool.eq_false_iff, ne_eq, finGraphIsConnectedBool_eq_true_iff]
  by_cases h0 : I.1 = 0
  · have : IsEmpty (Fin I.1) := ⟨fun x ↦ by have := x.isLt; omega⟩
    rw [SimpleGraph.radius_eq_top_of_isEmpty, SimpleGraph.ediam_eq_zero_of_subsingleton]
    simp [h0]
  · have hpos : 0 < I.1 := Nat.pos_of_ne_zero h0
    have hne : Nonempty (Fin I.1) := ⟨⟨0, hpos⟩⟩
    by_cases hconn : I.2.Connected
    · have hr_ne : I.2.radius ≠ ⊤ := I.2.radius_ne_top_iff.mpr hconn
      have hed_ne : I.2.ediam ≠ ⊤ := I.2.connected_iff_ediam_ne_top.mp hconn
      simp only [hpos, hconn, not_true_eq_false, false_or, true_and]
      nth_rw 1 [← ENat.natCast_toNat hr_ne]
      rw [← I.2.natCast_diam_eq_ediam_iff.mpr hed_ne, Nat.cast_inj, eq_comm]
    · simp only [hpos, hconn, not_false_eq_true, true_or, and_true]
      rw [SimpleGraph.radius_eq_top_of_not_connected hconn,
        SimpleGraph.ediam_eq_top_of_not_connected hconn]
      simp

/-- For every fixed `t : ℕ`, deciding `{I : SimpleGraph.FinGraph | I.2.ediam = t}` belongs to
`InP SimpleGraph.encodeFinGraph`. -/
theorem inP_ediam_eq_finGraph (t : ℕ) :
    InP SimpleGraph.encodeFinGraph {I | I.2.ediam = t} := by
  let d : SimpleGraph.FinGraph → Bool := fun I ↦
    (decide (I.1 = 0) && decide (t = 0)) ||
      (finGraphIsConnectedBool I && decide (I.2.diam = t))
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool d :=
    (((computableInPolyTime_numVertices_finGraph.prodMk (pconst 0)).comp
        computableInPolyTime_eq_unary).and (pconst (decide (t = 0)))).or
      (computableInPolyTime_isConnected_finGraph.and
        ((computableInPolyTime_diam_finGraph.prodMk (pconst t)).comp
          computableInPolyTime_eq_unary))
  refine inP_iff.mpr ⟨d, fun I ↦ ?_, hd⟩
  simp only [d, Set.mem_ofPred_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    finGraphIsConnectedBool_eq_true_iff]
  by_cases h0 : I.1 = 0
  · have : Subsingleton (Fin I.1) := ⟨fun a b ↦ Fin.ext (by have := a.isLt; omega)⟩
    rw [SimpleGraph.ediam_eq_zero_of_subsingleton]
    have hnc : ¬ I.2.Connected := fun hc ↦ by
      obtain ⟨w₀⟩ := hc.nonempty
      have := w₀.isLt; omega
    simp [h0, hnc, eq_comm]
  · have hpos : 0 < I.1 := Nat.pos_of_ne_zero h0
    have hne : Nonempty (Fin I.1) := ⟨⟨0, hpos⟩⟩
    by_cases hconn : I.2.Connected
    · have hed_ne : I.2.ediam ≠ ⊤ := I.2.connected_iff_ediam_ne_top.mp hconn
      simp only [h0, false_and, hconn, true_and, false_or]
      rw [← I.2.natCast_diam_eq_ediam_iff.mpr hed_ne, Nat.cast_inj]
    · simp [h0, hconn, SimpleGraph.ediam_eq_top_of_not_connected hconn]

/-- For every fixed `t : ℕ`, deciding `{I : SimpleGraph.FinGraph | I.2.radius = t}` belongs to
`InP SimpleGraph.encodeFinGraph`. -/
theorem inP_radius_eq_finGraph (t : ℕ) :
    InP SimpleGraph.encodeFinGraph {I | I.2.radius = t} := by
  let d : SimpleGraph.FinGraph → Bool := fun I ↦
    finGraphIsConnectedBool I && decide (I.2.radius.toNat = t)
  have hd : ComputableInPolyTime SimpleGraph.encodeFinGraph encodeBool d :=
    computableInPolyTime_isConnected_finGraph.and
      ((computableInPolyTime_radius_finGraph.prodMk (pconst t)).comp
        computableInPolyTime_eq_unary)
  refine inP_iff.mpr ⟨d, fun I ↦ ?_, hd⟩
  simp only [d, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
    finGraphIsConnectedBool_eq_true_iff]
  by_cases hconn : I.2.Connected
  · have : Nonempty (Fin I.1) := hconn.nonempty
    have hr_ne : I.2.radius ≠ ⊤ := I.2.radius_ne_top_iff.mpr hconn
    simp only [hconn, true_and]
    nth_rw 1 [← ENat.natCast_toNat hr_ne]
    rw [Nat.cast_inj]
  · simp [hconn, SimpleGraph.radius_eq_top_of_not_connected hconn]

/-! ### Section 6: Concrete Metric and Connectivity Witnesses -/

/-- Positive connectivity witness: `K_2 = ⟨2, ⊤⟩` is connected. -/
theorem topFinTwo_mem_connected :
    (⟨2, ⊤⟩ : SimpleGraph.FinGraph) ∈ {I | I.2.Connected} :=
  SimpleGraph.connected_top

/-- Negative connectivity witness: the edgeless graph `⟨2, ⊥⟩` is disconnected. -/
theorem botFinTwo_not_mem_connected :
    (⟨2, ⊥⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.Connected} :=
  SimpleGraph.not_connected_bot

/-- Positive universal-vertex and radius-one witness on `K_2 = ⟨2, ⊤⟩`. -/
theorem topFinTwo_hasUniversal :
    finGraphHasUniversalBool ⟨2, ⊤⟩ = true ∧ (⊤ : SimpleGraph (Fin 2)).radius = 1 :=
  ⟨(finGraphHasUniversalBool_eq_true_iff ⟨2, ⊤⟩).mpr ⟨0, fun _ hne ↦ hne⟩,
    SimpleGraph.radius_top⟩

/-- Sharpness witness for `2 ≤ I.1` in `hasUniversal_iff_radius_eq_one`: the single-vertex graph
`⟨1, ⊤⟩` has a universal vertex, yet its radius is `0 ≠ 1`. -/
theorem topFinOne_hasUniversal_radius_ne_one :
    (∃ u : Fin 1, (⊤ : SimpleGraph (Fin 1)).IsUniversal u) ∧
      (⊤ : SimpleGraph (Fin 1)).radius ≠ 1 := by
  refine ⟨⟨0, fun w hne ↦ (hne (Subsingleton.elim _ _)).elim⟩, ?_⟩
  rw [SimpleGraph.radius_eq_zero_iff.mpr ⟨⟨0⟩, inferInstance⟩]
  exact zero_ne_one

private lemma pathGraph_edist_eq {n : ℕ} (u v : Fin n) :
    (SimpleGraph.pathGraph n).edist u v = (Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) : ℕ) := by
  have hlb : ∀ {a b : Fin n} (w : (SimpleGraph.pathGraph n).Walk a b),
      Int.natAbs ((a.val : ℤ) - (b.val : ℤ)) ≤ w.length := fun w ↦ by
    induction w with
    | nil => simp
    | @cons _ _ _ h _ ih => have := SimpleGraph.pathGraph_adj.mp h; simp; omega
  have hsub : ∀ (d : ℕ) (a b : Fin n), a.val + d = b.val →
      ∃ w : (SimpleGraph.pathGraph n).Walk a b, w.length = d := fun d ↦ by
    induction d with
    | zero => intro a b hab; obtain rfl : a = b := Fin.ext (by omega); exact ⟨.nil, rfl⟩
    | succ d ih =>
      intro a b hab
      obtain ⟨w', hw'⟩ := ih ⟨a.val + 1, by omega⟩ b (by simp; omega)
      exact ⟨.cons (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)) w', by simp [hw']⟩
  refine le_antisymm ?_ (le_iInf fun w ↦ Nat.cast_le.mpr (hlb w))
  rcases le_total u.val v.val with huv | hvu
  · obtain ⟨w, hw⟩ := hsub (v.val - u.val) u v (by omega)
    exact w.edist_le.trans_eq (congrArg Nat.cast (hw.trans (by omega)))
  · obtain ⟨w, hw⟩ := hsub (u.val - v.val) v u (by omega)
    exact w.reverse.edist_le.trans_eq (congrArg Nat.cast (by
      rw [SimpleGraph.Walk.length_reverse, hw]; omega))

/-- `SimpleGraph.pathGraph 4` is connected. -/
theorem pathGraphFour_mem_connected :
    (⟨4, SimpleGraph.pathGraph 4⟩ : SimpleGraph.FinGraph) ∈ {I | I.2.Connected} :=
  SimpleGraph.connected_pathGraph_add_one 3

/-- `SimpleGraph.pathGraph 4` has extended diameter `3`. -/
theorem pathGraphFour_ediam_eq_three :
    (SimpleGraph.pathGraph 4).ediam = 3 := by
  refine le_antisymm (SimpleGraph.ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [pathGraph_edist_eq, show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Nat.cast_le]; omega
  · calc (3 : ℕ∞) = (SimpleGraph.pathGraph 4).edist 0 3 := by rw [pathGraph_edist_eq]; decide
      _ ≤ (SimpleGraph.pathGraph 4).ediam := SimpleGraph.edist_le_ediam

/-- `SimpleGraph.pathGraph 4` has radius `2`. -/
theorem pathGraphFour_radius_eq_two :
    (SimpleGraph.pathGraph 4).radius = 2 := by
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · refine SimpleGraph.radius_le_eccent.trans ((SimpleGraph.pathGraph 4).eccent_le_iff 1 2 |>.mpr
      fun v ↦ ?_)
    rw [pathGraph_edist_eq, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
    fin_cases v <;> decide
  · fin_cases u
    · exact le_trans (by rw [pathGraph_edist_eq]; decide)
        ((SimpleGraph.pathGraph 4).edist_le_eccent (v := 3))
    · exact le_trans (by rw [pathGraph_edist_eq]; decide)
        ((SimpleGraph.pathGraph 4).edist_le_eccent (v := 3))
    · exact le_trans (by rw [pathGraph_edist_eq]; decide)
        ((SimpleGraph.pathGraph 4).edist_le_eccent (v := 0))
    · exact le_trans (by rw [pathGraph_edist_eq]; decide)
        ((SimpleGraph.pathGraph 4).edist_le_eccent (v := 0))

/-- Negative `ediam ≤ 2` witness: `pathGraph 4` does not have extended diameter at most `2`. -/
theorem pathGraphFour_not_ediam_le_two :
    (⟨4, SimpleGraph.pathGraph 4⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.ediam ≤ 2} := by
  simp only [Set.mem_ofPred_eq, pathGraphFour_ediam_eq_three]; decide

/-- Negative self-centeredness witness: `pathGraph 4` satisfies `radius = 2 ≠ 3 = ediam`. -/
theorem pathGraphFour_not_selfCentered :
    (⟨4, SimpleGraph.pathGraph 4⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.radius = I.2.ediam} := by
  simp only [Set.mem_ofPred_eq, pathGraphFour_radius_eq_two, pathGraphFour_ediam_eq_three]
  decide

/-- `SimpleGraph.cycleGraph 5` is connected. -/
theorem cycleGraphFive_mem_connected :
    (⟨5, SimpleGraph.cycleGraph 5⟩ : SimpleGraph.FinGraph) ∈ {I | I.2.Connected} :=
  SimpleGraph.connected_cycleGraph_add_one (n := 4)

private lemma cycleGraphFive_eccent_eq_two (u : Fin 5) :
    (SimpleGraph.cycleGraph 5).eccent u = 2 := by
  refine le_antisymm ((SimpleGraph.cycleGraph 5).eccent_le_iff u 2 |>.mpr fun v ↦ ?_) ?_
  · have hcommon : ∀ a b : Fin 5, a ≠ b → ¬ (SimpleGraph.cycleGraph 5).Adj a b →
        ∃ w : Fin 5, (SimpleGraph.cycleGraph 5).Adj a w ∧ (SimpleGraph.cycleGraph 5).Adj b w := by
      decide
    by_cases heq : u = v
    · subst heq; simp
    · by_cases hadj : (SimpleGraph.cycleGraph 5).Adj u v
      · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]; decide
      · obtain ⟨w, huw, hvw⟩ := hcommon u v heq hadj
        exact (SimpleGraph.Walk.cons huw (.cons hvw.symm .nil)).edist_le
  · have hnon : ∀ a : Fin 5, ∃ b : Fin 5, a ≠ b ∧ ¬ (SimpleGraph.cycleGraph 5).Adj a b := by
      decide
    obtain ⟨v, hne, hnadj⟩ := hnon u
    have hgt : 1 < (SimpleGraph.cycleGraph 5).edist u v := by
      refine lt_of_le_of_ne (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne hne)) ?_
      exact fun h1 ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h1.symm)
    exact ((show (2 : ℕ∞) = 1 + 1 from rfl) ▸ Order.add_one_le_of_lt hgt).trans
      SimpleGraph.edist_le_eccent

/-- `SimpleGraph.cycleGraph 5` has extended diameter `2`. -/
theorem cycleGraphFive_ediam_eq_two :
    (SimpleGraph.cycleGraph 5).ediam = 2 := by
  simp [SimpleGraph.ediam, cycleGraphFive_eccent_eq_two]

/-- `SimpleGraph.cycleGraph 5` has radius `2`. -/
theorem cycleGraphFive_radius_eq_two :
    (SimpleGraph.cycleGraph 5).radius = 2 := by
  simp [SimpleGraph.radius, cycleGraphFive_eccent_eq_two]

/-- Positive `ediam ≤ 2` witness on `cycleGraph 5`. -/
theorem cycleGraphFive_mem_ediam_le_two :
    (⟨5, SimpleGraph.cycleGraph 5⟩ : SimpleGraph.FinGraph) ∈ {I | I.2.ediam ≤ 2} := by
  simp [cycleGraphFive_ediam_eq_two]

/-- Positive self-centeredness witness: `cycleGraph 5` satisfies `radius = 2 = ediam`. -/
theorem cycleGraphFive_mem_selfCentered :
    (⟨5, SimpleGraph.cycleGraph 5⟩ : SimpleGraph.FinGraph) ∈ {I | I.2.radius = I.2.ediam} := by
  simp [cycleGraphFive_radius_eq_two, cycleGraphFive_ediam_eq_two]

/-- Negative universal-vertex witness: `cycleGraph 5` is connected without a universal vertex. -/
theorem cycleGraphFive_not_hasUniversal :
    finGraphHasUniversalBool ⟨5, SimpleGraph.cycleGraph 5⟩ = false := by
  rw [Bool.eq_false_iff, ne_eq, finGraphHasUniversalBool_eq_true_iff,
    ← hasUniversal_iff_radius_eq_one (I := ⟨5, SimpleGraph.cycleGraph 5⟩) (by decide),
    cycleGraphFive_radius_eq_two]
  decide

/-- Negative `ediam ≤ 2` witness on the disconnected graph `⟨2, ⊥⟩`. -/
theorem botFinTwo_not_ediam_le_two :
    (⟨2, ⊥⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.ediam ≤ 2} := by
  simp

/-- Negative `ediam = 2` witness on `⟨2, ⊥⟩`. -/
theorem botFinTwo_not_mem_ediam_eq_two :
    (⟨2, ⊥⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.ediam = 2} := by
  simp

/-- Negative `radius = 2` witness on `⟨2, ⊥⟩`. -/
theorem botFinTwo_not_mem_radius_eq_two :
    (⟨2, ⊥⟩ : SimpleGraph.FinGraph) ∉ {I | I.2.radius = 2} := by
  simp

end Computability
