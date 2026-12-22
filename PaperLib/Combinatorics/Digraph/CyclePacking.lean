module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.OutStarPacking
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.Subgraph

/-!
# Directed Cycle Packings, Loop Decomposition, and Terminal Subdigraphs

This module develops vertex-disjoint directed cycle packings for directed graphs (`Digraph V`,
permitting self-loops unless excluded explicitly), the cycle packing number, loop-vertex
decomposition, out-regular spanning subdigraphs, and terminal strongly connected subdigraphs:

1. **Cycles up to cyclic rotation (`Digraph.Cycle`)**:
   quotienting `{C : List V // D.IsDirectedCycle C}` by `List.IsRotated` (`Digraph.cycleSetoid`),
   vertex sets `Cycle.verts`, classical `Finset V` carriers `Cycle.finset`, cycle lengths
   `Cycle.length` (`2 ≤ c.length` when loopless), finiteness instances under `[Finite V]`,
   subdigraph monotonicity `Cycle.mono`, induced-subdigraph lifting `Cycle.mapSubtypeVal`,
   vertex-deletion bridges `Cycle.ofDeleteVertices` / `Cycle.toDeleteVertices`, isomorphism
   transport `Iso.cycleEquiv`, cycle extraction from closed walks (`exists_cycle_of_closed_walk`),
   and cycle existence under positive outdegree or indegree.
2. **Disjoint cycle packings and loop decomposition (`HasCyclePacking`, `cyclePackingNum`,
   `loopedVertices`)**:
   pairwise vertex-disjoint cycle collections `HasCyclePacking`, upper bounds `k ≤ Nat.card V` and
   `2 * k ≤ Fintype.card V` (when loopless), `Fin k`-indexed packing equivalence, the cycle packing
   number `cyclePackingNum` with attainment, monotonicity, isomorphism invariance, induced/deletion
   bounds, and the exact loop-vertex decomposition
   `D.cyclePackingNum = D.loopedVertices.ncard +
     (D.deleteVertices D.loopedVertices).cyclePackingNum`.
3. **Out-regular spanning subdigraphs and terminal strong components**:
   existence of `d`-out-regular spanning subdigraphs for `d ≤ D.minOutDegree`, extraction of a
   sink strongly connected component preserving outdegrees (`exists_isSink_scc_induce`), and the
   near-closed outdegree lower bound `outDegree_induce_ge_sub_card`.
4. **Non-vacuity and sharpness witnesses**:
   exact evaluations on `directedCycle 3`, `(⊤ : Digraph (Fin 4)).loopless`, and the looped
   complete digraph `(⊤ : Digraph (Fin 3))`.

## Main declarations

- `Digraph.cycleSetoid`, `Digraph.Cycle`, `Digraph.Cycle.mk`, `Digraph.Cycle.verts`,
  `Digraph.Cycle.finset`, `Digraph.Cycle.length`, `Digraph.Cycle.mono`,
  `Digraph.Cycle.mapSubtypeVal`, `Digraph.Cycle.ofDeleteVertices`,
  `Digraph.Cycle.toDeleteVertices`, `Digraph.Iso.cycleEquiv`, `Digraph.exists_cycle_of_closed_walk`,
  `Digraph.exists_cycle_of_forall_outDegree_pos`,
  `Digraph.exists_cycle_of_forall_outDegree_pos_fintype`,
  `Digraph.exists_cycle_of_forall_inDegree_pos`
- `Digraph.HasCyclePacking`, `Digraph.hasCyclePacking_iff_fin`, `Digraph.cyclePackingNum`,
  `Digraph.hasCyclePacking_cyclePackingNum`, `Digraph.hasCyclePacking_iff_le_cyclePackingNum`,
  `Digraph.two_mul_cyclePackingNum_le_card`, `Digraph.one_le_cyclePackingNum_of_minOutDegree_pos`,
  `Digraph.loopedVertices`, `Digraph.cyclePackingNum_eq_ncard_loopedVertices_add`
- `Digraph.exists_le_forall_outDegree_eq`, `Digraph.exists_isSink_scc_induce`,
  `Digraph.outDegree_induce_ge_sub_card`
- `Digraph.cyclePackingNum_directedCycle_fin3`, `Digraph.cyclePackingNum_loopless_top_fin4`,
  `Digraph.cyclePackingNum_top_fin3`

## References

* Jørgen Bang-Jensen, Guanghui Wang, Yun Wang, *An asymptotic bound for the Bermond--Thomassen
  Conjecture*, arXiv:2610.11517 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function

namespace Digraph

/-! ### Section 1: Directed Cycles up to Cyclic Rotation -/

section CycleQuotient
variable {V : Type*}

private lemma list_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact congrArg₂ List.cons (hf h.1) (list_map_injective hf h.2)

/-- Restricting a directed cycle list whose vertices avoid `S` yields a directed cycle in
`D.deleteVertices S`. -/
theorem IsDirectedCycle.deleteVertices {D : Digraph V} {S : Set V} {C : List V}
    (hC : D.IsDirectedCycle C) (hdisj : ∀ v ∈ C, v ∉ S) :
    (D.deleteVertices S).IsDirectedCycle C := by
  refine ⟨hC.ne_nil, hC.nodup, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    have hadj := List.isChain_iff_getElem.mp hC.isChain i hi
    exact (deleteVertices_adj D S _ _).mpr
      ⟨hdisj _ (List.getElem_mem (by omega)), hdisj _ (List.getElem_mem hi), hadj⟩
  · exact (deleteVertices_adj D S _ _).mpr
      ⟨hdisj _ (List.getLast_mem hC.ne_nil), hdisj _ (List.head_mem hC.ne_nil),
        hC.adj_getLast_head⟩

/-- Transporting a directed cycle list along a digraph isomorphism `φ : D.Iso E` yields a
directed cycle list in `E`. -/
theorem IsDirectedCycle.map_iso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {C : List V} (hC : D.IsDirectedCycle C) : E.IsDirectedCycle (C.map φ) := by
  refine ⟨fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h), hC.nodup.map φ.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hC.isChain.imp fun _ _ h ↦ φ.map_rel_iff.mpr h
  · rw [List.getLast_map, List.head_map]
    exact φ.map_rel_iff.mpr hC.adj_getLast_head

/-- Cyclic-rotation equivalence on directed cycle lists of `D`. -/
def cycleSetoid (D : Digraph V) : Setoid {C : List V // D.IsDirectedCycle C} where
  r C₁ C₂ := C₁.val ~r C₂.val
  iseqv := ⟨fun C ↦ .refl C.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

lemma cycleSetoid_def (D : Digraph V) :
    D.cycleSetoid =
      { r := fun C₁ C₂ : {C : List V // D.IsDirectedCycle C} ↦ C₁.val ~r C₂.val
        iseqv := ⟨fun C ↦ .refl C.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ } := rfl

@[simp, grind =] theorem cycleSetoid_rel_iff {D : Digraph V}
    {C₁ C₂ : {C : List V // D.IsDirectedCycle C}} :
    D.cycleSetoid.r C₁ C₂ ↔ C₁.val ~r C₂.val := .rfl

/-- Directed cycles of a digraph `D`, defined as directed cycle lists modulo cyclic rotation. -/
def Cycle (D : Digraph V) : Type _ := Quotient D.cycleSetoid

lemma cycle_def (D : Digraph V) : D.Cycle = Quotient D.cycleSetoid := rfl

namespace Cycle

/-- The equivalence class in `D.Cycle` of a directed cycle list `C`. -/
def mk {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) : D.Cycle :=
  Quotient.mk D.cycleSetoid ⟨C, hC⟩

lemma mk_def {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) :
    Cycle.mk C hC = Quotient.mk D.cycleSetoid ⟨C, hC⟩ := rfl

@[simp, grind =] theorem mk_eq_mk_iff {D : Digraph V} {C₁ C₂ : List V}
    {h₁ : D.IsDirectedCycle C₁} {h₂ : D.IsDirectedCycle C₂} :
    Cycle.mk C₁ h₁ = Cycle.mk C₂ h₂ ↔ C₁ ~r C₂ :=
  Quotient.eq (r := D.cycleSetoid)

/-- Rotating a directed cycle list yields the same element of `D.Cycle`. -/
theorem mk_rotate {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) (k : ℕ) :
    Cycle.mk (C.rotate k) (hC.rotate k) = Cycle.mk C hC :=
  mk_eq_mk_iff.mpr (.symm ⟨k, rfl⟩)

/-- Induction principle for `D.Cycle`. -/
@[elab_as_elim]
theorem ind {D : Digraph V} {motive : D.Cycle → Prop}
    (h : ∀ (C : List V) (hC : D.IsDirectedCycle C), motive (Cycle.mk C hC))
    (c : D.Cycle) : motive c :=
  Quotient.ind (fun ⟨C, hC⟩ ↦ h C hC) c

/-- Every `c : D.Cycle` is represented by some directed cycle list `C`. -/
theorem exists_rep {D : Digraph V} (c : D.Cycle) :
    ∃ (C : List V) (hC : D.IsDirectedCycle C), Cycle.mk C hC = c :=
  Quotient.inductionOn c fun ⟨C, hC⟩ ↦ ⟨C, hC, rfl⟩

/-- The set of vertices visited by a directed cycle `c : D.Cycle`. -/
def verts {D : Digraph V} (c : D.Cycle) : Set V :=
  Quotient.lift (fun C : {C : List V // D.IsDirectedCycle C} ↦ {v | v ∈ C.val})
    (fun _ _ h ↦ Set.ext fun _ ↦ (cycleSetoid_rel_iff.mp h).mem_iff) c

lemma verts_def {D : Digraph V} (c : D.Cycle) :
    c.verts = Quotient.lift (fun C : {C : List V // D.IsDirectedCycle C} ↦ {v | v ∈ C.val})
      (fun _ _ h ↦ Set.ext fun _ ↦ (cycleSetoid_rel_iff.mp h).mem_iff) c := rfl

@[simp] theorem verts_mk {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) :
    (Cycle.mk C hC).verts = {v | v ∈ C} := rfl

@[simp, grind =] theorem mem_verts_mk {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C)
    (v : V) : v ∈ (Cycle.mk C hC).verts ↔ v ∈ C := .rfl

/-- Every directed cycle visits at least one vertex. -/
theorem verts_nonempty {D : Digraph V} (c : D.Cycle) : c.verts.Nonempty := by
  induction c using Cycle.ind with
  | h C hC =>
    obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C hC.ne_nil
    exact ⟨v, hv⟩

/-- Every vertex on a directed cycle `c` has an out-neighbor on `c`. -/
theorem exists_adj_of_mem_verts {D : Digraph V} (c : D.Cycle) :
    ∀ v ∈ c.verts, ∃ w ∈ c.verts, D.Adj v w := by
  induction c using Cycle.ind with
  | h C hC =>
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_verts_mk C hC v |>.mp hv)
    have hi_len : i < C.length := hi
    by_cases hi1 : i + 1 < C.length
    · exact ⟨C[i + 1], List.getElem_mem hi1, List.isChain_iff_getElem.mp hC.isChain i hi1⟩
    · have hilast : C[i]'hi_len = C.getLast hC.ne_nil := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      refine ⟨C.head hC.ne_nil, List.head_mem hC.ne_nil, ?_⟩
      rw [hilast]
      exact hC.adj_getLast_head

/-- The finite set of vertices visited by `c : D.Cycle`, defined classically without requiring
`[DecidableEq V]` or `[Fintype V]`. -/
noncomputable def finset {D : Digraph V} (c : D.Cycle) : Finset V := by
  classical
  exact Quotient.lift (fun C : {C : List V // D.IsDirectedCycle C} ↦ C.val.toFinset)
    (fun _ _ h ↦ by ext v; simp [(cycleSetoid_rel_iff.mp h).mem_iff]) c

lemma finset_def {D : Digraph V} (c : D.Cycle) : (c.finset : Set V) = c.verts := by
  classical
  induction c using Cycle.ind with
  | h C hC =>
    ext v
    simp only [finset, Cycle.mk, Quotient.lift_mk, Finset.mem_coe, List.mem_toFinset]
    rfl

@[simp] theorem finset_mk {D : Digraph V} [DecidableEq V] (C : List V)
    (hC : D.IsDirectedCycle C) : (Cycle.mk C hC).finset = C.toFinset := by
  ext v
  simp only [finset, Cycle.mk, Quotient.lift_mk, List.mem_toFinset]

@[simp, grind =] theorem mem_finset_iff {D : Digraph V} {c : D.Cycle} {v : V} :
    v ∈ c.finset ↔ v ∈ c.verts := by
  rw [← Finset.mem_coe, finset_def]

@[simp] theorem coe_finset {D : Digraph V} (c : D.Cycle) : (c.finset : Set V) = c.verts :=
  finset_def c

/-- The finite vertex set of a directed cycle is nonempty. -/
theorem finset_nonempty {D : Digraph V} (c : D.Cycle) : c.finset.Nonempty :=
  let ⟨v, hv⟩ := c.verts_nonempty
  ⟨v, mem_finset_iff.mpr hv⟩

/-- The length (number of vertices/arcs) of a directed cycle `c : D.Cycle`. -/
def length {D : Digraph V} (c : D.Cycle) : ℕ :=
  Quotient.lift (fun C : {C : List V // D.IsDirectedCycle C} ↦ C.val.length)
    (fun _ _ h ↦ (cycleSetoid_rel_iff.mp h).perm.length_eq) c

lemma length_def {D : Digraph V} (c : D.Cycle) :
    c.length = Quotient.lift (fun C : {C : List V // D.IsDirectedCycle C} ↦ C.val.length)
      (fun _ _ h ↦ (cycleSetoid_rel_iff.mp h).perm.length_eq) c := rfl

@[simp] theorem length_mk {D : Digraph V} (C : List V) (hC : D.IsDirectedCycle C) :
    (Cycle.mk C hC).length = C.length := rfl

/-- Every directed cycle has positive length. -/
theorem length_pos {D : Digraph V} (c : D.Cycle) : 0 < c.length := by
  induction c using Cycle.ind with
  | h C hC => exact hC.isDirectedPath.length_pos

/-- Every directed cycle in a loopless digraph has length at least `2`. -/
theorem two_le_length_of_isLoopless {D : Digraph V} (hloop : D.IsLoopless) (c : D.Cycle) :
    2 ≤ c.length := by
  induction c using Cycle.ind with
  | h C hC => exact hC.two_le_length_of_isLoopless hloop

/-- The cardinality of `c.finset` equals `c.length`. -/
@[simp] theorem card_finset_eq_length {D : Digraph V} (c : D.Cycle) :
    c.finset.card = c.length := by
  classical
  induction c using Cycle.ind with
  | h C hC => rw [finset_mk, length_mk, List.toFinset_card_of_nodup hC.nodup]

/-- The `Set.ncard` of `c.verts` equals `c.length`. -/
theorem ncard_verts_eq_length {D : Digraph V} (c : D.Cycle) : c.verts.ncard = c.length := by
  rw [← c.coe_finset, Set.ncard_coe_finset, c.card_finset_eq_length]

end Cycle

/-- A digraph on a finite vertex type has finitely many directed cycles up to rotation. -/
instance instFiniteCycle [Finite V] (D : Digraph V) : Finite D.Cycle := by
  cases nonempty_fintype V
  let emb : {C : List V // D.IsDirectedCycle C} → Σ n : Fin (Fintype.card V + 1), Fin n → V :=
    fun C ↦ ⟨⟨C.val.length, Nat.lt_succ_of_le C.property.nodup.length_le_card⟩, fun i ↦ C.val[i]⟩
  have hemb : Function.Injective emb := by
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ hEq
    have hlen : L₁.length = L₂.length := Fin.mk.inj (congrArg Sigma.fst hEq)
    have hfn : (fun i : Fin L₁.length ↦ L₁[i]) ≍ (fun i : Fin L₂.length ↦ L₂[i]) := by
      have hsnd := (Sigma.ext_iff.mp hEq).2
      simpa [emb] using hsnd
    have hget := (Fin.heq_fun_iff hlen).mp hfn
    apply Subtype.ext
    refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
    exact hget ⟨i, hi₁⟩
  have : Finite {C : List V // D.IsDirectedCycle C} := Finite.of_injective emb hemb
  exact Quotient.finite D.cycleSetoid

/-- Canonical `Fintype` instance on `D.Cycle` for a finite vertex type `V`. -/
noncomputable instance instFintypeCycle [Finite V] (D : Digraph V) : Fintype D.Cycle :=
  Fintype.ofFinite D.Cycle

namespace Cycle

/-- Lift a directed cycle along a spanning subdigraph inclusion `D₁ ≤ D₂`. -/
def mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (c : D₁.Cycle) : D₂.Cycle :=
  Quotient.map (sb := D₂.cycleSetoid)
    (fun C : {C : List V // D₁.IsDirectedCycle C} ↦ ⟨C.val, C.property.mono hle⟩)
    (fun {_ _} h ↦ (cycleSetoid_rel_iff (D := D₂)).mpr ((cycleSetoid_rel_iff (D := D₁)).mp h)) c

lemma mono_def {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (c : D₁.Cycle) :
    c.mono hle = Quotient.map (sb := D₂.cycleSetoid)
      (fun C : {C : List V // D₁.IsDirectedCycle C} ↦ ⟨C.val, C.property.mono hle⟩)
      (fun {_ _} h ↦ (cycleSetoid_rel_iff (D := D₂)).mpr ((cycleSetoid_rel_iff (D := D₁)).mp h))
      c := rfl

@[simp] theorem mono_mk {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (C : List V)
    (hC : D₁.IsDirectedCycle C) : (Cycle.mk C hC).mono hle = Cycle.mk C (hC.mono hle) := rfl

@[simp] theorem verts_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (c : D₁.Cycle) :
    (c.mono hle).verts = c.verts := by
  induction c using Cycle.ind with
  | h C hC => rfl

@[simp] theorem finset_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (c : D₁.Cycle) :
    (c.mono hle).finset = c.finset := by
  ext v; simp [mem_finset_iff]

@[simp] theorem length_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (c : D₁.Cycle) :
    (c.mono hle).length = c.length := by
  induction c using Cycle.ind with
  | h C hC => rfl

/-- Lifting directed cycles along a spanning subdigraph inclusion is injective. -/
theorem mono_injective {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    Function.Injective (Cycle.mono hle) := by
  intro c₁ c₂ hEq
  induction c₁ using Cycle.ind with
  | h C₁ h₁ =>
    induction c₂ using Cycle.ind with
    | h C₂ h₂ =>
      simp only [mono_mk, mk_eq_mk_iff] at hEq ⊢
      exact hEq

@[simp] theorem mono_refl {D : Digraph V} (c : D.Cycle) : c.mono le_rfl = c := by
  induction c using Cycle.ind with
  | h C hC => rfl

/-- Composing spanning subdigraph inclusions commutes with lifting directed cycles. -/
theorem mono_trans {D₁ D₂ D₃ : Digraph V} (h₁₂ : D₁ ≤ D₂) (h₂₃ : D₂ ≤ D₃) (c : D₁.Cycle) :
    (c.mono h₁₂).mono h₂₃ = c.mono (h₁₂.trans h₂₃) := by
  induction c using Cycle.ind with
  | h C hC => rfl

/-- Lift a directed cycle in `D.induce S` along `Subtype.val` to a directed cycle in `D`. -/
def mapSubtypeVal {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) : D.Cycle :=
  Quotient.map
    (fun C : {C : List S // (D.induce S).IsDirectedCycle C} ↦
      ⟨C.val.map Subtype.val, C.property.map_subtypeVal⟩)
    (fun {_ _} h ↦ cycleSetoid_rel_iff.mpr ((cycleSetoid_rel_iff.mp h).map Subtype.val)) c

lemma mapSubtypeVal_def {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) :
    c.mapSubtypeVal = Quotient.map
      (fun C : {C : List S // (D.induce S).IsDirectedCycle C} ↦
        ⟨C.val.map Subtype.val, C.property.map_subtypeVal⟩)
      (fun {_ _} h ↦ cycleSetoid_rel_iff.mpr ((cycleSetoid_rel_iff.mp h).map Subtype.val)) c := rfl

@[simp] theorem mapSubtypeVal_mk {D : Digraph V} {S : Set V} (C : List S)
    (hC : (D.induce S).IsDirectedCycle C) :
    (Cycle.mk C hC).mapSubtypeVal = Cycle.mk (C.map Subtype.val) hC.map_subtypeVal := rfl

@[simp] theorem verts_mapSubtypeVal {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) :
    c.mapSubtypeVal.verts = Subtype.val '' c.verts := by
  induction c using Cycle.ind with
  | h C hC =>
    ext v
    simp only [mapSubtypeVal_mk, mem_verts_mk, List.mem_map, Set.mem_image]

@[simp] theorem finset_mapSubtypeVal {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) :
    c.mapSubtypeVal.finset = c.finset.map ⟨Subtype.val, Subtype.val_injective⟩ := by
  ext v
  simp [mem_finset_iff]

@[simp] theorem length_mapSubtypeVal {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) :
    c.mapSubtypeVal.length = c.length := by
  induction c using Cycle.ind with
  | h C hC => simp

/-- Every vertex of a cycle lifted from `D.induce S` belongs to `S`. -/
theorem verts_mapSubtypeVal_subset {D : Digraph V} {S : Set V} (c : (D.induce S).Cycle) :
    c.mapSubtypeVal.verts ⊆ S := by
  rw [verts_mapSubtypeVal]
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Lifting directed cycles from `D.induce S` along `Subtype.val` is injective. -/
theorem mapSubtypeVal_injective {D : Digraph V} {S : Set V} :
    Function.Injective (Cycle.mapSubtypeVal (D := D) (S := S)) := by
  intro c₁ c₂ hEq
  induction c₁ using Cycle.ind with
  | h C₁ h₁ =>
    induction c₂ using Cycle.ind with
    | h C₂ h₂ =>
      simp only [mapSubtypeVal_mk, mk_eq_mk_iff] at hEq ⊢
      obtain ⟨k, hk⟩ := hEq
      rw [← List.map_rotate] at hk
      exact ⟨k, list_map_injective Subtype.val_injective hk⟩

/-- Every cycle in `D.deleteVertices S` is vertex-disjoint from `S`. -/
theorem disjoint_verts_of_deleteVertices {D : Digraph V} {S : Set V}
    (c : (D.deleteVertices S).Cycle) : Disjoint (c.mono (D.deleteVertices_le S)).verts S := by
  rw [verts_mono, Set.disjoint_left]
  intro v hv hvS
  obtain ⟨w, -, hadj⟩ := c.exists_adj_of_mem_verts v hv
  exact ((deleteVertices_adj D S v w).mp hadj).1 hvS

/-- Lift a cycle of `D.deleteVertices S` to a cycle of `D`. -/
def ofDeleteVertices {D : Digraph V} {S : Set V} (c : (D.deleteVertices S).Cycle) : D.Cycle :=
  c.mono (D.deleteVertices_le S)

lemma ofDeleteVertices_def {D : Digraph V} {S : Set V} (c : (D.deleteVertices S).Cycle) :
    c.ofDeleteVertices = c.mono (D.deleteVertices_le S) := rfl

@[simp] theorem verts_ofDeleteVertices {D : Digraph V} {S : Set V}
    (c : (D.deleteVertices S).Cycle) : c.ofDeleteVertices.verts = c.verts :=
  verts_mono (D.deleteVertices_le S) c

@[simp] theorem finset_ofDeleteVertices {D : Digraph V} {S : Set V}
    (c : (D.deleteVertices S).Cycle) : c.ofDeleteVertices.finset = c.finset :=
  finset_mono (D.deleteVertices_le S) c

@[simp] theorem length_ofDeleteVertices {D : Digraph V} {S : Set V}
    (c : (D.deleteVertices S).Cycle) : c.ofDeleteVertices.length = c.length :=
  length_mono (D.deleteVertices_le S) c

/-- Lifting directed cycles from `D.deleteVertices S` to `D` is injective. -/
theorem ofDeleteVertices_injective {D : Digraph V} {S : Set V} :
    Function.Injective (ofDeleteVertices (D := D) (S := S)) :=
  mono_injective (D.deleteVertices_le S)

/-- Restrict a cycle `c` of `D` disjoint from `S` to a cycle of `D.deleteVertices S`. -/
noncomputable def toDeleteVertices {D : Digraph V} {S : Set V} {c : D.Cycle}
    (hc : Disjoint c.verts S) : (D.deleteVertices S).Cycle := by
  classical
  let opt : Option (D.deleteVertices S).Cycle :=
    Quotient.liftOn c
      (fun C ↦ if h : ∀ v ∈ C.val, v ∉ S then
        some (Cycle.mk C.val (C.property.deleteVertices h)) else none)
      (fun C₁ C₂ hrot ↦ by
        have hrot' : C₁.val ~r C₂.val := hrot
        have hiff : (∀ v ∈ C₁.val, v ∉ S) ↔ (∀ v ∈ C₂.val, v ∉ S) :=
          ⟨fun h v hv ↦ h v (hrot'.mem_iff.mpr hv), fun h v hv ↦ h v (hrot'.mem_iff.mp hv)⟩
        split_ifs
        · exact congrArg some (mk_eq_mk_iff.mpr hrot')
        · exact absurd (hiff.mp ‹_›) ‹_›
        · exact absurd (hiff.mpr ‹_›) ‹_›
        · rfl)
  have hsome : opt.isSome := by
    induction c using Cycle.ind with
    | h C hC =>
      have hdisj : ∀ v ∈ C, v ∉ S := fun _ hv ↦ Set.disjoint_left.mp hc hv
      change (Quotient.liftOn (Quotient.mk D.cycleSetoid ⟨C, hC⟩)
        (fun C ↦ if h : ∀ v ∈ C.val, v ∉ S then
          some (Cycle.mk C.val (C.property.deleteVertices h)) else none) _).isSome = true
      rw [Quotient.liftOn_mk]
      split_ifs with h'
      · rfl
      · exact (h' hdisj).elim
  exact opt.get hsome

@[simp] theorem toDeleteVertices_mk {D : Digraph V} {S : Set V} {C : List V}
    (hC : D.IsDirectedCycle C) (hc : Disjoint (Cycle.mk C hC).verts S) :
    (Cycle.mk C hC).toDeleteVertices hc =
      Cycle.mk C (hC.deleteVertices fun _ hv ↦ Set.disjoint_left.mp hc hv) := by
  classical
  have hdisj : ∀ v ∈ C, v ∉ S := fun v hv ↦ Set.disjoint_left.mp hc hv
  dsimp only [toDeleteVertices]
  change (Quotient.liftOn (Quotient.mk D.cycleSetoid ⟨C, hC⟩)
    (fun C ↦ if h : ∀ v ∈ C.val, v ∉ S then
      some (Cycle.mk C.val (C.property.deleteVertices h)) else none) _).get _ = _
  simp only [Quotient.liftOn_mk]
  split_ifs
  rfl

@[simp] theorem ofDeleteVertices_toDeleteVertices {D : Digraph V} {S : Set V} {c : D.Cycle}
    (hc : Disjoint c.verts S) : (c.toDeleteVertices hc).ofDeleteVertices = c := by
  induction c using Cycle.ind with
  | h C hC => simp [ofDeleteVertices_def]

@[simp] theorem toDeleteVertices_ofDeleteVertices {D : Digraph V} {S : Set V}
    (c : (D.deleteVertices S).Cycle) :
    c.ofDeleteVertices.toDeleteVertices c.disjoint_verts_of_deleteVertices = c :=
  ofDeleteVertices_injective (ofDeleteVertices_toDeleteVertices _)

@[simp] theorem verts_toDeleteVertices {D : Digraph V} {S : Set V} {c : D.Cycle}
    (hc : Disjoint c.verts S) : (c.toDeleteVertices hc).verts = c.verts := by
  rw [← verts_ofDeleteVertices, ofDeleteVertices_toDeleteVertices]

@[simp] theorem finset_toDeleteVertices {D : Digraph V} {S : Set V} {c : D.Cycle}
    (hc : Disjoint c.verts S) : (c.toDeleteVertices hc).finset = c.finset := by
  ext v; simp [mem_finset_iff]

@[simp] theorem length_toDeleteVertices {D : Digraph V} {S : Set V} {c : D.Cycle}
    (hc : Disjoint c.verts S) : (c.toDeleteVertices hc).length = c.length := by
  rw [← length_ofDeleteVertices, ofDeleteVertices_toDeleteVertices]

end Cycle

/-- A digraph isomorphism `φ : D.Iso E` induces an equivalence `D.Cycle ≃ E.Cycle` preserving
vertex sets and lengths. -/
def Iso.cycleEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.Cycle ≃ E.Cycle where
  toFun := Quotient.map (fun C ↦ ⟨C.val.map φ, C.property.map_iso φ⟩)
    (fun {_ _} h ↦ cycleSetoid_rel_iff.mpr ((cycleSetoid_rel_iff.mp h).map φ))
  invFun := Quotient.map (fun C ↦ ⟨C.val.map φ.symm, C.property.map_iso (φ.symm : E.Iso D)⟩)
    (fun {_ _} h ↦ cycleSetoid_rel_iff.mpr ((cycleSetoid_rel_iff.mp h).map φ.symm))
  left_inv c := by
    induction c using Cycle.ind with
    | h C hC =>
      change Cycle.mk ((C.map φ).map φ.symm) _ = Cycle.mk C hC
      rw [Cycle.mk_eq_mk_iff, List.map_map]
      simp only [Function.comp_def, RelIso.symm_apply_apply, List.map_id']
      exact .refl C
  right_inv c := by
    induction c using Cycle.ind with
    | h C hC =>
      change Cycle.mk ((C.map φ.symm).map φ) _ = Cycle.mk C hC
      rw [Cycle.mk_eq_mk_iff, List.map_map]
      simp only [Function.comp_def, RelIso.apply_symm_apply, List.map_id']
      exact .refl C

lemma Iso.cycleEquiv_def {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (C : List V) (hC : D.IsDirectedCycle C) :
    φ.cycleEquiv (Cycle.mk C hC) = Cycle.mk (C.map φ) (hC.map_iso φ) := rfl

@[simp] theorem Iso.cycleEquiv_mk {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (C : List V) (hC : D.IsDirectedCycle C) :
    φ.cycleEquiv (Cycle.mk C hC) = Cycle.mk (C.map φ) (hC.map_iso φ) := rfl

@[simp] theorem Iso.cycleEquiv_symm {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    φ.cycleEquiv.symm = Iso.cycleEquiv (φ.symm : E.Iso D) := rfl

@[simp] theorem Iso.verts_cycleEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : D.Cycle) : (φ.cycleEquiv c).verts = φ '' c.verts := by
  induction c using Cycle.ind with
  | h C hC =>
    ext w
    simp only [Iso.cycleEquiv_mk, Cycle.mem_verts_mk, List.mem_map, Set.mem_image]

@[simp] theorem Iso.finset_cycleEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : D.Cycle) : (φ.cycleEquiv c).finset = c.finset.map φ.toEquiv.toEmbedding := by
  ext w
  simp only [Cycle.mem_finset_iff, Iso.verts_cycleEquiv, Set.mem_image, Finset.mem_map,
    Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]

@[simp] theorem Iso.length_cycleEquiv {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (c : D.Cycle) : (φ.cycleEquiv c).length = c.length := by
  induction c using Cycle.ind with
  | h C hC => simp

/-- **Closed-walk cycle extraction**: every nonempty closed directed walk `W` contains the vertex
set of some directed cycle `c : D.Cycle`. -/
theorem exists_cycle_of_closed_walk {D : Digraph V} {W : List V} (hne : W ≠ [])
    (hchain : W.IsChain D.Adj) (hclose : D.Adj (W.getLast hne) (W.head hne)) :
    ∃ c : D.Cycle, c.verts ⊆ {v | v ∈ W} := by
  induction hlen : W.length using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    by_cases hnd : W.Nodup
    · exact ⟨Cycle.mk W ⟨hne, hnd, hchain, hclose⟩, fun _ hv ↦ hv⟩
    · have hinj : ¬ Function.Injective (fun i : Fin W.length ↦ W[i.val]) := by
        rwa [← List.nodup_iff_injective_getElem]
      rw [Function.Injective] at hinj
      push Not at hinj
      obtain ⟨a, b, hEq, hab⟩ := hinj
      wlog hlt : a.val < b.val generalizing a b
      · have hgt : b.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hab.symm)
        exact this b a hEq.symm hab.symm hgt
      let W' : List V := (W.drop a.val).take (b.val - a.val)
      have hW'_len : W'.length = b.val - a.val := by
        simp only [W', List.length_take, List.length_drop]
        omega
      have hW'_ne : W' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hW'_lt : W'.length < n := by omega
      have hW'_chain : W'.IsChain D.Adj := (hchain.drop a.val).take (b.val - a.val)
      have hW'_get : ∀ (k : ℕ) (hk : k < W'.length),
          W'[k] = W[a.val + k]'(by omega) := fun k hk ↦ by
        simp only [W', List.getElem_take, List.getElem_drop]
      have hW'_head : W'.head hW'_ne = W[a.val]'a.isLt := by
        rw [List.head_eq_getElem_zero, hW'_get 0 (by omega)]; simp
      have hW'_last : W'.getLast hW'_ne = W[b.val - 1]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have h1 : W'.length - 1 < W'.length := Nat.sub_lt (by omega) Nat.one_pos
        rw [hW'_get (W'.length - 1) h1]
        congr 1; omega
      have hW'_close : D.Adj (W'.getLast hW'_ne) (W'.head hW'_ne) := by
        have hEq_val : W[a.val] = W[b.val] := hEq
        rw [hW'_last, hW'_head, hEq_val]
        have hstep := List.isChain_iff_getElem.mp hchain (b.val - 1) (by omega)
        simpa [show b.val - 1 + 1 = b.val by omega] using hstep
      obtain ⟨c, hc⟩ := ih W'.length hW'_lt hW'_ne hW'_chain hW'_close rfl
      refine ⟨c, hc.trans fun v hv ↦ ?_⟩
      exact List.mem_of_mem_drop (List.mem_of_mem_take hv)

/-- Every nonempty finite digraph in which every vertex has at least one outgoing arc contains a
directed cycle. -/
theorem exists_cycle_of_forall_outDegree_pos [Finite V] [Nonempty V] {D : Digraph V}
    (hdeg : ∀ v : V, ∃ w : V, D.Adj v w) : Nonempty D.Cycle := by
  cases nonempty_fintype V
  let f : V → V := fun v ↦ (hdeg v).choose
  have hf : ∀ v : V, D.Adj v (f v) := fun v ↦ (hdeg v).choose_spec
  let v₀ : V := Classical.arbitrary V
  let g : Fin (Fintype.card V + 1) → V := fun k ↦ (f^[k.val]) v₀
  obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  wlog hlt : a.val < b.val generalizing a b
  · have hgt : b.val < a.val := lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_iff.mpr hab.symm)
    exact this b a hab.symm hEq.symm hgt
  let W : List V := (List.range (b.val - a.val)).map fun k ↦ (f^[a.val + k]) v₀
  have hW_ne : W ≠ [] := by
    refine List.ne_nil_of_length_pos ?_
    simp only [W, List.length_map, List.length_range]; omega
  have hW_chain : W.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [W, List.getElem_map, List.getElem_range]
    rw [show a.val + (i + 1) = (a.val + i) + 1 by omega, Function.iterate_succ_apply']
    exact hf _
  have hW_close : D.Adj (W.getLast hW_ne) (W.head hW_ne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [W, List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      add_zero]
    have hstep : f ((f^[a.val + (b.val - a.val - 1)]) v₀) = (f^[a.val]) v₀ := by
      rw [← Function.iterate_succ_apply' f (a.val + (b.val - a.val - 1)) v₀,
        show (a.val + (b.val - a.val - 1)).succ = b.val by omega]
      exact hEq.symm
    have hadj := hf ((f^[a.val + (b.val - a.val - 1)]) v₀)
    rwa [hstep] at hadj
  obtain ⟨c, _⟩ := exists_cycle_of_closed_walk hW_ne hW_chain hW_close
  exact ⟨c⟩

/-- Every nonempty finite digraph with strictly positive outdegree at every vertex contains a
directed cycle. -/
theorem exists_cycle_of_forall_outDegree_pos_fintype [Fintype V] [Nonempty V] {D : Digraph V}
    (hdeg : ∀ v : V, 0 < D.outDegree v) : Nonempty D.Cycle :=
  exists_cycle_of_forall_outDegree_pos fun v ↦ outDegree_pos_iff.mp (hdeg v)

/-- Every nonempty finite digraph with strictly positive indegree at every vertex contains a
directed cycle. -/
theorem exists_cycle_of_forall_inDegree_pos [Fintype V] [Nonempty V] {D : Digraph V}
    (hdeg : ∀ v : V, 0 < D.inDegree v) : Nonempty D.Cycle := by
  have hrev_deg : ∀ v : V, 0 < D.reverse.outDegree v := fun v ↦ by
    simpa [outDegree_reverse] using hdeg v
  obtain ⟨c⟩ := exists_cycle_of_forall_outDegree_pos_fintype hrev_deg
  induction c using Cycle.ind with
  | h C hC =>
    have hne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hC.ne_nil
    have hnd : C.reverse.Nodup := List.nodup_reverse.mpr hC.nodup
    have hchain : C.reverse.IsChain D.Adj := by
      rw [List.isChain_reverse]
      exact hC.isChain.imp fun _ _ h ↦ h
    have hclose : D.Adj (C.reverse.getLast hne) (C.reverse.head hne) := by
      rw [List.getLast_reverse, List.head_reverse]
      exact hC.adj_getLast_head
    exact ⟨Cycle.mk C.reverse ⟨hne, hnd, hchain, hclose⟩⟩

end CycleQuotient

/-! ### Section 2: Disjoint Cycle Packings, Cycle Packing Number, and Loop Decomposition -/

section CyclePacking
variable {V : Type*}

/-- `D.HasCyclePacking k` holds when `D` contains `k` pairwise vertex-disjoint directed cycles. -/
def HasCyclePacking (D : Digraph V) (k : ℕ) : Prop :=
  ∃ Cs : Finset D.Cycle, Cs.card = k ∧ (Cs : Set D.Cycle).PairwiseDisjoint Cycle.verts

lemma hasCyclePacking_def (D : Digraph V) (k : ℕ) :
    D.HasCyclePacking k =
      ∃ Cs : Finset D.Cycle, Cs.card = k ∧ (Cs : Set D.Cycle).PairwiseDisjoint Cycle.verts := rfl

/-- Characterization of `Digraph.HasCyclePacking`.
(Tagged `@[grind =]` rather than `@[simp]` so `hasCyclePacking_zero` and
`hasCyclePacking_bot_iff` remain in `simpNF`.) -/
@[grind =] theorem hasCyclePacking_iff {D : Digraph V} {k : ℕ} :
    D.HasCyclePacking k ↔
      ∃ Cs : Finset D.Cycle, Cs.card = k ∧ (Cs : Set D.Cycle).PairwiseDisjoint Cycle.verts := .rfl

/-- Every digraph admits a directed cycle packing of size `0`. -/
@[simp] theorem hasCyclePacking_zero (D : Digraph V) : D.HasCyclePacking 0 :=
  ⟨∅, rfl, by simp⟩

/-- The empty digraph `⊥` admits a directed cycle packing of size `k` if and only if `k = 0`. -/
@[simp] theorem hasCyclePacking_bot_iff {k : ℕ} :
    (⊥ : Digraph V).HasCyclePacking k ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun hk ↦ hk ▸ hasCyclePacking_zero ⊥⟩
  obtain ⟨Cs, hcard, _⟩ := hasCyclePacking_iff.mp h
  have hemp : Cs = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c _
    induction c using Cycle.ind with
    | h C hC => exact hC.adj_getLast_head
  rw [hemp, Finset.card_empty] at hcard
  exact hcard.symm

/-- Cycle packings are downward closed in the packing size `k`. -/
theorem HasCyclePacking.of_le {D : Digraph V} {j k : ℕ} (h : D.HasCyclePacking k) (hjk : j ≤ k) :
    D.HasCyclePacking j := by
  obtain ⟨Cs, hcard, hdisj⟩ := h
  obtain ⟨Cs', hsub, hcard'⟩ := Finset.exists_subset_card_eq (hcard ▸ hjk)
  exact ⟨Cs', hcard', hdisj.subset hsub⟩

private lemma hasCyclePacking_map {W : Type*} {D : Digraph V} {E : Digraph W}
    (f : D.Cycle ↪ E.Cycle)
    (hf : ∀ c₁ c₂ : D.Cycle, Disjoint c₁.verts c₂.verts → Disjoint (f c₁).verts (f c₂).verts)
    {k : ℕ} (h : D.HasCyclePacking k) : E.HasCyclePacking k := by
  obtain ⟨Cs, hcard, hdisj⟩ := h
  refine ⟨Cs.map f, by simpa using hcard, ?_⟩
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Finset.mem_coe, Finset.mem_map] at hc₁ hc₂
  obtain ⟨c₁', hc₁', rfl⟩ := hc₁
  obtain ⟨c₂', hc₂', rfl⟩ := hc₂
  have hne' : c₁' ≠ c₂' := fun hEq ↦ hne (congrArg f hEq)
  exact hf c₁' c₂' (hdisj hc₁' hc₂' hne')

/-- Cycle packings are preserved under spanning subdigraph inclusion. -/
theorem HasCyclePacking.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {k : ℕ}
    (h : D₁.HasCyclePacking k) : D₂.HasCyclePacking k :=
  hasCyclePacking_map ⟨Cycle.mono hle, Cycle.mono_injective hle⟩
    (fun c₁ c₂ hd ↦ by
      dsimp only [Function.Embedding.coeFn_mk]
      rwa [Cycle.verts_mono, Cycle.verts_mono]) h

/-- Lifting a cycle packing from an induced subdigraph `D.induce S` to `D`. -/
theorem HasCyclePacking.mapSubtypeVal {D : Digraph V} {S : Set V} {k : ℕ}
    (h : (D.induce S).HasCyclePacking k) : D.HasCyclePacking k :=
  hasCyclePacking_map ⟨Cycle.mapSubtypeVal, Cycle.mapSubtypeVal_injective⟩
    (fun c₁ c₂ hd ↦ by
      dsimp only [Function.Embedding.coeFn_mk]
      rw [Cycle.verts_mapSubtypeVal, Cycle.verts_mapSubtypeVal, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
      exact Set.disjoint_left.mp hd ha (Subtype.val_injective hEq ▸ hb)) h

/-- Lifting a cycle packing from `D.deleteVertices S` to `D`. -/
theorem HasCyclePacking.of_deleteVertices {D : Digraph V} {S : Set V} {k : ℕ}
    (h : (D.deleteVertices S).HasCyclePacking k) : D.HasCyclePacking k :=
  h.mono (D.deleteVertices_le S)

private lemma hasCyclePacking_of_iso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} (h : D.HasCyclePacking k) : E.HasCyclePacking k :=
  hasCyclePacking_map φ.cycleEquiv.toEmbedding
    (fun c₁ c₂ hd ↦ by
      change Disjoint (φ.cycleEquiv c₁).verts (φ.cycleEquiv c₂).verts
      rw [φ.verts_cycleEquiv, φ.verts_cycleEquiv, Set.disjoint_left]
      rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
      exact Set.disjoint_left.mp hd ha (φ.injective hEq ▸ hb)) h

/-- Digraph isomorphisms preserve and reflect directed cycle packings of size `k`. -/
theorem Iso.hasCyclePacking_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {k : ℕ} : D.HasCyclePacking k ↔ E.HasCyclePacking k :=
  ⟨hasCyclePacking_of_iso φ, hasCyclePacking_of_iso (φ.symm : E.Iso D)⟩

/-- Every cycle packing on a finite vertex type has size at most `Nat.card V`. -/
theorem HasCyclePacking.le_card_of_finite [Finite V] {D : Digraph V} {k : ℕ}
    (h : D.HasCyclePacking k) : k ≤ Nat.card V := by
  classical
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card]
  obtain ⟨Cs, rfl, hdisj⟩ := h
  have hpw : (Cs : Set D.Cycle).PairwiseDisjoint Cycle.finset := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁.finset c₂.finset
    rw [← Finset.disjoint_coe, Cycle.coe_finset, Cycle.coe_finset]
    exact hdisj hc₁ hc₂ hne
  calc Cs.card
      = ∑ _c ∈ Cs, 1 := by simp
    _ ≤ ∑ c ∈ Cs, c.finset.card :=
        Finset.sum_le_sum fun c _ ↦ by rw [c.card_finset_eq_length]; exact c.length_pos
    _ = (Cs.biUnion Cycle.finset).card := (Finset.card_biUnion hpw).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- In a finite loopless digraph, every cycle packing of size `k` satisfies
`2 * k ≤ Fintype.card V`. -/
theorem HasCyclePacking.two_mul_le_card_of_isLoopless [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) {k : ℕ} (h : D.HasCyclePacking k) : 2 * k ≤ Fintype.card V := by
  classical
  obtain ⟨Cs, rfl, hdisj⟩ := h
  have hpw : (Cs : Set D.Cycle).PairwiseDisjoint Cycle.finset := by
    intro c₁ hc₁ c₂ hc₂ hne
    change Disjoint c₁.finset c₂.finset
    rw [← Finset.disjoint_coe, Cycle.coe_finset, Cycle.coe_finset]
    exact hdisj hc₁ hc₂ hne
  calc 2 * Cs.card
      = ∑ _c ∈ Cs, 2 := by simp [mul_comm]
    _ ≤ ∑ c ∈ Cs, c.finset.card :=
        Finset.sum_le_sum fun c _ ↦ by
          rw [c.card_finset_eq_length]
          exact c.two_le_length_of_isLoopless hloop
    _ = (Cs.biUnion Cycle.finset).card := (Finset.card_biUnion hpw).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Characterization of `HasCyclePacking` via `Fin k`-indexed pairwise vertex-disjoint cycles. -/
theorem hasCyclePacking_iff_fin {D : Digraph V} {k : ℕ} :
    D.HasCyclePacking k ↔
      ∃ f : Fin k → D.Cycle, Pairwise (fun i j ↦ Disjoint (f i).verts (f j).verts) := by
  classical
  constructor
  · rintro ⟨Cs, hcard, hdisj⟩
    let e : Cs ≃ Fin k := Cs.equivFinOfCardEq hcard
    refine ⟨fun i ↦ (e.symm i).val, fun i j hij ↦ ?_⟩
    have hne : (e.symm i).val ≠ (e.symm j).val := fun hEq ↦
      hij (e.symm.injective (Subtype.ext hEq))
    exact hdisj (e.symm i).property (e.symm j).property hne
  · rintro ⟨f, hpw⟩
    have hinj : Function.Injective f := fun i j hEq ↦ by
      by_contra hij
      have hdisj : Disjoint (f i).verts (f j).verts := hpw hij
      rw [hEq, disjoint_self] at hdisj
      exact (f j).verts_nonempty.ne_empty hdisj
    refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hc₁ hc₂
    obtain ⟨i, _, rfl⟩ := hc₁
    obtain ⟨j, _, rfl⟩ := hc₂
    have hij : i ≠ j := fun hEq ↦ hne (congrArg f hEq)
    exact hpw hij

/-- The cycle packing number of `D`: the maximum number of pairwise vertex-disjoint directed
cycles in `D`. -/
noncomputable def cyclePackingNum (D : Digraph V) : ℕ :=
  sSup {k : ℕ | D.HasCyclePacking k}

lemma cyclePackingNum_def (D : Digraph V) :
    D.cyclePackingNum = sSup {k : ℕ | D.HasCyclePacking k} := rfl

private lemma bddAbove_hasCyclePacking [Finite V] (D : Digraph V) :
    BddAbove {k : ℕ | D.HasCyclePacking k} :=
  ⟨Nat.card V, fun _ hk ↦ hk.le_card_of_finite⟩

/-- Every finite digraph admits a directed cycle packing of size `D.cyclePackingNum`. -/
theorem hasCyclePacking_cyclePackingNum [Finite V] (D : Digraph V) :
    D.HasCyclePacking D.cyclePackingNum :=
  Nat.sSup_mem ⟨0, D.hasCyclePacking_zero⟩ (bddAbove_hasCyclePacking D)

/-- In a finite digraph, `D` admits a packing of `k` disjoint directed cycles iff
`k ≤ D.cyclePackingNum`. -/
theorem hasCyclePacking_iff_le_cyclePackingNum [Finite V] {D : Digraph V} {k : ℕ} :
    D.HasCyclePacking k ↔ k ≤ D.cyclePackingNum :=
  ⟨fun h ↦ le_csSup (bddAbove_hasCyclePacking D) h,
    fun hk ↦ D.hasCyclePacking_cyclePackingNum.of_le hk⟩

/-- Any directed cycle packing of size `k` in a finite digraph yields `k ≤ D.cyclePackingNum`. -/
theorem le_cyclePackingNum_of_hasCyclePacking [Finite V] {D : Digraph V} {k : ℕ}
    (h : D.HasCyclePacking k) : k ≤ D.cyclePackingNum :=
  hasCyclePacking_iff_le_cyclePackingNum.mp h

/-- Upper-bound characterization of `D.cyclePackingNum` on finite digraphs. -/
theorem cyclePackingNum_le_iff [Finite V] {D : Digraph V} {m : ℕ} :
    D.cyclePackingNum ≤ m ↔ ∀ k : ℕ, D.HasCyclePacking k → k ≤ m :=
  csSup_le_iff (bddAbove_hasCyclePacking D) ⟨0, D.hasCyclePacking_zero⟩

/-- Strict upper-bound characterization of `D.cyclePackingNum` on finite digraphs. -/
theorem cyclePackingNum_lt_iff_not_hasCyclePacking [Finite V] {D : Digraph V} {m : ℕ} :
    D.cyclePackingNum < m ↔ ¬ D.HasCyclePacking m := by
  rw [← not_le, ← hasCyclePacking_iff_le_cyclePackingNum]

/-- The empty digraph `⊥` has cycle packing number `0`. -/
@[simp] theorem cyclePackingNum_bot : (⊥ : Digraph V).cyclePackingNum = 0 := by
  rw [cyclePackingNum_def]
  have hset : {k : ℕ | (⊥ : Digraph V).HasCyclePacking k} = {0} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, hasCyclePacking_bot_iff]
  rw [hset, csSup_singleton]

/-- The cycle packing number is monotone under spanning subdigraph inclusion. -/
@[gcongr] theorem cyclePackingNum_mono [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₁.cyclePackingNum ≤ D₂.cyclePackingNum :=
  le_cyclePackingNum_of_hasCyclePacking (D₁.hasCyclePacking_cyclePackingNum.mono hle)

/-- Digraph isomorphisms preserve the cycle packing number. -/
theorem Iso.cyclePackingNum_eq {W : Type*} [Finite V] [Finite W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : D.cyclePackingNum = E.cyclePackingNum := by
  refine le_antisymm ?_ ?_
  · exact le_cyclePackingNum_of_hasCyclePacking
      (φ.hasCyclePacking_iff.mp D.hasCyclePacking_cyclePackingNum)
  · exact le_cyclePackingNum_of_hasCyclePacking
      (φ.hasCyclePacking_iff.mpr E.hasCyclePacking_cyclePackingNum)

/-- The cycle packing number of an induced subdigraph `D.induce S` is at most `D.cyclePackingNum`.
-/
theorem cyclePackingNum_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).cyclePackingNum ≤ D.cyclePackingNum :=
  le_cyclePackingNum_of_hasCyclePacking (D.induce S).hasCyclePacking_cyclePackingNum.mapSubtypeVal

/-- Deleting vertices cannot increase the cycle packing number. -/
theorem cyclePackingNum_deleteVertices_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.deleteVertices S).cyclePackingNum ≤ D.cyclePackingNum :=
  cyclePackingNum_mono (D.deleteVertices_le S)

/-- In a finite loopless digraph, `2 * D.cyclePackingNum ≤ Fintype.card V`. -/
theorem two_mul_cyclePackingNum_le_card [Fintype V] {D : Digraph V} (hloop : D.IsLoopless) :
    2 * D.cyclePackingNum ≤ Fintype.card V :=
  D.hasCyclePacking_cyclePackingNum.two_mul_le_card_of_isLoopless hloop

/-- In any finite digraph, `D.cyclePackingNum ≤ Fintype.card V`. -/
theorem cyclePackingNum_le_card [Fintype V] (D : Digraph V) :
    D.cyclePackingNum ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using D.hasCyclePacking_cyclePackingNum.le_card_of_finite

/-- Any finite digraph with strictly positive minimum outdegree has at least one directed cycle. -/
theorem one_le_cyclePackingNum_of_minOutDegree_pos [Fintype V] {D : Digraph V}
    (hdeg : 0 < D.minOutDegree) : 1 ≤ D.cyclePackingNum := by
  classical
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [minOutDegree_def, Set.range_eq_empty_iff.mpr h, Nat.sInf_empty] at hdeg
    exact Nat.lt_irrefl 0 hdeg
  obtain ⟨c⟩ := exists_cycle_of_forall_outDegree_pos_fintype
    fun v ↦ lt_of_lt_of_le hdeg (D.minOutDegree_le v)
  refine le_cyclePackingNum_of_hasCyclePacking ⟨{c}, Finset.card_singleton c, ?_⟩
  simp

/-- The set of vertices carrying a self-loop `(v, v)` in `D`. -/
def loopedVertices (D : Digraph V) : Set V := {v | D.Adj v v}

lemma loopedVertices_def (D : Digraph V) : D.loopedVertices = {v | D.Adj v v} := rfl

@[simp, grind =] theorem mem_loopedVertices_iff {D : Digraph V} {v : V} :
    v ∈ D.loopedVertices ↔ D.Adj v v := .rfl

@[simp] theorem loopedVertices_bot : (⊥ : Digraph V).loopedVertices = ∅ := rfl

@[simp] theorem loopedVertices_top : (⊤ : Digraph V).loopedVertices = Set.univ := rfl

/-- A digraph is loopless if and only if its set of looped vertices is empty. -/
theorem isLoopless_iff_loopedVertices_eq_empty {D : Digraph V} :
    D.IsLoopless ↔ D.loopedVertices = ∅ := by
  rw [isLoopless_iff, Set.eq_empty_iff_forall_notMem]; rfl

/-- Deleting all looped vertices from `D` yields a loopless digraph. -/
theorem isLoopless_deleteVertices_loopedVertices (D : Digraph V) :
    (D.deleteVertices D.loopedVertices).IsLoopless := by
  intro v hv
  rw [deleteVertices_adj] at hv
  exact hv.1 hv.2.2

private lemma isDirectedCycle_singleton_of_mem_loopedVertices {D : Digraph V} {v : V}
    (hv : v ∈ D.loopedVertices) : D.IsDirectedCycle [v] :=
  ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v, hv⟩

/-- **Loop-decomposition theorem for cycle packing**: on any finite vertex type, removing all
looped vertices splits `D.cyclePackingNum` into the number of self-loops plus the cycle packing
number of the loopless remainder `D.deleteVertices D.loopedVertices`. -/
theorem cyclePackingNum_eq_ncard_loopedVertices_add [Finite V] (D : Digraph V) :
    D.cyclePackingNum =
      D.loopedVertices.ncard + (D.deleteVertices D.loopedVertices).cyclePackingNum := by
  classical
  let L : Set V := D.loopedVertices
  let Lfin : Finset V := (Set.toFinite L).toFinset
  have hLcard : L.ncard = Lfin.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let D₀ : Digraph V := D.deleteVertices L
  refine le_antisymm ?_ ?_
  · obtain ⟨Cs, hcard, hdisj⟩ := D.hasCyclePacking_cyclePackingNum
    let Cs₁ : Finset D.Cycle := Cs.filter fun c ↦ ¬ Disjoint c.verts L
    let Cs₂ : Finset D.Cycle := Cs.filter fun c ↦ Disjoint c.verts L
    have hsplit : Cs.card = Cs₁.card + Cs₂.card := by
      simpa [Cs₁, Cs₂] using (Finset.card_filter_add_card_filter_not
        (p := fun c : D.Cycle ↦ ¬ Disjoint c.verts L) (s := Cs)).symm
    have hCs₁_le : Cs₁.card ≤ Lfin.card := by
      have hnonempty : ∀ c ∈ Cs₁, 1 ≤ (c.finset ∩ Lfin).card := fun c hc ↦ by
        have hc_not := (Finset.mem_filter.mp hc).2
        rw [Set.not_disjoint_iff] at hc_not
        obtain ⟨v, hv₁, hv₂⟩ := hc_not
        exact Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr
          ⟨Cycle.mem_finset_iff.mpr hv₁, (Set.Finite.mem_toFinset _).mpr hv₂⟩⟩
      have hpw : (Cs₁ : Set D.Cycle).PairwiseDisjoint fun c ↦ c.finset ∩ Lfin := by
        intro c₁ hc₁ c₂ hc₂ hne
        have hd := hdisj (Finset.mem_filter.mp (Finset.mem_coe.mp hc₁)).1
          (Finset.mem_filter.mp (Finset.mem_coe.mp hc₂)).1 hne
        change Disjoint (c₁.finset ∩ Lfin) (c₂.finset ∩ Lfin)
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        exact Set.disjoint_left.mp hd
          (Cycle.mem_finset_iff.mp (Finset.mem_inter.mp hv₁).1)
          (Cycle.mem_finset_iff.mp (Finset.mem_inter.mp hv₂).1)
      have hsub : Cs₁.biUnion (fun c ↦ c.finset ∩ Lfin) ⊆ Lfin := fun v hv ↦ by
        obtain ⟨c, _, hvc⟩ := Finset.mem_biUnion.mp hv
        exact (Finset.mem_inter.mp hvc).2
      calc Cs₁.card
          = ∑ _c ∈ Cs₁, 1 := by simp
        _ ≤ ∑ c ∈ Cs₁, (c.finset ∩ Lfin).card := Finset.sum_le_sum hnonempty
        _ = (Cs₁.biUnion fun c ↦ c.finset ∩ Lfin).card := (Finset.card_biUnion hpw).symm
        _ ≤ Lfin.card := Finset.card_le_card hsub
    have hCs₂_le : Cs₂.card ≤ D₀.cyclePackingNum := by
      let g : {c : D.Cycle // c ∈ Cs₂} → D₀.Cycle := fun c ↦
        c.val.toDeleteVertices (Finset.mem_filter.mp c.property).2
      have hginj : Function.Injective g := fun c₁ c₂ hEq ↦ by
        apply Subtype.ext
        have := congrArg Cycle.ofDeleteVertices hEq
        simpa [g] using this
      let Cs₀ : Finset D₀.Cycle := Cs₂.attach.image g
      have hCs₀_card : Cs₀.card = Cs₂.card := by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_attach]
      have hCs₀_disj : (Cs₀ : Set D₀.Cycle).PairwiseDisjoint Cycle.verts := by
        intro x hx y hy hne
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        obtain ⟨c₁, _, rfl⟩ := hx
        obtain ⟨c₂, _, rfl⟩ := hy
        have hne' : c₁.val ≠ c₂.val := fun hEq ↦ hne (congrArg g (Subtype.ext hEq))
        have hd := hdisj (Finset.mem_filter.mp c₁.property).1
            (Finset.mem_filter.mp c₂.property).1 hne'
        change Disjoint (g c₁).verts (g c₂).verts
        dsimp only [g]
        rw [Cycle.verts_toDeleteVertices, Cycle.verts_toDeleteVertices]
        exact hd
      exact le_cyclePackingNum_of_hasCyclePacking ⟨Cs₀, hCs₀_card, hCs₀_disj⟩
    calc D.cyclePackingNum
        = Cs.card := hcard.symm
      _ = Cs₁.card + Cs₂.card := hsplit
      _ ≤ Lfin.card + D₀.cyclePackingNum := Nat.add_le_add hCs₁_le hCs₂_le
      _ = D.loopedVertices.ncard + (D.deleteVertices D.loopedVertices).cyclePackingNum := by
          rw [← hLcard]
  · obtain ⟨Cs₀, hcard₀, hdisj₀⟩ := D₀.hasCyclePacking_cyclePackingNum
    let loopCyc : {v : V // v ∈ Lfin} → D.Cycle := fun v ↦
      Cycle.mk [v.val] (isDirectedCycle_singleton_of_mem_loopedVertices
        ((Set.Finite.mem_toFinset _).mp v.property))
    have hloop_inj : Function.Injective loopCyc := fun v₁ v₂ hEq ↦ by
      have hmem : v₁.val ∈ (loopCyc v₂).verts := by
        rw [← hEq]; simp [loopCyc]
      simp only [loopCyc, Cycle.mem_verts_mk, List.mem_singleton] at hmem
      exact Subtype.ext hmem
    let Cs_loop : Finset D.Cycle := Lfin.attach.image loopCyc
    have hloop_card : Cs_loop.card = Lfin.card := by
      rw [Finset.card_image_of_injective _ hloop_inj, Finset.card_attach]
    let Cs_rem : Finset D.Cycle :=
      Cs₀.map ⟨Cycle.ofDeleteVertices, Cycle.ofDeleteVertices_injective⟩
    have hrem_card : Cs_rem.card = D₀.cyclePackingNum := by
      simpa [Cs_rem] using hcard₀
    have hcross : ∀ c₁ ∈ Cs_loop, ∀ c₂ ∈ Cs_rem, Disjoint c₁.verts c₂.verts := by
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨c₂', _, rfl⟩ := Finset.mem_map.mp hc₂
      have hvL : v.val ∈ L := (Set.Finite.mem_toFinset _).mp v.property
      have hdisj_c₂ := c₂'.disjoint_verts_of_deleteVertices
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [loopCyc, Cycle.mem_verts_mk, List.mem_singleton] at hx₁
      rw [← hx₁] at hvL
      exact Set.disjoint_left.mp hdisj_c₂ hx₂ hvL
    have hdisj_lr : Disjoint Cs_loop Cs_rem := by
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      have hd := hcross c hc₁ c hc₂
      rw [disjoint_self] at hd
      exact c.verts_nonempty.ne_empty hd
    refine le_cyclePackingNum_of_hasCyclePacking
      ⟨Cs_loop ∪ Cs_rem, by rw [Finset.card_union_of_disjoint hdisj_lr, hloop_card, hrem_card,
        hLcard], ?_⟩
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Finset.mem_coe, Finset.mem_union] at hc₁ hc₂
    rcases hc₁ with hc₁ | hc₁ <;> rcases hc₂ with hc₂ | hc₂
    · obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hc₂
      have hvne : v₁.val ≠ v₂.val := fun hEq ↦ hne (congrArg loopCyc (Subtype.ext hEq))
      change Disjoint (loopCyc v₁).verts (loopCyc v₂).verts
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [loopCyc, Cycle.mem_verts_mk, List.mem_singleton] at hx₁ hx₂
      exact hvne (hx₁.symm.trans hx₂)
    · exact hcross c₁ hc₁ c₂ hc₂
    · exact (hcross c₂ hc₂ c₁ hc₁).symm
    · obtain ⟨c₁', hc₁', rfl⟩ := Finset.mem_map.mp hc₁
      obtain ⟨c₂', hc₂', rfl⟩ := Finset.mem_map.mp hc₂
      have hcne : c₁' ≠ c₂' := fun hEq ↦ hne (congrArg Cycle.ofDeleteVertices hEq)
      change Disjoint c₁'.ofDeleteVertices.verts c₂'.ofDeleteVertices.verts
      rw [Cycle.verts_ofDeleteVertices, Cycle.verts_ofDeleteVertices]
      exact hdisj₀ hc₁' hc₂' hcne

end CyclePacking

/-! ### Section 3: Out-Regular Spanning Subdigraphs and Terminal Strong Components -/

section RegularAndSinkSCC
variable {V : Type*}

/-- **Out-regular spanning subdigraph extraction**: every finite digraph `D` contains a spanning
subdigraph `D' ≤ D` in which every vertex has outdegree exactly `d`, for any `d ≤ D.minOutDegree`.
-/
theorem exists_le_forall_outDegree_eq [Fintype V] {D : Digraph V} {d : ℕ}
    (hd : d ≤ D.minOutDegree) : ∃ D' ≤ D, ∀ v : V, D'.outDegree v = d := by
  classical
  have hex : ∀ v : V, ∃ S : Finset V, S ⊆ Finset.univ.filter (fun w ↦ D.Adj v w) ∧ S.card = d := by
    intro v
    have hcard : d ≤ (Finset.univ.filter fun w ↦ D.Adj v w).card := by
      rw [← outDegree_eq_card_filter]
      exact hd.trans (D.minOutDegree_le v)
    exact Finset.exists_subset_card_eq hcard
  let S : V → Finset V := fun v ↦ (hex v).choose
  let D' : Digraph V := { Adj := fun v w ↦ w ∈ S v }
  refine ⟨D', fun v w hvw ↦ ?_, fun v ↦ ?_⟩
  · have hsub := (hex v).choose_spec.1
    exact (Finset.mem_filter.mp (hsub hvw)).2
  · rw [outDegree_def]
    have hset : D'.outNeighborSet v = (S v : Set V) := by
      ext w; simp [D']
    rw [hset, Set.ncard_coe_finset]
    exact (hex v).choose_spec.2

/-- **Terminal strong component extraction**: every nonempty finite digraph `D` has a sink
strongly connected component `S : D.SCC` whose induced subdigraph is strongly connected and
preserves the outdegree of every vertex in `S`. -/
theorem exists_isSink_scc_induce [Fintype V] [Nonempty V] (D : Digraph V) :
    ∃ S : D.SCC,
      S.IsSink ∧
      (D.induce (S.finset : Set V)).IsStronglyConnected ∧
      ∀ u : (S.finset : Set V), (D.induce (S.finset : Set V)).outDegree u = D.outDegree u.val := by
  obtain ⟨S, hS, -⟩ := D.exists_isSink_le (D.toSCC (Classical.arbitrary V))
  have hsc : (D.induce (S.finset : Set V)).IsStronglyConnected := by
    rw [S.coe_finset]
    exact isStronglyConnected_induce_scc S
  refine ⟨S, hS, hsc, fun u ↦ ?_⟩
  rw [outDegree_def, outDegree_def, ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  simp only [Set.mem_image, mem_outNeighborSet_iff, induce_adj, Subtype.exists]
  refine ⟨fun ⟨a, _, ha, haw⟩ ↦ haw ▸ ha, fun huw ↦ ?_⟩
  have hu_car : u.val ∈ S.carrier := S.coe_finset ▸ u.property
  have hw_car : w ∈ S.carrier := hS.mem_carrier_of_adj hu_car huw
  exact ⟨w, S.coe_finset.symm ▸ hw_car, huw, rfl⟩

/-- **Near-closed outdegree lower bound**: if every outgoing arc of `D` from `U` lands in `U ∪ S`,
then for every vertex `u ∈ U`, `D.outDegree u.1 ≤ (D.induce (U : Set V)).outDegree u + S.card`.
-/
theorem outDegree_induce_ge_sub_card [Fintype V] {D : Digraph V} {U S : Finset V}
    (hclosed : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ (U : Set V) ∪ (S : Set V))
    (u : (U : Set V)) :
    D.outDegree u.val ≤ (D.induce (U : Set V)).outDegree u + S.card := by
  rw [outDegree_def, outDegree_def]
  have hsplit : D.outNeighborSet u.val =
      (D.outNeighborSet u.val ∩ (U : Set V)) ∪ (D.outNeighborSet u.val ∩ (S : Set V)) := by
    ext w
    simp only [Set.mem_union, Set.mem_inter_iff, mem_outNeighborSet_iff, Finset.mem_coe]
    refine ⟨fun huw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases hclosed u.val u.property w huw with hwU | hwS
    exacts [.inl ⟨huw, hwU⟩, .inr ⟨huw, hwS⟩]
  have hind : ((D.induce (U : Set V)).outNeighborSet u).ncard =
      (D.outNeighborSet u.val ∩ (U : Set V)).ncard := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_inter_iff, mem_outNeighborSet_iff, induce_adj, Finset.mem_coe,
      Subtype.exists]
    exact ⟨fun ⟨a, haU, hua, haw⟩ ↦ haw ▸ ⟨hua, haU⟩, fun ⟨huw, hwU⟩ ↦ ⟨w, hwU, huw, rfl⟩⟩
  have hS_le : (D.outNeighborSet u.val ∩ (S : Set V)).ncard ≤ S.card :=
    (Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)).trans_eq
      (Set.ncard_coe_finset S)
  calc (D.outNeighborSet u.val).ncard
      = ((D.outNeighborSet u.val ∩ (U : Set V)) ∪
          (D.outNeighborSet u.val ∩ (S : Set V))).ncard := by conv_lhs => rw [hsplit]
    _ ≤ (D.outNeighborSet u.val ∩ (U : Set V)).ncard +
          (D.outNeighborSet u.val ∩ (S : Set V)).ncard := Set.ncard_union_le _ _
    _ ≤ ((D.induce (U : Set V)).outNeighborSet u).ncard + S.card := by
        rw [hind]; exact Nat.add_le_add_left hS_le _

/-- `Finset.union` form of `outDegree_induce_ge_sub_card` when `[DecidableEq V]` is available. -/
theorem outDegree_induce_ge_sub_card_union [Fintype V] [DecidableEq V] {D : Digraph V}
    {U S : Finset V} (hclosed : ∀ u ∈ U, ∀ w : V, D.Adj u w → w ∈ U ∪ S) (u : (U : Set V)) :
    D.outDegree u.val ≤ (D.induce (U : Set V)).outDegree u + S.card :=
  outDegree_induce_ge_sub_card
    (fun x hx w hxw ↦ by
      simpa only [Finset.coe_union] using Finset.mem_coe.mpr (hclosed x hx w hxw))
    u

end RegularAndSinkSCC

/-! ### Section 4: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 3`: the directed 3-cycle has cycle packing number `1`. -/
theorem cyclePackingNum_directedCycle_fin3 : (directedCycle 3).cyclePackingNum = 1 := by
  classical
  have hlb : 1 ≤ (directedCycle 3).cyclePackingNum := by
    let c : (directedCycle 3).Cycle := Cycle.mk [0, 1, 2] isDirectedCycle_directedCycle_fin3
    refine le_cyclePackingNum_of_hasCyclePacking ⟨{c}, Finset.card_singleton c, ?_⟩
    simp
  have hub : 2 * (directedCycle 3).cyclePackingNum ≤ Fintype.card (Fin 3) :=
    two_mul_cyclePackingNum_le_card (isLoopless_directedCycle (by omega))
  rw [Fintype.card_fin] at hub
  omega

/-- Non-vacuity witness on `Fin 4`: the loopless complete digraph on `4` vertices has cycle
packing number `2` (attained by two vertex-disjoint `2`-cycles). -/
theorem cyclePackingNum_loopless_top_fin4 :
    ((⊤ : Digraph (Fin 4)).loopless).cyclePackingNum = 2 := by
  classical
  have h1 : ((⊤ : Digraph (Fin 4)).loopless).IsDirectedCycle ([0, 1] : List (Fin 4)) := by
    refine ⟨by simp, by decide, ?_, ?_⟩
    · simp [List.isChain_cons_cons, loopless_adj]
    · simp [loopless_adj]
  have h2 : ((⊤ : Digraph (Fin 4)).loopless).IsDirectedCycle ([2, 3] : List (Fin 4)) := by
    refine ⟨by simp, by decide, ?_, ?_⟩
    · simp [List.isChain_cons_cons, loopless_adj]
    · simp [loopless_adj]
  let c₁ := Cycle.mk [0, 1] h1
  let c₂ := Cycle.mk [2, 3] h2
  have hdisj : Disjoint c₁.verts c₂.verts := by
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    simp only [c₁, c₂, Cycle.mem_verts_mk, List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with hEq | hEq <;> cases hEq
  have hne : c₁ ≠ c₂ := fun hEq ↦ by
    have h0 : (0 : Fin 4) ∈ c₂.verts := hEq ▸ (by simp [c₁])
    simp only [c₂, Cycle.mem_verts_mk, List.mem_cons, List.not_mem_nil, or_false] at h0
    rcases h0 with hEq' | hEq' <;> cases hEq'
  have hlb : 2 ≤ ((⊤ : Digraph (Fin 4)).loopless).cyclePackingNum := by
    refine le_cyclePackingNum_of_hasCyclePacking ⟨{c₁, c₂}, Finset.card_pair hne, ?_⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hxy rfl).elim
  have hub : 2 * ((⊤ : Digraph (Fin 4)).loopless).cyclePackingNum ≤ Fintype.card (Fin 4) :=
    two_mul_cyclePackingNum_le_card (isLoopless_loopless ⊤)
  rw [Fintype.card_fin] at hub
  omega

/-- Sharpness of `D.IsLoopless` in `two_mul_cyclePackingNum_le_card`: on `Fin 3`, the looped
complete digraph `⊤` has cycle packing number `3` (three self-loops), exceeding `3 / 2`. -/
theorem cyclePackingNum_top_fin3 : (⊤ : Digraph (Fin 3)).cyclePackingNum = 3 := by
  rw [cyclePackingNum_eq_ncard_loopedVertices_add, loopedVertices_top, deleteVertices_univ,
    cyclePackingNum_bot, add_zero, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end Witnesses

end Digraph
