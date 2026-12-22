module

public import TauCeti.Combinatorics.Young.Addable
public import TauCeti.Combinatorics.Young.BetaNumbers
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.StandardTableau.Reading

/-!
# Young's Lattice Chains, Standard Tableaux, Infinite Tableaux, and Frobenius Dimensions

This module develops the combinatorial lattice-path theory of Young's lattice and its bridges to
standard Young tableaux and computable dimension formulas:

1. **Sized Young diagrams (`YoungDiagram.SizedYoungDiagram`)**: canonical subtype of Young diagrams
   of fixed cardinality `n`, equipped with its equivalence `sizedYoungDiagramEquivPartition` to
   `n.Partition`, finiteness, nonemptiness, nontriviality at `n = 2`, the explicit upper-cover
   bijection `addablesEquivUpperCover`, and the branching sum identity
   `sum_card_succ_ite_le_eq_sum_addables`.
2. **Saturated chains in Young's lattice (`YoungDiagram.IsLatticeChain`,
   `YoungDiagram.LatticeChain`)**: predicates and bundled saturated chains
   $\varnothing = \gamma_0 \subset \gamma_1 \subset \cdots \subset \gamma_{|\Lambda|} = \Lambda$
   with $|\gamma_{i+1}| = |\gamma_i| + 1$, monotonicity, step cells `stepCell`, finiteness,
   nonemptiness, and concrete positive/negative and nontriviality witnesses on the shape `(2, 1)`.
3. **Choice-free bijection with standard Young tableaux
   (`TauCeti.StandardYoungTableau.equivLatticeChain`)**: explicit choice-free equivalence between
   `TauCeti.StandardYoungTableau μ` and `YoungDiagram.LatticeChain μ` via subdiagrams
   `subdiagramAt` and cell-birth counting, yielding
   `Fintype.card (YoungDiagram.LatticeChain μ) = TauCeti.standardCount μ`.
4. **Infinite Young tableaux (`YoungDiagram.InfiniteYoungTableau`)**: infinite saturated chains
   $\varnothing = T_0 \subset T_1 \subset T_2 \subset \cdots$ in Young's lattice, their finite
   prefixes `prefixChain`, and nontriviality witnessed by the horizontal and vertical infinite
   tableaux `horizontalInfiniteTableau` and `verticalInfiniteTableau`.
5. **Computable Frobenius dimension (`YoungDiagram.frobList`, `YoungDiagram.frobHookDim`)**:
   computable list-based beta-number formula matching `TauCeti.standardCount μ` via
   `standardCount_eq_frobHookDim`.

## Main declarations

- `YoungDiagram.SizedYoungDiagram`, `YoungDiagram.sizedYoungDiagramEquivPartition`,
  `YoungDiagram.instFintypeSizedYoungDiagram`, `YoungDiagram.instNonemptySizedYoungDiagram`,
  `YoungDiagram.instNontrivialSizedYoungDiagram_two`, `YoungDiagram.addablesEquivUpperCover`,
  `YoungDiagram.sum_card_succ_ite_le_eq_sum_addables`: sized Young diagrams, upper covers, and
  branching sums.
- `YoungDiagram.IsLatticeChain`, `YoungDiagram.isLatticeChain_def`, `YoungDiagram.LatticeChain`,
  `YoungDiagram.LatticeChain.stepCell`, `YoungDiagram.LatticeChain.isAddable_stepCell`,
  `YoungDiagram.LatticeChain.addCell_stepCell`, `YoungDiagram.LatticeChain.instFintype`,
  `YoungDiagram.LatticeChain.instNonempty`, `YoungDiagram.isLatticeChain_singletonSecondRow_one`,
  `YoungDiagram.not_isLatticeChain_singletonSecondRow_one_const`,
  `YoungDiagram.LatticeChain.instNontrivial_singletonSecondRow_one`: saturated chains in Young's
  lattice and witnesses on `(2, 1)`.
- `TauCeti.StandardYoungTableau.subdiagramAt`, `TauCeti.StandardYoungTableau.equivLatticeChain`,
  `TauCeti.StandardYoungTableau.card_latticeChain_eq_standardCount`: choice-free bijection between
  standard Young tableaux and saturated chains in Young's lattice.
- `YoungDiagram.InfiniteYoungTableau`, `YoungDiagram.InfiniteYoungTableau.prefixChain`,
  `YoungDiagram.horizontalInfiniteTableau`, `YoungDiagram.verticalInfiniteTableau`,
  `YoungDiagram.InfiniteYoungTableau.instNontrivial`: infinite Young tableaux and finite prefixes.
- `YoungDiagram.frobList`, `YoungDiagram.frobHookDim`, `YoungDiagram.standardCount_eq_frobHookDim`:
  computable Frobenius beta-number formula for `TauCeti.standardCount`.
-/

public section

namespace YoungDiagram

/-! ### Sized Young Diagrams and Upper Covers -/

/-- Canonical subtype of Young diagrams having exactly `n` cells. -/
abbrev SizedYoungDiagram (n : ℕ) := { μ : YoungDiagram // μ.card = n }

/-- Canonical equivalence between sized Young diagrams of cardinality `n` and integer partitions
of `n`, wrapping `YoungDiagram.equivPartition`. -/
def sizedYoungDiagramEquivPartition (n : ℕ) : SizedYoungDiagram n ≃ n.Partition :=
  YoungDiagram.equivPartition

/-- Defining equation for `YoungDiagram.sizedYoungDiagramEquivPartition`. -/
theorem sizedYoungDiagramEquivPartition_def (n : ℕ) :
    sizedYoungDiagramEquivPartition n = YoungDiagram.equivPartition := (rfl)

@[simp, grind =]
theorem sizedYoungDiagramEquivPartition_apply {n : ℕ} (μ : SizedYoungDiagram n) :
    sizedYoungDiagramEquivPartition n μ = μ.val.toPartition μ.property := (rfl)

@[simp, grind =]
theorem sizedYoungDiagramEquivPartition_symm_apply {n : ℕ} (p : n.Partition) :
    (sizedYoungDiagramEquivPartition n).symm p = ⟨ofPartition p, card_ofPartition p⟩ := (rfl)

/-- Finite type structure on `SizedYoungDiagram n` transported from `n.Partition`. -/
instance instFintypeSizedYoungDiagram (n : ℕ) : Fintype (SizedYoungDiagram n) :=
  Fintype.ofEquiv n.Partition (sizedYoungDiagramEquivPartition n).symm

/-- Every size `n : ℕ` admits at least one Young diagram, namely the one-row diagram `(n)`. -/
instance instNonemptySizedYoungDiagram (n : ℕ) : Nonempty (SizedYoungDiagram n) :=
  ⟨⟨ofPartition (Nat.Partition.indiscrete n), card_ofPartition _⟩⟩

/-- There are at least two distinct Young diagrams of size `2`, namely `(2)` and `(1, 1)`. -/
instance instNontrivialSizedYoungDiagram_two : Nontrivial (SizedYoungDiagram 2) := by
  refine ⟨⟨ofPartition (Nat.Partition.indiscrete 2), card_ofPartition _⟩,
    ⟨ofPartition (TauCeti.Nat.Partition.ones 2), card_ofPartition _⟩, fun h ↦ ?_⟩
  have hcol := congrArg (fun x : SizedYoungDiagram 2 ↦ x.val.colLen 0) h
  dsimp only at hcol
  rw [colLen_zero_ofPartition, colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by omega),
    TauCeti.Nat.Partition.ones_parts] at hcol
  simp at hcol

/-- Witness that `SizedYoungDiagram n` is nontrivial for `n = 2`. -/
theorem exists_nontrivial_sizedYoungDiagram : ∃ n : ℕ, Nontrivial (SizedYoungDiagram n) :=
  ⟨2, instNontrivialSizedYoungDiagram_two⟩

private theorem card_sdiff_eq_one_of_le_of_card_succ {μ ν : YoungDiagram}
    (hle : μ ≤ ν) (hcard : ν.card = μ.card + 1) : (ν.cells \ μ.cells).card = 1 := by
  rw [Finset.card_sdiff_of_subset hle]; change ν.card - μ.card = 1; omega

private theorem exists_unique_addable_of_le_of_card_succ {μ ν : YoungDiagram}
    (hle : μ ≤ ν) (hcard : ν.card = μ.card + 1) :
    ∃ c, μ.IsAddable c ∧ ν = μ.addCell c ∧ ν.cells \ μ.cells = {c} := by
  obtain ⟨c, hc_sdiff⟩ := Finset.card_eq_one.mp (card_sdiff_eq_one_of_le_of_card_succ hle hcard)
  obtain ⟨hcν, hcμ⟩ := Finset.mem_sdiff.mp (hc_sdiff ▸ Finset.mem_singleton_self c)
  have hmemμ : ∀ d ∈ ν, d ≠ c → d ∈ μ := fun d hd hne ↦ by
    by_contra hdμ
    exact hne (Finset.mem_singleton.mp (hc_sdiff ▸ Finset.mem_sdiff.mpr ⟨hd, hdμ⟩))
  have hc_add : μ.IsAddable c := (isAddable_def μ c).mpr ⟨hcμ, fun d hdc ↦
    hmemμ d (ν.isLowerSet hdc.le hcν) hdc.ne⟩
  have hν_eq : ν = μ.addCell c := by
    ext d; rw [mem_cells, mem_cells, hc_add.mem_addCell_iff]
    exact ⟨fun hd ↦ by_cases (fun hdc : d = c ↦ Or.inr hdc) (fun hne ↦ Or.inl (hmemμ d hd hne)),
      fun hd ↦ hd.elim (fun h ↦ hle h) (fun h ↦ h ▸ hcν)⟩
  exact ⟨c, hc_add, hν_eq, hc_sdiff⟩

private def diffCellOfCover (μ ν : YoungDiagram) : ℕ × ℕ :=
  (∑ c ∈ ν.cells \ μ.cells, c.1, ∑ c ∈ ν.cells \ μ.cells, c.2)

private theorem diffCellOfCover_spec {μ ν : YoungDiagram}
    (hle : μ ≤ ν) (hcard : ν.card = μ.card + 1) :
    μ.IsAddable (diffCellOfCover μ ν) ∧ ν = μ.addCell (diffCellOfCover μ ν) := by
  obtain ⟨c, hc_add, hν_eq, hsdiff⟩ := exists_unique_addable_of_le_of_card_succ hle hcard
  have hcell : diffCellOfCover μ ν = c := by
    simp only [diffCellOfCover, hsdiff, Finset.sum_singleton]
  exact hcell ▸ ⟨hc_add, hν_eq⟩

private theorem addCell_injective_on_addables {μ : YoungDiagram} {c d : ℕ × ℕ}
    (hc : μ.IsAddable c) (hd : μ.IsAddable d) (heq : μ.addCell c = μ.addCell d) : c = d :=
  (hd.mem_addCell_iff.mp (heq ▸ mem_addCell_self μ c)).resolve_left hc.notMem

/-- Explicit choice-free bijection between the addable cells of `μ` and the upper covers of `μ`
among sized Young diagrams of cardinality `μ.card + 1`. -/
def addablesEquivUpperCover (μ : YoungDiagram) :
    μ.addables ≃ { ν : SizedYoungDiagram (μ.card + 1) // μ ≤ ν.val } where
  toFun c := ⟨⟨μ.addCell c.val, (mem_addables.mp c.property).card_addCell⟩, le_addCell μ c.val⟩
  invFun ν := ⟨diffCellOfCover μ ν.val.val,
    mem_addables.mpr (diffCellOfCover_spec ν.property ν.val.property).1⟩
  left_inv c := by
    have hc : μ.IsAddable c.val := mem_addables.mp c.property
    have hspec := diffCellOfCover_spec (le_addCell μ c.val) hc.card_addCell
    exact Subtype.ext (addCell_injective_on_addables hspec.1 hc hspec.2.symm)
  right_inv ν := Subtype.ext <| Subtype.ext (diffCellOfCover_spec ν.property ν.val.property).2.symm

@[simp, grind =]
theorem addablesEquivUpperCover_apply_val (μ : YoungDiagram) (c : μ.addables) :
    (addablesEquivUpperCover μ c).val.val = μ.addCell c.val := (rfl)

@[simp, grind =]
theorem addCell_addablesEquivUpperCover_symm (μ : YoungDiagram)
    (ν : { ν : SizedYoungDiagram (μ.card + 1) // μ ≤ ν.val }) :
    μ.addCell ((addablesEquivUpperCover μ).symm ν).val = ν.val.val :=
  (diffCellOfCover_spec ν.property ν.val.property).2.symm

/-- **Combinatorial branching sum over upper covers**: for a sized Young diagram `μ` of size `n`
and any function `f : YoungDiagram → R` into an `AddCommMonoid`, summing `f ν` over sized diagrams
`ν` of size `n + 1` containing `μ` equals summing `f (μ.addCell c)` over addable cells
`c ∈ μ.addables`. -/
theorem sum_card_succ_ite_le_eq_sum_addables {n : ℕ} (μ : SizedYoungDiagram n)
    {R : Type*} [AddCommMonoid R] (f : YoungDiagram → R)
    [DecidablePred fun ν : SizedYoungDiagram (n + 1) ↦ μ.val ≤ ν.val] :
    ∑ ν : SizedYoungDiagram (n + 1), (if μ.val ≤ ν.val then f ν.val else 0) =
      ∑ c ∈ μ.val.addables, f (μ.val.addCell c) := by
  have hcast : ∀ {m : ℕ} (hm : μ.val.card = m)
      [DecidablePred fun ν : SizedYoungDiagram (m + 1) ↦ μ.val ≤ ν.val],
      ∑ ν : SizedYoungDiagram (m + 1), (if μ.val ≤ ν.val then f ν.val else 0) =
        ∑ c ∈ μ.val.addables, f (μ.val.addCell c) := by
    intro m hm _; subst hm
    have : Fintype { ν : SizedYoungDiagram (μ.val.card + 1) // μ.val ≤ ν.val } :=
      Subtype.fintype (fun ν : SizedYoungDiagram (μ.val.card + 1) ↦ μ.val ≤ ν.val)
    rw [← Finset.sum_filter,
      Finset.sum_subtype (p := fun ν : SizedYoungDiagram (μ.val.card + 1) ↦ μ.val ≤ ν.val)
        (Finset.univ.filter fun ν : SizedYoungDiagram (μ.val.card + 1) ↦ μ.val ≤ ν.val)
        (fun ν ↦ by simp) (fun ν ↦ f ν.val),
      ← Finset.sum_coe_sort μ.val.addables (fun c ↦ f (μ.val.addCell c))]
    exact (Fintype.sum_equiv (addablesEquivUpperCover μ.val) _ _ fun _ ↦ rfl).symm
  exact hcast μ.property

/-! ### Saturated Chains in Young's Lattice -/

/-- A function `γ : Fin (Λ.card + 1) → YoungDiagram` is a **saturated chain** (lattice chain) in
Young's lattice from `⊥` to `Λ` if it starts at `⊥`, ends at `Λ`, and adds a single cell at each
step. -/
def IsLatticeChain (Λ : YoungDiagram) (γ : Fin (Λ.card + 1) → YoungDiagram) : Prop :=
  γ 0 = ⊥ ∧ γ (Fin.last Λ.card) = Λ ∧
    ∀ i : Fin Λ.card, γ i.castSucc ≤ γ i.succ ∧ (γ i.succ).card = (γ i.castSucc).card + 1

/-- Defining conjunction of `YoungDiagram.IsLatticeChain`. -/
theorem isLatticeChain_def (Λ : YoungDiagram) (γ : Fin (Λ.card + 1) → YoungDiagram) :
    IsLatticeChain Λ γ ↔ γ 0 = ⊥ ∧ γ (Fin.last Λ.card) = Λ ∧
      ∀ i : Fin Λ.card, γ i.castSucc ≤ γ i.succ ∧ (γ i.succ).card = (γ i.castSucc).card + 1 :=
  Iff.rfl

/-- A **saturated chain** in Young's lattice from `⊥` to `Λ`, representing a sequence of Young
diagrams $\varnothing = \gamma_0 \subset \gamma_1 \subset \cdots \subset \gamma_{|\Lambda|} =
\Lambda$ adding one cell at each step. -/
@[ext]
structure LatticeChain (Λ : YoungDiagram) where
  /-- The sequence of Young diagrams along the chain. -/
  toFun : Fin (Λ.card + 1) → YoungDiagram
  /-- The chain starts at the empty diagram `⊥`. -/
  apply_zero' : toFun 0 = ⊥
  /-- The chain terminates at `Λ`. -/
  apply_last' : toFun (Fin.last Λ.card) = Λ
  /-- Each step is a containment of Young diagrams. -/
  step_le' : ∀ i : Fin Λ.card, toFun i.castSucc ≤ toFun i.succ
  /-- Each step adds exactly one cell. -/
  step_card' : ∀ i : Fin Λ.card, (toFun i.succ).card = (toFun i.castSucc).card + 1

namespace LatticeChain

/-- Function-like coercion on `YoungDiagram.LatticeChain Λ`. -/
instance instFunLike {Λ : YoungDiagram} :
    FunLike (LatticeChain Λ) (Fin (Λ.card + 1)) YoungDiagram where
  coe := LatticeChain.toFun
  coe_injective _ _ h := LatticeChain.ext h

@[simp, grind =]
theorem coe_mk {Λ : YoungDiagram} (f : Fin (Λ.card + 1) → YoungDiagram)
    (h0 : f 0 = ⊥) (hl : f (Fin.last Λ.card) = Λ)
    (hle : ∀ i : Fin Λ.card, f i.castSucc ≤ f i.succ)
    (hcard : ∀ i : Fin Λ.card, (f i.succ).card = (f i.castSucc).card + 1) :
    ⇑(LatticeChain.mk f h0 hl hle hcard) = f := (rfl)

@[simp, grind =]
theorem apply_zero {Λ : YoungDiagram} (γ : LatticeChain Λ) : γ 0 = ⊥ := γ.apply_zero'

@[simp, grind =]
theorem apply_last {Λ : YoungDiagram} (γ : LatticeChain Λ) : γ (Fin.last Λ.card) = Λ :=
  γ.apply_last'

/-- Consecutive diagrams in a saturated chain are ordered by containment. -/
theorem step_le {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    γ i.castSucc ≤ γ i.succ := γ.step_le' i

/-- Consecutive diagrams in a saturated chain differ in cardinality by `1`. -/
theorem step_card {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    (γ i.succ).card = (γ i.castSucc).card + 1 := γ.step_card' i

/-- The underlying function of a `LatticeChain Λ` satisfies `IsLatticeChain Λ`. -/
theorem isLatticeChain {Λ : YoungDiagram} (γ : LatticeChain Λ) : IsLatticeChain Λ γ :=
  ⟨γ.apply_zero, γ.apply_last, fun i ↦ ⟨γ.step_le i, γ.step_card i⟩⟩

/-- Construct a `LatticeChain Λ` from a function satisfying `IsLatticeChain Λ`. -/
def ofIsLatticeChain {Λ : YoungDiagram} (γ : Fin (Λ.card + 1) → YoungDiagram)
    (hγ : IsLatticeChain Λ γ) : LatticeChain Λ where
  toFun := γ; apply_zero' := hγ.1; apply_last' := hγ.2.1
  step_le' i := (hγ.2.2 i).1; step_card' i := (hγ.2.2 i).2

@[simp, grind =]
theorem ofIsLatticeChain_apply {Λ : YoungDiagram} (γ : Fin (Λ.card + 1) → YoungDiagram)
    (hγ : IsLatticeChain Λ γ) (k : Fin (Λ.card + 1)) : ofIsLatticeChain γ hγ k = γ k := (rfl)

/-- The `k`-th diagram in a saturated chain has cardinality `k.val`. -/
@[simp, grind =]
theorem card_apply {Λ : YoungDiagram} (γ : LatticeChain Λ) (k : Fin (Λ.card + 1)) :
    (γ k).card = k.val := by
  induction k using Fin.induction with
  | zero => simp [YoungDiagram.card]
  | succ i ih => rw [γ.step_card i, ih, Fin.val_castSucc, Fin.val_succ]

/-- A saturated chain is monotone in its step index. -/
theorem monotone {Λ : YoungDiagram} (γ : LatticeChain Λ) : Monotone γ :=
  Fin.monotone_iff_le_succ.mpr γ.step_le

/-- A saturated chain is strictly monotone in its step index. -/
theorem strictMono {Λ : YoungDiagram} (γ : LatticeChain Λ) : StrictMono γ := fun a b hab ↦
  lt_of_le_of_ne (γ.monotone hab.le) fun heq ↦
    hab.ne (Fin.ext (by simpa only [γ.card_apply] using congrArg YoungDiagram.card heq))

/-- Every diagram in a saturated chain ending at `Λ` is contained in `Λ`. -/
theorem apply_le_last {Λ : YoungDiagram} (γ : LatticeChain Λ) (k : Fin (Λ.card + 1)) : γ k ≤ Λ :=
  (γ.monotone (Fin.le_last k)).trans_eq γ.apply_last

/-- The unique cell added at step `i : Fin Λ.card` of the saturated chain `γ`. -/
def stepCell {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) : ℕ × ℕ :=
  diffCellOfCover (γ i.castSucc) (γ i.succ)

/-- The cell added at step `i` is addable to `γ i.castSucc`. -/
theorem isAddable_stepCell {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    (γ i.castSucc).IsAddable (γ.stepCell i) :=
  (diffCellOfCover_spec (γ.step_le i) (γ.step_card i)).1

/-- Adding `γ.stepCell i` to `γ i.castSucc` yields `γ i.succ`. -/
@[simp, grind =]
theorem addCell_stepCell {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    (γ i.castSucc).addCell (γ.stepCell i) = γ i.succ :=
  (diffCellOfCover_spec (γ.step_le i) (γ.step_card i)).2.symm

/-- The step cell `γ.stepCell i` belongs to `γ i.succ`. -/
theorem stepCell_mem_succ {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    γ.stepCell i ∈ γ i.succ := by
  rw [← γ.addCell_stepCell i]; exact mem_addCell_self _ _

/-- The step cell `γ.stepCell i` belongs to `Λ`. -/
theorem stepCell_mem {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    γ.stepCell i ∈ Λ := γ.apply_le_last i.succ (γ.stepCell_mem_succ i)

/-- The step cell `γ.stepCell i` does not belong to `γ i.castSucc`. -/
theorem stepCell_notMem_castSucc {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) :
    γ.stepCell i ∉ γ i.castSucc := (γ.isAddable_stepCell i).notMem

/-- A cell lies in `γ i.succ` iff it lies in `γ i.castSucc` or equals `γ.stepCell i`. -/
theorem mem_succ_iff {Λ : YoungDiagram} (γ : LatticeChain Λ) (i : Fin Λ.card) {c : ℕ × ℕ} :
    c ∈ γ i.succ ↔ c ∈ γ i.castSucc ∨ c = γ.stepCell i := by
  rw [← γ.addCell_stepCell i, (γ.isAddable_stepCell i).mem_addCell_iff]

/-- Every cell of `γ k` is the step cell at some step strictly before `k`. -/
theorem mem_iff_exists_stepCell {Λ : YoungDiagram} (γ : LatticeChain Λ) (k : Fin (Λ.card + 1))
    {c : ℕ × ℕ} : c ∈ γ k ↔ ∃ i : Fin Λ.card, i.val < k.val ∧ γ.stepCell i = c := by
  induction k using Fin.induction with
  | zero =>
    simp only [apply_zero, notMem_bot, Fin.val_zero, Nat.not_lt_zero, false_and, exists_false]
  | succ j ih =>
    rw [γ.mem_succ_iff j, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨j, Nat.lt_succ_self j.val, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr (congrArg γ.stepCell (Fin.ext heq))

/-- Distinct steps of a saturated chain add distinct cells. -/
theorem stepCell_injective {Λ : YoungDiagram} (γ : LatticeChain Λ) :
    Function.Injective γ.stepCell := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij ▸ γ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      (γ.stepCell_mem_succ i)) (γ.stepCell_notMem_castSucc j)
  · rfl
  · exact absurd (hij.symm ▸ γ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hgt))
      (γ.stepCell_mem_succ j)) (γ.stepCell_notMem_castSucc i)

/-- Saturated chains ending at `Λ` form a finite type. -/
noncomputable instance instFintype (Λ : YoungDiagram) : Fintype (LatticeChain Λ) := by
  classical
  have : Finite { μ : YoungDiagram // μ ≤ Λ } := Set.finite_coe_iff.mpr (finite_Iic Λ)
  have hinj : Function.Injective (fun γ : LatticeChain Λ ↦
      fun k : Fin (Λ.card + 1) ↦ (⟨γ k, γ.apply_le_last k⟩ : { μ : YoungDiagram // μ ≤ Λ })) := by
    intro _ _ h; ext k c
    exact eq_iff_iff.mp
      (congrArg (fun f : Fin (Λ.card + 1) → { μ : YoungDiagram // μ ≤ Λ } ↦ c ∈ (f k).val) h)
  have : Finite (LatticeChain Λ) := Finite.of_injective _ hinj
  exact Fintype.ofFinite (LatticeChain Λ)

end LatticeChain

end YoungDiagram

/-! ### Choice-Free Bijection Between Standard Young Tableaux and Lattice Chains -/

namespace TauCeti

namespace StandardYoungTableau

open YoungDiagram

private theorem card_fin_filter_lt {n m : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ x.val < m).card = m := by
  have hbij : (Finset.univ.filter fun x : Fin n ↦ x.val < m).card = (Finset.range m).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun _ hx ↦ Finset.mem_range.mpr
        (Finset.mem_filter.mp hx).2) (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ?_)
    have hjm : j < m := Finset.mem_range.mp hj
    exact ⟨⟨j, hjm.trans_le hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjm⟩, rfl⟩
  rw [hbij, Finset.card_range]

/-- The Young diagram formed by all cells of `μ` whose label in `T` is strictly less than `k`. -/
def subdiagramAt {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : Fin (μ.card + 1)) :
    YoungDiagram where
  cells := μ.cells.filter fun c ↦ ∃ h : c ∈ μ, (T ⟨c, h⟩).val < k.val
  isLowerSet := by
    intro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hba ha
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells] at ha ⊢
    have haμ : (i₂, j₂) ∈ μ := ha.1
    have hbμ : (i₁, j₁) ∈ μ := μ.isLowerSet hba haμ
    obtain ⟨hi, hj⟩ := Prod.mk_le_mk.mp hba
    have hmid : (i₁, j₂) ∈ μ := μ.up_left_mem hi le_rfl haμ
    have h1 : (T ⟨(i₁, j₁), hbμ⟩).val ≤ (T ⟨(i₁, j₂), hmid⟩).val :=
      (eq_or_lt_of_le hj).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (T.row_strict hlt hmid).le
    have h2 : (T ⟨(i₁, j₂), hmid⟩).val ≤ (T ⟨(i₂, j₂), haμ⟩).val :=
      (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (T.col_strict hlt haμ).le
    exact ⟨hbμ, hbμ, (h1.trans h2).trans_lt ha.2.2⟩

@[simp, grind =]
theorem mem_subdiagramAt {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : Fin (μ.card + 1))
    (c : ℕ × ℕ) : c ∈ T.subdiagramAt k ↔ ∃ h : c ∈ μ, (T ⟨c, h⟩).val < k.val := by
  change c ∈ (T.subdiagramAt k).cells ↔ _
  simp only [subdiagramAt, Finset.mem_filter, YoungDiagram.mem_cells]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hc, hlt⟩ ↦ ⟨hc, hc, hlt⟩⟩

@[simp, grind =]
theorem subdiagramAt_zero {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.subdiagramAt 0 = ⊥ := by ext c; simp [YoungDiagram.mem_cells]

@[simp, grind =]
theorem subdiagramAt_last {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    T.subdiagramAt (Fin.last μ.card) = μ := by
  ext c; simp only [YoungDiagram.mem_cells, mem_subdiagramAt, Fin.val_last]
  exact ⟨fun ⟨hc, _⟩ ↦ hc, fun hc ↦ ⟨hc, (T ⟨c, hc⟩).isLt⟩⟩

/-- Every `T.subdiagramAt k` is contained in `μ`. -/
theorem subdiagramAt_le {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : Fin (μ.card + 1)) :
    T.subdiagramAt k ≤ μ := fun _ hc ↦ ((mem_subdiagramAt T k _).mp hc).1

/-- `T.subdiagramAt` is monotone in `k`. -/
theorem subdiagramAt_mono {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    Monotone T.subdiagramAt := fun _ _ hab c hc ↦
  let ⟨hcμ, hlt⟩ := (mem_subdiagramAt T _ c).mp hc
  (mem_subdiagramAt T _ c).mpr ⟨hcμ, hlt.trans_le hab⟩

@[simp, grind =]
theorem card_subdiagramAt {μ : YoungDiagram} (T : StandardYoungTableau μ) (k : Fin (μ.card + 1)) :
    (T.subdiagramAt k).card = k.val := by
  have hbij : (T.subdiagramAt k).cells.card =
      (Finset.univ.filter fun x : Fin μ.card ↦ x.val < k.val).card := by
    refine Finset.card_bij (fun c hc ↦ T ⟨c, ((mem_subdiagramAt T k c).mp hc).1⟩)
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((mem_subdiagramAt T k c).mp hc).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (T.injective h)) (fun x hx ↦ ?_)
    obtain ⟨c, rfl⟩ := T.surjective x
    exact ⟨c.val, (mem_subdiagramAt T k c.val).mpr ⟨c.property, (Finset.mem_filter.mp hx).2⟩, rfl⟩
  rw [YoungDiagram.card, hbij, card_fin_filter_lt (Nat.lt_succ_iff.mp k.isLt)]

/-- Forward map sending a standard Young tableau `T` to its saturated chain of prefix subdiagrams
`k ↦ T.subdiagramAt k`. -/
def toLatticeChain {μ : YoungDiagram} (T : StandardYoungTableau μ) : LatticeChain μ where
  toFun := T.subdiagramAt; apply_zero' := T.subdiagramAt_zero; apply_last' := T.subdiagramAt_last
  step_le' i := T.subdiagramAt_mono (Fin.castSucc_le_succ i)
  step_card' i := by rw [card_subdiagramAt, card_subdiagramAt, Fin.val_castSucc, Fin.val_succ]

private theorem card_filter_notMem_succ_stepCell {μ : YoungDiagram} (γ : LatticeChain μ)
    (i : Fin μ.card) :
    (Finset.univ.filter fun j : Fin μ.card ↦ γ.stepCell i ∉ γ j.succ).card = i.val := by
  have hfilt : (Finset.univ.filter fun j : Fin μ.card ↦ γ.stepCell i ∉ γ j.succ) =
      Finset.univ.filter fun j : Fin μ.card ↦ j.val < i.val := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hnot ↦ ?_, fun hlt hmem ↦ γ.stepCell_notMem_castSucc i
        (γ.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hlt)) hmem)⟩
    by_contra hge
    exact hnot (γ.monotone (Fin.succ_le_succ_iff.mpr (Fin.le_def.mpr (Nat.le_of_not_lt hge)))
      (γ.stepCell_mem_succ i))
  rw [hfilt, card_fin_filter_lt i.isLt.le]

private theorem exists_stepCell_eq {μ : YoungDiagram} (γ : LatticeChain μ) (c : ↥μ.cells) :
    ∃ i : Fin μ.card, γ.stepCell i = c.val := by
  have hc : c.val ∈ γ (Fin.last μ.card) := by rw [γ.apply_last]; exact c.property
  obtain ⟨i, -, hi⟩ := (γ.mem_iff_exists_stepCell (Fin.last μ.card)).mp hc; exact ⟨i, hi⟩

private theorem card_filter_notMem_succ_lt {μ : YoungDiagram} (γ : LatticeChain μ)
    (c : ↥μ.cells) : (Finset.univ.filter fun i : Fin μ.card ↦ c.val ∉ γ i.succ).card < μ.card := by
  obtain ⟨i, hi⟩ := exists_stepCell_eq γ c
  rw [← hi, card_filter_notMem_succ_stepCell]; exact i.isLt

private def birthLabel {μ : YoungDiagram} (γ : LatticeChain μ) (c : ↥μ.cells) : Fin μ.card :=
  ⟨(Finset.univ.filter fun i : Fin μ.card ↦ c.val ∉ γ i.succ).card,
    card_filter_notMem_succ_lt γ c⟩

private theorem birthLabel_stepCell {μ : YoungDiagram} (γ : LatticeChain μ) (i : Fin μ.card) :
    birthLabel γ ⟨γ.stepCell i, γ.stepCell_mem i⟩ = i :=
  Fin.ext (card_filter_notMem_succ_stepCell γ i)

private theorem stepCell_birthLabel {μ : YoungDiagram} (γ : LatticeChain μ) (c : ↥μ.cells) :
    γ.stepCell (birthLabel γ c) = c.val := by
  obtain ⟨i, hi⟩ := exists_stepCell_eq γ c
  have hsub : c = ⟨γ.stepCell i, γ.stepCell_mem i⟩ := Subtype.ext hi.symm
  rw [hsub, birthLabel_stepCell]

private theorem birthLabel_lt_of_lt {μ : YoungDiagram} (γ : LatticeChain μ)
    {c d : ↥μ.cells} (hcd : c.val < d.val) : birthLabel γ c < birthLabel γ d := by
  set i := birthLabel γ d
  have hc_mem : c.val ∈ γ i.castSucc :=
    (γ.isAddable_stepCell i).mem_of_lt ((stepCell_birthLabel γ d).symm ▸ hcd)
  obtain ⟨j, hjlt, hjcell⟩ := (γ.mem_iff_exists_stepCell i.castSucc).mp hc_mem
  have hsub : c = ⟨γ.stepCell j, γ.stepCell_mem j⟩ := Subtype.ext hjcell.symm
  rw [hsub, birthLabel_stepCell]; exact Fin.lt_def.mpr hjlt

/-- Choice-free inverse map converting a saturated chain `γ : LatticeChain μ` into a
`StandardYoungTableau μ`. -/
def ofLatticeChain {μ : YoungDiagram} (γ : LatticeChain μ) : StandardYoungTableau μ where
  toTableau :=
    { toFun := birthLabel γ, invFun := fun i ↦ ⟨γ.stepCell i, γ.stepCell_mem i⟩
      left_inv := fun c ↦ Subtype.ext (stepCell_birthLabel γ c)
      right_inv := birthLabel_stepCell γ }
  row_strict' h _ := birthLabel_lt_of_lt γ (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, h⟩))
  col_strict' h _ := birthLabel_lt_of_lt γ (Prod.lt_iff.mpr (Or.inl ⟨h, le_rfl⟩))

/-- **Choice-free bijection between standard Young tableaux and saturated chains in Young's
lattice**: `T ↦ (k ↦ T.subdiagramAt k)` with explicit inverse assigning to each cell `c ∈ μ`
the count of steps `i : Fin μ.card` with `c ∉ γ i.succ`. -/
def equivLatticeChain (μ : YoungDiagram) : StandardYoungTableau μ ≃ LatticeChain μ where
  toFun := toLatticeChain
  invFun := ofLatticeChain
  left_inv T := by
    ext c
    change (Finset.univ.filter fun i : Fin μ.card ↦ c.val ∉ T.subdiagramAt i.succ).card = (T c).val
    have hfilt : (Finset.univ.filter fun i : Fin μ.card ↦ c.val ∉ T.subdiagramAt i.succ) =
        Finset.univ.filter fun i : Fin μ.card ↦ i.val < (T c).val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_subdiagramAt, Fin.val_succ,
        not_exists]
      refine ⟨fun h ↦ ?_, fun h hc hlt ↦ ?_⟩
      · by_contra hle; exact h c.property (by change (T c).val < i.val + 1; omega)
      · have hsub : (⟨c.val, hc⟩ : ↥μ.cells) = c := Subtype.ext rfl; rw [hsub] at hlt; omega
    rw [hfilt, card_fin_filter_lt (T c).isLt.le]
  right_inv γ := by
    ext k c; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells]
    change c ∈ (ofLatticeChain γ).subdiagramAt k ↔ c ∈ γ k
    rw [mem_subdiagramAt, γ.mem_iff_exists_stepCell k]
    refine ⟨fun ⟨hcμ, hlt⟩ ↦ ⟨birthLabel γ ⟨c, hcμ⟩, hlt, stepCell_birthLabel γ ⟨c, hcμ⟩⟩, ?_⟩
    rintro ⟨i, hilt, rfl⟩; refine ⟨γ.stepCell_mem i, ?_⟩
    change (birthLabel γ ⟨γ.stepCell i, γ.stepCell_mem i⟩).val < k.val
    rw [birthLabel_stepCell]; exact hilt

@[simp, grind =]
theorem equivLatticeChain_apply {μ : YoungDiagram} (T : StandardYoungTableau μ)
    (k : Fin (μ.card + 1)) : equivLatticeChain μ T k = T.subdiagramAt k := (rfl)

@[simp, grind =]
theorem equivLatticeChain_symm_apply {μ : YoungDiagram} (γ : LatticeChain μ) (c : ↥μ.cells) :
    ((equivLatticeChain μ).symm γ c).val =
      (Finset.univ.filter fun i : Fin μ.card ↦ c.val ∉ γ i.succ).card := (rfl)

theorem equivLatticeChain_apply_zero {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    equivLatticeChain μ T 0 = ⊥ := T.subdiagramAt_zero

theorem equivLatticeChain_apply_last {μ : YoungDiagram} (T : StandardYoungTableau μ) :
    equivLatticeChain μ T (Fin.last μ.card) = μ := T.subdiagramAt_last

/-- The number of saturated chains from `⊥` to `μ` in Young's lattice equals
`TauCeti.standardCount μ`. -/
theorem card_latticeChain_eq_standardCount (μ : YoungDiagram) :
    Fintype.card (LatticeChain μ) = TauCeti.standardCount μ := by
  rw [TauCeti.standardCount_def, Fintype.card_congr (equivLatticeChain μ).symm]

end StandardYoungTableau

end TauCeti

namespace YoungDiagram

/-! ### Nonemptiness and Concrete Witnesses for Lattice Chains -/

/-- Every Young diagram `Λ` admits at least one saturated chain from `⊥` to `Λ`, transported from
the row-superstandard tableau. -/
instance LatticeChain.instNonempty (Λ : YoungDiagram) : Nonempty (LatticeChain Λ) :=
  ⟨TauCeti.StandardYoungTableau.equivLatticeChain Λ
    (TauCeti.StandardYoungTableau.rowSuperstandard Λ)⟩

/-- Positive witness for `IsLatticeChain` on the non-rectangular hook shape `(2, 1)`: the chain
associated to the row-superstandard tableau satisfies `IsLatticeChain`. -/
theorem isLatticeChain_singletonSecondRow_one :
    ∃ γ : Fin ((ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).card + 1) → YoungDiagram,
      IsLatticeChain (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) γ :=
  ⟨TauCeti.StandardYoungTableau.equivLatticeChain _
    (TauCeti.StandardYoungTableau.rowSuperstandard _),
    (TauCeti.StandardYoungTableau.equivLatticeChain _
      (TauCeti.StandardYoungTableau.rowSuperstandard _)).isLatticeChain⟩

/-- Negative witness for `IsLatticeChain` on the hook shape `(2, 1)`: the constant sequence at `⊥`
is not a saturated chain because it fails to terminate at `(2, 1)`. -/
theorem not_isLatticeChain_singletonSecondRow_one_const :
    ¬ IsLatticeChain (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) (fun _ ↦ ⊥) := by
  intro h; have hcard := congrArg YoungDiagram.card h.2.1
  rw [card_ofPartition] at hcard; simp [YoungDiagram.card] at hcard

/-- The hook shape `(2, 1)` admits at least two distinct saturated chains from `⊥` to `(2, 1)`. -/
instance LatticeChain.instNontrivial_singletonSecondRow_one :
    Nontrivial (LatticeChain (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))) := by
  set Λ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  have hrow : 1 < Λ.rowLen 0 := by
    rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]; simp
  have hcol : 1 < Λ.colLen 0 := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.singletonSecondRow_parts]; simp
  refine ⟨TauCeti.StandardYoungTableau.equivLatticeChain Λ
      (TauCeti.StandardYoungTableau.rowSuperstandard Λ),
    TauCeti.StandardYoungTableau.equivLatticeChain Λ
      (TauCeti.StandardYoungTableau.colSuperstandard Λ), fun heq ↦
    TauCeti.StandardYoungTableau.rowSuperstandard_ne_colSuperstandard hrow hcol
      ((TauCeti.StandardYoungTableau.equivLatticeChain Λ).injective heq)⟩

/-! ### Infinite Young Tableaux -/

/-- An **infinite Young tableau** (infinite path in Young's lattice starting at `⊥`): a sequence
$\varnothing = T_0 \subset T_1 \subset T_2 \subset \cdots$ of Young diagrams adding one cell at
each step. -/
@[ext]
structure InfiniteYoungTableau where
  /-- The `n`-th Young diagram along the infinite chain. -/
  toFun : ℕ → YoungDiagram
  /-- The infinite tableau begins at the empty diagram `⊥`. -/
  apply_zero' : toFun 0 = ⊥
  /-- Each step is a containment of Young diagrams. -/
  step_le' : ∀ n : ℕ, toFun n ≤ toFun (n + 1)
  /-- Each step adds exactly one cell. -/
  step_card' : ∀ n : ℕ, (toFun (n + 1)).card = (toFun n).card + 1

namespace InfiniteYoungTableau

/-- Function-like coercion on `YoungDiagram.InfiniteYoungTableau`. -/
instance instFunLike : FunLike InfiniteYoungTableau ℕ YoungDiagram where
  coe := InfiniteYoungTableau.toFun
  coe_injective _ _ h := InfiniteYoungTableau.ext h

@[simp, grind =]
theorem coe_mk (f : ℕ → YoungDiagram) (h0 : f 0 = ⊥)
    (hle : ∀ n : ℕ, f n ≤ f (n + 1)) (hcard : ∀ n : ℕ, (f (n + 1)).card = (f n).card + 1) :
    ⇑(InfiniteYoungTableau.mk f h0 hle hcard) = f := (rfl)

@[simp, grind =]
theorem apply_zero (T : InfiniteYoungTableau) : T 0 = ⊥ := T.apply_zero'

/-- Consecutive diagrams in an infinite Young tableau are ordered by containment. -/
theorem step_le (T : InfiniteYoungTableau) (n : ℕ) : T n ≤ T (n + 1) := T.step_le' n

/-- Consecutive diagrams in an infinite Young tableau differ in cardinality by `1`. -/
theorem step_card (T : InfiniteYoungTableau) (n : ℕ) : (T (n + 1)).card = (T n).card + 1 :=
  T.step_card' n

@[simp, grind =]
theorem card_apply (T : InfiniteYoungTableau) (n : ℕ) : (T n).card = n := by
  induction n with
  | zero => simp [YoungDiagram.card]
  | succ n ih => rw [T.step_card n, ih]

/-- An infinite Young tableau is monotone in its step index. -/
theorem monotone (T : InfiniteYoungTableau) : Monotone T := monotone_nat_of_le_succ T.step_le

/-- An infinite Young tableau is strictly monotone in its step index. -/
theorem strictMono (T : InfiniteYoungTableau) : StrictMono T := fun m n hmn ↦
  lt_of_le_of_ne (T.monotone hmn.le) fun heq ↦
    hmn.ne (by simpa only [T.card_apply] using congrArg YoungDiagram.card heq)

/-- The finite prefix of length `n` of an infinite Young tableau `T`, as a `LatticeChain (T n)`. -/
def prefixChain (T : InfiniteYoungTableau) (n : ℕ) : LatticeChain (T n) where
  toFun k := T k.val; apply_zero' := T.apply_zero
  apply_last' := by simp [T.card_apply n]
  step_le' i := T.step_le i.val; step_card' i := T.step_card i.val

@[simp, grind =]
theorem prefixChain_apply (T : InfiniteYoungTableau) (n : ℕ) (k : Fin ((T n).card + 1)) :
    T.prefixChain n k = T k.val := (rfl)

end InfiniteYoungTableau

/-- The horizontal infinite Young tableau growing solely along the first row:
$n \mapsto (n) = \mathrm{ofPartition}(\mathrm{indiscrete}\ n)$. -/
def horizontalInfiniteTableau : InfiniteYoungTableau where
  toFun n := ofPartition (Nat.Partition.indiscrete n)
  apply_zero' := by
    ext c; rw [Finset.card_eq_zero.mp (card_ofPartition (Nat.Partition.indiscrete 0))]; simp
  step_le' n := by
    rw [le_iff_forall_rowLen_le]
    rintro (_ | i)
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [rowLen_ofPartition, Nat.Partition.partition_zero_parts]; simp
      · rw [rowLen_ofPartition, rowLen_ofPartition, Nat.Partition.indiscrete_parts hn.ne',
          Nat.Partition.indiscrete_parts (Nat.succ_ne_zero n)]; simp
    · rw [rowLen_eq_zero_iff.mpr ((colLen_ofPartition_indiscrete_le_one n).trans (by omega))]
      exact Nat.zero_le _
  step_card' n := by rw [card_ofPartition, card_ofPartition]

@[simp, grind =]
theorem horizontalInfiniteTableau_apply (n : ℕ) :
    horizontalInfiniteTableau n = ofPartition (Nat.Partition.indiscrete n) := (rfl)

/-- The vertical infinite Young tableau growing solely down the first column:
$n \mapsto (1^n) = \mathrm{ofPartition}(\mathrm{ones}\ n)$. -/
def verticalInfiniteTableau : InfiniteYoungTableau where
  toFun n := ofPartition (TauCeti.Nat.Partition.ones n)
  apply_zero' := by
    ext c; rw [Finset.card_eq_zero.mp (card_ofPartition (TauCeti.Nat.Partition.ones 0))]; simp
  step_le' n := by
    rw [le_iff_forall_rowLen_le]
    intro i
    by_cases hi : i < n
    · have h1 : (i, 0) ∈ ofPartition (TauCeti.Nat.Partition.ones (n + 1)) := by
        rw [mem_iff_lt_colLen, colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
          Multiset.card_replicate]; omega
      have h2 := mem_iff_lt_rowLen.mp h1
      have hle := rowLen_ofPartition_ones_le_one n i; omega
    · have hcol : (ofPartition (TauCeti.Nat.Partition.ones n)).colLen 0 ≤ i := by
        rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
        omega
      rw [rowLen_eq_zero_iff.mpr hcol]; exact Nat.zero_le _
  step_card' n := by rw [card_ofPartition, card_ofPartition]

@[simp, grind =]
theorem verticalInfiniteTableau_apply (n : ℕ) :
    verticalInfiniteTableau n = ofPartition (TauCeti.Nat.Partition.ones n) := (rfl)

/-- The horizontal and vertical infinite Young tableaux are distinct (they already differ at
`n = 2`). -/
theorem horizontalInfiniteTableau_ne_verticalInfiniteTableau :
    horizontalInfiniteTableau ≠ verticalInfiniteTableau := by
  intro h
  have h2 := congrArg (fun T : InfiniteYoungTableau ↦ (T 2).colLen 0) h
  rw [horizontalInfiniteTableau_apply, verticalInfiniteTableau_apply,
    colLen_zero_ofPartition, colLen_zero_ofPartition, Nat.Partition.indiscrete_parts (by omega),
    TauCeti.Nat.Partition.ones_parts] at h2
  simp at h2

/-- The type of infinite Young tableaux is nontrivial, witnessed by the horizontal and vertical
infinite tableaux. -/
instance InfiniteYoungTableau.instNontrivial : Nontrivial InfiniteYoungTableau :=
  ⟨horizontalInfiniteTableau, verticalInfiniteTableau,
    horizontalInfiniteTableau_ne_verticalInfiniteTableau⟩

/-! ### Computable Frobenius Beta-Number Dimension Formula -/

/-- The `i`-th Frobenius beta-number computed directly from a row-length list `w`:
`w[i]?.getD 0 + (w.length - 1 - i)`. -/
def frobList (w : List ℕ) (i : ℕ) : ℕ := w[i]?.getD 0 + (w.length - 1 - i)

/-- Defining equation for `YoungDiagram.frobList`. -/
theorem frobList_def (w : List ℕ) (i : ℕ) :
    frobList w i = w[i]?.getD 0 + (w.length - 1 - i) := (rfl)

@[simp, grind =]
theorem frobList_rowLens (μ : YoungDiagram) (i : ℕ) :
    frobList μ.rowLens i = μ.betaNumber (μ.colLen 0) i := by
  rw [frobList_def, betaNumber_def, length_rowLens, ← List.getD_eq_getElem?_getD, getD_rowLens]

/-- Computable Frobenius beta-number dimension formula from cardinality `n` and row-length list `w`:
`(n! * ∏_{i < k < w.length} (β_i - β_k)) / ∏_{i < w.length} β_i!`. -/
def frobHookDim (n : ℕ) (w : List ℕ) : ℕ :=
  (n.factorial *
    ∏ i ∈ Finset.range w.length, ∏ k ∈ Finset.Ioo i w.length, (frobList w i - frobList w k)) /
    ∏ i ∈ Finset.range w.length, (frobList w i).factorial

/-- Defining equation for `YoungDiagram.frobHookDim`. -/
theorem frobHookDim_def (n : ℕ) (w : List ℕ) :
    frobHookDim n w =
      (n.factorial *
        ∏ i ∈ Finset.range w.length, ∏ k ∈ Finset.Ioo i w.length, (frobList w i - frobList w k)) /
        ∏ i ∈ Finset.range w.length, (frobList w i).factorial := (rfl)

/-- **Computable Frobenius dimension bridge**: the number of standard Young tableaux
`TauCeti.standardCount μ` equals the computable Frobenius beta-number formula
`frobHookDim μ.card μ.rowLens`. -/
theorem standardCount_eq_frobHookDim (μ : YoungDiagram) :
    TauCeti.standardCount μ = frobHookDim μ.card μ.rowLens := by
  have hmul := TauCeti.standardCount_mul_prod_factorial_betaNumber μ (le_refl (μ.colLen 0))
  have hpos : 0 < ∏ i ∈ Finset.range (μ.colLen 0), (μ.betaNumber (μ.colLen 0) i).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  have hIoo : ∀ i : ℕ, Finset.Ioo i (μ.colLen 0) = Finset.Ico (i + 1) (μ.colLen 0) := fun i ↦ by
    ext k; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
  rw [frobHookDim_def, length_rowLens]
  have hnum : (∏ i ∈ Finset.range (μ.colLen 0),
        ∏ k ∈ Finset.Ioo i (μ.colLen 0), (frobList μ.rowLens i - frobList μ.rowLens k)) =
      ∏ i ∈ Finset.range (μ.colLen 0),
        ∏ k ∈ Finset.Ico (i + 1) (μ.colLen 0),
          (μ.betaNumber (μ.colLen 0) i - μ.betaNumber (μ.colLen 0) k) :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [hIoo i]; exact Finset.prod_congr rfl fun k _ ↦ by rw [frobList_rowLens, frobList_rowLens]
  have hden : (∏ i ∈ Finset.range (μ.colLen 0), (frobList μ.rowLens i).factorial) =
      ∏ i ∈ Finset.range (μ.colLen 0), (μ.betaNumber (μ.colLen 0) i).factorial :=
    Finset.prod_congr rfl fun i _ ↦ by rw [frobList_rowLens]
  rw [hnum, hden, ← hmul, Nat.mul_div_cancel _ hpos]

end YoungDiagram
