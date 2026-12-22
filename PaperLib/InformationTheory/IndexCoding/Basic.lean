module

public import PaperLib.Analysis.Subadditive.PositiveFekete
public import PaperLib.Combinatorics.Digraph.CliqueCover
public import Mathlib.Data.Nat.Log

/-!
# Index Coding on Digraphs and Graphs: Bit Length, Clique-Cover Codes, and Rate

This module develops the foundational theory of index coding over arbitrary finite alphabets on
directed and undirected side-information graphs:

1. **Binary bit length** (`InformationTheory.bitLength`): ceiling base-`2` logarithm
   `Nat.clog 2 (Fintype.card α)` measuring broadcast length in bits, with exact evaluations on
   `Fin k → Bool`, zero characterization, monotonicity under injections, and subadditivity under
   cartesian products (`InformationTheory.bitLength_prod_le`).
2. **Side information and index encodings** (`Digraph.sideInfo`, `Digraph.IsIndexEncoding`):
   loopless out-neighborhood side information `D.loopless.outNeighborSet i`, receiver-decoding
   index encodings, confusion characterization
   `Digraph.isIndexEncoding_iff_forall_eq_of_eq_sideInfo`, equivalence and injective codomain
   transport, identity encodings, and tensor-product encodings `Digraph.IsIndexEncoding.prod`.
3. **Clique-cover index codes** (`Digraph.xorBoolFinset`, `Digraph.cliqueCoverEncoder`,
   `Digraph.IsCliqueCoverIndexCode`): bitwise XOR encodings over clique partitions of
   `D.toSimpleGraphStrict`, valid decoding and exact bit-length evaluation, and existence from
   `Digraph.IsCliqueCoverable` and `List` clique covers.
4. **Finite-block index coding cost and asymptotic rate** (`Digraph.blockIndexCodingCost`,
   `Digraph.indexCodingRate`): the finite-block optimum $\beta_t(D)$ over all alphabets of size
   $2^t$, canonical binary reduction `Digraph.blockIndexCodingCost_eq_sInf_fin_bool`, positive-index
   (and global) subadditivity, asymptotic rate $\beta(D) = \lim_{t \to \infty} \beta_t(D)/t$ via
   `Subadditive.tendsto_div_of_pos`, and the MAIS--clique-cover sandwich
   $\mathrm{MAIS}(D) \le \beta(D) \le \mathrm{CC}(D)$.
5. **Undirected wrappers and non-vacuity / boundary witnesses**:
   `SimpleGraph.blockIndexCodingCost`, `SimpleGraph.indexCodingRate`, the classical sandwich
   $\alpha(G) \le \beta(G) \le \overline{\chi}(G)$ (`SimpleGraph.indepNum_le_indexCodingRate`,
   `SimpleGraph.indexCodingRate_le_cliqueCoverNumber`,
   `SimpleGraph.IsCliqueCoverable.exists_cliqueCoverIndexCode`), and exact witnesses on `K₂`,
   empty digraphs, and self-looped digraphs.

## Main declarations

- `InformationTheory.bitLength`, `InformationTheory.bitLength_fin_fun_bool`,
  `InformationTheory.bitLength_eq_zero_iff`, `InformationTheory.bitLength_le_of_injective`,
  `InformationTheory.bitLength_prod_le`
- `Digraph.sideInfo`, `Digraph.notMem_sideInfo_self`,
  `Digraph.sideInfo_eq_outNeighborSet_of_isLoopless`, `Digraph.Iso.sideInfo`
- `Digraph.IsIndexEncoding`, `Digraph.isIndexEncoding_iff_forall_eq_of_eq_sideInfo`,
  `Digraph.isIndexEncoding_id`, `Digraph.IsIndexEncoding.prod`,
  `Digraph.Iso.isIndexEncoding_comp_iff`
- `Digraph.xorBoolFinset`, `Digraph.cliqueCoverEncoder`, `Digraph.IsCliqueCoverIndexCode`,
  `Digraph.IsCliqueCoverIndexCode.isIndexEncoding`, `Digraph.IsCliqueCoverIndexCode.bitLength_eq`,
  `Digraph.isCliqueCoverable_toSimpleGraphStrict_exists_cliqueCoverIndexCode`,
  `Digraph.IsCliqueCoverable.exists_cliqueCoverIndexCode`,
  `Digraph.exists_cliqueCoverIndexCode_of_list`
- `Digraph.blockIndexCodingCost`, `Digraph.blockIndexCodingCost_eq_sInf_fin_bool`,
  `Digraph.blockIndexCodingCost_le_mul`, `Digraph.blockIndexCodingCost_posSubadditive`,
  `Digraph.t_mul_card_le_blockIndexCodingCost_of_isAcyclic`
- `Digraph.indexCodingRate`, `Digraph.tendsto_blockIndexCodingCost_div_indexCodingRate`,
  `Digraph.indexCodingRate_le_blockIndexCodingCost_one`,
  `Digraph.card_le_indexCodingRate_of_isAcyclic`, `Digraph.mais_le_indexCodingRate`,
  `Digraph.indexCodingRate_le_of_isCliqueCoverable_toSimpleGraphStrict`,
  `Digraph.indexCodingRate_le_cliqueCoverNumber`
- `SimpleGraph.blockIndexCodingCost`, `SimpleGraph.indexCodingRate`,
  `SimpleGraph.indepNum_le_indexCodingRate`, `SimpleGraph.indexCodingRate_le_cliqueCoverNumber`,
  `SimpleGraph.IsCliqueCoverable.exists_cliqueCoverIndexCode`
- `SimpleGraph.indexCodingRate_top_fin_two`, `Digraph.indexCodingRate_bot_fin_two`,
  `Digraph.sideInfo_top_unit_and_indexCodingRate`

## References

* Dror Chawin, Ishay Haviv, *Improved Approximation Algorithms for Index Coding*,
  arXiv:2408.08382 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function
open scoped Topology

namespace InformationTheory

/-! ### 1. Binary bit length -/

section BitLength

/-- The binary bit length `⌈log₂ |α|⌉` of a finite alphabet `α`. -/
def bitLength (α : Type*) [Fintype α] : ℕ :=
  Nat.clog 2 (Fintype.card α)

/-- Definitional unfolding of `InformationTheory.bitLength`. -/
lemma bitLength_def (α : Type*) [Fintype α] :
    bitLength α = Nat.clog 2 (Fintype.card α) := rfl

/-- Characterization of `bitLength α ≤ k` via cardinality `Fintype.card α ≤ 2 ^ k`. -/
theorem bitLength_le_iff {α : Type*} [Fintype α] {k : ℕ} :
    bitLength α ≤ k ↔ Fintype.card α ≤ 2 ^ k :=
  Nat.clog_le_iff_le_pow one_lt_two

/-- Characterization of `k < bitLength α` via `2 ^ k < Fintype.card α`. -/
theorem lt_bitLength_iff {α : Type*} [Fintype α] {k : ℕ} :
    k < bitLength α ↔ 2 ^ k < Fintype.card α :=
  Nat.lt_clog_iff_pow_lt one_lt_two

/-- Every finite type `α` has cardinality at most `2 ^ bitLength α`. -/
theorem le_two_pow_bitLength (α : Type*) [Fintype α] :
    Fintype.card α ≤ 2 ^ bitLength α :=
  Nat.le_pow_clog one_lt_two (Fintype.card α)

/-- Exact bit length of `k`-bit Boolean strings `Fin k → Bool`. -/
@[simp] theorem bitLength_fin_fun_bool (k : ℕ) :
    bitLength (Fin k → Bool) = k := by
  rw [bitLength_def, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact Nat.clog_pow 2 k one_lt_two

/-- The bit length of `Bool` is `1`. -/
@[simp] theorem bitLength_bool : bitLength Bool = 1 := by
  rw [bitLength_def, Fintype.card_bool]
  exact Nat.clog_eq_one le_rfl le_rfl

/-- A finite type has bit length `0` if and only if it is a subsingleton (`|α| ≤ 1`). -/
@[simp] theorem bitLength_eq_zero_iff {α : Type*} [Fintype α] :
    bitLength α = 0 ↔ Subsingleton α := by
  rw [← Nat.le_zero, bitLength_le_iff, pow_zero, Fintype.card_le_one_iff_subsingleton]

/-- A finite type has positive bit length if and only if it is nontrivial (`2 ≤ |α|`). -/
theorem bitLength_pos_iff {α : Type*} [Fintype α] :
    0 < bitLength α ↔ Nontrivial α := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bitLength_eq_zero_iff, not_subsingleton_iff_nontrivial]

/-- Injections cannot increase bit length. -/
theorem bitLength_le_of_injective {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β} (hf : Injective f) : bitLength α ≤ bitLength β :=
  Nat.clog_mono_right 2 (Fintype.card_le_of_injective f hf)

/-- Equivalences preserve bit length. -/
theorem bitLength_congr {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) :
    bitLength α = bitLength β :=
  le_antisymm (bitLength_le_of_injective e.injective)
    (bitLength_le_of_injective e.symm.injective)

/-- Subadditivity of bit length under Cartesian products. -/
theorem bitLength_prod_le (α β : Type*) [Fintype α] [Fintype β] :
    bitLength (α × β) ≤ bitLength α + bitLength β := by
  rw [bitLength_le_iff, Fintype.card_prod, pow_add]
  exact Nat.mul_le_mul (le_two_pow_bitLength α) (le_two_pow_bitLength β)

/-- Bit length of a finite function space `ι → α` is at most `|ι| * bitLength α`. -/
theorem bitLength_fun_le (ι α : Type*) [Fintype ι] [Fintype α] [Fintype (ι → α)] :
    bitLength (ι → α) ≤ Fintype.card ι * bitLength α := by
  classical
  have hcard : Fintype.card (ι → α) = Fintype.card α ^ Fintype.card ι :=
    (@Fintype.card_congr (ι → α) (ι → α) _ (@Pi.instFintype ι (fun _ ↦ α) _ _ _)
      (Equiv.refl (ι → α))).trans Fintype.card_fun
  rw [bitLength_le_iff, hcard, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (le_two_pow_bitLength α) (Fintype.card ι)

/-- Every finite type `α` embeds injectively into `Fin (bitLength α) → Bool`. -/
theorem exists_injective_fin_fun_bool (α : Type*) [Fintype α] :
    ∃ f : α → (Fin (bitLength α) → Bool), Injective f := by
  have hcard : Fintype.card α ≤ Fintype.card (Fin (bitLength α) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact le_two_pow_bitLength α
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact ⟨e, e.injective⟩

end BitLength
end InformationTheory

namespace Digraph

/-! ### 2. Side information and index encodings -/

section SideInfoAndEncoding

variable {V W : Type*}

/-- The side-information vertex set available to receiver `i` in a digraph `D`: all out-neighbors
of `i` distinct from `i`. -/
def sideInfo (D : Digraph V) (i : V) : Set V :=
  D.loopless.outNeighborSet i

/-- Definitional unfolding of `Digraph.sideInfo`. -/
lemma sideInfo_def (D : Digraph V) (i : V) :
    D.sideInfo i = D.loopless.outNeighborSet i := rfl

/-- Membership characterization for `Digraph.sideInfo`. -/
@[simp, grind =] theorem mem_sideInfo_iff {D : Digraph V} {i j : V} :
    j ∈ D.sideInfo i ↔ D.Adj i j ∧ i ≠ j := .rfl

/-- No vertex belongs to its own side information. -/
theorem notMem_sideInfo_self (D : Digraph V) (i : V) : i ∉ D.sideInfo i :=
  fun h ↦ h.2 rfl

/-- For a loopless digraph, `D.sideInfo i` coincides with `D.outNeighborSet i`. -/
theorem sideInfo_eq_outNeighborSet_of_isLoopless {D : Digraph V} (h : D.IsLoopless) (i : V) :
    D.sideInfo i = D.outNeighborSet i := by
  ext j
  simp only [mem_sideInfo_iff, mem_outNeighborSet_iff]
  exact ⟨And.left, fun hij ↦ ⟨hij, h.ne_of_adj hij⟩⟩

/-- Loopless truncation does not alter side information. -/
@[simp] theorem sideInfo_loopless (D : Digraph V) (i : V) :
    D.loopless.sideInfo i = D.sideInfo i := by
  ext j
  simp only [mem_sideInfo_iff, loopless_adj]
  tauto

/-- Every receiver in the empty digraph `⊥` has empty side information. -/
@[simp] theorem sideInfo_bot (i : V) : (⊥ : Digraph V).sideInfo i = ∅ := by
  ext j
  simp

/-- Side information is monotone with respect to spanning subdigraph inclusion. -/
theorem sideInfo_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (i : V) :
    D₁.sideInfo i ⊆ D₂.sideInfo i :=
  fun _ hj ↦ ⟨h hj.1, hj.2⟩

/-- Digraph isomorphisms preserve and reflect side-information membership. -/
theorem Iso.mem_sideInfo_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {i j : V} :
    φ j ∈ E.sideInfo (φ i) ↔ j ∈ D.sideInfo i := by
  simp only [Digraph.mem_sideInfo_iff, φ.map_rel_iff, ne_eq, φ.injective.eq_iff]

/-- Digraph isomorphisms map `D.sideInfo i` onto `E.sideInfo (φ i)`. -/
theorem Iso.sideInfo {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (i : V) :
    φ '' D.sideInfo i = E.sideInfo (φ i) := by
  ext w
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨j, hj, rfl⟩
    exact φ.mem_sideInfo_iff.mpr hj
  · obtain ⟨j, rfl⟩ := φ.surjective w
    exact ⟨j, φ.mem_sideInfo_iff.mp hw, rfl⟩

/-- An encoding map `enc : (V → α) → β` is a valid **index encoding** for `D` if every receiver
`i : V` admits a decoding map `dec` recovering `x i` from `enc x` and the side information
`x|_{D.sideInfo i}`. -/
def IsIndexEncoding (D : Digraph V) {α β : Type*} (enc : (V → α) → β) : Prop :=
  ∀ i : V, ∃ dec : β × (D.sideInfo i → α) → α,
    ∀ x : V → α, dec (enc x, Set.domRestrict (D.sideInfo i) x) = x i

/-- Definitional unfolding of `Digraph.IsIndexEncoding`. -/
lemma isIndexEncoding_def (D : Digraph V) {α β : Type*} (enc : (V → α) → β) :
    D.IsIndexEncoding enc =
      ∀ i : V, ∃ dec : β × (D.sideInfo i → α) → α,
        ∀ x : V → α, dec (enc x, Set.domRestrict (D.sideInfo i) x) = x i := rfl

/-- Logical characterization of `Digraph.IsIndexEncoding`. -/
@[grind =] theorem isIndexEncoding_iff {D : Digraph V} {α β : Type*} {enc : (V → α) → β} :
    D.IsIndexEncoding enc ↔
      ∀ i : V, ∃ dec : β × (D.sideInfo i → α) → α,
        ∀ x : V → α, dec (enc x, Set.domRestrict (D.sideInfo i) x) = x i := .rfl

/-- Agreement of an index encoding and receiver `i`'s side information forces agreement on `x i`.
-/
theorem IsIndexEncoding.eq_of_eq_sideInfo {D : Digraph V} {α β : Type*} {enc : (V → α) → β}
    (h : D.IsIndexEncoding enc) {i : V} {x y : V → α} (henc : enc x = enc y)
    (hside : ∀ j ∈ D.sideInfo i, x j = y j) : x i = y i := by
  obtain ⟨dec, hdec⟩ := h i
  have hres : Set.domRestrict (D.sideInfo i) x = Set.domRestrict (D.sideInfo i) y := by
    ext ⟨j, hj⟩
    exact hside j hj
  rw [← hdec x, ← hdec y, henc, hres]

/-- **Confusion characterization** for nonempty alphabets: `enc` is a valid index encoding for `D`
if and only if equal broadcasts and equal side information at every receiver `i` force `x i = y i`.
-/
theorem isIndexEncoding_iff_forall_eq_of_eq_sideInfo {D : Digraph V} {α β : Type*} [Nonempty α]
    {enc : (V → α) → β} :
    D.IsIndexEncoding enc ↔
      ∀ (i : V) (x y : V → α),
        enc x = enc y → (∀ j ∈ D.sideInfo i, x j = y j) → x i = y i := by
  classical
  refine ⟨fun h _ _ _ henc hside ↦ h.eq_of_eq_sideInfo henc hside, fun h i ↦ ?_⟩
  let a₀ : α := Classical.arbitrary α
  refine ⟨fun p ↦
    if hex : ∃ x : V → α, enc x = p.1 ∧ Set.domRestrict (D.sideInfo i) x = p.2
    then (Classical.choose hex) i
    else a₀, fun x ↦ ?_⟩
  have hex : ∃ y : V → α, enc y = enc x ∧
      Set.domRestrict (D.sideInfo i) y = Set.domRestrict (D.sideInfo i) x := ⟨x, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left hex]
  obtain ⟨hyenc, hyres⟩ := Classical.choose_spec hex
  exact h i (Classical.choose hex) x hyenc fun j hj ↦ congrFun hyres ⟨j, hj⟩

/-- Loopless truncation preserves and reflects `IsIndexEncoding`. -/
@[simp] theorem isIndexEncoding_loopless_iff {D : Digraph V} {α β : Type*}
    {enc : (V → α) → β} : D.loopless.IsIndexEncoding enc ↔ D.IsIndexEncoding enc := by
  rw [isIndexEncoding_iff, isIndexEncoding_iff]
  refine forall_congr' fun i ↦ ?_
  refine ⟨fun ⟨dec, hdec⟩ ↦ ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val,
      (Set.ext_iff.mp (sideInfo_loopless D i) u.val).mp u.property⟩), fun x ↦ hdec x⟩,
    fun ⟨dec, hdec⟩ ↦ ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val,
      (Set.ext_iff.mp (sideInfo_loopless D i) u.val).mpr u.property⟩), fun x ↦ hdec x⟩⟩

/-- Monotonicity of `IsIndexEncoding`: adding side-information arcs preserves index encodings. -/
theorem IsIndexEncoding.mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) {α β : Type*}
    {enc : (V → α) → β} (h₁ : D₁.IsIndexEncoding enc) : D₂.IsIndexEncoding enc := by
  intro i
  obtain ⟨dec, hdec⟩ := h₁ i
  refine ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨u.val, sideInfo_mono h i u.property⟩), fun x ↦ ?_⟩
  exact hdec x

/-- The identity map on `V → α` is always a valid index encoding. -/
theorem isIndexEncoding_id (D : Digraph V) (α : Type*) :
    D.IsIndexEncoding (id : (V → α) → (V → α)) :=
  fun i ↦ ⟨fun p ↦ p.1 i, fun _ ↦ rfl⟩

/-- Transport of `IsIndexEncoding` along alphabet and broadcast equivalences. -/
theorem isIndexEncoding_comp_equiv {D : Digraph V} {α₁ α₂ β₁ β₂ : Type*}
    (e₁ : α₁ ≃ α₂) (e₂ : β₁ ≃ β₂) {enc : (V → α₁) → β₁} :
    D.IsIndexEncoding (fun y : V → α₂ ↦ e₂ (enc (e₁.symm ∘ y))) ↔
      D.IsIndexEncoding enc := by
  constructor
  · intro h i
    obtain ⟨dec, hdec⟩ := h i
    refine ⟨fun p ↦ e₁.symm (dec (e₂ p.1, fun u ↦ e₁ (p.2 u))), fun x ↦ ?_⟩
    have hcomp : e₁.symm ∘ (e₁ ∘ x) = x := by
      ext v
      simp
    have hx := hdec (e₁ ∘ x)
    dsimp only at hx
    have hres : Set.domRestrict (D.sideInfo i) (e₁ ∘ x) =
        (fun u ↦ e₁ (Set.domRestrict (D.sideInfo i) x u)) := rfl
    rw [hcomp, hres] at hx
    dsimp only
    rw [hx]
    simp
  · intro h i
    obtain ⟨dec, hdec⟩ := h i
    refine ⟨fun p ↦ e₁ (dec (e₂.symm p.1, fun u ↦ e₁.symm (p.2 u))), fun y ↦ ?_⟩
    have hx := hdec (e₁.symm ∘ y)
    dsimp only
    simp only [Equiv.symm_apply_apply]
    have hres : Set.domRestrict (D.sideInfo i) (e₁.symm ∘ y) =
        (fun u ↦ e₁.symm (Set.domRestrict (D.sideInfo i) y u)) := rfl
    rw [← hres, hx]
    simp

/-- Post-composing an index encoding on a nonempty alphabet by an injective map yields an index
encoding. -/
theorem isIndexEncoding_comp_injective {D : Digraph V} {α β₁ β₂ : Type*} [Nonempty α]
    {f : β₁ → β₂} (hf : Injective f) {enc : (V → α) → β₁} (h : D.IsIndexEncoding enc) :
    D.IsIndexEncoding (f ∘ enc) := by
  rw [isIndexEncoding_iff_forall_eq_of_eq_sideInfo] at h ⊢
  intro i x y henc hside
  exact h i x y (hf henc) hside

/-- Digraph isomorphisms transport index encodings via precomposition on inputs. -/
theorem Iso.isIndexEncoding_comp_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {α β : Type*} {enc : (V → α) → β} :
    E.IsIndexEncoding (fun y : W → α ↦ enc (y ∘ φ)) ↔ D.IsIndexEncoding enc := by
  constructor
  · intro h i
    obtain ⟨dec, hdec⟩ := h (φ i)
    refine ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨φ.symm u.val, ?_⟩), fun x ↦ ?_⟩
    · have hu : φ (φ.symm u.val) ∈ E.sideInfo (φ i) := by simp
      exact φ.mem_sideInfo_iff.mp hu
    · have hx := hdec (x ∘ φ.symm)
      dsimp only at hx
      have hcomp : (x ∘ φ.symm) ∘ φ = x := by
        ext v
        simp
      have hres : Set.domRestrict (E.sideInfo (φ i)) (x ∘ φ.symm) =
          (fun u ↦ Set.domRestrict (D.sideInfo i) x ⟨φ.symm u.val,
            φ.mem_sideInfo_iff.mp (by simp)⟩) := rfl
      rw [hcomp, hres] at hx
      dsimp only
      exact hx.trans (by simp)
  · intro h w
    obtain ⟨dec, hdec⟩ := h (φ.symm w)
    refine ⟨fun p ↦ dec (p.1, fun u ↦ p.2 ⟨φ u.val, ?_⟩), fun y ↦ ?_⟩
    · have hu := φ.mem_sideInfo_iff.mpr u.property
      rwa [φ.apply_symm_apply] at hu
    · have hy := hdec (y ∘ φ)
      dsimp only
      exact hy.trans (congrArg y (φ.apply_symm_apply w))

/-- Tensor-product (parallel) index encoding on product alphabets `α₁ × α₂`. -/
theorem IsIndexEncoding.prod {D : Digraph V} {α₁ α₂ β₁ β₂ : Type*}
    {enc₁ : (V → α₁) → β₁} {enc₂ : (V → α₂) → β₂}
    (h₁ : D.IsIndexEncoding enc₁) (h₂ : D.IsIndexEncoding enc₂) :
    D.IsIndexEncoding
      (fun x : V → α₁ × α₂ ↦ (enc₁ (Prod.fst ∘ x), enc₂ (Prod.snd ∘ x))) := by
  intro i
  obtain ⟨dec₁, hdec₁⟩ := h₁ i
  obtain ⟨dec₂, hdec₂⟩ := h₂ i
  refine ⟨fun p ↦ (dec₁ (p.1.1, Prod.fst ∘ p.2), dec₂ (p.1.2, Prod.snd ∘ p.2)), fun x ↦ ?_⟩
  ext
  · exact hdec₁ (Prod.fst ∘ x)
  · exact hdec₂ (Prod.snd ∘ x)

end SideInfoAndEncoding

/-! ### 3. Clique-cover index codes -/

section CliqueCoverCode

variable {V : Type*}

/-- Parity (XOR) of the Boolean values `x v` over a finite vertex subset `S : Finset V`. -/
def xorBoolFinset (S : Finset V) (x : V → Bool) : Bool :=
  decide (Odd (S.filter (fun v ↦ x v = true)).card)

/-- Definitional unfolding of `Digraph.xorBoolFinset`. -/
lemma xorBoolFinset_def (S : Finset V) (x : V → Bool) :
    xorBoolFinset S x = decide (Odd (S.filter (fun v ↦ x v = true)).card) := rfl

/-- The XOR over the empty finset is `false`. -/
@[simp] theorem xorBoolFinset_empty (x : V → Bool) : xorBoolFinset (∅ : Finset V) x = false := by
  simp [xorBoolFinset_def]

/-- Restriction congruence for `Digraph.xorBoolFinset`. -/
theorem xorBoolFinset_congr {S : Finset V} {x y : V → Bool} (h : ∀ v ∈ S, x v = y v) :
    xorBoolFinset S x = xorBoolFinset S y := by
  have hfilt : S.filter (fun v ↦ x v = true) = S.filter (fun v ↦ y v = true) :=
    Finset.filter_congr fun v hv ↦ by rw [h v hv]
  simp only [xorBoolFinset_def, hfilt]

/-- Removing one element `i ∈ S` from `S` XORs `x i` into `xorBoolFinset S x`. -/
theorem xorBoolFinset_erase [DecidableEq V] {S : Finset V} {i : V} (hi : i ∈ S) (x : V → Bool) :
    xorBoolFinset S x = xor (x i) (xorBoolFinset (S.erase i) x) := by
  simp only [xorBoolFinset_def]
  have hpart : (S.filter (fun v ↦ x v = true)).card =
      (if x i = true then 1 else 0) + ((S.erase i).filter (fun v ↦ x v = true)).card := by
    have hins : insert i (S.erase i) = S := Finset.insert_erase hi
    conv_lhs => rw [← hins]
    by_cases hxi : x i = true
    · rw [Finset.filter_insert, ite_eq_left hxi, Finset.card_insert_of_notMem, ite_eq_left hxi]
      · omega
      · simp
    · rw [Finset.filter_insert, ite_eq_right hxi, ite_eq_right hxi]
      omega
  rw [hpart]
  cases x i
  · simp
  · simp only [↓reduceIte, Bool.true_xor]
    by_cases hodd : Odd ((S.erase i).filter (fun v ↦ x v = true)).card
    · have hnot : ¬ Odd (1 + ((S.erase i).filter (fun v ↦ x v = true)).card) := by
        rw [Nat.odd_iff] at hodd ⊢
        omega
      simp [hodd, hnot]
    · have hodd1 : Odd (1 + ((S.erase i).filter (fun v ↦ x v = true)).card) := by
        rw [Nat.odd_iff] at hodd ⊢
        omega
      simp [hodd, hodd1]

/-- XORing `xorBoolFinset S x` with `xorBoolFinset (S.erase i) x` recovers `x i`. -/
theorem xor_xorBoolFinset_erase [DecidableEq V] {S : Finset V} {i : V} (hi : i ∈ S)
    (x : V → Bool) :
    xor (xorBoolFinset S x) (xorBoolFinset (S.erase i) x) = x i := by
  rw [xorBoolFinset_erase hi]
  cases x i <;> cases xorBoolFinset (S.erase i) x <;> rfl

/-- Toggling `x i` at a single coordinate `i ∈ S` flips `xorBoolFinset S x` if `b ≠ x i`. -/
theorem xorBoolFinset_update [DecidableEq V] {S : Finset V} {i : V} (hi : i ∈ S)
    (x : V → Bool) (b : Bool) :
    xorBoolFinset S (Function.update x i b) = xor (xor b (x i)) (xorBoolFinset S x) := by
  have hcongr : xorBoolFinset (S.erase i) (Function.update x i b) =
      xorBoolFinset (S.erase i) x :=
    xorBoolFinset_congr fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) b x
  rw [xorBoolFinset_erase hi (Function.update x i b), Function.update_self, hcongr,
    xorBoolFinset_erase hi x]
  cases b <;> cases x i <;> cases xorBoolFinset (S.erase i) x <;> rfl

/-- The binary clique-cover encoder associated to a family of vertex subsets `P : Fin k → Finset V`,
outputting the vector of XOR parities `(xorBoolFinset (P i) x)_{i < k}`. -/
def cliqueCoverEncoder {k : ℕ} (P : Fin k → Finset V) (x : V → Bool) : Fin k → Bool :=
  fun i ↦ xorBoolFinset (P i) x

/-- Definitional unfolding of `Digraph.cliqueCoverEncoder`. -/
lemma cliqueCoverEncoder_def {k : ℕ} (P : Fin k → Finset V) (x : V → Bool) :
    cliqueCoverEncoder P x = fun i ↦ xorBoolFinset (P i) x := rfl

/-- Coordinatewise evaluation of `Digraph.cliqueCoverEncoder`. -/
@[simp, grind =] theorem cliqueCoverEncoder_apply {k : ℕ} (P : Fin k → Finset V)
    (x : V → Bool) (i : Fin k) :
    cliqueCoverEncoder P x i = xorBoolFinset (P i) x := rfl

/-- A binary encoding `enc : (V → Bool) → β` is a **clique-cover index code** for `D` if it is
equivalent on its codomain to `cliqueCoverEncoder P` for a family of `D.toSimpleGraphStrict`-cliques
covering `V`. -/
def IsCliqueCoverIndexCode (D : Digraph V) {β : Type*}
    (enc : (V → Bool) → β) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Finset V) (φ : (Fin k → Bool) ≃ β),
    (∀ i, D.toSimpleGraphStrict.IsClique (P i : Set V)) ∧
      (∀ v, ∃ i, v ∈ P i) ∧ enc = φ ∘ cliqueCoverEncoder P

/-- Definitional unfolding of `Digraph.IsCliqueCoverIndexCode`. -/
lemma isCliqueCoverIndexCode_def (D : Digraph V) {β : Type*}
    (enc : (V → Bool) → β) :
    D.IsCliqueCoverIndexCode enc =
      ∃ (k : ℕ) (P : Fin k → Finset V) (φ : (Fin k → Bool) ≃ β),
        (∀ i, D.toSimpleGraphStrict.IsClique (P i : Set V)) ∧
          (∀ v, ∃ i, v ∈ P i) ∧ enc = φ ∘ cliqueCoverEncoder P := rfl

/-- Logical characterization of `Digraph.IsCliqueCoverIndexCode`. -/
@[grind =] theorem isCliqueCoverIndexCode_iff {D : Digraph V} {β : Type*}
    {enc : (V → Bool) → β} :
    D.IsCliqueCoverIndexCode enc ↔
      ∃ (k : ℕ) (P : Fin k → Finset V) (φ : (Fin k → Bool) ≃ β),
        (∀ i, D.toSimpleGraphStrict.IsClique (P i : Set V)) ∧
          (∀ v, ∃ i, v ∈ P i) ∧ enc = φ ∘ cliqueCoverEncoder P := .rfl

/-- Every clique-cover index code is a valid index encoding. -/
theorem IsCliqueCoverIndexCode.isIndexEncoding {D : Digraph V} {β : Type*}
    {enc : (V → Bool) → β} (h : D.IsCliqueCoverIndexCode enc) : D.IsIndexEncoding enc := by
  classical
  obtain ⟨k, P, φ, hcl, hcov, rfl⟩ := h
  intro v
  obtain ⟨i, hvi⟩ := hcov v
  refine ⟨fun p ↦ xor (φ.symm p.1 i)
      (xorBoolFinset ((P i).erase v)
        (fun w ↦ if hw : w ∈ D.sideInfo v then p.2 ⟨w, hw⟩ else false)),
    fun x ↦ ?_⟩
  have hcongr : xorBoolFinset ((P i).erase v)
      (fun w ↦ if hw : w ∈ D.sideInfo v
        then Set.domRestrict (D.sideInfo v) x ⟨w, hw⟩ else false) =
      xorBoolFinset ((P i).erase v) x := by
    refine xorBoolFinset_congr fun w hw ↦ ?_
    obtain ⟨hne, hwP⟩ := Finset.mem_erase.mp hw
    have hadj : D.toSimpleGraphStrict.Adj v w := hcl i hvi hwP hne.symm
    have hwside : w ∈ D.sideInfo v := ⟨hadj.2.1, hadj.1⟩
    simp [hwside]
  dsimp only
  rw [hcongr]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, cliqueCoverEncoder_apply]
  exact xor_xorBoolFinset_erase hvi x

/-- Unpacking the clique-cover witness from `IsCliqueCoverIndexCode` fixes `bitLength β = k`. -/
theorem IsCliqueCoverIndexCode.bitLength_eq {D : Digraph V} {β : Type*} [Fintype β]
    {enc : (V → Bool) → β} (h : D.IsCliqueCoverIndexCode enc) :
    ∃ (k : ℕ) (P : Fin k → Finset V) (φ : (Fin k → Bool) ≃ β),
      (∀ i, D.toSimpleGraphStrict.IsClique (P i : Set V)) ∧
        (∀ v, ∃ i, v ∈ P i) ∧ enc = φ ∘ cliqueCoverEncoder P ∧
        InformationTheory.bitLength β = k := by
  obtain ⟨k, P, φ, hcl, hcov, rfl⟩ := h
  exact ⟨k, P, φ, hcl, hcov, rfl,
    (InformationTheory.bitLength_congr φ.symm).trans (InformationTheory.bitLength_fin_fun_bool k)⟩

/-- Any `k`-clique-coverable strict underlying simple graph yields a clique-cover index code of
length `k`. -/
theorem isCliqueCoverable_toSimpleGraphStrict_exists_cliqueCoverIndexCode [Finite V]
    {D : Digraph V} {k : ℕ} (h : PaperLib.SimpleGraph.IsCliqueCoverable D.toSimpleGraphStrict k) :
    ∃ enc : (V → Bool) → (Fin k → Bool),
      D.IsCliqueCoverIndexCode enc ∧ D.IsIndexEncoding enc ∧
      InformationTheory.bitLength (Fin k → Bool) = k := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨P₀, hP₀⟩ :=
    (PaperLib.SimpleGraph.isCliqueCoverable_iff_exists_isCliquePartition
      D.toSimpleGraphStrict k).mp h
  let P : Fin k → Finset V := fun i ↦ (P₀ i).toFinset
  have hcc : D.IsCliqueCoverIndexCode (cliqueCoverEncoder P) := by
    refine ⟨k, P, Equiv.refl _, fun i ↦ ?_, fun v ↦ ?_, rfl⟩
    · simpa [P] using hP₀.1 i
    · have hv : v ∈ ⋃ i : Fin k, P₀ i := hP₀.2.2 ▸ Set.mem_univ v
      obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv
      exact ⟨i, Set.mem_toFinset.mpr hvi⟩
  exact ⟨cliqueCoverEncoder P, hcc, hcc.isIndexEncoding, InformationTheory.bitLength_fin_fun_bool k⟩

/-- Any `k`-clique-coverable digraph yields a clique-cover index code of bit length `k`. -/
theorem IsCliqueCoverable.exists_cliqueCoverIndexCode [Finite V] {D : Digraph V} {k : ℕ}
    (h : D.IsCliqueCoverable k) :
    ∃ enc : (V → Bool) → (Fin k → Bool),
      D.IsCliqueCoverIndexCode enc ∧ D.IsIndexEncoding enc ∧
      InformationTheory.bitLength (Fin k → Bool) = k :=
  isCliqueCoverable_toSimpleGraphStrict_exists_cliqueCoverIndexCode
    ((isCliqueCoverable_iff_toSimpleGraphStrict D k).mp h)

/-- Any list `C` of directed cliques covering `V` explicitly yields a clique-cover index code
of bit length `C.length` via `cliqueCoverEncoder`. -/
theorem exists_cliqueCoverIndexCode_of_list {D : Digraph V} (C : List (Finset V))
    (hcl : ∀ S ∈ C, D.toSimpleGraphStrict.IsClique (S : Set V))
    (hcov : ∀ v : V, ∃ S ∈ C, v ∈ S) :
    let enc := cliqueCoverEncoder (fun i : Fin C.length ↦ C[i])
    D.IsCliqueCoverIndexCode enc ∧ D.IsIndexEncoding enc ∧
    InformationTheory.bitLength (Fin C.length → Bool) = C.length := by
  dsimp only
  let P : Fin C.length → Finset V := fun i ↦ C[i]
  have hcc : D.IsCliqueCoverIndexCode (cliqueCoverEncoder P) := by
    refine ⟨C.length, P, Equiv.refl _, fun i ↦ hcl C[i] (List.getElem_mem _), fun v ↦ ?_, rfl⟩
    obtain ⟨S, hSC, hvS⟩ := hcov v
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hSC
    exact ⟨⟨i, hi⟩, hvS⟩
  exact ⟨hcc, hcc.isIndexEncoding, InformationTheory.bitLength_fin_fun_bool C.length⟩

end CliqueCoverCode

/-! ### 4. Finite-block index coding cost and asymptotic rate -/

section CostAndRate

variable {V : Type*}

/-- The finite-block index coding cost `β_t(D)`: minimum bit length of a valid index encoding for
`D` over an alphabet of cardinality `2 ^ t`. -/
noncomputable def blockIndexCodingCost (D : Digraph V) (t : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Fintype.card α = 2 ^ t)
    (β : Type) (_ : Fintype β) (_ : Nonempty β) (enc : (V → α) → β),
    D.IsIndexEncoding enc ∧ InformationTheory.bitLength β ≤ k}

/-- Definitional unfolding of `Digraph.blockIndexCodingCost`. -/
lemma blockIndexCodingCost_def (D : Digraph V) (t : ℕ) :
    D.blockIndexCodingCost t =
      sInf {k : ℕ | ∃ (α : Type) (_ : Fintype α) (_ : Fintype.card α = 2 ^ t)
        (β : Type) (_ : Fintype β) (_ : Nonempty β) (enc : (V → α) → β),
        D.IsIndexEncoding enc ∧ InformationTheory.bitLength β ≤ k} := rfl

private lemma exists_fin_bool_encoding_trivial [Finite V] (D : Digraph V) (t : ℕ) :
    ∃ enc : (V → Fin t → Bool) → (Fin (t * Nat.card V) → Bool), D.IsIndexEncoding enc := by
  have := Fintype.ofFinite V
  let eV : V ≃ Fin (Nat.card V) := Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm
  let e : (V → Fin t → Bool) ≃ (Fin (t * Nat.card V) → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Fin t → Bool) eV).trans
      ((Equiv.curry (Fin (Nat.card V)) (Fin t) Bool).symm.trans
        (Equiv.piCongrLeft' (fun _ ↦ Bool)
          (finProdFinEquiv.trans (finCongr (Nat.mul_comm (Nat.card V) t)))))
  refine ⟨e, ?_⟩
  have hid := D.isIndexEncoding_id (Fin t → Bool)
  exact (isIndexEncoding_comp_equiv (Equiv.refl (Fin t → Bool)) e).mpr hid

/-- Canonical binary formulation of `Digraph.blockIndexCodingCost` using `(V → Fin t → Bool)` and
`Fin k → Bool`. -/
theorem blockIndexCodingCost_eq_sInf_fin_bool (D : Digraph V) (t : ℕ) :
    D.blockIndexCodingCost t =
      sInf {k : ℕ | ∃ enc : (V → Fin t → Bool) → (Fin k → Bool), D.IsIndexEncoding enc} := by
  rw [blockIndexCodingCost_def]
  congr 1
  ext k
  constructor
  · rintro ⟨α, _, hcard, β, _, hneβ, enc, henc, hlen⟩
    have hcard_eq : Fintype.card α = Fintype.card (Fin t → Bool) := by
      simp [hcard]
    obtain ⟨e₁⟩ := Nonempty.intro (Fintype.equivOfCardEq hcard_eq)
    have hcardβ : Fintype.card β ≤ Fintype.card (Fin k → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact InformationTheory.bitLength_le_iff.mp hlen
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcardβ
    have h1 : D.IsIndexEncoding (fun y : V → Fin t → Bool ↦ enc (e₁.symm ∘ y)) :=
      (isIndexEncoding_comp_equiv e₁ (Equiv.refl β)).mpr henc
    exact ⟨f ∘ fun y ↦ enc (e₁.symm ∘ y), isIndexEncoding_comp_injective f.injective h1⟩
  · rintro ⟨enc, henc⟩
    exact ⟨Fin t → Bool, inferInstance, by simp, Fin k → Bool, inferInstance,
      ⟨fun _ ↦ false⟩, enc, henc, (InformationTheory.bitLength_fin_fun_bool k).le⟩

/-- Characterization of `D.blockIndexCodingCost t ≤ k` via existence of a `k`-bit binary index
encoding for `D` over `Fin t → Bool`. -/
theorem blockIndexCodingCost_le_iff [Finite V] {D : Digraph V} {t k : ℕ} :
    D.blockIndexCodingCost t ≤ k ↔
      ∃ enc : (V → Fin t → Bool) → (Fin k → Bool), D.IsIndexEncoding enc := by
  rw [blockIndexCodingCost_eq_sInf_fin_bool]
  constructor
  · intro hle
    have hne : {m : ℕ | ∃ enc : (V → Fin t → Bool) → (Fin m → Bool),
        D.IsIndexEncoding enc}.Nonempty :=
      ⟨t * Nat.card V, exists_fin_bool_encoding_trivial D t⟩
    obtain ⟨enc, henc⟩ := Nat.sInf_mem hne
    let pad : (Fin (sInf {m : ℕ | ∃ enc : (V → Fin t → Bool) → (Fin m → Bool),
          D.IsIndexEncoding enc}) → Bool) → (Fin k → Bool) :=
      fun w i ↦ if hi : i.val < sInf {m : ℕ | ∃ enc : (V → Fin t → Bool) → (Fin m → Bool),
        D.IsIndexEncoding enc} then w ⟨i.val, hi⟩ else false
    have hpad : Injective pad := by
      intro w₁ w₂ hw
      ext j
      have hj := congrFun hw (Fin.castLE hle j)
      simpa [pad, j.isLt] using hj
    exact ⟨pad ∘ enc, isIndexEncoding_comp_injective hpad henc⟩
  · exact fun h ↦ Nat.sInf_le h

/-- Every finite digraph admits a binary index encoding achieving `D.blockIndexCodingCost t`. -/
theorem exists_isIndexEncoding_blockIndexCodingCost [Finite V] (D : Digraph V) (t : ℕ) :
    ∃ enc : (V → Fin t → Bool) → (Fin (D.blockIndexCodingCost t) → Bool),
      D.IsIndexEncoding enc :=
  blockIndexCodingCost_le_iff.mp le_rfl

/-- Trivial upper bound `β_t(D) ≤ t * |V|`. -/
theorem blockIndexCodingCost_le_mul [Finite V] (D : Digraph V) (t : ℕ) :
    D.blockIndexCodingCost t ≤ t * Nat.card V :=
  blockIndexCodingCost_le_iff.mpr (exists_fin_bool_encoding_trivial D t)

/-- At `t = 0`, the block index coding cost is `0`. -/
@[simp] theorem blockIndexCodingCost_zero [Finite V] (D : Digraph V) :
    D.blockIndexCodingCost 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using D.blockIndexCodingCost_le_mul 0)

/-- Global subadditivity of `t ↦ (D.blockIndexCodingCost t : ℝ)`. -/
theorem blockIndexCodingCost_subadditive [Finite V] (D : Digraph V) :
    Subadditive (fun t ↦ (D.blockIndexCodingCost t : ℝ)) := by
  intro t₁ t₂
  obtain ⟨enc₁, h₁⟩ := D.exists_isIndexEncoding_blockIndexCodingCost t₁
  obtain ⟨enc₂, h₂⟩ := D.exists_isIndexEncoding_blockIndexCodingCost t₂
  let k₁ := D.blockIndexCodingCost t₁
  let k₂ := D.blockIndexCodingCost t₂
  let e_in : (Fin t₁ → Bool) × (Fin t₂ → Bool) ≃ (Fin (t₁ + t₂) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin t₁) (Fin t₂) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv)
  let e_out : (Fin k₁ → Bool) × (Fin k₂ → Bool) ≃ (Fin (k₁ + k₂) → Bool) :=
    (Equiv.sumArrowEquivProdArrow (Fin k₁) (Fin k₂) Bool).symm.trans
      (Equiv.piCongrLeft' (fun _ ↦ Bool) finSumFinEquiv)
  have hprod := h₁.prod h₂
  have htrans := (isIndexEncoding_comp_equiv e_in e_out).mpr hprod
  have hle : D.blockIndexCodingCost (t₁ + t₂) ≤ k₁ + k₂ :=
    blockIndexCodingCost_le_iff.mpr ⟨_, htrans⟩
  dsimp only
  exact_mod_cast hle

/-- Positive-index subadditivity of `t ↦ (D.blockIndexCodingCost t : ℝ)`. -/
theorem blockIndexCodingCost_posSubadditive [Finite V] (D : Digraph V) :
    Subadditive.PosSubadditive (fun t ↦ (D.blockIndexCodingCost t : ℝ)) :=
  Subadditive.posSubadditive D.blockIndexCodingCost_subadditive

/-- Every `k`-clique cover of `D.toSimpleGraphStrict` bounds `β₁(D) ≤ k`. -/
theorem blockIndexCodingCost_one_le_of_isCliqueCoverable_toSimpleGraphStrict [Finite V]
    {D : Digraph V} {k : ℕ} (h : PaperLib.SimpleGraph.IsCliqueCoverable D.toSimpleGraphStrict k) :
    D.blockIndexCodingCost 1 ≤ k := by
  obtain ⟨enc, -, henc, hlen⟩ :=
    isCliqueCoverable_toSimpleGraphStrict_exists_cliqueCoverIndexCode h
  rw [blockIndexCodingCost_def]
  exact Nat.sInf_le ⟨Bool, inferInstance, by simp, Fin k → Bool, inferInstance,
    ⟨fun _ ↦ false⟩, (fun x ↦ enc x), henc, hlen.le⟩

/-- **Acyclic induced subdigraph lower bound** (arbitrary alphabet `|α| = 2^t`): if `S : Finset V`
induces an acyclic subdigraph of `D`, then any valid index encoding over `α` uses at least
`t * S.card` bits. -/
theorem mul_card_le_bitLength_of_isAcyclic {D : Digraph V} {S : Finset V}
    (hS : (D.induce (S : Set V)).IsAcyclic) {t : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = 2 ^ t) {enc : (V → α) → β} (henc : D.IsIndexEncoding enc) :
    t * S.card ≤ InformationTheory.bitLength β := by
  classical
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  let a₀ : α := Classical.arbitrary α
  let ext : (S → α) → (V → α) := fun u v ↦ if hv : v ∈ S then u ⟨v, hv⟩ else a₀
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_equiv_fin.mp hS
  have hinj : Injective (fun u : S → α ↦ enc (ext u)) := by
    intro u₁ u₂ henc_eq
    have hrev : ∀ r : ℕ, ∀ x : S, Fintype.card S - r ≤ (σ x).val → u₁ x = u₂ x := by
      intro r
      induction r with
      | zero =>
        intro x hx
        exact absurd hx (not_le_of_gt (σ x).isLt)
      | succ r ih =>
        intro x hx
        have hside : ∀ j ∈ D.sideInfo x.val, ext u₁ j = ext u₂ j := by
          intro j hj
          by_cases hjS : j ∈ S
          · have hadj : (D.induce (S : Set V)).Adj x ⟨j, hjS⟩ := induce_adj.mpr hj.1
            have hlt : (σ x).val < (σ ⟨j, hjS⟩).val := hσ hadj
            have hrec := ih ⟨j, hjS⟩ (by omega)
            dsimp only [ext]
            rw [dite_eq_left hjS, dite_eq_left hjS]
            exact hrec
          · dsimp only [ext]
            rw [dite_eq_right hjS, dite_eq_right hjS]
        have hx_eq := henc.eq_of_eq_sideInfo henc_eq hside
        dsimp only [ext] at hx_eq
        rwa [dite_eq_left x.property, dite_eq_left x.property] at hx_eq
    ext x
    exact hrev (Fintype.card S) x (by omega)
  have hbit : InformationTheory.bitLength (S → α) ≤ InformationTheory.bitLength β :=
    InformationTheory.bitLength_le_of_injective hinj
  have hS_bit : InformationTheory.bitLength (S → α) = t * S.card := by
    rw [InformationTheory.bitLength_def, Fintype.card_fun, hcard, Fintype.card_coe,
      ← pow_mul]
    exact Nat.clog_pow 2 (t * S.card) one_lt_two
  exact hS_bit ▸ hbit

/-- **Acyclic induced subdigraph lower bound on `β_t(D)`**: if `S : Finset V` induces an acyclic
subdigraph of `D`, then `t * S.card ≤ D.blockIndexCodingCost t`. -/
theorem t_mul_card_le_blockIndexCodingCost_of_isAcyclic [Finite V] {D : Digraph V} {S : Finset V}
    (hS : (D.induce (S : Set V)).IsAcyclic) (t : ℕ) :
    t * S.card ≤ D.blockIndexCodingCost t := by
  rw [blockIndexCodingCost_def]
  refine le_csInf ?_ ?_
  · obtain ⟨enc, henc⟩ := exists_fin_bool_encoding_trivial D t
    exact ⟨t * Nat.card V, Fin t → Bool, inferInstance, by simp,
      Fin (t * Nat.card V) → Bool, inferInstance, ⟨fun _ ↦ false⟩, enc, henc,
      (InformationTheory.bitLength_fin_fun_bool _).le⟩
  · rintro k ⟨α, _, hcard, β, _, _, enc, henc, hlen⟩
    exact (mul_card_le_bitLength_of_isAcyclic hS hcard henc).trans hlen

/-- Loopless truncation preserves `blockIndexCodingCost`. -/
@[simp] theorem blockIndexCodingCost_loopless (D : Digraph V) (t : ℕ) :
    D.loopless.blockIndexCodingCost t = D.blockIndexCodingCost t := by
  simp only [blockIndexCodingCost_eq_sInf_fin_bool, isIndexEncoding_loopless_iff]

/-- Adding side-information arcs cannot increase `blockIndexCodingCost`. -/
theorem blockIndexCodingCost_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (t : ℕ) :
    D₂.blockIndexCodingCost t ≤ D₁.blockIndexCodingCost t := by
  rw [blockIndexCodingCost_le_iff]
  obtain ⟨enc, henc⟩ := D₁.exists_isIndexEncoding_blockIndexCodingCost t
  exact ⟨enc, henc.mono h⟩

private lemma blockIndexCodingCost_le_of_iso {A B : Type*} [Finite A] [Finite B]
    {DA : Digraph A} {DB : Digraph B} (ψ : DA.Iso DB) (t : ℕ) :
    DA.blockIndexCodingCost t ≤ DB.blockIndexCodingCost t := by
  rw [blockIndexCodingCost_le_iff]
  obtain ⟨enc, henc⟩ := DB.exists_isIndexEncoding_blockIndexCodingCost t
  exact ⟨fun x ↦ enc (x ∘ ψ.symm), (Iso.isIndexEncoding_comp_iff (ψ.symm : DB.Iso DA)).mpr henc⟩

/-- Digraph isomorphisms preserve `blockIndexCodingCost`. -/
theorem Iso.blockIndexCodingCost_eq {W : Type*} [Finite V] [Finite W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) (t : ℕ) :
    D.blockIndexCodingCost t = E.blockIndexCodingCost t :=
  le_antisymm (blockIndexCodingCost_le_of_iso φ t) (blockIndexCodingCost_le_of_iso φ.symm t)

/-- The asymptotic **index coding rate** `β(D) = lim_{t → ∞} β_t(D) / t`, constructed via
`PositiveFekete` from the positive-index subadditivity of `blockIndexCodingCost`. -/
noncomputable def indexCodingRate [Finite V] (D : Digraph V) : ℝ :=
  (Subadditive.subadditive_posZeroExtend_iff.mpr D.blockIndexCodingCost_posSubadditive).lim

/-- Definitional unfolding of `Digraph.indexCodingRate`. -/
lemma indexCodingRate_def [Finite V] (D : Digraph V) :
    D.indexCodingRate =
      (Subadditive.subadditive_posZeroExtend_iff.mpr D.blockIndexCodingCost_posSubadditive).lim :=
  rfl

private lemma bddBelow_posZeroExtend_cost (D : Digraph V) :
    BddBelow (Set.range fun t : ℕ ↦
      Subadditive.posZeroExtend (fun k : ℕ ↦ (D.blockIndexCodingCost k : ℝ)) t / (t : ℝ)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rw [Subadditive.posZeroExtend_of_pos _ ht]
    positivity

/-- Convergence `β_t(D) / t → β(D)` as `t → ∞`. -/
theorem tendsto_blockIndexCodingCost_div_indexCodingRate [Finite V] (D : Digraph V) :
    Tendsto (fun t : ℕ ↦ (D.blockIndexCodingCost t : ℝ) / (t : ℝ)) atTop (𝓝 D.indexCodingRate) := by
  have ha₀ := Subadditive.subadditive_posZeroExtend_iff.mpr D.blockIndexCodingCost_posSubadditive
  exact (ha₀.tendsto_lim (bddBelow_posZeroExtend_cost D)).congr'
    (Subadditive.posZeroExtend_div_eventuallyEq (fun k : ℕ ↦ (D.blockIndexCodingCost k : ℝ)))

/-- For every `t ≥ 1`, `β(D) ≤ β_t(D) / t`. -/
theorem indexCodingRate_le_blockIndexCodingCost_div [Finite V] (D : Digraph V) {t : ℕ}
    (ht : 1 ≤ t) :
    D.indexCodingRate ≤ (D.blockIndexCodingCost t : ℝ) / (t : ℝ) := by
  have ha₀ := Subadditive.subadditive_posZeroExtend_iff.mpr D.blockIndexCodingCost_posSubadditive
  simpa only [indexCodingRate_def, Subadditive.posZeroExtend_of_pos _ ht] using
    ha₀.lim_le_div (bddBelow_posZeroExtend_cost D) (Nat.pos_iff_ne_zero.mp ht)

/-- Scalar upper bound `β(D) ≤ β₁(D)`. -/
theorem indexCodingRate_le_blockIndexCodingCost_one [Finite V] (D : Digraph V) :
    D.indexCodingRate ≤ (D.blockIndexCodingCost 1 : ℝ) := by
  simpa using D.indexCodingRate_le_blockIndexCodingCost_div le_rfl

/-- Nonnegativity of the index coding rate: `0 ≤ β(D)`. -/
theorem indexCodingRate_nonneg [Finite V] (D : Digraph V) : 0 ≤ D.indexCodingRate := by
  refine ge_of_tendsto D.tendsto_blockIndexCodingCost_div_indexCodingRate ?_
  filter_upwards with t
  positivity

/-- Trivial upper bound `β(D) ≤ |V|`. -/
theorem indexCodingRate_le_card [Finite V] (D : Digraph V) :
    D.indexCodingRate ≤ (Nat.card V : ℝ) := by
  have hbdd : ∀ t : ℕ, 1 ≤ t → 0 ≤ (D.blockIndexCodingCost t : ℝ) ∧
      (D.blockIndexCodingCost t : ℝ) ≤ (Nat.card V : ℝ) * (t : ℝ) := by
    intro t _
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hmul : (D.blockIndexCodingCost t : ℝ) ≤ (t * Nat.card V : ℕ) :=
      Nat.cast_le.mpr (D.blockIndexCodingCost_le_mul t)
    simpa [Nat.cast_mul, mul_comm] using hmul
  obtain ⟨L, hL_mem, hL_tend⟩ :=
    Subadditive.tendsto_div_of_pos D.blockIndexCodingCost_posSubadditive hbdd
  rw [tendsto_nhds_unique D.tendsto_blockIndexCodingCost_div_indexCodingRate hL_tend]
  exact hL_mem.2

/-- Clique-cover upper bound on the index coding rate: `θ(D.toSimpleGraphStrict) ≤ k → β(D) ≤ k`.
-/
theorem indexCodingRate_le_of_isCliqueCoverable_toSimpleGraphStrict [Finite V]
    {D : Digraph V} {k : ℕ} (h : PaperLib.SimpleGraph.IsCliqueCoverable D.toSimpleGraphStrict k) :
    D.indexCodingRate ≤ (k : ℝ) :=
  D.indexCodingRate_le_blockIndexCodingCost_one.trans
    (Nat.cast_le.mpr (blockIndexCodingCost_one_le_of_isCliqueCoverable_toSimpleGraphStrict h))

/-- Clique-cover number upper bound `β(D) ≤ CC(D)` for every finite digraph `D`. -/
theorem indexCodingRate_le_cliqueCoverNumber [Finite V] (D : Digraph V) :
    D.indexCodingRate ≤ (D.cliqueCoverNumber.toNat : ℝ) :=
  indexCodingRate_le_of_isCliqueCoverable_toSimpleGraphStrict
    ((isCliqueCoverable_iff_toSimpleGraphStrict D _).mp
      D.isCliqueCoverable_toNat_cliqueCoverNumber)

/-- **MAIS lower bound**: any acyclic induced subdigraph `D.induce S` forces `S.card ≤ β(D)`. -/
theorem card_le_indexCodingRate_of_isAcyclic [Finite V] {D : Digraph V} {S : Finset V}
    (hS : (D.induce (S : Set V)).IsAcyclic) : (S.card : ℝ) ≤ D.indexCodingRate := by
  refine ge_of_tendsto D.tendsto_blockIndexCodingCost_div_indexCodingRate ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [le_div_iff₀ ht_pos]
  have hnat := t_mul_card_le_blockIndexCodingCost_of_isAcyclic hS t
  exact_mod_cast (mul_comm S.card t).trans_le hnat

/-- **MAIS lower bound**: `MAIS(D) ≤ β(D)` for every finite digraph `D`. -/
theorem mais_le_indexCodingRate [Finite V] (D : Digraph V) :
    (D.mais : ℝ) ≤ D.indexCodingRate := by
  obtain ⟨S, hSac, hScard⟩ := D.exists_finset_isAcyclic_induce_card_eq_mais
  have hle := card_le_indexCodingRate_of_isAcyclic hSac
  rwa [hScard] at hle

/-- Every acyclic digraph on a finite vertex type has index coding rate equal to `|V|`. -/
theorem indexCodingRate_eq_card_of_isAcyclic [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    D.indexCodingRate = (Nat.card V : ℝ) := by
  have := Fintype.ofFinite V
  refine le_antisymm D.indexCodingRate_le_card ?_
  have hac : (D.induce ((Finset.univ : Finset V) : Set V)).IsAcyclic := hD.induce _
  have hle := card_le_indexCodingRate_of_isAcyclic hac
  simpa [Nat.card_eq_fintype_card] using hle

/-- Loopless truncation preserves `indexCodingRate`. -/
@[simp] theorem indexCodingRate_loopless [Finite V] (D : Digraph V) :
    D.loopless.indexCodingRate = D.indexCodingRate := by
  refine tendsto_nhds_unique D.loopless.tendsto_blockIndexCodingCost_div_indexCodingRate ?_
  simpa [blockIndexCodingCost_loopless] using D.tendsto_blockIndexCodingCost_div_indexCodingRate

/-- Adding side-information arcs cannot increase `indexCodingRate`. -/
theorem indexCodingRate_anti [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₂.indexCodingRate ≤ D₁.indexCodingRate := by
  refine le_of_tendsto_of_tendsto D₂.tendsto_blockIndexCodingCost_div_indexCodingRate
    D₁.tendsto_blockIndexCodingCost_div_indexCodingRate ?_
  filter_upwards [eventually_ge_atTop 1] with t _
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (blockIndexCodingCost_anti h t))
    (Nat.cast_nonneg _)

/-- Digraph isomorphisms preserve `indexCodingRate`. -/
theorem Iso.indexCodingRate_eq {W : Type*} [Finite V] [Finite W] {D : Digraph V}
    {E : Digraph W} (φ : D.Iso E) : D.indexCodingRate = E.indexCodingRate := by
  refine tendsto_nhds_unique D.tendsto_blockIndexCodingCost_div_indexCodingRate ?_
  have ht := E.tendsto_blockIndexCodingCost_div_indexCodingRate
  simpa [φ.blockIndexCodingCost_eq] using ht

end CostAndRate
end Digraph

/-! ### 5. Undirected graph wrappers and witnesses -/

namespace SimpleGraph

variable {V W : Type*}

/-- The finite-block index coding cost `β_t(G) := β_t(G.toDigraph)` of an undirected graph `G`. -/
noncomputable def blockIndexCodingCost (G : SimpleGraph V) (t : ℕ) : ℕ :=
  G.toDigraph.blockIndexCodingCost t

/-- Definitional unfolding of `SimpleGraph.blockIndexCodingCost`. -/
lemma blockIndexCodingCost_def (G : SimpleGraph V) (t : ℕ) :
    G.blockIndexCodingCost t = G.toDigraph.blockIndexCodingCost t := rfl

/-- The asymptotic index coding rate `β(G) := β(G.toDigraph)` of an undirected graph `G`. -/
noncomputable def indexCodingRate [Finite V] (G : SimpleGraph V) : ℝ :=
  G.toDigraph.indexCodingRate

/-- Definitional unfolding of `SimpleGraph.indexCodingRate`. -/
lemma indexCodingRate_def [Finite V] (G : SimpleGraph V) :
    G.indexCodingRate = G.toDigraph.indexCodingRate := rfl

/-- Independence number lower bound `α(G) ≤ β(G)` for every finite simple graph `G`. -/
theorem indepNum_le_indexCodingRate [Finite V] (G : SimpleGraph V) :
    (G.indepNum : ℝ) ≤ G.indexCodingRate := by
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  have hac : (G.toDigraph.induce (S : Set V)).IsAcyclic := by
    have hbot : G.toDigraph.induce (S : Set V) = ⊥ := by
      ext u v
      simp only [Digraph.induce_adj, toDigraph_adj, Digraph.bot_adj, iff_false]
      rcases eq_or_ne u v with rfl | hne
      · exact G.loopless.irrefl u.val
      · exact hS.isIndepSet u.property v.property (Subtype.coe_ne_coe.mpr hne)
    rw [hbot]
    exact Digraph.isAcyclic_bot
  have hle := Digraph.card_le_indexCodingRate_of_isAcyclic hac
  rwa [hS.card_eq] at hle

/-- Clique-coverability upper bound `β(G) ≤ k` for
`PaperLib.SimpleGraph.IsCliqueCoverable G k`. -/
theorem IsCliqueCoverable.indexCodingRate_le [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : PaperLib.SimpleGraph.IsCliqueCoverable G k) : G.indexCodingRate ≤ (k : ℝ) := by
  rw [indexCodingRate_def]
  exact Digraph.indexCodingRate_le_of_isCliqueCoverable_toSimpleGraphStrict
    (by simpa [toSimpleGraphStrict_toDigraph] using h)

/-- Clique-cover number upper bound `β(G) ≤ θ(G)` for every finite simple graph `G`. -/
theorem indexCodingRate_le_cliqueCoverNumber [Finite V] (G : SimpleGraph V) :
    G.indexCodingRate ≤ ((PaperLib.SimpleGraph.cliqueCoverNumber G).toNat : ℝ) :=
  IsCliqueCoverable.indexCodingRate_le
    (PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber G)

/-- Any `k`-clique-coverable simple graph yields a clique-cover index code for `G.toDigraph` of
bit length `k`. -/
theorem IsCliqueCoverable.exists_cliqueCoverIndexCode [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : PaperLib.SimpleGraph.IsCliqueCoverable G k) :
    ∃ enc : (V → Bool) → (Fin k → Bool),
      G.toDigraph.IsCliqueCoverIndexCode enc ∧ G.toDigraph.IsIndexEncoding enc ∧
      InformationTheory.bitLength (Fin k → Bool) = k :=
  Digraph.isCliqueCoverable_toSimpleGraphStrict_exists_cliqueCoverIndexCode
    (by simpa [toSimpleGraphStrict_toDigraph] using h)

/-- Any list `C` of cliques covering `V` explicitly yields a clique-cover index code for
`G.toDigraph` of bit length `C.length`. -/
theorem exists_cliqueCoverIndexCode_of_list {G : SimpleGraph V} (C : List (Finset V))
    (hcl : ∀ S ∈ C, G.IsClique (S : Set V)) (hcov : ∀ v : V, ∃ S ∈ C, v ∈ S) :
    let enc := Digraph.cliqueCoverEncoder (fun i : Fin C.length ↦ C[i])
    G.toDigraph.IsCliqueCoverIndexCode enc ∧ G.toDigraph.IsIndexEncoding enc ∧
    InformationTheory.bitLength (Fin C.length → Bool) = C.length :=
  Digraph.exists_cliqueCoverIndexCode_of_list C
    (fun S hS ↦ by simpa [toSimpleGraphStrict_toDigraph] using hcl S hS) hcov

/-- Graph isomorphisms preserve `blockIndexCodingCost`. -/
theorem Iso.blockIndexCodingCost_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (t : ℕ) :
    G.blockIndexCodingCost t = H.blockIndexCodingCost t := by
  let φ : G.toDigraph.Iso H.toDigraph :=
    { toEquiv := e.toEquiv
      map_rel_iff' := e.map_rel_iff' }
  exact φ.blockIndexCodingCost_eq t

/-- Graph isomorphisms preserve `indexCodingRate`. -/
theorem Iso.indexCodingRate_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.indexCodingRate = H.indexCodingRate := by
  let φ : G.toDigraph.Iso H.toDigraph :=
    { toEquiv := e.toEquiv
      map_rel_iff' := e.map_rel_iff' }
  exact φ.indexCodingRate_eq

end SimpleGraph

section Witnesses

/-- Non-vacuity witness: the complete graph `K₂` on `Fin 2` has index coding rate `1`. -/
theorem SimpleGraph.indexCodingRate_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).indexCodingRate = 1 := by
  have hup : (⊤ : SimpleGraph (Fin 2)).indexCodingRate ≤ 1 := by
    have hcov :=
      PaperLib.SimpleGraph.isCliqueCoverable_toNat_cliqueCoverNumber (⊤ : SimpleGraph (Fin 2))
    rw [PaperLib.SimpleGraph.cliqueCoverNumber_top_fin_two] at hcov
    simpa using SimpleGraph.IsCliqueCoverable.indexCodingRate_le hcov
  have hlo : (1 : ℝ) ≤ (⊤ : SimpleGraph (Fin 2)).indexCodingRate := by
    have hind : 1 ≤ (⊤ : SimpleGraph (Fin 2)).indepNum := by
      have hset : (⊤ : SimpleGraph (Fin 2)).IsIndepSet ({(0 : Fin 2)} : Finset (Fin 2)) := by
        simp [SimpleGraph.IsIndepSet]
      simpa using hset.card_le_indepNum
    exact (by exact_mod_cast hind : (1 : ℝ) ≤ _).trans
      (⊤ : SimpleGraph (Fin 2)).indepNum_le_indexCodingRate
  exact le_antisymm hup hlo

/-- Boundary witness: the empty digraph on `Fin 2` has index coding rate `2`. -/
theorem Digraph.indexCodingRate_bot_fin_two :
    (⊥ : Digraph (Fin 2)).indexCodingRate = 2 := by
  simpa using Digraph.indexCodingRate_eq_card_of_isAcyclic (Digraph.isAcyclic_bot (V := Fin 2))

/-- Self-loop guard witness: `(⊤ : Digraph Unit)` has a self-loop at `()`, yet
`sideInfo () = ∅` and `indexCodingRate = 1`. -/
theorem Digraph.sideInfo_top_unit_and_indexCodingRate :
    (⊤ : Digraph Unit).sideInfo () = ∅ ∧ (⊤ : Digraph Unit).indexCodingRate = 1 := by
  refine ⟨?_, ?_⟩
  · ext u
    have hu : u = () := Subsingleton.elim u ()
    subst hu
    simp
  · have hloop : (⊤ : Digraph Unit).loopless = ⊥ := by
      ext u v
      simp [Subsingleton.elim u v]
    rw [← Digraph.indexCodingRate_loopless, hloop,
      Digraph.indexCodingRate_eq_card_of_isAcyclic Digraph.isAcyclic_bot]
    simp

end Witnesses
