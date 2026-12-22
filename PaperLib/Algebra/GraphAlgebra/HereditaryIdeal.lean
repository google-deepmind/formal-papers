module

public import PaperLib.Algebra.GraphAlgebra.GraphMonoid
public import PaperLib.Algebra.GraphAlgebra.LeavittPathAlgebra

import Mathlib.RingTheory.TwoSidedIdeal.BigOperators

/-!
# Hereditary Saturated Ideals, Quotient Leavitt Path Algebras, and Ideal Order-Embeddings

This module develops complement induced subquivers, vertex traces of two-sided ideals,
idempotent-generated two-sided ideals, the canonical quotient Leavitt path algebra isomorphism for
hereditary saturated subsets of row-finite quivers, and the resulting lattice order-embeddings from
hereditary saturated vertex sets and graph-monoid / talented-monoid order-ideals into the two-sided
ideal lattice of `Quiver.LeavittPathAlgebra k V`:

1. **Complement induced subquivers (`Quiver.ComplSubquiver`)**: the full induced subquiver on
   `{u : V // u ∉ H}`, its inclusion `Prefunctor` `ComplSubquiver.incl`, the outgoing-star
   embedding `ComplSubquiver.starEmbedding`, finiteness transfer `IsRowFinite.complSubquiver`, and
   preservation of regular vertices and sinks when `H` is saturated
   (`isRegularVertex_complSubquiver_iff`, `isSink_complSubquiver_iff`).
2. **Vertex traces and idempotent-generated ideals (`namespace Quiver.LeavittPathAlgebra`)**:
   `vertexTrace`, `hereditaryIdeal`, unconditional hereditary and saturated closure of vertex
   traces (`isHereditarySet_vertexTrace`, `isSaturatedSet_vertexTrace`,
   `isHereditarySaturated_vertexTrace`, `vertexTraceHS`) with no finiteness assumption on arrow
   sets, and the Galois connection `gc_hereditaryIdeal_vertexTraceHS`
   (`hereditaryIdeal_vertexTrace_le`).
3. **Quotient Leavitt path algebra isomorphism and lattice order-embeddings**:
   `hereditaryQuotientMk`, `quotientHereditaryAlgEquiv` identifying the quotient
   `LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal` with
   `LeavittPathAlgebra k (ComplSubquiver H)` for row-finite `V` and hereditary saturated `H`,
   exact vertex-trace recovery `vertexTrace_hereditaryIdeal` over nontrivial `k`,
   `gciHereditaryIdealVertexTraceHS`, `hereditaryIdealOrderEmbedding`,
   `graphMonoidOrderIdealOrderEmbedding`, and `zInvariantOrderIdealOrderEmbedding`.
4. **Nontrivial positive and negative sharpness witnesses**:
   proper nontrivial hereditary ideal `{false}` on `DisjointTwoLoopsQuiver` over `ℤ`, and failure of
   `vertexTrace_hereditaryIdeal` for the hereditary but non-saturated singleton `{OrientedA2.v₁}` on
   `OrientedA2` (`hereditaryIdeal ℤ {OrientedA2.v₁} = ⊤`).

## Main declarations

* `Quiver.ComplSubquiver`, `Quiver.ComplSubquiver.incl`, `Quiver.ComplSubquiver.starEmbedding`,
  `Quiver.IsRowFinite.complSubquiver`, `Quiver.isRegularVertex_complSubquiver_iff`,
  `Quiver.isSink_complSubquiver_iff`.
* `Quiver.LeavittPathAlgebra.vertexTrace`, `Quiver.LeavittPathAlgebra.vertexTraceHS`,
  `Quiver.LeavittPathAlgebra.hereditaryIdeal`, `Quiver.LeavittPathAlgebra.hereditaryQuotientMk`,
  `Quiver.LeavittPathAlgebra.isHereditarySet_vertexTrace`,
  `Quiver.LeavittPathAlgebra.isSaturatedSet_vertexTrace`,
  `Quiver.LeavittPathAlgebra.isHereditarySaturated_vertexTrace`,
  `Quiver.LeavittPathAlgebra.hereditaryIdeal_vertexTrace_le`,
  `Quiver.LeavittPathAlgebra.gc_hereditaryIdeal_vertexTraceHS`.
* `Quiver.LeavittPathAlgebra.quotientHereditaryAlgEquiv`,
  `Quiver.LeavittPathAlgebra.quotientHereditaryHSAlgEquiv`,
  `Quiver.LeavittPathAlgebra.vertexTrace_hereditaryIdeal`,
  `Quiver.LeavittPathAlgebra.vertexTraceHS_hereditaryIdeal`,
  `Quiver.LeavittPathAlgebra.gciHereditaryIdealVertexTraceHS`,
  `Quiver.LeavittPathAlgebra.hereditaryIdealOrderEmbedding`,
  `Quiver.LeavittPathAlgebra.graphMonoidOrderIdealOrderEmbedding`,
  `Quiver.LeavittPathAlgebra.zInvariantOrderIdealOrderEmbedding`.
* `Quiver.LeavittPathAlgebra.bot_lt_hereditaryIdeal_disjointTwoLoops_and_lt_top`,
  `Quiver.LeavittPathAlgebra.hereditaryIdeal_orientedA2_singleton_v₁`,
  `Quiver.LeavittPathAlgebra.vertexTrace_hereditaryIdeal_orientedA2_singleton_v₁`.

## References

* Roman Gorazd, *Cocompact unfolding trees*, arXiv:2507.07503 (2025) (source licensed under CC
  BY 4.0).
-/

public section

universe u v w

namespace Quiver

/-! ### 1. Complement induced subquivers and regularity preservation -/

section ComplSubquiverCarrier

variable {V : Type u}

/-- The **complement subquiver carrier** `V \ H` of a vertex subset `H : Set V`, defined as the
subtype `{u : V // u ∉ H}`. -/
abbrev ComplSubquiver (H : Set V) : Type u := {u : V // u ∉ H}

/-- Definitional unfolding of `ComplSubquiver`. -/
lemma complSubquiver_def (H : Set V) : ComplSubquiver H = {u : V // u ∉ H} := rfl

end ComplSubquiverCarrier

section ComplSubquiverQuiver

variable {V : Type u} [Quiver.{v} V]

namespace ComplSubquiver

/-- Full induced quiver structure on `ComplSubquiver H`, with `(u ⟶ v) := (u.1 ⟶ v.1)`. -/
@[reducible] instance instQuiver (H : Set V) : Quiver.{v} (ComplSubquiver H) where
  Hom u v := u.val ⟶ v.val

/-- View an ambient arrow `e : u ⟶ v` with `hu : u ∉ H` and `hv : v ∉ H` as an arrow in
`ComplSubquiver H`. -/
@[expose] def ofHom {H : Set V} {u v : V} (hu : u ∉ H) (hv : v ∉ H) (e : u ⟶ v) :
    (⟨u, hu⟩ : ComplSubquiver H) ⟶ (⟨v, hv⟩ : ComplSubquiver H) := e

/-- Definitional unfolding of `ComplSubquiver.ofHom`. -/
lemma ofHom_def {H : Set V} {u v : V} (hu : u ∉ H) (hv : v ∉ H) (e : u ⟶ v) :
    (ofHom hu hv e : u ⟶ v) = e := rfl

/-- Canonical inclusion `Prefunctor` from `ComplSubquiver H` into the ambient quiver `V`. -/
@[expose] def incl (H : Set V) : ComplSubquiver H ⥤q V where
  obj u := u.val
  map e := e

/-- Definitional unfolding of `ComplSubquiver.incl`. -/
lemma incl_def (H : Set V) : incl H = ⟨Subtype.val, fun e ↦ e⟩ := rfl

/-- `ComplSubquiver.incl` maps `u` to its underlying vertex `u.1`. -/
@[simp, grind =] theorem incl_obj (H : Set V) (u : ComplSubquiver H) : (incl H).obj u = u.val := rfl

/-- `ComplSubquiver.incl` acts definitionally as the identity on arrows. -/
@[simp, grind =] theorem incl_map (H : Set V) {u v : ComplSubquiver H} (e : u ⟶ v) :
    (incl H).map e = e := rfl

/-- `ComplSubquiver.incl` sends `ofHom hu hv e` back to `e`. -/
@[grind =] theorem incl_map_ofHom {H : Set V} {u v : V} (hu : u ∉ H) (hv : v ∉ H)
    (e : u ⟶ v) : (incl H).map (ofHom hu hv e) = e := rfl

/-- Canonical embedding of the outgoing star of `u : ComplSubquiver H` into the ambient outgoing
star `Star u.1`. -/
@[expose] def starEmbedding {H : Set V} (u : ComplSubquiver H) :
    Star u ↪ Star u.val where
  toFun x := ⟨x.1.val, x.2⟩
  inj' := by
    rintro ⟨⟨x₁, _⟩, e₁⟩ ⟨⟨x₂, _⟩, e₂⟩ h
    obtain ⟨rfl, he⟩ := Sigma.mk.inj h
    obtain rfl := eq_of_heq he
    rfl

/-- Definitional unfolding of `ComplSubquiver.starEmbedding`. -/
lemma starEmbedding_def {H : Set V} (u : ComplSubquiver H) (x : Star u) :
    starEmbedding u x = ⟨x.1.val, x.2⟩ := rfl

/-- Target vertex of `starEmbedding u x` is the underlying ambient vertex `x.1.1`. -/
@[simp, grind =] theorem starEmbedding_apply_fst {H : Set V} (u : ComplSubquiver H) (x : Star u) :
    (starEmbedding u x).1 = x.1.val := rfl

/-- Arrow component of `starEmbedding u x` agrees definitionally with `x.2`. -/
@[simp, grind =] theorem starEmbedding_apply_snd {H : Set V} (u : ComplSubquiver H) (x : Star u) :
    (starEmbedding u x).2 = x.2 := rfl

/-- Outgoing stars in `ComplSubquiver H` inherit finiteness from the ambient quiver `V`. -/
theorem finite_star {H : Set V} (u : ComplSubquiver H) [Finite (Star u.val)] :
    Finite (Star u) :=
  Finite.of_injective (starEmbedding u) (starEmbedding u).injective

end ComplSubquiver

/-- Every complement subquiver `ComplSubquiver H` of a row-finite quiver `V` is row-finite. -/
theorem IsRowFinite.complSubquiver (hrow : IsRowFinite V) (H : Set V) :
    IsRowFinite (ComplSubquiver H) := fun u ↦
  have _ : Finite (Star u.val) := hrow u.val
  ComplSubquiver.finite_star u

/-- If `V` is row-finite and `H` is saturated, a vertex `u : ComplSubquiver H` is regular in
`ComplSubquiver H` if and only if `u.1` is regular in `V`. -/
theorem isRegularVertex_complSubquiver_iff (hrow : IsRowFinite V) {H : Set V}
    (hH : IsSaturatedSet H) (u : ComplSubquiver H) :
    IsRegularVertex u ↔ IsRegularVertex u.val := by
  have _ : Finite (Star u.val) := hrow u.val
  have _ : Finite (Star u) := (hrow.complSubquiver H) u
  rw [isRegularVertex_iff_nonempty_star, isRegularVertex_iff_nonempty_star]
  refine ⟨fun ⟨⟨x⟩, _⟩ ↦ ⟨⟨ComplSubquiver.starEmbedding u x⟩, hrow u.val⟩,
    fun ⟨⟨s₀⟩, _⟩ ↦ ⟨?_, (hrow.complSubquiver H) u⟩⟩
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have hall : ∀ s : Star u.val, s.1 ∈ H := fun s ↦ by
    by_contra hs
    exact isEmptyElim (⟨⟨s.1, hs⟩, s.2⟩ : Star u)
  exact u.property (hH ⟨⟨s₀⟩, hrow u.val⟩ hall)

/-- If `V` is row-finite and `H` is saturated, a vertex `u : ComplSubquiver H` is a sink in
`ComplSubquiver H` if and only if `u.1` is a sink in `V`. -/
theorem isSink_complSubquiver_iff (hrow : IsRowFinite V) {H : Set V}
    (hH : IsSaturatedSet H) (u : ComplSubquiver H) :
    TauCeti.Quiver.IsSink u ↔ TauCeti.Quiver.IsSink u.val := by
  have _ : Finite (Star u.val) := hrow u.val
  have _ : Finite (Star u) := (hrow.complSubquiver H) u
  rw [← not_iff_not, ← isRegularVertex_iff_not_isSink, ← isRegularVertex_iff_not_isSink]
  exact isRegularVertex_complSubquiver_iff hrow hH u

/-- Bundled specialization of `isRegularVertex_complSubquiver_iff` to `HereditarySaturatedSet V`. -/
theorem HereditarySaturatedSet.isRegularVertex_complSubquiver_iff (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (u : ComplSubquiver (H : Set V)) :
    IsRegularVertex u ↔ IsRegularVertex u.val :=
  Quiver.isRegularVertex_complSubquiver_iff hrow H.isSaturatedSet u

/-- Bundled specialization of `isSink_complSubquiver_iff` to `HereditarySaturatedSet V`. -/
theorem HereditarySaturatedSet.isSink_complSubquiver_iff (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) (u : ComplSubquiver (H : Set V)) :
    TauCeti.Quiver.IsSink u ↔ TauCeti.Quiver.IsSink u.val :=
  Quiver.isSink_complSubquiver_iff hrow H.isSaturatedSet u

end ComplSubquiverQuiver

namespace LeavittPathAlgebra

/-! ### 2. Vertex traces, idempotent-generated ideals, and unconditional closure -/

section VertexTraceAndHereditaryIdeal

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]

/-- The **vertex trace** `V(J) = {u : V | vertex k u ∈ J}` of a two-sided ideal `J` of
`LeavittPathAlgebra k V`. -/
@[expose] def vertexTrace (J : TwoSidedIdeal (LeavittPathAlgebra k V)) : Set V :=
  {u : V | vertex k u ∈ J}

/-- Definitional unfolding of `vertexTrace`. -/
lemma vertexTrace_def (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    vertexTrace k J = {u : V | vertex k u ∈ J} := rfl

/-- Membership characterization for `vertexTrace`. -/
@[simp, grind =] theorem mem_vertexTrace_iff {J : TwoSidedIdeal (LeavittPathAlgebra k V)} {u : V} :
    u ∈ vertexTrace k J ↔ vertex k u ∈ J := Iff.rfl

/-- Bridge identifying `vertexTrace` on `Ideal.toTwoSided I` for a two-sided `Ideal` `I`. -/
@[simp, grind =] theorem vertexTrace_toTwoSided (I : Ideal (LeavittPathAlgebra k V))
    [I.IsTwoSided] : vertexTrace k I.toTwoSided = {u : V | vertex k u ∈ I} := by ext u; simp

/-- `vertexTrace k` is monotone with respect to inclusion of two-sided ideals. -/
theorem vertexTrace_mono {J₁ J₂ : TwoSidedIdeal (LeavittPathAlgebra k V)} (h : J₁ ≤ J₂) :
    vertexTrace k J₁ ⊆ vertexTrace k J₂ :=
  fun _ hu ↦ h hu

/-- Over a nontrivial commutative ring `k`, the vertex trace of the zero ideal is empty. -/
@[simp, grind =] theorem vertexTrace_bot [Nontrivial k] :
    vertexTrace k (⊥ : TwoSidedIdeal (LeavittPathAlgebra k V)) = ∅ := by
  ext u
  simp only [mem_vertexTrace_iff, TwoSidedIdeal.mem_bot, Set.mem_empty_iff_false, iff_false]
  exact vertex_ne_zero k u

/-- The vertex trace of the unit ideal `⊤` is the whole vertex set `Set.univ`. -/
@[simp, grind =] theorem vertexTrace_top :
    vertexTrace k (⊤ : TwoSidedIdeal (LeavittPathAlgebra k V)) = Set.univ := by ext u; simp

/-- `vertexTrace` preserves binary meets of two-sided ideals. -/
@[simp, grind =] theorem vertexTrace_inf (J₁ J₂ : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    vertexTrace k (J₁ ⊓ J₂) = vertexTrace k J₁ ∩ vertexTrace k J₂ := rfl

/-- `vertexTrace` preserves arbitrary infima of two-sided ideals. -/
@[grind =] theorem vertexTrace_sInf (S : Set (TwoSidedIdeal (LeavittPathAlgebra k V))) :
    vertexTrace k (sInf S) = ⋂ J ∈ S, vertexTrace k J := by ext u; simp [TwoSidedIdeal.mem_sInf]

/-- For every two-sided ideal `J` of `LeavittPathAlgebra k V` (with no finiteness assumption on
arrow sets), `vertexTrace k J` is hereditary. -/
theorem isHereditarySet_vertexTrace (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    IsHereditarySet (vertexTrace k J) := by
  rintro u v hu ⟨e⟩
  rw [mem_vertexTrace_iff] at hu ⊢
  have hmul : vertex k v = arrow k e * (vertex k u * ghostArrow k e) := by
    rw [vertex_mul_ghostArrow, arrow_mul_ghostArrow_self]
  rw [hmul]
  exact J.mul_mem_left _ _ (J.mul_mem_right _ _ hu)

/-- For every two-sided ideal `J` of `LeavittPathAlgebra k V` (with no finiteness assumption on
arrow sets), `vertexTrace k J` is saturated. -/
theorem isSaturatedSet_vertexTrace (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    IsSaturatedSet (vertexTrace k J) := by
  intro u hu hs
  have _ : Finite (Star u) := hu.2
  let _ := Fintype.ofFinite (Star u)
  rw [mem_vertexTrace_iff, vertex_eq_sum_star k hu]
  refine J.finsetSum_mem Finset.univ _ fun x _ ↦ ?_
  have hx : vertex k x.1 ∈ J := hs x
  have hterm :
      ghostArrow k x.2 * arrow k x.2 = (ghostArrow k x.2 * vertex k x.1) * arrow k x.2 := by
    rw [ghostArrow_mul_vertex]
  rw [hterm]
  exact J.mul_mem_right _ _ (J.mul_mem_left _ _ hx)

/-- **Unconditional vertex-trace closure**: for every two-sided ideal `J` of
`LeavittPathAlgebra k V` (with no finiteness assumption on arrow sets), `vertexTrace k J` is both
hereditary and saturated. -/
theorem isHereditarySaturated_vertexTrace (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    IsHereditarySaturated (vertexTrace k J) :=
  ⟨isHereditarySet_vertexTrace k J, isSaturatedSet_vertexTrace k J⟩

/-- Bundled vertex trace `J ↦ V(J)` valued in `HereditarySaturatedSet V`. -/
@[expose] def vertexTraceHS (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    HereditarySaturatedSet V :=
  HereditarySaturatedSet.ofSet (vertexTrace k J) (isHereditarySaturated_vertexTrace k J)

/-- Definitional unfolding of `vertexTraceHS`. -/
lemma vertexTraceHS_def (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    vertexTraceHS k J =
      HereditarySaturatedSet.ofSet (vertexTrace k J) (isHereditarySaturated_vertexTrace k J) := rfl

/-- Underlying vertex subset of `vertexTraceHS k J`. -/
@[simp, norm_cast] theorem coe_vertexTraceHS (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    (vertexTraceHS k J : Set V) = vertexTrace k J := rfl

/-- Membership characterization for `vertexTraceHS`. -/
@[simp, grind =] theorem mem_vertexTraceHS_iff {J : TwoSidedIdeal (LeavittPathAlgebra k V)}
    {u : V} : u ∈ vertexTraceHS k J ↔ vertex k u ∈ J := Iff.rfl

/-- `vertexTraceHS k` is monotone. -/
theorem vertexTraceHS_mono :
    Monotone
      (vertexTraceHS k : TwoSidedIdeal (LeavittPathAlgebra k V) → HereditarySaturatedSet V) :=
  fun _ _ h ↦ vertexTrace_mono k h

/-- Over a nontrivial commutative ring `k`, `vertexTraceHS` sends `⊥` to `⊥`. -/
@[simp, grind =] theorem vertexTraceHS_bot [Nontrivial k] :
    vertexTraceHS k (⊥ : TwoSidedIdeal (LeavittPathAlgebra k V)) = ⊥ :=
  HereditarySaturatedSet.ext fun u ↦ by
    simp only [mem_vertexTraceHS_iff, TwoSidedIdeal.mem_bot, HereditarySaturatedSet.notMem_bot,
      iff_false]
    exact vertex_ne_zero k u

/-- `vertexTraceHS` sends the unit ideal `⊤` to `⊤`. -/
@[simp, grind =] theorem vertexTraceHS_top :
    vertexTraceHS k (⊤ : TwoSidedIdeal (LeavittPathAlgebra k V)) = ⊤ :=
  HereditarySaturatedSet.ext fun _ ↦ by simp

/-- The **idempotent-generated two-sided ideal** `I(H)` of `LeavittPathAlgebra k V` generated by
`{vertex k u | u ∈ H}` for a vertex subset `H : Set V`. -/
noncomputable def hereditaryIdeal (H : Set V) : TwoSidedIdeal (LeavittPathAlgebra k V) :=
  TwoSidedIdeal.span (vertex k '' H)

/-- Definitional unfolding of `hereditaryIdeal`. -/
lemma hereditaryIdeal_def (H : Set V) :
    hereditaryIdeal k H = TwoSidedIdeal.span (vertex k '' H) := by rfl

/-- Every vertex `u ∈ H` has `vertex k u ∈ hereditaryIdeal k H`. -/
theorem vertex_mem_hereditaryIdeal {H : Set V} {u : V} (hu : u ∈ H) :
    vertex k u ∈ hereditaryIdeal k H :=
  TwoSidedIdeal.subset_span ⟨u, hu, rfl⟩

/-- `hereditaryIdeal k H ≤ J` if and only if `H ⊆ vertexTrace k J`. -/
@[simp, grind =] theorem hereditaryIdeal_le_iff {H : Set V}
    {J : TwoSidedIdeal (LeavittPathAlgebra k V)} :
    hereditaryIdeal k H ≤ J ↔ H ⊆ vertexTrace k J := by
  rw [hereditaryIdeal_def, TwoSidedIdeal.span_le, Set.image_subset_iff]
  rfl

/-- `hereditaryIdeal k` is monotone with respect to subset inclusion. -/
theorem hereditaryIdeal_mono {H₁ H₂ : Set V} (h : H₁ ⊆ H₂) :
    hereditaryIdeal k H₁ ≤ hereditaryIdeal k H₂ :=
  TwoSidedIdeal.span_mono (Set.image_mono h)

/-- The empty vertex set generates the zero ideal `⊥`. -/
@[simp, grind =] theorem hereditaryIdeal_empty :
    hereditaryIdeal k (∅ : Set V) = ⊥ := by
  rw [eq_bot_iff, hereditaryIdeal_le_iff]
  exact Set.empty_subset _

/-- The full vertex set `Set.univ` generates the unit ideal `⊤`. -/
@[simp, grind =] theorem hereditaryIdeal_univ :
    hereditaryIdeal k (Set.univ : Set V) = ⊤ := by
  let _ := Fintype.ofFinite V
  rw [eq_top_iff]
  have h1 : (1 : LeavittPathAlgebra k V) ∈ hereditaryIdeal k (Set.univ : Set V) := by
    rw [← (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one]
    exact (hereditaryIdeal k Set.univ).finsetSum_mem Finset.univ _ fun u _ ↦
      vertex_mem_hereditaryIdeal k (Set.mem_univ u)
  intro x _
  simpa only [mul_one] using (hereditaryIdeal k Set.univ).mul_mem_left x 1 h1

/-- Unit inclusion `H ⊆ V(I(H))` for any subset `H : Set V`. -/
theorem subset_vertexTrace_hereditaryIdeal (H : Set V) :
    H ⊆ vertexTrace k (hereditaryIdeal k H) :=
  (hereditaryIdeal_le_iff k).mp le_rfl

/-- Counit containment `I(V(J)) ≤ J` for every two-sided ideal `J` of `LeavittPathAlgebra k V`. -/
theorem hereditaryIdeal_vertexTrace_le (J : TwoSidedIdeal (LeavittPathAlgebra k V)) :
    hereditaryIdeal k (vertexTrace k J) ≤ J :=
  (hereditaryIdeal_le_iff k).mpr Set.Subset.rfl

/-- Unconditional Galois connection between `H ↦ hereditaryIdeal k (H : Set V)` on
`HereditarySaturatedSet V` and `vertexTraceHS k` on `TwoSidedIdeal (LeavittPathAlgebra k V)`. -/
theorem gc_hereditaryIdeal_vertexTraceHS :
    GaloisConnection
      (fun H : HereditarySaturatedSet V ↦ hereditaryIdeal k (H : Set V))
      (vertexTraceHS k : TwoSidedIdeal (LeavittPathAlgebra k V) → HereditarySaturatedSet V) :=
  fun H J ↦ hereditaryIdeal_le_iff k (H := (H : Set V)) (J := J)

/-- Any outgoing arrow from `u ∈ H` belongs to `hereditaryIdeal k H`. -/
theorem arrow_mem_hereditaryIdeal_of_source_mem {H : Set V} {u v : V} (hu : u ∈ H) (e : u ⟶ v) :
    arrow k e ∈ hereditaryIdeal k H := by
  rw [← arrow_mul_vertex k e]
  exact (hereditaryIdeal k H).mul_mem_left _ _ (vertex_mem_hereditaryIdeal k hu)

/-- Any incoming arrow into `v ∈ H` belongs to `hereditaryIdeal k H`. -/
theorem arrow_mem_hereditaryIdeal_of_target_mem {H : Set V} {u v : V} (hv : v ∈ H) (e : u ⟶ v) :
    arrow k e ∈ hereditaryIdeal k H := by
  rw [← vertex_mul_arrow k e]
  exact (hereditaryIdeal k H).mul_mem_right _ _ (vertex_mem_hereditaryIdeal k hv)

/-- Any ghost arrow from `u ∈ H` belongs to `hereditaryIdeal k H`. -/
theorem ghostArrow_mem_hereditaryIdeal_of_source_mem {H : Set V} {u v : V} (hu : u ∈ H)
    (e : u ⟶ v) : ghostArrow k e ∈ hereditaryIdeal k H := by
  rw [← vertex_mul_ghostArrow k e]
  exact (hereditaryIdeal k H).mul_mem_right _ _ (vertex_mem_hereditaryIdeal k hu)

/-- Any ghost arrow with target `v ∈ H` belongs to `hereditaryIdeal k H`. -/
theorem ghostArrow_mem_hereditaryIdeal_of_target_mem {H : Set V} {u v : V} (hv : v ∈ H)
    (e : u ⟶ v) : ghostArrow k e ∈ hereditaryIdeal k H := by
  rw [← ghostArrow_mul_vertex k e]
  exact (hereditaryIdeal k H).mul_mem_left _ _ (vertex_mem_hereditaryIdeal k hv)

end VertexTraceAndHereditaryIdeal
/-! ### 3. Quotient Leavitt path algebra isomorphism and lattice order-embeddings -/
section QuotientIsoAndOrderEmbeddings

variable (k : Type w) [CommRing k] {V : Type u} [Quiver.{v} V] [Finite V]

/-- Canonical quotient `k`-algebra projection
`LeavittPathAlgebra k V →ₐ[k] (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal)`. -/
noncomputable def hereditaryQuotientMk (H : Set V) :
    LeavittPathAlgebra k V →ₐ[k] (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal) :=
  Ideal.Quotient.mkₐ k (hereditaryIdeal k H).asIdeal

/-- Definitional unfolding of `hereditaryQuotientMk`. -/
lemma hereditaryQuotientMk_def (H : Set V) :
    hereditaryQuotientMk k H = Ideal.Quotient.mkₐ k (hereditaryIdeal k H).asIdeal := by rfl

/-- Evaluation of `hereditaryQuotientMk` as `Ideal.Quotient.mk`. -/
theorem hereditaryQuotientMk_apply (H : Set V) (x : LeavittPathAlgebra k V) :
    hereditaryQuotientMk k H x = Ideal.Quotient.mk (hereditaryIdeal k H).asIdeal x :=
  congrFun (Ideal.Quotient.mkₐ_eq_mk k (hereditaryIdeal k H).asIdeal) x

/-- The quotient projection `hereditaryQuotientMk k H` is surjective. -/
theorem hereditaryQuotientMk_surjective (H : Set V) :
    Function.Surjective (hereditaryQuotientMk k H) := Ideal.Quotient.mk_surjective

/-- An element of `LeavittPathAlgebra k V` vanishes under `hereditaryQuotientMk k H` if and only
if it belongs to `hereditaryIdeal k H`. -/
@[grind =] theorem hereditaryQuotientMk_eq_zero_iff {H : Set V}
    {x : LeavittPathAlgebra k V} :
    hereditaryQuotientMk k H x = 0 ↔ x ∈ hereditaryIdeal k H := by
  rw [hereditaryQuotientMk_apply, Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]

private noncomputable def toComplVertex (H : Set V) (u : V) :
    LeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if hu : u ∉ H then vertex k (⟨u, hu⟩ : ComplSubquiver H) else 0

private lemma toComplVertex_of_notMem {H : Set V} {u : V} (hu : u ∉ H) :
    toComplVertex k H u = vertex k (⟨u, hu⟩ : ComplSubquiver H) := by
  classical exact dite_eq_left hu

private lemma toComplVertex_of_mem {H : Set V} {u : V} (hu : u ∈ H) :
    toComplVertex k H u = 0 := by classical exact dite_eq_right (not_not.mpr hu)

private noncomputable def toComplArrow (H : Set V) ⦃u v : V⦄ (e : u ⟶ v) :
    LeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if h : u ∉ H ∧ v ∉ H then arrow k (ComplSubquiver.ofHom h.1 h.2 e) else 0

private lemma toComplArrow_of_notMem {H : Set V} {u v : V} (hu : u ∉ H) (hv : v ∉ H)
    (e : u ⟶ v) : toComplArrow k H e = arrow k (ComplSubquiver.ofHom hu hv e) := by
  classical exact dite_eq_left (⟨hu, hv⟩ : u ∉ H ∧ v ∉ H)

private lemma toComplArrow_of_not_and {H : Set V} {u v : V} (h : ¬ (u ∉ H ∧ v ∉ H))
    (e : u ⟶ v) : toComplArrow k H e = 0 := by classical exact dite_eq_right h

private noncomputable def toComplGhostArrow (H : Set V) ⦃u v : V⦄ (e : u ⟶ v) :
    LeavittPathAlgebra k (ComplSubquiver H) :=
  by classical exact if h : u ∉ H ∧ v ∉ H then ghostArrow k (ComplSubquiver.ofHom h.1 h.2 e) else 0

private lemma toComplGhostArrow_of_notMem {H : Set V} {u v : V} (hu : u ∉ H) (hv : v ∉ H)
    (e : u ⟶ v) : toComplGhostArrow k H e = ghostArrow k (ComplSubquiver.ofHom hu hv e) := by
  classical exact dite_eq_left (⟨hu, hv⟩ : u ∉ H ∧ v ∉ H)

private lemma toComplGhostArrow_of_not_and {H : Set V} {u v : V} (h : ¬ (u ∉ H ∧ v ∉ H))
    (e : u ⟶ v) : toComplGhostArrow k H e = 0 := by classical exact dite_eq_right h

private theorem isUnitalCuntzKriegerFamily_toCompl (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    IsUnitalCuntzKriegerFamily (toComplVertex k H) (toComplArrow k H) (toComplGhostArrow k H) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (ComplSubquiver H)
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ ?_, fun {u v} hne ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hstar ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
  · by_cases hu : u ∉ H
    · rw [toComplVertex_of_notMem k hu, vertex_mul_self]
    · push Not at hu; rw [toComplVertex_of_mem k hu, zero_mul]
  · by_cases hu : u ∉ H
    · by_cases hv : v ∉ H
      · rw [toComplVertex_of_notMem k hu, toComplVertex_of_notMem k hv]
        exact vertex_mul_of_ne k fun heq ↦ hne (congrArg Subtype.val heq)
      · push Not at hv; rw [toComplVertex_of_mem k hv, mul_zero]
    · push Not at hu; rw [toComplVertex_of_mem k hu, zero_mul]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · rw [toComplVertex_of_notMem k huv.2, toComplArrow_of_notMem k huv.1 huv.2, vertex_mul_arrow]
    · rw [toComplArrow_of_not_and k huv, mul_zero]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · rw [toComplVertex_of_notMem k huv.1, toComplArrow_of_notMem k huv.1 huv.2, arrow_mul_vertex]
    · rw [toComplArrow_of_not_and k huv, zero_mul]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · rw [toComplVertex_of_notMem k huv.1, toComplGhostArrow_of_notMem k huv.1 huv.2,
        vertex_mul_ghostArrow]
    · rw [toComplGhostArrow_of_not_and k huv, mul_zero]
  · by_cases huv : u ∉ H ∧ v ∉ H
    · rw [toComplVertex_of_notMem k huv.2, toComplGhostArrow_of_notMem k huv.1 huv.2,
        ghostArrow_mul_vertex]
    · rw [toComplGhostArrow_of_not_and k huv, zero_mul]
  · by_cases hv : v ∉ H
    · have hu : u ∉ H := fun huH ↦ hv (hH.1.mem_of_hom huH e)
      rw [toComplArrow_of_notMem k hu hv, toComplGhostArrow_of_notMem k hu hv,
        toComplVertex_of_notMem k hv, arrow_mul_ghostArrow_self]
    · have hnot : ¬ (u ∉ H ∧ v ∉ H) := fun hc ↦ hv hc.2
      push Not at hv
      rw [toComplArrow_of_not_and k hnot, toComplVertex_of_mem k hv, zero_mul]
  · by_cases h₁ : u ∉ H ∧ v₁ ∉ H
    · by_cases h₂ : u ∉ H ∧ v₂ ∉ H
      · rw [toComplArrow_of_notMem k h₁.1 h₁.2, toComplGhostArrow_of_notMem k h₂.1 h₂.2]
        refine arrow_mul_ghostArrow_of_star_ne k _ _ fun heq ↦ hstar ?_
        obtain ⟨hsub, he⟩ := Sigma.mk.inj heq
        have hv : v₁ = v₂ := congrArg Subtype.val hsub
        subst hv
        cases eq_of_heq he
        rfl
      · rw [toComplGhostArrow_of_not_and k h₂, mul_zero]
    · rw [toComplArrow_of_not_and k h₁, zero_mul]
  · have _ : Finite (Star u) := hrow u
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype]
    by_cases huH : u ∉ H
    · let u' : ComplSubquiver H := ⟨u, huH⟩
      have hu'_reg : IsRegularVertex u' :=
        (isRegularVertex_complSubquiver_iff hrow hH.2 u').mpr hu
      have _ : Finite (Star u') := (hrow.complSubquiver H) u'
      let _ := Fintype.ofFinite (Star u')
      rw [toComplVertex_of_notMem k huH, vertex_eq_sum_star k hu'_reg]
      let emb := ComplSubquiver.starEmbedding u'
      have hsum_emb :
          (∑ y : Star u', ghostArrow k y.2 * arrow k y.2) =
            ∑ y : Star u', toComplGhostArrow k H (emb y).2 * toComplArrow k H (emb y).2 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rcases y with ⟨⟨v, hv⟩, e⟩
        change ghostArrow k (ComplSubquiver.ofHom huH hv e) *
            arrow k (ComplSubquiver.ofHom huH hv e) =
          toComplGhostArrow k H e * toComplArrow k H e
        rw [toComplGhostArrow_of_notMem k huH hv, toComplArrow_of_notMem k huH hv]
      rw [hsum_emb]
      exact Fintype.sum_of_injective emb emb.injective
        (fun y ↦ toComplGhostArrow k H (emb y).2 * toComplArrow k H (emb y).2)
        (fun x ↦ toComplGhostArrow k H x.2 * toComplArrow k H x.2)
        (fun x hx ↦ by
          rcases x with ⟨v, e⟩
          have hvH : v ∈ H := by
            by_contra hvNot
            exact hx ⟨⟨⟨v, hvNot⟩, e⟩, rfl⟩
          rw [toComplGhostArrow_of_not_and k (fun hc ↦ hc.2 hvH), zero_mul])
        (fun _ ↦ rfl)
    · push Not at huH
      rw [toComplVertex_of_mem k huH]
      symm
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [toComplGhostArrow_of_not_and k (fun hc ↦ hc.1 huH), zero_mul]
  · have hcomp := (isUnitalCuntzKriegerFamily_universal k (ComplSubquiver H)).sum_vertex_eq_one
    rw [← hcomp]
    symm
    exact Fintype.sum_of_injective (Subtype.val : ComplSubquiver H → V) Subtype.val_injective
      (fun y : ComplSubquiver H ↦ vertex k y) (toComplVertex k H)
      (fun u hu ↦ by
        have huH : u ∈ H := by
          by_contra huNot
          exact hu ⟨⟨u, huNot⟩, rfl⟩
        rw [toComplVertex_of_mem k huH])
      (fun y ↦ by rcases y with ⟨u, hu⟩; exact (toComplVertex_of_notMem k hu).symm)

private noncomputable def toComplAlgHom (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    LeavittPathAlgebra k V →ₐ[k] LeavittPathAlgebra k (ComplSubquiver H) :=
  liftAlgHom k (toComplVertex k H) (toComplArrow k H) (toComplGhostArrow k H)
    (isUnitalCuntzKriegerFamily_toCompl k hrow hH)

private theorem hereditaryIdeal_le_ker_toComplAlgHom (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    hereditaryIdeal k H ≤ TwoSidedIdeal.ker (toComplAlgHom k hrow hH) := by
  rw [hereditaryIdeal_le_iff]
  intro u hu
  rw [mem_vertexTrace_iff, TwoSidedIdeal.mem_ker, toComplAlgHom, liftAlgHom_vertex,
    toComplVertex_of_mem k hu]

private theorem toComplAlgHom_vanishes (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    ∀ a ∈ (hereditaryIdeal k H).asIdeal, toComplAlgHom k hrow hH a = 0 :=
  fun _ ha ↦ (TwoSidedIdeal.mem_ker (toComplAlgHom k hrow hH)).mp
    (hereditaryIdeal_le_ker_toComplAlgHom k hrow hH (TwoSidedIdeal.mem_asIdeal.mp ha))

private noncomputable def toComplQuotAlgHom (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal) →ₐ[k]
      LeavittPathAlgebra k (ComplSubquiver H) :=
  Ideal.Quotient.liftₐ (hereditaryIdeal k H).asIdeal (toComplAlgHom k hrow hH)
    (toComplAlgHom_vanishes k hrow hH)

private lemma toComplQuotAlgHom_mk (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) (x : LeavittPathAlgebra k V) :
    toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H x) = toComplAlgHom k hrow hH x :=
  DFunLike.congr_fun
    (Ideal.Quotient.liftₐ_comp (hereditaryIdeal k H).asIdeal (toComplAlgHom k hrow hH)
      (toComplAlgHom_vanishes k hrow hH)) x

private noncomputable def quotVertex (H : Set V) (u : ComplSubquiver H) :
    LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal :=
  hereditaryQuotientMk k H (vertex k ((ComplSubquiver.incl H).obj u))

private noncomputable def quotArrow (H : Set V) ⦃u v : ComplSubquiver H⦄ (e : u ⟶ v) :
    LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal :=
  hereditaryQuotientMk k H (arrow k ((ComplSubquiver.incl H).map e))

private noncomputable def quotGhostArrow (H : Set V) ⦃u v : ComplSubquiver H⦄ (e : u ⟶ v) :
    LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal :=
  hereditaryQuotientMk k H (ghostArrow k ((ComplSubquiver.incl H).map e))

private theorem isUnitalCuntzKriegerFamily_quotient (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    IsUnitalCuntzKriegerFamily (quotVertex k H) (quotArrow k H) (quotGhostArrow k H) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (ComplSubquiver H)
  let q := hereditaryQuotientMk k H
  rw [isUnitalCuntzKriegerFamily_iff_sum]
  refine ⟨⟨fun u ↦ ?_, fun {u v} hne ↦ ?_, fun {u v} e ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun {u v} e ↦ ?_, fun {u v₁ v₂} e f hstar ↦ ?_, fun u hu ↦ ?_⟩, ?_⟩
  · rw [quotVertex, ← map_mul, vertex_mul_self]
  · rw [quotVertex, quotVertex, ComplSubquiver.incl_obj, ComplSubquiver.incl_obj, ← map_mul,
      vertex_mul_of_ne k (Subtype.val_injective.ne hne), map_zero]
  · rw [quotVertex, quotArrow, ← map_mul, vertex_mul_arrow]
  · rw [quotVertex, quotArrow, ← map_mul, arrow_mul_vertex]
  · rw [quotVertex, quotGhostArrow, ← map_mul, vertex_mul_ghostArrow]
  · rw [quotVertex, quotGhostArrow, ← map_mul, ghostArrow_mul_vertex]
  · rw [quotVertex, quotArrow, quotGhostArrow, ← map_mul, arrow_mul_ghostArrow_self]
  · rw [quotArrow, quotGhostArrow, ← map_mul]
    have hzero : arrow k ((ComplSubquiver.incl H).map e) *
        ghostArrow k ((ComplSubquiver.incl H).map f) = 0 := by
      refine arrow_mul_ghostArrow_of_star_ne k _ _ fun heq ↦ hstar ?_
      obtain ⟨hsub, he⟩ := Sigma.mk.inj heq
      cases Subtype.ext hsub
      cases eq_of_heq he
      rfl
    rw [hzero, map_zero]
  · have hu_reg : IsRegularVertex u.val := (isRegularVertex_complSubquiver_iff hrow hH.2 u).mp hu
    have _ : Finite (Star u.val) := hrow u.val
    have _ : Finite (Star u) := (hrow.complSubquiver H) u
    let _ := Fintype.ofFinite (Star u.val)
    let _ := Fintype.ofFinite (Star u)
    rw [finsum_eq_sum_of_fintype, quotVertex, ComplSubquiver.incl_obj, vertex_eq_sum_star k hu_reg,
      map_sum]
    let emb := ComplSubquiver.starEmbedding u
    symm
    exact Fintype.sum_of_injective emb emb.injective
      (fun y : Star u ↦ quotGhostArrow k H y.2 * quotArrow k H y.2)
      (fun x : Star u.val ↦ q (ghostArrow k x.2 * arrow k x.2))
      (fun x hx ↦ by
        rcases x with ⟨w, f⟩
        have hwH : w ∈ H := by
          by_contra hwNot
          exact hx ⟨⟨⟨w, hwNot⟩, f⟩, rfl⟩
        have hmem : ghostArrow k f * arrow k f ∈ hereditaryIdeal k H := by
          rw [← ghostArrow_mul_vertex k f]
          exact (hereditaryIdeal k H).mul_mem_right _ _
            ((hereditaryIdeal k H).mul_mem_left _ _ (vertex_mem_hereditaryIdeal k hwH))
        exact (hereditaryQuotientMk_eq_zero_iff k).mpr hmem)
      (fun y ↦ (map_mul q _ _).symm)
  · have h1 := (isUnitalCuntzKriegerFamily_universal k V).sum_vertex_eq_one
    have hq1 : ∑ x : V, q (vertex k x) = 1 := by
      rw [← map_sum, h1, map_one]
    rw [← hq1]
    exact Fintype.sum_of_injective (Subtype.val : ComplSubquiver H → V) Subtype.val_injective
      (quotVertex k H) (fun x : V ↦ q (vertex k x))
      (fun x hx ↦ by
        have hxH : x ∈ H := by
          by_contra hxNot
          exact hx ⟨⟨x, hxNot⟩, rfl⟩
        exact (hereditaryQuotientMk_eq_zero_iff k).mpr (vertex_mem_hereditaryIdeal k hxH))
      (fun _ ↦ rfl)

private noncomputable def fromComplAlgHom (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    LeavittPathAlgebra k (ComplSubquiver H) →ₐ[k]
      (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal) :=
  liftAlgHom k (quotVertex k H) (quotArrow k H) (quotGhostArrow k H)
    (isUnitalCuntzKriegerFamily_quotient k hrow hH)

/-- **Quotient Leavitt path algebra isomorphism**: for a row-finite quiver `V` with finite vertex
type and a hereditary saturated subset `H : Set V`, the quotient
`LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal` is canonically `k`-algebra isomorphic to
`LeavittPathAlgebra k (ComplSubquiver H)`. -/
noncomputable def quotientHereditaryAlgEquiv (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k H).asIdeal) ≃ₐ[k]
      LeavittPathAlgebra k (ComplSubquiver H) :=
  AlgEquiv.ofAlgHom (toComplQuotAlgHom k hrow hH) (fromComplAlgHom k hrow hH)
    (algHom_ext
      (fun u ↦ by
        rcases u with ⟨u, hu⟩
        change toComplQuotAlgHom k hrow hH
            (fromComplAlgHom k hrow hH (vertex k (⟨u, hu⟩ : ComplSubquiver H))) =
          vertex k (⟨u, hu⟩ : ComplSubquiver H)
        rw [fromComplAlgHom, liftAlgHom_vertex, quotVertex, ComplSubquiver.incl_obj,
          toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_vertex, toComplVertex_of_notMem k hu])
      (fun {u v} e ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        let e₀ : u ⟶ v := e
        change toComplQuotAlgHom k hrow hH
            (fromComplAlgHom k hrow hH (arrow k (ComplSubquiver.ofHom hu hv e₀))) =
          arrow k (ComplSubquiver.ofHom hu hv e₀)
        rw [fromComplAlgHom, liftAlgHom_arrow, quotArrow, toComplQuotAlgHom_mk, toComplAlgHom,
          liftAlgHom_arrow]
        exact toComplArrow_of_notMem k hu hv e₀)
      (fun {u v} e ↦ by
        rcases u with ⟨u, hu⟩; rcases v with ⟨v, hv⟩
        let e₀ : u ⟶ v := e
        change toComplQuotAlgHom k hrow hH
            (fromComplAlgHom k hrow hH (ghostArrow k (ComplSubquiver.ofHom hu hv e₀))) =
          ghostArrow k (ComplSubquiver.ofHom hu hv e₀)
        rw [fromComplAlgHom, liftAlgHom_ghostArrow, quotGhostArrow, toComplQuotAlgHom_mk,
          toComplAlgHom, liftAlgHom_ghostArrow]
        exact toComplGhostArrow_of_notMem k hu hv e₀))
    (by
      have hcomp :
          ((fromComplAlgHom k hrow hH).comp (toComplQuotAlgHom k hrow hH)).comp
            (hereditaryQuotientMk k H) = hereditaryQuotientMk k H := by
        apply algHom_ext
        · intro u
          change fromComplAlgHom k hrow hH
              (toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (vertex k u))) =
            hereditaryQuotientMk k H (vertex k u)
          rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_vertex]
          by_cases hu : u ∉ H
          · rw [toComplVertex_of_notMem k hu, fromComplAlgHom, liftAlgHom_vertex]; rfl
          · push Not at hu
            rw [toComplVertex_of_mem k hu, map_zero]
            exact ((hereditaryQuotientMk_eq_zero_iff k).mpr (vertex_mem_hereditaryIdeal k hu)).symm
        · intro u v e
          change fromComplAlgHom k hrow hH
              (toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (arrow k e))) =
            hereditaryQuotientMk k H (arrow k e)
          rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_arrow]
          by_cases huv : u ∉ H ∧ v ∉ H
          · rw [toComplArrow_of_notMem k huv.1 huv.2, fromComplAlgHom, liftAlgHom_arrow]; rfl
          · rw [toComplArrow_of_not_and k huv, map_zero]
            symm
            rw [hereditaryQuotientMk_eq_zero_iff]
            by_cases hu : u ∈ H
            · exact arrow_mem_hereditaryIdeal_of_source_mem k hu e
            · have hv : v ∈ H := by
                by_contra hvNot
                exact huv ⟨hu, hvNot⟩
              exact arrow_mem_hereditaryIdeal_of_target_mem k hv e
        · intro u v e
          change fromComplAlgHom k hrow hH
              (toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (ghostArrow k e))) =
            hereditaryQuotientMk k H (ghostArrow k e)
          rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_ghostArrow]
          by_cases huv : u ∉ H ∧ v ∉ H
          · rw [toComplGhostArrow_of_notMem k huv.1 huv.2, fromComplAlgHom, liftAlgHom_ghostArrow]
            rfl
          · rw [toComplGhostArrow_of_not_and k huv, map_zero]
            symm
            rw [hereditaryQuotientMk_eq_zero_iff]
            by_cases hu : u ∈ H
            · exact ghostArrow_mem_hereditaryIdeal_of_source_mem k hu e
            · have hv : v ∈ H := by
                by_contra hvNot
                exact huv ⟨hu, hvNot⟩
              exact ghostArrow_mem_hereditaryIdeal_of_target_mem k hv e
      refine AlgHom.ext fun z ↦ ?_
      obtain ⟨x, rfl⟩ := hereditaryQuotientMk_surjective k H z
      exact DFunLike.congr_fun hcomp x)

/-- Image under `quotientHereditaryAlgEquiv` of a vertex idempotent `u ∉ H`. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_vertex_of_notMem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u : V} (hu : u ∉ H) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (vertex k u)) =
      vertex k (⟨u, hu⟩ : ComplSubquiver H) := by
  change toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (vertex k u)) = _
  rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_vertex, toComplVertex_of_notMem k hu]

/-- Image under `quotientHereditaryAlgEquiv` of a vertex idempotent `u ∈ H` is zero. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_vertex_of_mem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u : V} (hu : u ∈ H) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (vertex k u)) = 0 := by
  change toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (vertex k u)) = 0
  rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_vertex, toComplVertex_of_mem k hu]

/-- Image under `quotientHereditaryAlgEquiv` of a real arrow with both endpoints outside `H`. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_arrow_of_notMem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hu : u ∉ H) (hv : v ∉ H)
    (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (arrow k e)) =
      arrow k (ComplSubquiver.ofHom hu hv e) := by
  change toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (arrow k e)) = _
  rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_arrow, toComplArrow_of_notMem k hu hv]

/-- Image under `quotientHereditaryAlgEquiv` of a real arrow with source in `H` is zero. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_arrow_of_source_mem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hu : u ∈ H) (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (arrow k e)) = 0 := by
  rw [(hereditaryQuotientMk_eq_zero_iff k).mpr (arrow_mem_hereditaryIdeal_of_source_mem k hu e),
    map_zero]

/-- Image under `quotientHereditaryAlgEquiv` of a real arrow with target in `H` is zero. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_arrow_of_target_mem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hv : v ∈ H) (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (arrow k e)) = 0 := by
  rw [(hereditaryQuotientMk_eq_zero_iff k).mpr (arrow_mem_hereditaryIdeal_of_target_mem k hv e),
    map_zero]

/-- Image under `quotientHereditaryAlgEquiv` of a ghost arrow with both endpoints outside `H`. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_ghostArrow_of_notMem (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hu : u ∉ H) (hv : v ∉ H)
    (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (ghostArrow k e)) =
      ghostArrow k (ComplSubquiver.ofHom hu hv e) := by
  change toComplQuotAlgHom k hrow hH (hereditaryQuotientMk k H (ghostArrow k e)) = _
  rw [toComplQuotAlgHom_mk, toComplAlgHom, liftAlgHom_ghostArrow,
    toComplGhostArrow_of_notMem k hu hv]

/-- Image under `quotientHereditaryAlgEquiv` of a ghost arrow with source in `H` is zero. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_ghostArrow_of_source_mem
    (hrow : IsRowFinite V) {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hu : u ∈ H)
    (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (ghostArrow k e)) = 0 := by
  rw [(hereditaryQuotientMk_eq_zero_iff k).mpr
    (ghostArrow_mem_hereditaryIdeal_of_source_mem k hu e), map_zero]

/-- Image under `quotientHereditaryAlgEquiv` of a ghost arrow with target in `H` is zero. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_mk_ghostArrow_of_target_mem
    (hrow : IsRowFinite V) {H : Set V} (hH : IsHereditarySaturated H) {u v : V} (hv : v ∈ H)
    (e : u ⟶ v) :
    quotientHereditaryAlgEquiv k hrow hH (hereditaryQuotientMk k H (ghostArrow k e)) = 0 := by
  rw [(hereditaryQuotientMk_eq_zero_iff k).mpr
    (ghostArrow_mem_hereditaryIdeal_of_target_mem k hv e), map_zero]

/-- Inverse `quotientHereditaryAlgEquiv.symm` sends a complement vertex idempotent to its quotient
class. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_symm_vertex (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) (u : ComplSubquiver H) :
    (quotientHereditaryAlgEquiv k hrow hH).symm (vertex k u) =
      hereditaryQuotientMk k H (vertex k u.val) := by
  change fromComplAlgHom k hrow hH (vertex k u) = _
  rw [fromComplAlgHom, liftAlgHom_vertex, quotVertex, ComplSubquiver.incl_obj]

/-- Inverse `quotientHereditaryAlgEquiv.symm` sends a complement real arrow to its quotient
class. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_symm_arrow (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : ComplSubquiver H} (e : u ⟶ v) :
    (quotientHereditaryAlgEquiv k hrow hH).symm (arrow k e) =
      hereditaryQuotientMk k H (arrow k ((ComplSubquiver.incl H).map e)) := by
  change fromComplAlgHom k hrow hH (arrow k e) = _
  rw [fromComplAlgHom, liftAlgHom_arrow, quotArrow]

/-- Inverse `quotientHereditaryAlgEquiv.symm` sends a complement ghost arrow to its quotient
class. -/
@[simp, grind =] theorem quotientHereditaryAlgEquiv_symm_ghostArrow (hrow : IsRowFinite V)
    {H : Set V} (hH : IsHereditarySaturated H) {u v : ComplSubquiver H} (e : u ⟶ v) :
    (quotientHereditaryAlgEquiv k hrow hH).symm (ghostArrow k e) =
      hereditaryQuotientMk k H (ghostArrow k ((ComplSubquiver.incl H).map e)) := by
  change fromComplAlgHom k hrow hH (ghostArrow k e) = _
  rw [fromComplAlgHom, liftAlgHom_ghostArrow, quotGhostArrow]

/-- Bundled specialization of `quotientHereditaryAlgEquiv` to `H : HereditarySaturatedSet V`. -/
noncomputable def quotientHereditaryHSAlgEquiv (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) :
    (LeavittPathAlgebra k V ⧸ (hereditaryIdeal k (H : Set V)).asIdeal) ≃ₐ[k]
      LeavittPathAlgebra k (ComplSubquiver (H : Set V)) :=
  quotientHereditaryAlgEquiv k hrow H.isHereditarySaturated

/-- Definitional unfolding of `quotientHereditaryHSAlgEquiv`. -/
lemma quotientHereditaryHSAlgEquiv_def (hrow : IsRowFinite V) (H : HereditarySaturatedSet V) :
    quotientHereditaryHSAlgEquiv k hrow H =
      quotientHereditaryAlgEquiv k hrow H.isHereditarySaturated := by rfl

/-- **Exact vertex-trace recovery**: for a row-finite quiver `V` over a nontrivial commutative ring
`k`, `vertexTrace k (hereditaryIdeal k H) = H` for every hereditary and saturated subset
`H : Set V`. -/
theorem vertexTrace_hereditaryIdeal [Nontrivial k] (hrow : IsRowFinite V) {H : Set V}
    (hH : IsHereditarySaturated H) :
    vertexTrace k (hereditaryIdeal k H) = H := by
  refine Set.Subset.antisymm (fun u hu ↦ ?_) (subset_vertexTrace_hereditaryIdeal k H)
  by_contra huNot
  rw [mem_vertexTrace_iff, ← hereditaryQuotientMk_eq_zero_iff] at hu
  have himg := congrArg (quotientHereditaryAlgEquiv k hrow hH) hu
  rw [map_zero, quotientHereditaryAlgEquiv_mk_vertex_of_notMem k hrow hH huNot] at himg
  exact vertex_ne_zero k (⟨u, huNot⟩ : ComplSubquiver H) himg

/-- Bundled vertex-trace retraction `vertexTraceHS k (hereditaryIdeal k H) = H` on
`HereditarySaturatedSet V`. -/
@[grind =] theorem vertexTraceHS_hereditaryIdeal [Nontrivial k] (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) :
    vertexTraceHS k (hereditaryIdeal k (H : Set V)) = H :=
  HereditarySaturatedSet.ext fun u ↦ by
    change u ∈ vertexTrace k (hereditaryIdeal k (H : Set V)) ↔ u ∈ (H : Set V)
    rw [vertexTrace_hereditaryIdeal k hrow H.isHereditarySaturated]

/-- Typeclass-powered `@[simp]` retraction `vertexTraceHS k (hereditaryIdeal k H) = H` when every
outgoing star in `V` is finite. -/
@[simp] theorem vertexTraceHS_hereditaryIdeal_of_finite_star [Nontrivial k]
    [∀ u : V, Finite (Star u)] (H : HereditarySaturatedSet V) :
    vertexTraceHS k (hereditaryIdeal k (H : Set V)) = H :=
  vertexTraceHS_hereditaryIdeal k (fun u ↦ ‹∀ x : V, Finite (Star x)› u) H

/-- **Galois coinsertion** between `H ↦ hereditaryIdeal k (H : Set V)` on
`HereditarySaturatedSet V` and `vertexTraceHS k` on `TwoSidedIdeal (LeavittPathAlgebra k V)` for a
row-finite quiver `V` over a nontrivial commutative ring `k`. -/
noncomputable def gciHereditaryIdealVertexTraceHS [Nontrivial k] (hrow : IsRowFinite V) :
    GaloisCoinsertion
      (fun H : HereditarySaturatedSet V ↦ hereditaryIdeal k (H : Set V))
      (vertexTraceHS k : TwoSidedIdeal (LeavittPathAlgebra k V) → HereditarySaturatedSet V) :=
  (gc_hereditaryIdeal_vertexTraceHS k).toGaloisCoinsertion fun H ↦
    (vertexTraceHS_hereditaryIdeal k hrow H).le

/-- **Order-embedding of hereditary saturated vertex sets** into the complete lattice of two-sided
ideals of `LeavittPathAlgebra k V`. -/
noncomputable def hereditaryIdealOrderEmbedding [Nontrivial k] (hrow : IsRowFinite V) :
    HereditarySaturatedSet V ↪o TwoSidedIdeal (LeavittPathAlgebra k V) where
  toFun H := hereditaryIdeal k (H : Set V)
  inj' := (gciHereditaryIdealVertexTraceHS k hrow).l_injective
  map_rel_iff' := (gciHereditaryIdealVertexTraceHS k hrow).l_le_l_iff

/-- Evaluation of `hereditaryIdealOrderEmbedding` on a hereditary saturated vertex set `H`. -/
@[simp, grind =] theorem hereditaryIdealOrderEmbedding_apply [Nontrivial k] (hrow : IsRowFinite V)
    (H : HereditarySaturatedSet V) :
    hereditaryIdealOrderEmbedding k hrow H = hereditaryIdeal k (H : Set V) := by rfl

/-- Applying `vertexTraceHS` after `hereditaryIdealOrderEmbedding` recovers `H`. -/
@[grind =] theorem vertexTraceHS_hereditaryIdealOrderEmbedding [Nontrivial k]
    (hrow : IsRowFinite V) (H : HereditarySaturatedSet V) :
    vertexTraceHS k (hereditaryIdealOrderEmbedding k hrow H) = H := by
  rw [hereditaryIdealOrderEmbedding_apply, vertexTraceHS_hereditaryIdeal k hrow H]

/-- **Canonical order-embedding of graph-monoid order-ideals** `OrderIdeal (GraphMonoid V)` into
the two-sided ideal lattice of `LeavittPathAlgebra k V`, obtained by composing the inverse
Ara–Moreno–Pardo isomorphism `(hereditarySaturatedOrderIsoOrderIdeal hrow).symm` with
`hereditaryIdealOrderEmbedding k hrow`. -/
noncomputable def graphMonoidOrderIdealOrderEmbedding [Nontrivial k] (hrow : IsRowFinite V) :
    AddCommMonoid.OrderIdeal (GraphMonoid V) ↪o TwoSidedIdeal (LeavittPathAlgebra k V) :=
  (hereditarySaturatedOrderIsoOrderIdeal hrow).symm.toOrderEmbedding.trans
    (hereditaryIdealOrderEmbedding k hrow)

/-- Evaluation of `graphMonoidOrderIdealOrderEmbedding` on an order-ideal `I` of
`GraphMonoid V`. -/
@[simp, grind =] theorem graphMonoidOrderIdealOrderEmbedding_apply [Nontrivial k]
    (hrow : IsRowFinite V) (I : AddCommMonoid.OrderIdeal (GraphMonoid V)) :
    graphMonoidOrderIdealOrderEmbedding k hrow I =
      hereditaryIdeal k {v : V | GraphMonoid.of v ∈ I} := by
  rw [graphMonoidOrderIdealOrderEmbedding, RelEmbedding.trans_apply,
    OrderIso.coe_toOrderEmbedding, hereditaryIdealOrderEmbedding_apply,
    coe_hereditarySaturatedOrderIsoOrderIdeal_symm_apply]

/-- Vertex trace of the image of an order-ideal `I` under `graphMonoidOrderIdealOrderEmbedding`. -/
@[grind =] theorem vertexTrace_graphMonoidOrderIdealOrderEmbedding [Nontrivial k]
    (hrow : IsRowFinite V) (I : AddCommMonoid.OrderIdeal (GraphMonoid V)) :
    vertexTrace k (graphMonoidOrderIdealOrderEmbedding k hrow I) =
      {v : V | GraphMonoid.of v ∈ I} := by
  rw [graphMonoidOrderIdealOrderEmbedding_apply]
  exact vertexTrace_hereditaryIdeal k hrow (hrow.isHereditarySaturated_trace I)

/-- **Canonical order-embedding of $\mathbb{Z}$-invariant talented-monoid order-ideals**
`TalentedMonoid.ZInvariantOrderIdeal V` into the two-sided ideal lattice of
`LeavittPathAlgebra k V`. -/
noncomputable def zInvariantOrderIdealOrderEmbedding [Nontrivial k] (hrow : IsRowFinite V) :
    TalentedMonoid.ZInvariantOrderIdeal V ↪o TwoSidedIdeal (LeavittPathAlgebra k V) :=
  (hereditarySaturatedOrderIsoZInvariantOrderIdeal hrow).symm.toOrderEmbedding.trans
    (hereditaryIdealOrderEmbedding k hrow)

/-- Evaluation of `zInvariantOrderIdealOrderEmbedding` on a `ℤ`-invariant order-ideal `J` of
`TalentedMonoid V`. -/
@[simp, grind =] theorem zInvariantOrderIdealOrderEmbedding_apply [Nontrivial k]
    (hrow : IsRowFinite V) (J : TalentedMonoid.ZInvariantOrderIdeal V) :
    zInvariantOrderIdealOrderEmbedding k hrow J =
      hereditaryIdeal k {v : V | TalentedMonoid.of v 0 ∈ J} := by
  rw [zInvariantOrderIdealOrderEmbedding, RelEmbedding.trans_apply,
    OrderIso.coe_toOrderEmbedding, hereditaryIdealOrderEmbedding_apply,
    coe_hereditarySaturatedOrderIsoZInvariantOrderIdeal_symm_apply]

/-- Vertex trace of the image of a `ℤ`-invariant order-ideal `J` under
`zInvariantOrderIdealOrderEmbedding`. -/
@[grind =] theorem vertexTrace_zInvariantOrderIdealOrderEmbedding [Nontrivial k]
    (hrow : IsRowFinite V) (J : TalentedMonoid.ZInvariantOrderIdeal V) :
    vertexTrace k (zInvariantOrderIdealOrderEmbedding k hrow J) =
      {v : V | TalentedMonoid.of v 0 ∈ J} := by
  rw [zInvariantOrderIdealOrderEmbedding_apply]
  exact vertexTrace_hereditaryIdeal k hrow (hrow.isHereditarySaturated_zInvariantTrace J)

end QuotientIsoAndOrderEmbeddings
/-! ### 4. Concrete nontrivial positive and negative sharpness witnesses -/
section SharpnessWitnesses

/-- Exact vertex-trace recovery on `DisjointTwoLoopsQuiver`: the proper nonempty hereditary
saturated singleton `{false}` has `vertexTrace ℤ (hereditaryIdeal ℤ {false}) = {false}`. -/
theorem vertexTrace_hereditaryIdeal_disjointTwoLoops_singleton_false :
    vertexTrace ℤ
      (hereditaryIdeal ℤ ({(false : DisjointTwoLoopsQuiver)} : Set DisjointTwoLoopsQuiver)) =
        {(false : DisjointTwoLoopsQuiver)} :=
  vertexTrace_hereditaryIdeal ℤ isRowFinite_disjointTwoLoopsQuiver
    isHereditarySaturated_disjointTwoLoopsQuiver_singleton_false

/-- Positive nontrivial witness on `DisjointTwoLoopsQuiver` over `ℤ`: the idempotent-generated
ideal `hereditaryIdeal ℤ {false}` is strictly between `⊥` and `⊤`. -/
theorem bot_lt_hereditaryIdeal_disjointTwoLoops_and_lt_top :
    let J := hereditaryIdeal ℤ ({(false : DisjointTwoLoopsQuiver)} : Set DisjointTwoLoopsQuiver)
    ⊥ < J ∧ J < ⊤ := by
  intro J
  let u₀ : DisjointTwoLoopsQuiver := false
  let u₁ : DisjointTwoLoopsQuiver := true
  refine ⟨lt_of_le_of_ne bot_le fun hbot ↦ ?_, lt_of_le_of_ne le_top fun htop ↦ ?_⟩
  · have hmem : vertex ℤ u₀ ∈
        (⊥ : TwoSidedIdeal (LeavittPathAlgebra ℤ DisjointTwoLoopsQuiver)) :=
      hbot ▸ vertex_mem_hereditaryIdeal ℤ (Set.mem_singleton u₀)
    exact vertex_ne_zero ℤ u₀ ((TwoSidedIdeal.mem_bot (x := vertex ℤ u₀)).mp hmem)
  · have htr := congrArg (vertexTrace ℤ) htop
    rw [vertexTrace_hereditaryIdeal_disjointTwoLoops_singleton_false, vertexTrace_top] at htr
    have htrue : u₁ ∈ ({u₀} : Set DisjointTwoLoopsQuiver) :=
      htr ▸ Set.mem_univ u₁
    exact Bool.noConfusion (Set.mem_singleton_iff.mp htrue)

/-- On `OrientedA2`, the sink singleton `{OrientedA2.v₁}` is hereditary. -/
theorem isHereditarySet_orientedA2_singleton_v₁ :
    IsHereditarySet ({OrientedA2.v₁} : Set OrientedA2) := by
  rintro u v hu ⟨e⟩
  cases e
  exact absurd (Set.mem_singleton_iff.mp hu) OrientedA2.v₀_ne_v₁

/-- On `OrientedA2`, `{OrientedA2.v₁}` is not saturated (since `v₀` is regular and its unique
outgoing arrow lands in `v₁`). -/
theorem not_isSaturatedSet_orientedA2_singleton_v₁ :
    ¬ IsSaturatedSet ({OrientedA2.v₁} : Set OrientedA2) := by
  intro hsat
  have hv₀ : OrientedA2.v₀ ∈ ({OrientedA2.v₁} : Set OrientedA2) :=
    hsat OrientedA2.isRegularVertex_v₀ fun s ↦ by
      rcases s with ⟨_, e⟩
      cases e
      exact Set.mem_singleton _
  exact OrientedA2.v₀_ne_v₁ (Set.mem_singleton_iff.mp hv₀)

/-- On `OrientedA2` over any commutative ring `k`, the hereditary non-saturated singleton
`{OrientedA2.v₁}` generates the unit ideal `hereditaryIdeal k {OrientedA2.v₁} = ⊤`. -/
theorem hereditaryIdeal_orientedA2_singleton_v₁ (k : Type w) [CommRing k] :
    hereditaryIdeal k ({OrientedA2.v₁} : Set OrientedA2) = ⊤ := by
  rw [eq_top_iff, ← hereditaryIdeal_univ k (V := OrientedA2), hereditaryIdeal_le_iff]
  intro u _
  rw [mem_vertexTrace_iff]
  fin_cases u
  · change vertex k OrientedA2.v₀ ∈ hereditaryIdeal k {OrientedA2.v₁}
    have hv₀ : vertex k OrientedA2.v₀ =
        (ghostArrow k OrientedA2.edge * vertex k OrientedA2.v₁) * arrow k OrientedA2.edge := by
      rw [ghostArrow_mul_vertex, vertex_eq_sum_star k OrientedA2.isRegularVertex_v₀,
        Finset.univ_unique, Finset.sum_singleton]
      rfl
    rw [hv₀]
    exact (hereditaryIdeal k {OrientedA2.v₁}).mul_mem_right _ _
      ((hereditaryIdeal k {OrientedA2.v₁}).mul_mem_left _ _
        (vertex_mem_hereditaryIdeal k (Set.mem_singleton _)))
  · exact vertex_mem_hereditaryIdeal k (Set.mem_singleton _)

/-- **Sharpness of saturation in `vertexTrace_hereditaryIdeal`**: on `OrientedA2` over `ℤ`,
`{OrientedA2.v₁}` is hereditary (`isHereditarySet_orientedA2_singleton_v₁`) yet fails saturation,
and `vertexTrace ℤ (hereditaryIdeal ℤ {OrientedA2.v₁}) = Set.univ ≠ {OrientedA2.v₁}`. -/
theorem vertexTrace_hereditaryIdeal_orientedA2_singleton_v₁ :
    vertexTrace ℤ (hereditaryIdeal ℤ ({OrientedA2.v₁} : Set OrientedA2)) = Set.univ ∧
      vertexTrace ℤ (hereditaryIdeal ℤ ({OrientedA2.v₁} : Set OrientedA2)) ≠
        ({OrientedA2.v₁} : Set OrientedA2) := by
  have htop : vertexTrace ℤ (hereditaryIdeal ℤ ({OrientedA2.v₁} : Set OrientedA2)) = Set.univ := by
    rw [hereditaryIdeal_orientedA2_singleton_v₁, vertexTrace_top]
  refine ⟨htop, ?_⟩
  rw [htop]
  intro heq
  have hv₀ : OrientedA2.v₀ ∈ ({OrientedA2.v₁} : Set OrientedA2) := heq ▸ Set.mem_univ _
  exact OrientedA2.v₀_ne_v₁ (Set.mem_singleton_iff.mp hv₀)

end SharpnessWitnesses
end LeavittPathAlgebra
end Quiver
