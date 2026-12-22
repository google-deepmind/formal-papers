module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.LinearAlgebra.Submodule.Relation.FiberProduct

import TauCeti.LinearAlgebra.Submodule.Quotient

/-!
# Converse, Structural Submodules, and Subquotient Isomorphism of Linear Relations

A submodule `L : Submodule R (M × N)` is a linear relation from `M` to `N`. Building on relational
composition `Submodule.relComp` from `TauCeti.LinearAlgebra.Submodule.Relation`, this module
develops the converse operation `Submodule.relInv`, the four structural submodules (`relDom`,
`relRange`, `relKer`, `relIndet`), characterizations of graphs of linear maps and linear
equivalences, and the canonical subquotient isomorphism
`(L.relDom ⧸ L.relKer) ≃ₗ[R] (L.relRange ⧸ L.relIndet)`.

## Main declarations
- `Submodule.relInv`: converse linear relation `Submodule R (N × M)` of `L : Submodule R (M × N)`.
- `Submodule.relDom`: domain projection `L.map (LinearMap.fst R M N)`.
- `Submodule.relRange`: range projection `L.map (LinearMap.snd R M N)`.
- `Submodule.relKer`: kernel slice `L.comap (LinearMap.inl R M N)`.
- `Submodule.relIndet`: indeterminacy slice `L.comap (LinearMap.inr R M N)`.
- `Submodule.relInv_relComp`: anti-homomorphism law
  `(L.relComp K).relInv = K.relInv.relComp L.relInv`.
- `Submodule.exists_eq_graph_iff`: graph criterion `L.relDom = ⊤ ∧ L.relIndet = ⊥`.
- `Submodule.exists_equiv_eq_graph_iff`: isomorphism graph criterion.
- `Submodule.relSubquotientEquiv`: canonical subquotient equivalence induced by `L`.
- `Submodule.relInvDomQuotEquiv`, `Submodule.relInvRangeQuotEquiv`: canonical quotient
  identifications between the structural subquotients of `L.relInv` and `L`.
- `Submodule.relSubquotientEquiv_symm`, `Submodule.relSubquotientEquiv_relInv`: converse symmetry
  of `Submodule.relSubquotientEquiv`.

## References

* Seppo Hassi, Henk de Snoo, *Lebesgue type decompositions and Radon-Nikodym derivatives for
  pairs of bounded linear operators*, arXiv:2103.15699 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Submodule

open scoped SetRel

section Semiring

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module R P]

/-- The converse (transpose) of a linear relation `L : Submodule R (M × N)`, consisting of all
swapped pairs `(n, m) : N × M` with `(m, n) ∈ L`. -/
def relInv (L : Submodule R (M × N)) : Submodule R (N × M) :=
  L.comap (LinearEquiv.prodComm R N M).toLinearMap

/-- Explicit definition of `Submodule.relInv` as preimage under coordinate swap. -/
theorem relInv_def (L : Submodule R (M × N)) :
    L.relInv = L.comap (LinearEquiv.prodComm R N M).toLinearMap := by
  rfl

/-- The underlying set-theoretic relation of `L.relInv` is `SetRel.inv` of `L`. -/
@[simp]
theorem coe_relInv (L : Submodule R (M × N)) :
    (L.relInv : SetRel N M) = SetRel.inv (L : SetRel M N) := by
  rfl

/-- A pair `x : N × M` belongs to `L.relInv` if and only if `(x.2, x.1) ∈ L`. -/
@[simp, grind =]
theorem mem_relInv {L : Submodule R (M × N)} {x : N × M} :
    x ∈ L.relInv ↔ (x.2, x.1) ∈ L :=
  Iff.rfl

/-- Taking the converse of a linear relation twice returns the original relation. -/
@[simp]
theorem relInv_relInv (L : Submodule R (M × N)) : L.relInv.relInv = L := by
  rfl

/-- Taking the converse of a linear relation is monotone with respect to inclusion. -/
@[gcongr]
theorem relInv_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) : L₁.relInv ≤ L₂.relInv := by
  exact comap_mono h

/-- `L₁.relInv ≤ L₂.relInv` if and only if `L₁ ≤ L₂`. -/
@[simp]
theorem relInv_le_relInv_iff {L₁ L₂ : Submodule R (M × N)} :
    L₁.relInv ≤ L₂.relInv ↔ L₁ ≤ L₂ :=
  ⟨fun h ↦ by simpa using relInv_mono h, relInv_mono⟩

/-- Two linear relations have the same converse if and only if they are equal. -/
@[simp]
theorem relInv_inj {L₁ L₂ : Submodule R (M × N)} :
    L₁.relInv = L₂.relInv ↔ L₁ = L₂ :=
  ⟨fun h ↦ by simpa using congrArg relInv h, congrArg relInv⟩

/-- The converse of the zero linear relation `⊥` is `⊥`. -/
@[simp]
theorem relInv_bot : (⊥ : Submodule R (M × N)).relInv = ⊥ := by
  ext ⟨n, m⟩
  simp [and_comm]

/-- The converse of the total linear relation `⊤` is `⊤`. -/
@[simp]
theorem relInv_top : (⊤ : Submodule R (M × N)).relInv = ⊤ := by
  exact comap_top _

/-- Taking the converse of linear relations preserves binary infima. -/
@[simp]
theorem relInv_inf (L₁ L₂ : Submodule R (M × N)) :
    (L₁ ⊓ L₂).relInv = L₁.relInv ⊓ L₂.relInv := by
  rfl

/-- The converse `L.relInv` coincides with the image of `L` under coordinate swap. -/
theorem relInv_eq_map_prodComm (L : Submodule R (M × N)) :
    L.relInv = L.map (LinearEquiv.prodComm R M N).toLinearMap := by
  ext ⟨n, m⟩
  simp

/-- Taking the converse of linear relations preserves binary suprema. -/
@[simp]
theorem relInv_sup (L₁ L₂ : Submodule R (M × N)) :
    (L₁ ⊔ L₂).relInv = L₁.relInv ⊔ L₂.relInv := by
  rw [relInv_eq_map_prodComm, relInv_eq_map_prodComm, relInv_eq_map_prodComm, map_sup]

/-- The domain of a linear relation `L : Submodule R (M × N)`, defined as its image under the
first projection `M × N →ₗ[R] M`. -/
def relDom (L : Submodule R (M × N)) : Submodule R M :=
  L.map (LinearMap.fst R M N)

/-- Explicit definition of `Submodule.relDom` as image under `LinearMap.fst`. -/
theorem relDom_def (L : Submodule R (M × N)) : L.relDom = L.map (LinearMap.fst R M N) := by
  rfl

/-- An element `m : M` belongs to `L.relDom` if and only if `(m, n) ∈ L` for some `n : N`. -/
@[simp, grind =]
theorem mem_relDom {L : Submodule R (M × N)} {m : M} :
    m ∈ L.relDom ↔ ∃ n : N, (m, n) ∈ L := by
  simp [relDom, Prod.exists]

/-- The domain of a linear relation is monotone with respect to inclusion. -/
@[gcongr]
theorem relDom_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) : L₁.relDom ≤ L₂.relDom := by
  exact map_mono h

/-- The range (codomain) of a linear relation `L : Submodule R (M × N)`, defined as its image
under the second projection `M × N →ₗ[R] N`. -/
def relRange (L : Submodule R (M × N)) : Submodule R N :=
  L.map (LinearMap.snd R M N)

/-- Explicit definition of `Submodule.relRange` as image under `LinearMap.snd`. -/
theorem relRange_def (L : Submodule R (M × N)) : L.relRange = L.map (LinearMap.snd R M N) := by
  rfl

/-- An element `n : N` belongs to `L.relRange` if and only if `(m, n) ∈ L` for some `m : M`. -/
@[simp, grind =]
theorem mem_relRange {L : Submodule R (M × N)} {n : N} :
    n ∈ L.relRange ↔ ∃ m : M, (m, n) ∈ L := by
  simp [relRange, Prod.exists]

/-- The range of a linear relation is monotone with respect to inclusion. -/
@[gcongr]
theorem relRange_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) :
    L₁.relRange ≤ L₂.relRange := by
  exact map_mono h

/-- The kernel of a linear relation `L : Submodule R (M × N)`, consisting of all `m : M` such
that `(m, 0) ∈ L`. -/
def relKer (L : Submodule R (M × N)) : Submodule R M :=
  L.comap (LinearMap.inl R M N)

/-- Explicit definition of `Submodule.relKer` as preimage under `LinearMap.inl`. -/
theorem relKer_def (L : Submodule R (M × N)) : L.relKer = L.comap (LinearMap.inl R M N) := by
  rfl

/-- An element `m : M` belongs to `L.relKer` if and only if `(m, 0) ∈ L`. -/
@[simp, grind =]
theorem mem_relKer {L : Submodule R (M × N)} {m : M} :
    m ∈ L.relKer ↔ (m, (0 : N)) ∈ L :=
  Iff.rfl

/-- The kernel of a linear relation is monotone with respect to inclusion. -/
@[gcongr]
theorem relKer_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) : L₁.relKer ≤ L₂.relKer := by
  exact comap_mono h

/-- The indeterminacy (multivalued part) of a linear relation `L : Submodule R (M × N)`,
consisting of all `n : N` such that `(0, n) ∈ L`. -/
def relIndet (L : Submodule R (M × N)) : Submodule R N :=
  L.comap (LinearMap.inr R M N)

/-- Explicit definition of `Submodule.relIndet` as preimage under `LinearMap.inr`. -/
theorem relIndet_def (L : Submodule R (M × N)) :
    L.relIndet = L.comap (LinearMap.inr R M N) := by
  rfl

/-- An element `n : N` belongs to `L.relIndet` if and only if `(0, n) ∈ L`. -/
@[simp, grind =]
theorem mem_relIndet {L : Submodule R (M × N)} {n : N} :
    n ∈ L.relIndet ↔ ((0 : M), n) ∈ L :=
  Iff.rfl

/-- The indeterminacy of a linear relation is monotone with respect to inclusion. -/
@[gcongr]
theorem relIndet_mono {L₁ L₂ : Submodule R (M × N)} (h : L₁ ≤ L₂) :
    L₁.relIndet ≤ L₂.relIndet := by
  exact comap_mono h

/-- The kernel of a linear relation is contained in its domain. -/
theorem relKer_le_relDom (L : Submodule R (M × N)) : L.relKer ≤ L.relDom :=
  fun _ hm ↦ mem_relDom.mpr ⟨0, hm⟩

/-- The indeterminacy of a linear relation is contained in its range. -/
theorem relIndet_le_relRange (L : Submodule R (M × N)) : L.relIndet ≤ L.relRange :=
  fun _ hn ↦ mem_relRange.mpr ⟨0, hn⟩

/-- The domain of the zero linear relation `⊥` is `⊥`. -/
@[simp]
theorem relDom_bot : (⊥ : Submodule R (M × N)).relDom = ⊥ := by
  exact map_bot _

/-- The range of the zero linear relation `⊥` is `⊥`. -/
@[simp]
theorem relRange_bot : (⊥ : Submodule R (M × N)).relRange = ⊥ := by
  exact map_bot _

/-- The kernel of the zero linear relation `⊥` is `⊥`. -/
@[simp]
theorem relKer_bot : (⊥ : Submodule R (M × N)).relKer = ⊥ := by
  ext m
  simp

/-- The indeterminacy of the zero linear relation `⊥` is `⊥`. -/
@[simp]
theorem relIndet_bot : (⊥ : Submodule R (M × N)).relIndet = ⊥ := by
  ext n
  simp

/-- The domain of the total linear relation `⊤` is `⊤`. -/
@[simp]
theorem relDom_top : (⊤ : Submodule R (M × N)).relDom = ⊤ := by
  ext m
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_relDom.mpr ⟨0, trivial⟩⟩

/-- The range of the total linear relation `⊤` is `⊤`. -/
@[simp]
theorem relRange_top : (⊤ : Submodule R (M × N)).relRange = ⊤ := by
  ext n
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_relRange.mpr ⟨0, trivial⟩⟩

/-- The kernel of the total linear relation `⊤` is `⊤`. -/
@[simp]
theorem relKer_top : (⊤ : Submodule R (M × N)).relKer = ⊤ := by
  exact comap_top _

/-- The indeterminacy of the total linear relation `⊤` is `⊤`. -/
@[simp]
theorem relIndet_top : (⊤ : Submodule R (M × N)).relIndet = ⊤ := by
  exact comap_top _

/-- The domain of the converse relation is the range of the original relation. -/
@[simp]
theorem relDom_relInv (L : Submodule R (M × N)) : L.relInv.relDom = L.relRange := by
  ext n
  simp

/-- The range of the converse relation is the domain of the original relation. -/
@[simp]
theorem relRange_relInv (L : Submodule R (M × N)) : L.relInv.relRange = L.relDom := by
  ext m
  simp

/-- The kernel of the converse relation is the indeterminacy of the original relation. -/
@[simp]
theorem relKer_relInv (L : Submodule R (M × N)) : L.relInv.relKer = L.relIndet := by
  rfl

/-- The indeterminacy of the converse relation is the kernel of the original relation. -/
@[simp]
theorem relIndet_relInv (L : Submodule R (M × N)) : L.relInv.relIndet = L.relKer := by
  rfl

/-- Relational converse reverses relational composition:
`(L.relComp K).relInv = K.relInv.relComp L.relInv`. -/
@[simp]
theorem relInv_relComp (L : Submodule R (M × N)) (K : Submodule R (N × P)) :
    (L.relComp K).relInv = K.relInv.relComp L.relInv :=
  SetLike.coe_injective <| by
    rw [coe_relInv, coe_relComp, coe_relComp, coe_relInv, coe_relInv, SetRel.inv_comp]

/-- The domain of the graph of a linear map is the entire domain module. -/
@[simp]
theorem relDom_graph (f : M →ₗ[R] N) : f.graph.relDom = ⊤ := by
  ext m
  exact ⟨fun _ ↦ trivial, fun _ ↦ mem_relDom.mpr ⟨f m, (LinearMap.mem_graph_iff f _).mpr rfl⟩⟩

/-- The range of the graph of a linear map is `LinearMap.range f`. -/
@[simp]
theorem relRange_graph (f : M →ₗ[R] N) : f.graph.relRange = LinearMap.range f := by
  ext n
  simp [eq_comm]

/-- The kernel of the graph of a linear map is `LinearMap.ker f`. -/
@[simp]
theorem relKer_graph (f : M →ₗ[R] N) : f.graph.relKer = LinearMap.ker f := by
  ext m
  simp [eq_comm]

/-- The indeterminacy of the graph of a linear map is trivial. -/
@[simp]
theorem relIndet_graph (f : M →ₗ[R] N) : f.graph.relIndet = ⊥ := by
  ext n
  simp

/-- The converse of the graph of a linear equivalence is the graph of its inverse equivalence. -/
@[simp]
theorem relInv_graph_equiv (e : M ≃ₗ[R] N) :
    e.toLinearMap.graph.relInv = e.symm.toLinearMap.graph := by
  ext ⟨n, m⟩
  simp [LinearEquiv.eq_symm_apply, eq_comm]

end Semiring

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma bijective_fst_subtype_of_relDom_of_relIndet {L : Submodule R (M × N)}
    (hdom : L.relDom = ⊤) (hind : L.relIndet = ⊥) :
    Function.Bijective (Prod.fst ∘ L.subtype) := by
  refine ⟨fun x y hxy ↦ ?_, fun m ↦ ?_⟩
  · change x.val.1 = y.val.1 at hxy
    apply Subtype.ext
    refine Prod.ext hxy ?_
    have hmem : ((0 : M), x.val.2 - y.val.2) ∈ L := by
      have hsub : x.val - y.val ∈ L := L.sub_mem x.property y.property
      rwa [Prod.mk_sub_mk, hxy, sub_self] at hsub
    have hz : x.val.2 - y.val.2 ∈ (⊥ : Submodule R N) := hind ▸ mem_relIndet.mpr hmem
    exact sub_eq_zero.mp ((mem_bot R).mp hz)
  · have hm : m ∈ L.relDom := hdom.symm ▸ mem_top
    obtain ⟨n, hmn⟩ := mem_relDom.mp hm
    exact ⟨⟨(m, n), hmn⟩, rfl⟩

/-- A linear relation `L : Submodule R (M × N)` over a ring is the graph of a linear map
`M →ₗ[R] N` if and only if its domain is `⊤` and its indeterminacy is `⊥`. -/
theorem exists_eq_graph_iff {L : Submodule R (M × N)} :
    (∃ f : M →ₗ[R] N, L = f.graph) ↔ L.relDom = ⊤ ∧ L.relIndet = ⊥ := by
  refine ⟨?_, fun ⟨hdom, hind⟩ ↦ L.exists_eq_graph
    (bijective_fst_subtype_of_relDom_of_relIndet hdom hind)⟩
  rintro ⟨f, rfl⟩
  exact ⟨relDom_graph f, relIndet_graph f⟩

/-- A linear relation `L : Submodule R (M × N)` over a ring is the graph of a linear equivalence
`M ≃ₗ[R] N` if and only if its domain and range are `⊤` and its kernel and indeterminacy are
`⊥`. -/
theorem exists_equiv_eq_graph_iff {L : Submodule R (M × N)} :
    (∃ e : M ≃ₗ[R] N, L = e.toLinearMap.graph) ↔
      L.relDom = ⊤ ∧ L.relRange = ⊤ ∧ L.relKer = ⊥ ∧ L.relIndet = ⊥ := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨relDom_graph _, ?_, ?_, relIndet_graph _⟩
    · rw [relRange_graph]
      exact e.range
    · rw [relKer_graph]
      exact e.ker
  · rintro ⟨hdom, hran, hker, hind⟩
    have h₁ := bijective_fst_subtype_of_relDom_of_relIndet hdom hind
    have h₂ : Function.Bijective (Prod.snd ∘ L.subtype) := by
      have hinv := bijective_fst_subtype_of_relDom_of_relIndet (L := L.relInv)
        (by rw [relDom_relInv, hran]) (by rw [relIndet_relInv, hker])
      refine ⟨fun x y hxy ↦ ?_, fun n ↦ ?_⟩
      · have hswap : (⟨(x.val.2, x.val.1), mem_relInv.mpr x.property⟩ : L.relInv) =
            ⟨(y.val.2, y.val.1), mem_relInv.mpr y.property⟩ :=
          hinv.1 hxy
        exact Subtype.ext (Prod.ext (congrArg (fun z : L.relInv ↦ z.val.2) hswap) hxy)
      · obtain ⟨⟨⟨n', m⟩, hmn⟩, rfl⟩ := hinv.2 n
        exact ⟨⟨(m, n'), mem_relInv.mp hmn⟩, rfl⟩
    exact L.exists_equiv_eq_graph h₁ h₂

private def relDomQuotProj (L : Submodule R (M × N)) :
    L →ₗ[R] L.relDom ⧸ L.relKer.submoduleOf L.relDom :=
  (L.relKer.submoduleOf L.relDom).mkQ ∘ₗ
    (LinearMap.fst R M N ∘ₗ L.subtype).codRestrict L.relDom fun x ↦ mem_relDom.mpr ⟨x.val.2,
      x.property⟩

private def relRangeQuotProj (L : Submodule R (M × N)) :
    L →ₗ[R] L.relRange ⧸ L.relIndet.submoduleOf L.relRange :=
  (L.relIndet.submoduleOf L.relRange).mkQ ∘ₗ
    (LinearMap.snd R M N ∘ₗ L.subtype).codRestrict L.relRange fun x ↦
      mem_relRange.mpr ⟨x.val.1, x.property⟩

private lemma relDomQuotProj_surjective (L : Submodule R (M × N)) :
    Function.Surjective (relDomQuotProj L) := by
  intro q
  obtain ⟨⟨m, hm⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨n, hmn⟩ := mem_relDom.mp hm
  exact ⟨⟨(m, n), hmn⟩, rfl⟩

private lemma relRangeQuotProj_surjective (L : Submodule R (M × N)) :
    Function.Surjective (relRangeQuotProj L) := by
  intro q
  obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, hmn⟩ := mem_relRange.mp hn
  exact ⟨⟨(m, n), hmn⟩, rfl⟩

private lemma ker_relDomQuotProj_eq_ker_relRangeQuotProj (L : Submodule R (M × N)) :
    LinearMap.ker (relDomQuotProj L) = LinearMap.ker (relRangeQuotProj L) := by
  ext x
  have h₁ : x ∈ LinearMap.ker (relDomQuotProj L) ↔ (x.val.1, (0 : N)) ∈ L :=
    LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  have h₂ : x ∈ LinearMap.ker (relRangeQuotProj L) ↔ ((0 : M), x.val.2) ∈ L :=
    LinearMap.mem_ker.trans (Submodule.Quotient.mk_eq_zero _)
  rw [h₁, h₂]
  rcases x with ⟨⟨m, n⟩, hmn⟩
  refine ⟨fun hm0 ↦ ?_, fun h0n ↦ ?_⟩
  · simpa using L.sub_mem hmn hm0
  · simpa using L.sub_mem hmn h0n

/-- The canonical linear equivalence `(L.relDom ⧸ L.relKer) ≃ₗ[R] (L.relRange ⧸ L.relIndet)`
induced by a linear relation `L : Submodule R (M × N)`, sending the class of `m` to the class of
`n` whenever `(m, n) ∈ L`. -/
noncomputable def relSubquotientEquiv (L : Submodule R (M × N)) :
    (L.relDom ⧸ L.relKer.submoduleOf L.relDom) ≃ₗ[R]
      (L.relRange ⧸ L.relIndet.submoduleOf L.relRange) :=
  LinearMap.equivOfSurjectiveOfKerEq (relDomQuotProj L) (relRangeQuotProj L)
    (relDomQuotProj_surjective L) (relRangeQuotProj_surjective L)
    (ker_relDomQuotProj_eq_ker_relRangeQuotProj L)

/-- For any pair `(m, n) ∈ L`, `L.relSubquotientEquiv` sends the quotient class of `m` in
`L.relDom ⧸ L.relKer` to the quotient class of `n` in `L.relRange ⧸ L.relIndet`. -/
theorem relSubquotientEquiv_mk_of_mem {L : Submodule R (M × N)} {m : M} {n : N}
    (hmn : (m, n) ∈ L) :
    L.relSubquotientEquiv (Submodule.Quotient.mk ⟨m, mem_relDom.mpr ⟨n, hmn⟩⟩) =
      Submodule.Quotient.mk ⟨n, mem_relRange.mpr ⟨m, hmn⟩⟩ :=
  LinearMap.equivOfSurjectiveOfKerEq_apply (relDomQuotProj L) (relRangeQuotProj L)
    (relDomQuotProj_surjective L) (relRangeQuotProj_surjective L)
    (ker_relDomQuotProj_eq_ker_relRangeQuotProj L) ⟨(m, n), hmn⟩

/-- The inverse of `L.relSubquotientEquiv` sends the quotient class of `n` to the quotient class
of `m` whenever `(m, n) ∈ L`. -/
theorem relSubquotientEquiv_symm_mk_of_mem {L : Submodule R (M × N)} {m : M} {n : N}
    (hmn : (m, n) ∈ L) :
    L.relSubquotientEquiv.symm (Submodule.Quotient.mk ⟨n, mem_relRange.mpr ⟨m, hmn⟩⟩) =
      Submodule.Quotient.mk ⟨m, mem_relDom.mpr ⟨n, hmn⟩⟩ :=
  LinearMap.equivOfSurjectiveOfKerEq_symm_apply (relDomQuotProj L) (relRangeQuotProj L)
    (relDomQuotProj_surjective L) (relRangeQuotProj_surjective L)
    (ker_relDomQuotProj_eq_ker_relRangeQuotProj L) ⟨(m, n), hmn⟩

/-- Any linear map `(L.relDom ⧸ L.relKer) →ₗ[R] (L.relRange ⧸ L.relIndet)` sending the class of
`m` to the class of `n` for every `(m, n) ∈ L` coincides with `L.relSubquotientEquiv`. -/
theorem relSubquotientEquiv_unique {L : Submodule R (M × N)}
    {f : (L.relDom ⧸ L.relKer.submoduleOf L.relDom) →ₗ[R]
      (L.relRange ⧸ L.relIndet.submoduleOf L.relRange)}
    (hf : ∀ m n (hmn : (m, n) ∈ L),
      f (Submodule.Quotient.mk ⟨m, mem_relDom.mpr ⟨n, hmn⟩⟩) =
        Submodule.Quotient.mk ⟨n, mem_relRange.mpr ⟨m, hmn⟩⟩) :
    f = L.relSubquotientEquiv.toLinearMap := by
  ext ⟨m, hm⟩
  obtain ⟨n, hmn⟩ := mem_relDom.mp hm
  exact (hf m n hmn).trans (relSubquotientEquiv_mk_of_mem hmn).symm

/-- For any pair `(m, n) ∈ L`, the subquotient equivalence `L.relInv.relSubquotientEquiv` of the
converse relation maps the quotient class `Submodule.Quotient.mk ⟨n, _⟩` in
`L.relInv.relDom ⧸ L.relInv.relKer` to `Submodule.Quotient.mk ⟨m, _⟩` in
`L.relInv.relRange ⧸ L.relInv.relIndet`. -/
theorem relSubquotientEquiv_relInv_mk_of_mem {L : Submodule R (M × N)} {m : M} {n : N}
    (hmn : (m, n) ∈ L) :
    L.relInv.relSubquotientEquiv
        (Submodule.Quotient.mk ⟨n, mem_relDom.mpr ⟨m, mem_relInv.mpr hmn⟩⟩) =
      Submodule.Quotient.mk ⟨m, mem_relRange.mpr ⟨n, mem_relInv.mpr hmn⟩⟩ :=
  relSubquotientEquiv_mk_of_mem (mem_relInv.mpr hmn)

/-- The canonical linear equivalence `(L.relInv.relDom ⧸ L.relInv.relKer) ≃ₗ[R]
(L.relRange ⧸ L.relIndet)` induced by the equalities `L.relInv.relDom = L.relRange` and
`L.relInv.relKer = L.relIndet`. -/
def relInvDomQuotEquiv (L : Submodule R (M × N)) :
    (L.relInv.relDom ⧸ L.relInv.relKer.submoduleOf L.relInv.relDom) ≃ₗ[R]
      (L.relRange ⧸ L.relIndet.submoduleOf L.relRange) :=
  Submodule.Quotient.equiv
    (L.relInv.relKer.submoduleOf L.relInv.relDom)
    (L.relIndet.submoduleOf L.relRange)
    (LinearEquiv.ofEq L.relInv.relDom L.relRange (relDom_relInv L))
    (by ext ⟨n, hn⟩; simp [submoduleOf])

/-- Explicit formula for `Submodule.relInvDomQuotEquiv` via `Submodule.Quotient.equiv` and
`LinearEquiv.ofEq`. -/
theorem relInvDomQuotEquiv_def (L : Submodule R (M × N)) :
    L.relInvDomQuotEquiv =
      Submodule.Quotient.equiv
        (L.relInv.relKer.submoduleOf L.relInv.relDom)
        (L.relIndet.submoduleOf L.relRange)
        (LinearEquiv.ofEq L.relInv.relDom L.relRange (relDom_relInv L))
        (by ext ⟨n, hn⟩; simp [submoduleOf]) := by
  rfl

/-- `Submodule.relInvDomQuotEquiv` sends the quotient class of `x : L.relInv.relDom` to the
quotient class of the same underlying element in `L.relRange ⧸ L.relIndet`. -/
@[simp, grind =]
theorem relInvDomQuotEquiv_mk (L : Submodule R (M × N)) (x : L.relInv.relDom) :
    L.relInvDomQuotEquiv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.val, (relDom_relInv L) ▸ x.property⟩ := by
  rfl

/-- The inverse of `Submodule.relInvDomQuotEquiv` sends the quotient class of `x : L.relRange` to
the quotient class of the same underlying element in `L.relInv.relDom ⧸ L.relInv.relKer`. -/
@[simp, grind =]
theorem relInvDomQuotEquiv_symm_mk (L : Submodule R (M × N)) (x : L.relRange) :
    L.relInvDomQuotEquiv.symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.val, (relDom_relInv L).symm ▸ x.property⟩ := by
  apply L.relInvDomQuotEquiv.injective
  simp

/-- The canonical linear equivalence `(L.relInv.relRange ⧸ L.relInv.relIndet) ≃ₗ[R]
(L.relDom ⧸ L.relKer)` induced by the equalities `L.relInv.relRange = L.relDom` and
`L.relInv.relIndet = L.relKer`. -/
def relInvRangeQuotEquiv (L : Submodule R (M × N)) :
    (L.relInv.relRange ⧸ L.relInv.relIndet.submoduleOf L.relInv.relRange) ≃ₗ[R]
      (L.relDom ⧸ L.relKer.submoduleOf L.relDom) :=
  Submodule.Quotient.equiv
    (L.relInv.relIndet.submoduleOf L.relInv.relRange)
    (L.relKer.submoduleOf L.relDom)
    (LinearEquiv.ofEq L.relInv.relRange L.relDom (relRange_relInv L))
    (by ext ⟨n, hn⟩; simp [submoduleOf])

/-- Explicit formula for `Submodule.relInvRangeQuotEquiv` via `Submodule.Quotient.equiv` and
`LinearEquiv.ofEq`. -/
theorem relInvRangeQuotEquiv_def (L : Submodule R (M × N)) :
    L.relInvRangeQuotEquiv =
      Submodule.Quotient.equiv
        (L.relInv.relIndet.submoduleOf L.relInv.relRange)
        (L.relKer.submoduleOf L.relDom)
        (LinearEquiv.ofEq L.relInv.relRange L.relDom (relRange_relInv L))
        (by ext ⟨n, hn⟩; simp [submoduleOf]) := by
  rfl

/-- `Submodule.relInvRangeQuotEquiv` sends the quotient class of `x : L.relInv.relRange` to the
quotient class of the same underlying element in `L.relDom ⧸ L.relKer`. -/
@[simp, grind =]
theorem relInvRangeQuotEquiv_mk (L : Submodule R (M × N)) (x : L.relInv.relRange) :
    L.relInvRangeQuotEquiv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.val, (relRange_relInv L) ▸ x.property⟩ := by
  rfl

/-- The inverse of `Submodule.relInvRangeQuotEquiv` sends the quotient class of `x : L.relDom` to
the quotient class of the same underlying element in `L.relInv.relRange ⧸ L.relInv.relIndet`. -/
@[simp, grind =]
theorem relInvRangeQuotEquiv_symm_mk (L : Submodule R (M × N)) (x : L.relDom) :
    L.relInvRangeQuotEquiv.symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨x.val, (relRange_relInv L).symm ▸ x.property⟩ := by
  apply L.relInvRangeQuotEquiv.injective
  simp

/-- The inverse of `L.relSubquotientEquiv` is the subquotient equivalence of the converse relation
`L.relInv`, conjugated by the canonical identifications `Submodule.relInvDomQuotEquiv` and
`Submodule.relInvRangeQuotEquiv`. -/
@[simp]
theorem relSubquotientEquiv_symm (L : Submodule R (M × N)) :
    L.relSubquotientEquiv.symm =
      (L.relInvDomQuotEquiv.symm.trans L.relInv.relSubquotientEquiv).trans
        L.relInvRangeQuotEquiv := by
  ext q
  obtain ⟨⟨n, hn⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨m, hmn⟩ := mem_relRange.mp hn
  have hn' : (⟨n, hn⟩ : L.relRange) = ⟨n, mem_relRange.mpr ⟨m, hmn⟩⟩ := rfl
  rw [hn', relSubquotientEquiv_symm_mk_of_mem hmn]
  simp only [LinearEquiv.trans_apply, relInvDomQuotEquiv_symm_mk]
  have hdom : (⟨n, (relDom_relInv L).symm ▸ mem_relRange.mpr ⟨m, hmn⟩⟩ : L.relInv.relDom) =
      ⟨n, mem_relDom.mpr ⟨m, mem_relInv.mpr hmn⟩⟩ := rfl
  rw [hdom, relSubquotientEquiv_relInv_mk_of_mem hmn, relInvRangeQuotEquiv_mk]

/-- The subquotient equivalence induced by the converse relation `L.relInv` equals the inverse of
`L.relSubquotientEquiv` conjugated by `Submodule.relInvDomQuotEquiv` and
`Submodule.relInvRangeQuotEquiv`. -/
theorem relSubquotientEquiv_relInv (L : Submodule R (M × N)) :
    L.relInv.relSubquotientEquiv =
      (L.relInvDomQuotEquiv.trans L.relSubquotientEquiv.symm).trans
        L.relInvRangeQuotEquiv.symm := by
  ext q
  simp

end Ring

section Witnesses

/-- Non-vacuity witness on `ℤ × ℤ`: there exists a linear relation with `relDom = ⊤` and
`relIndet = ⊥` that is the graph of a linear map. -/
theorem exists_linearRelation_eq_graph_int :
    ∃ L : Submodule ℤ (ℤ × ℤ),
      L.relDom = ⊤ ∧ L.relIndet = ⊥ ∧ ∃ f : ℤ →ₗ[ℤ] ℤ, L = f.graph :=
  ⟨(LinearMap.id : ℤ →ₗ[ℤ] ℤ).graph, relDom_graph _, relIndet_graph _, LinearMap.id, rfl⟩

/-- Non-tautology witness on `ℤ × ℤ`: the vertical submodule `{0} × ℤ` is a linear relation with
proper domain `⊥` and nontrivial indeterminacy `⊤`, hence is not the graph of any linear map. -/
theorem exists_linearRelation_not_eq_graph_int :
    ∃ L : Submodule ℤ (ℤ × ℤ), L.relIndet ≠ ⊥ ∧ ¬ ∃ f : ℤ →ₗ[ℤ] ℤ, L = f.graph := by
  have hne : (Submodule.snd ℤ ℤ ℤ).relIndet ≠ ⊥ := by
    intro hbot
    have h1 : (1 : ℤ) ∈ (Submodule.snd ℤ ℤ ℤ).relIndet := by
      simp [Submodule.snd]
    exact one_ne_zero ((mem_bot ℤ).mp (hbot ▸ h1))
  exact ⟨Submodule.snd ℤ ℤ ℤ, hne, fun h ↦ hne (exists_eq_graph_iff.mp h).2⟩

end Witnesses

end Submodule
