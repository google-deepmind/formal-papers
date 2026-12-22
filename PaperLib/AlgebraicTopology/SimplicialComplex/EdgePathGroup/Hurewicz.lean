module

public import PaperLib.AlgebraicTopology.SimplicialComplex.EdgePathGroup.Realization
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import Mathlib.Order.RelClasses
import Mathlib.SetTheory.Cardinal.Order
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Simplicial and Topological Hurewicz Isomorphisms in Degree One

For an abstract simplicial complex `K` on a vertex type `ι : Type u`, this module proves:
1. the combinatorial degree-one Hurewicz isomorphism
   `Additive (Group.Abelianization (K.EdgePathGroup v₀)) ≃+`
   `(orderedSimplicialChainComplex K R).homology 1`
   over `R = ULift.{u} ℤ` whenever every vertex of `K` is joined to `v₀` by an `EdgePath`; and
2. the order-free topological degree-one Hurewicz isomorphism
   `Additive (Group.Abelianization (FundamentalGroup (Realization K) (vertex K v₀))) ≃+`
   `H₁(|K|; R)`
   for every path-connected weak simplicial realization `Realization K` in any universe `u`.

## Main declarations

* `AbstractSimplicialComplex.edgeChain`: signed ordered simplicial `1`-chain of an edge in `K`.
* `AbstractSimplicialComplex.edgePathChain`: ordered simplicial `1`-chain of an `EdgePath`.
* `AbstractSimplicialComplex.abelianizationEdgePathGroupAddEquivOrderedHomologyOne`: isomorphism
  `Additive (Group.Abelianization (K.EdgePathGroup v₀)) ≃+
    (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1`.
* `AbstractSimplicialComplex.abelianizationFundamentalGroupAddEquivSingularHomologyOne`:
  isomorphism from
  `Additive (Group.Abelianization (FundamentalGroup (Realization K) (vertex K v₀)))`
  to singular `H₁(|K|; ULift.{u} ℤ)` for path-connected `Realization K`.

## References

* Mike Krebs, Maya Sankar, *Abelian groups without 3-chromatic Cayley graphs*, arXiv:2410.11028
  (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory TauCeti.SetLike

universe u

namespace AbstractSimplicialComplex

section LinearOrder

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

private def edgeCell {u v : ι} (h : K.IsEdge u v) (huv : u < v) : RealizationCell K 1 :=
  ⟨⟨{u, v}, by
    obtain ⟨σ, hσ, hu, hv⟩ := K.isEdge_iff.mp h
    exact K.isRelLowerSet_faces.mem_of_le hσ
      (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
      (Finset.insert_nonempty u {v})⟩, Finset.card_pair huv.ne⟩

private theorem edgeCell_vertexEmbedding_zero {u v : ι} (h : K.IsEdge u v) (huv : u < v) :
    (edgeCell K h huv).vertexEmbedding 0 = u := by
  let c := edgeCell K h huv
  have h0 : c.vertexEmbedding 0 = u ∨ c.vertexEmbedding 0 = v := by
    simpa [c, edgeCell] using c.vertexEmbedding_mem 0
  have h1 : c.vertexEmbedding 1 = u ∨ c.vertexEmbedding 1 = v := by
    simpa [c, edgeCell] using c.vertexEmbedding_mem 1
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  rcases h0 with h0u | h0v
  · exact h0u
  · exfalso
    rcases h1 with h1u | h1v
    · rw [h0v, h1u] at hlt
      exact lt_asymm huv hlt
    · rw [h0v, h1v] at hlt
      exact lt_irrefl v hlt

private theorem edgeCell_vertexEmbedding_one {u v : ι} (h : K.IsEdge u v) (huv : u < v) :
    (edgeCell K h huv).vertexEmbedding 1 = v := by
  let c := edgeCell K h huv
  have h0 : c.vertexEmbedding 0 = u := edgeCell_vertexEmbedding_zero K h huv
  have h1 : c.vertexEmbedding 1 = u ∨ c.vertexEmbedding 1 = v := by
    simpa [c, edgeCell] using c.vertexEmbedding_mem 1
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  rcases h1 with h1u | h1v
  · exfalso
    rw [h0, h1u] at hlt
    exact lt_irrefl u hlt
  · exact h1v

private theorem edgeCell_face_zero {u v : ι} (h : K.IsEdge u v) (huv : u < v) :
    (edgeCell K h huv).face 0 = RealizationCell.vertex K v := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val, edgeCell_vertexEmbedding_zero K h huv, RealizationCell.vertex_val]
  change ({u, v} : Finset ι).erase u = {v}
  exact Finset.erase_insert (Finset.notMem_singleton.mpr huv.ne)

private theorem edgeCell_face_one {u v : ι} (h : K.IsEdge u v) (huv : u < v) :
    (edgeCell K h huv).face 1 = RealizationCell.vertex K u := by
  apply RealizationCell.ext
  rw [RealizationCell.face_val, edgeCell_vertexEmbedding_one K h huv, RealizationCell.vertex_val]
  change ({u, v} : Finset ι).erase v = {u}
  rw [Finset.pair_comm u v]
  exact Finset.erase_insert (Finset.notMem_singleton.mpr huv.ne')

/-- Signed ordered simplicial `1`-chain associated to an edge `h : K.IsEdge u v` over
`ULift.{u} ℤ`. -/
def edgeChain {u v : ι} (h : K.IsEdge u v) :
    TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1 :=
  if huv : u < v then
    Finsupp.single (edgeCell K h huv) 1
  else if hvu : v < u then
    - Finsupp.single (edgeCell K h.symm hvu) 1
  else
    0

private theorem edgeChain_congr {u v : ι} (h₁ h₂ : K.IsEdge u v) :
    K.edgeChain h₁ = K.edgeChain h₂ :=
  rfl

@[simp]
theorem edgeChain_self {u : ι} (h : K.IsEdge u u) : K.edgeChain h = 0 := by
  simp [edgeChain]

private theorem edgeChain_of_lt {u v : ι} (h : K.IsEdge u v) (huv : u < v) :
    K.edgeChain h = Finsupp.single (edgeCell K h huv) 1 := by
  simp [edgeChain, huv]

theorem edgeChain_symm {u v : ι} (h : K.IsEdge u v) :
    K.edgeChain h.symm = - K.edgeChain h := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · have hnvu : ¬ v < u := lt_asymm huv
    simp [edgeChain, huv, hnvu]
  · simp [edgeChain]
  · have hnuv : ¬ u < v := lt_asymm hvu
    simp [edgeChain, hvu, hnuv]

theorem boundary_edgeChain {u v : ι} (h : K.IsEdge u v) :
    TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 (K.edgeChain h) =
      Finsupp.single (RealizationCell.vertex K v) 1 -
        Finsupp.single (RealizationCell.vertex K u) 1 := by
  rcases lt_trichotomy u v with huv | rfl | hvu
  · rw [edgeChain_of_lt K h huv, TauCeti.OrderedSimplicialChain.boundary_single,
      Fin.sum_univ_two, edgeCell_face_zero K h huv, edgeCell_face_one K h huv]
    simp [sub_eq_add_neg]
  · simp
  · have hneg : K.edgeChain h = - K.edgeChain h.symm := by rw [edgeChain_symm K h, neg_neg]
    rw [hneg, map_neg, edgeChain_of_lt K h.symm hvu,
      TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
      edgeCell_face_zero K h.symm hvu, edgeCell_face_one K h.symm hvu]
    simp [sub_eq_add_neg]

/-- Ordered simplicial `1`-chain associated to a combinatorial `EdgePath` in `K`. -/
def edgePathChain {u v : ι} :
    K.EdgePath u v → TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1
  | .nil => 0
  | .cons h p => K.edgeChain h + edgePathChain p

@[simp]
theorem edgePathChain_nil (u : ι) :
    K.edgePathChain (.nil : K.EdgePath u u) = 0 := by
  rfl

@[simp]
theorem edgePathChain_cons {u v w : ι} (h : K.IsEdge u v) (p : K.EdgePath v w) :
    K.edgePathChain (.cons h p) = K.edgeChain h + K.edgePathChain p := by
  rfl

theorem edgePathChain_append {u v w : ι} (p : K.EdgePath u v) (q : K.EdgePath v w) :
    K.edgePathChain (p.append q) = K.edgePathChain p + K.edgePathChain q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

@[simp]
theorem edgePathChain_single {u v : ι} (h : K.IsEdge u v) :
    K.edgePathChain (EdgePath.single h) = K.edgeChain h := by
  simp [EdgePath.single_def]

theorem edgePathChain_reverse {u v : ι} (p : K.EdgePath u v) :
    K.edgePathChain p.reverse = - K.edgePathChain p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    simp only [EdgePath.reverse_cons, edgePathChain_append, ih, edgePathChain_cons,
      edgePathChain_nil, add_zero]
    rw [edgeChain_symm K h]
    abel

theorem boundary_edgePathChain {u v : ι} (p : K.EdgePath u v) :
    TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 (K.edgePathChain p) =
      Finsupp.single (RealizationCell.vertex K v) 1 -
        Finsupp.single (RealizationCell.vertex K u) 1 := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [edgePathChain_cons, map_add, boundary_edgeChain, ih]
    abel

theorem boundary_edgePathChain_loop {v₀ : ι} (p : K.EdgePath v₀ v₀) :
    TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 (K.edgePathChain p) = 0 := by
  rw [boundary_edgePathChain, sub_self]

private theorem boundary_cell_two (τ : RealizationCell K 2) :
    let x₀ := τ.vertexEmbedding 0
    let x₁ := τ.vertexEmbedding 1
    let x₂ := τ.vertexEmbedding 2
    have hx₀₁ : K.IsEdge x₀ x₁ :=
        K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 0,
      τ.vertexEmbedding_mem 1⟩
    have hx₁₂ : K.IsEdge x₁ x₂ :=
        K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 1,
      τ.vertexEmbedding_mem 2⟩
    have hx₀₂ : K.IsEdge x₀ x₂ :=
        K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 0,
      τ.vertexEmbedding_mem 2⟩
    TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 1 (Finsupp.single τ 1) =
      K.edgeChain hx₁₂ - K.edgeChain hx₀₂ + K.edgeChain hx₀₁ := by
  intro x₀ x₁ x₂ hx₀₁ hx₁₂ hx₀₂
  have h01 : x₀ < x₁ := τ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 : x₁ < x₂ := τ.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have h02 : x₀ < x₂ := h01.trans h12
  have hτ_set : τ.val.val = {x₀, x₁, x₂} := by
    rw [← τ.image_vertexEmbedding]
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hf0 : τ.face 0 = edgeCell K hx₁₂ h12 := by
    apply RealizationCell.ext
    rw [RealizationCell.face_val, hτ_set]
    change ({x₀, x₁, x₂} : Finset ι).erase x₀ = {x₁, x₂}
    exact Finset.erase_insert (by simp [h01.ne, h02.ne])
  have hf1 : τ.face 1 = edgeCell K hx₀₂ h02 := by
    apply RealizationCell.ext
    rw [RealizationCell.face_val, hτ_set]
    change ({x₀, x₁, x₂} : Finset ι).erase x₁ = {x₀, x₂}
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd rfl hne
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨h01.ne, Or.inl rfl⟩
      · exact ⟨h12.ne', Or.inr (Or.inr rfl)⟩
  have hf2 : τ.face 2 = edgeCell K hx₀₁ h01 := by
    apply RealizationCell.ext
    rw [RealizationCell.face_val, hτ_set]
    change ({x₀, x₁, x₂} : Finset ι).erase x₂ = {x₀, x₁}
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd rfl hne
    · rintro (rfl | rfl)
      · exact ⟨h02.ne, Or.inl rfl⟩
      · exact ⟨h12.ne, Or.inr (Or.inl rfl)⟩
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_three, hf0, hf1, hf2,
    edgeChain_of_lt K hx₁₂ h12, edgeChain_of_lt K hx₀₂ h02, edgeChain_of_lt K hx₀₁ h01]
  simp
  abel

private theorem triangle_chain_mem_range_boundary_of_lt {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c)
    (ht : K.IsTriangle a b c) (hab_lt : a < b) (hbc_lt : b < c) :
    K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1) := by
  have hac_lt : a < c := hab_lt.trans hbc_lt
  obtain ⟨σ, hσ, ha, hb, hc⟩ := K.isTriangle_iff.mp ht
  have hcard : ({a, b, c} : Finset ι).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab_lt.ne, hac_lt.ne]),
      Finset.card_pair hbc_lt.ne]
  let τ : RealizationCell K 2 :=
    ⟨⟨{a, b, c}, K.isRelLowerSet_faces.mem_of_le hσ
      (Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr
        ⟨hb, Finset.singleton_subset_iff.mpr hc⟩⟩)
      (Finset.insert_nonempty a {b, c})⟩, hcard⟩
  have hemb : τ.vertexEmbedding 0 = a ∧ τ.vertexEmbedding 1 = b ∧ τ.vertexEmbedding 2 = c := by
    have hm0 : τ.vertexEmbedding 0 = a ∨ τ.vertexEmbedding 0 = b ∨ τ.vertexEmbedding 0 = c := by
      simpa [τ] using τ.vertexEmbedding_mem 0
    have hm1 : τ.vertexEmbedding 1 = a ∨ τ.vertexEmbedding 1 = b ∨ τ.vertexEmbedding 1 = c := by
      simpa [τ] using τ.vertexEmbedding_mem 1
    have hm2 : τ.vertexEmbedding 2 = a ∨ τ.vertexEmbedding 2 = b ∨ τ.vertexEmbedding 2 = c := by
      simpa [τ] using τ.vertexEmbedding_mem 2
    have h01 : τ.vertexEmbedding 0 < τ.vertexEmbedding 1 :=
      τ.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
    have h12 : τ.vertexEmbedding 1 < τ.vertexEmbedding 2 :=
      τ.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
    rcases hm0 with e0 | e0 | e0 <;> rcases hm1 with e1 | e1 | e1 <;>
      rcases hm2 with e2 | e2 | e2 <;> rw [e0, e1] at h01 <;> rw [e1, e2] at h12
    all_goals
      first
      | exact ⟨e0, e1, e2⟩
      | exact False.elim (lt_irrefl _ h01)
      | exact False.elim (lt_irrefl _ h12)
      | exact False.elim (lt_asymm hab_lt h01)
      | exact False.elim (lt_asymm hac_lt h01)
      | exact False.elim (lt_asymm hbc_lt h01)
      | exact False.elim (lt_asymm hab_lt h12)
      | exact False.elim (lt_asymm hac_lt h12)
      | exact False.elim (lt_asymm hbc_lt h12)
  refine ⟨Finsupp.single τ 1, ?_⟩
  have hb2 := boundary_cell_two K τ
  dsimp only at hb2
  rw [hb2]
  rcases hemb with ⟨e0, e1, e2⟩
  have hedge_eq : ∀ (x y x' y' : ι) (_ex : x = x') (_ey : y = y')
      (h₁ : K.IsEdge x y) (h₂ : K.IsEdge x' y'), K.edgeChain h₁ = K.edgeChain h₂ := by
    rintro _ _ _ _ rfl rfl _ _; rfl
  rw [hedge_eq _ _ _ _ e1 e2 _ hbc, hedge_eq _ _ _ _ e0 e2 _ hac, hedge_eq _ _ _ _ e0 e1 _ hab]
  abel

private theorem triangle_chain_mem_range_boundary {a b c : ι}
    (hab : K.IsEdge a b) (hbc : K.IsEdge b c) (hac : K.IsEdge a c)
    (ht : K.IsTriangle a b c) :
    K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1) := by
  let B := LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1)
  by_cases h_ab : a = b
  · subst h_ab
    have hc_eq : K.edgeChain hbc = K.edgeChain hac := rfl
    rw [edgeChain_self, zero_add, hc_eq, sub_self]
    exact B.zero_mem
  by_cases h_bc : b = c
  · subst h_bc
    have hc_eq : K.edgeChain hab = K.edgeChain hac := rfl
    rw [edgeChain_self, add_zero, hc_eq, sub_self]
    exact B.zero_mem
  by_cases h_ac : a = c
  · subst h_ac
    have hc_eq : K.edgeChain hbc = K.edgeChain hab.symm := rfl
    rw [edgeChain_self, sub_zero, hc_eq, edgeChain_symm K hab, add_neg_cancel]
    exact B.zero_mem
  have hlt_ab : a < b ∨ b < a := lt_or_gt_of_ne h_ab
  have hlt_bc : b < c ∨ c < b := lt_or_gt_of_ne h_bc
  have hlt_ac : a < c ∨ c < a := lt_or_gt_of_ne h_ac
  rcases hlt_ab with lab | lba <;> rcases hlt_bc with lbc | lcb <;> rcases hlt_ac with lac | lca
  · exact triangle_chain_mem_range_boundary_of_lt K hab hbc hac ht lab lbc
  · exfalso; exact lt_asymm (lab.trans lbc) lca
  · have h1 := triangle_chain_mem_range_boundary_of_lt K hac hbc.symm hab ht.perm₂₁₃.perm₂₃₁ lac lcb
    have heq : K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac =
        -(K.edgeChain hac + K.edgeChain hbc.symm - K.edgeChain hab) := by
      rw [edgeChain_symm K hbc]; abel
    rw [heq]; exact B.neg_mem h1
  · have h1 := triangle_chain_mem_range_boundary_of_lt K hac.symm hab hbc.symm ht.perm₂₃₁.perm₂₃₁
      lca lab
    have heq : K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac =
        K.edgeChain hac.symm + K.edgeChain hab - K.edgeChain hbc.symm := by
      rw [edgeChain_symm K hac, edgeChain_symm K hbc]; abel
    rw [heq]; exact h1
  · have h1 := triangle_chain_mem_range_boundary_of_lt K hab.symm hac hbc ht.perm₂₁₃ lba lac
    have heq : K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac =
        -(K.edgeChain hab.symm + K.edgeChain hac - K.edgeChain hbc) := by
      rw [edgeChain_symm K hab]; abel
    rw [heq]; exact B.neg_mem h1
  · have h1 := triangle_chain_mem_range_boundary_of_lt K hbc hac.symm hab.symm ht.perm₂₃₁ lbc lca
    have heq : K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac =
        K.edgeChain hbc + K.edgeChain hac.symm - K.edgeChain hab.symm := by
      rw [edgeChain_symm K hac, edgeChain_symm K hab]; abel
    rw [heq]; exact h1
  · exfalso; exact lt_asymm (lcb.trans lba) lac
  · have h1 := triangle_chain_mem_range_boundary_of_lt K hbc.symm hab.symm hac.symm
      ht.perm₂₃₁.perm₂₁₃ lcb lba
    have heq : K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac =
        -(K.edgeChain hbc.symm + K.edgeChain hab.symm - K.edgeChain hac.symm) := by
      rw [edgeChain_symm K hbc, edgeChain_symm K hab, edgeChain_symm K hac]; abel
    rw [heq]; exact B.neg_mem h1

private theorem edgePathChain_sub_mem_range_boundary_of_step {u v : ι}
    {p q : K.EdgePath u v} (h : K.EdgePathStep p q) :
    K.edgePathChain p - K.edgePathChain q ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1) := by
  let B := LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1)
  cases h with
  | loop_del p' ha q' => simp [edgePathChain_append]
  | loop_ins p' ha q' => simp [edgePathChain_append]
  | triangle_contract p' hab hbc hac ht q' =>
    have heq : K.edgePathChain (p'.append (.cons hab (.cons hbc q'))) -
        K.edgePathChain (p'.append (.cons hac q')) =
        K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac := by
      simp only [edgePathChain_append, edgePathChain_cons]
      abel
    rw [heq]
    exact triangle_chain_mem_range_boundary K hab hbc hac ht
  | triangle_expand p' hab hbc hac ht q' =>
    have heq : K.edgePathChain (p'.append (.cons hac q')) -
        K.edgePathChain (p'.append (.cons hab (.cons hbc q'))) =
        -(K.edgeChain hab + K.edgeChain hbc - K.edgeChain hac) := by
      simp only [edgePathChain_append, edgePathChain_cons]
      abel
    rw [heq]
    exact B.neg_mem (triangle_chain_mem_range_boundary K hab hbc hac ht)

private abbrev CyclesOne : Submodule (ULift.{u} ℤ)
    (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1) :=
  LinearMap.ker (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 0)

private def cycleHomologyMap :
    CyclesOne K →ₗ[ULift.{u} ℤ]
      (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1 :=
  let C := TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)
  let e₁ : C.X 1 ≅ ModuleCat.of (ULift.{u} ℤ)
      (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 1)
  C.moduleCatHomologyClass (ChainComplex.next_nat_succ 0)
    (e₁.inv.hom ∘ₗ (CyclesOne K).subtype) fun z ↦ by
      let e₀ : C.X 0 ≅ ModuleCat.of (ULift.{u} ℤ)
          (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 0) :=
        eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 0)
      apply (ModuleCat.mono_iff_injective e₀.hom).mp inferInstance
      rw [map_zero]
      have hd := TauCeti.orderedSimplicialChainComplex_d (K := K) (ULift.{u} ℤ) 0
      have hcomp : e₁.inv ≫ C.d 1 0 ≫ e₀.hom =
          ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 0) := by
        change e₁.inv ≫ (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).d (0 + 1) 0 ≫
          e₀.hom = _
        rw [hd]
        simp [e₁, e₀]
      have hz0 : TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 0 z.val = 0 :=
          z.property
      change e₀.hom (C.d 1 0 (e₁.inv z.val)) = 0
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc,
        show (e₁.inv ≫ C.d 1 0) ≫ e₀.hom = e₁.inv ≫ C.d 1 0 ≫ e₀.hom from Category.assoc _ _ _,
        hcomp, ModuleCat.ofHom_apply]
      exact hz0

private theorem cycleHomologyMap_surjective :
    Function.Surjective (cycleHomologyMap K) := by
  let C := TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)
  let e₁ : C.X 1 ≅ ModuleCat.of (ULift.{u} ℤ)
      (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 1)
  let e₀ : C.X 0 ≅ ModuleCat.of (ULift.{u} ℤ)
      (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 0) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 0)
  rw [cycleHomologyMap]
  apply C.moduleCatHomologyClass_surjective
  intro x hx
  have h0 : TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 0 (e₁.hom x) = 0 := by
    have hd := TauCeti.orderedSimplicialChainComplex_d (K := K) (ULift.{u} ℤ) 0
    have hcomp : C.d 1 0 ≫ e₀.hom =
        e₁.hom ≫ ModuleCat.ofHom
          (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 0) := by
      change (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).d (0 + 1) 0 ≫ e₀.hom = _
      rw [hd]
      simp [e₁, e₀]
    have h1 := ConcreteCategory.congr_hom hcomp x
    simpa [hx] using h1.symm
  exact ⟨⟨e₁.hom x, h0⟩, Iso.hom_inv_id_apply e₁ x⟩

private theorem cycleHomologyMap_eq_zero_iff (z : CyclesOne K) :
    cycleHomologyMap K z = 0 ↔
      z.val ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K :=
          K) (ULift.{u} ℤ) 1) := by
  let C := TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)
  let e₁ : C.X 1 ≅ ModuleCat.of (ULift.{u} ℤ)
      (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 1)
  let e₂ : C.X (1 + 1) ≅ ModuleCat.of (ULift.{u} ℤ)
      (TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 2) :=
    eqToIso (TauCeti.orderedSimplicialChainComplex_X (ULift.{u} ℤ) 2)
  rw [cycleHomologyMap, C.moduleCatHomologyClass_eq_zero_iff _ _ _ (ChainComplex.prev ℕ 1) z]
  have hd := TauCeti.orderedSimplicialChainComplex_d (K := K) (ULift.{u} ℤ) 1
  have hcomp : C.d (1 + 1) 1 ≫ e₁.hom =
      e₂.hom ≫ ModuleCat.ofHom
        (TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1) := by
    change (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).d (1 + 1) 1 ≫ e₁.hom = _
    rw [hd]
    simp [e₁, e₂]
  have h (y : C.X (1 + 1)) :
      e₁.hom (C.d (1 + 1) 1 y) =
        TauCeti.OrderedSimplicialChain.boundary (K := K) (ULift.{u} ℤ) 1 (e₂.hom y) := by
    rw [← ModuleCat.comp_apply, hcomp, ModuleCat.comp_apply, ModuleCat.ofHom_apply]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e₂.hom y, ?_⟩
    rw [← h, hy]
    exact Iso.inv_hom_id_apply e₁ z.val
  · rintro ⟨y', hy'⟩
    refine ⟨e₂.inv y', ?_⟩
    rw [← Iso.hom_inv_id_apply e₁ (C.d (1 + 1) 1 _), h, Iso.inv_hom_id_apply, hy']
    rfl

/-- Homomorphism from `Additive (Group.Abelianization (K.EdgePathGroup v₀))` to degree-one
ordered simplicial homology sending `[p]` to the homology class of `K.edgePathChain p`. -/
def edgePathGroupToOrderedHomologyOne (v₀ : ι) :
    Additive (Group.Abelianization (K.EdgePathGroup v₀)) →+
      (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1 :=
  let toMul : K.EdgePathGroup v₀ →*
      Multiplicative ((TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1) :=
    { toFun := fun x ↦ Multiplicative.ofAdd <|
        EdgePathClass.lift
          (fun p ↦ cycleHomologyMap K ⟨K.edgePathChain p, boundary_edgePathChain_loop K p⟩)
          (fun p q hpq ↦ by
            rw [K.edgePathHomotopic_iff] at hpq
            induction hpq with
            | refl => rfl
            | tail _ hstep ih =>
              refine ih.trans ?_
              rw [← sub_eq_zero, ← map_sub, cycleHomologyMap_eq_zero_iff]
              exact edgePathChain_sub_mem_range_boundary_of_step K hstep)
          x
      map_one' := by
        rw [EdgePathGroup.one_def, EdgePathClass.id_def, EdgePathClass.lift_mk]
        change Multiplicative.ofAdd (cycleHomologyMap K 0) = 1
        simp
      map_mul' := fun x y ↦ by
        induction x, y using EdgePathClass.ind₂ with
        | hmk p q =>
          rw [EdgePathGroup.mul_def, EdgePathClass.comp_mk, EdgePathClass.lift_mk,
            EdgePathClass.lift_mk, EdgePathClass.lift_mk, ← ofAdd_add, ← map_add]
          congr 2
          apply Subtype.ext
          exact edgePathChain_append K p q }
  { toFun := fun a ↦ Multiplicative.toAdd (Group.Abelianization.lift toMul (Additive.toMul a))
    map_zero' := by simp
    map_add' := fun a b ↦ by simp [toMul_add] }

private theorem edgePathGroupToOrderedHomologyOne_mk (v₀ : ι) (p : K.EdgePath v₀ v₀) :
    K.edgePathGroupToOrderedHomologyOne v₀
      (Additive.ofMul (Group.Abelianization.of (EdgePathGroup.mk p))) =
      cycleHomologyMap K ⟨K.edgePathChain p, boundary_edgePathChain_loop K p⟩ := by
  simp [edgePathGroupToOrderedHomologyOne, EdgePathGroup.mk_def]

/-- **Simplicial Hurewicz isomorphism in degree one**: if every vertex of `K` can be joined to `v₀`
by an `EdgePath`, then `Additive (Group.Abelianization (K.EdgePathGroup v₀))` is canonically
isomorphic as an additive group to
`(TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1`. -/
def abelianizationEdgePathGroupAddEquivOrderedHomologyOne (v₀ : ι)
    (hconn : ∀ v : ι, Nonempty (K.EdgePath v₀ v)) :
    Additive (Group.Abelianization (K.EdgePathGroup v₀)) ≃+
      (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1 := by
  let A := Additive (Group.Abelianization (K.EdgePathGroup v₀))
  let rep (v : ι) : K.EdgePath v₀ v :=
    if hv : v = v₀ then hv ▸ .nil else (hconn v).some
  have hrep_v0 : rep v₀ = .nil := by simp [rep]
  let γ (v : ι) : K.EdgePathClass v₀ v := EdgePathClass.mk (rep v)
  have hγ_v0 : γ v₀ = EdgePathClass.id v₀ := by
    simp only [γ, hrep_v0, EdgePathClass.id_def]
  let edgeLoop {u v : ι} (h : K.IsEdge u v) : K.EdgePathGroup v₀ :=
    (γ u).comp ((EdgePathClass.ofEdge h).comp (γ v).inv)
  let cellPath (c : RealizationCell K 1) : K.EdgePath v₀ v₀ :=
    have hc : K.IsEdge (c.vertexEmbedding 0) (c.vertexEmbedding 1) :=
      K.isEdge_iff.mpr ⟨c.val.val, c.val.property, c.vertexEmbedding_mem 0, c.vertexEmbedding_mem 1⟩
    (rep (c.vertexEmbedding 0)).append
      ((EdgePath.single hc).append (rep (c.vertexEmbedding 1)).reverse)
  let βcell (c : RealizationCell K 1) : A :=
    Additive.ofMul (Group.Abelianization.of (EdgePathGroup.mk (cellPath c)))
  let β₀ : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1 →+ A :=
    Finsupp.liftAddHom fun c ↦
      { toFun := fun r ↦ r.down • βcell c
        map_zero' := zero_zsmul _
        map_add' := fun r s ↦ add_zsmul _ r.down s.down }
  have hβ₀_single : ∀ (c : RealizationCell K 1) (r : (ULift.{u} ℤ)),
      β₀ (Finsupp.single c r) = r.down • βcell c := by
    intro c r
    simp [β₀]
  have hcell_eq : ∀ {u v : ι} (h : K.IsEdge u v) (huv : u < v),
      EdgePathGroup.mk (cellPath (edgeCell K h huv)) = edgeLoop h := by
    intro u v h huv
    have e0 := edgeCell_vertexEmbedding_zero K h huv
    have e1 := edgeCell_vertexEmbedding_one K h huv
    rw [EdgePathGroup.mk_def]
    change EdgePathClass.mk ((rep ((edgeCell K h huv).vertexEmbedding 0)).append
      ((EdgePath.single _).append (rep ((edgeCell K h huv).vertexEmbedding 1)).reverse)) =
      (γ u).comp ((EdgePathClass.ofEdge h).comp (γ v).inv)
    have hgen : ∀ (a b : ι) (ea : a = u) (eb : b = v) (hab : K.IsEdge a b),
        EdgePathClass.mk ((rep a).append ((EdgePath.single hab).append (rep b).reverse)) =
          (γ u).comp ((EdgePathClass.ofEdge h).comp (γ v).inv) := by
      rintro _ _ rfl rfl hab
      have h_eq : EdgePathClass.ofEdge hab = EdgePathClass.ofEdge h := rfl
      rw [ ← h_eq]
      simp [EdgePathClass.comp_mk, EdgePathClass.ofEdge_def, γ]
    exact hgen _ _ e0 e1 _
  have hβ₀_edgeChain : ∀ {u v : ι} (h : K.IsEdge u v),
      β₀ (K.edgeChain h) = Additive.ofMul (Group.Abelianization.of (edgeLoop h)) := by
    intro u v h
    rcases lt_trichotomy u v with huv | rfl | hvu
    · rw [edgeChain_of_lt K h huv, hβ₀_single, show (1 : (ULift.{u} ℤ)).down = 1 from rfl,
        one_zsmul]
      dsimp only [βcell]
      rw [hcell_eq h huv]
    · rw [edgeChain_self, map_zero]
      have hid : edgeLoop h = 1 := by
        simp [edgeLoop, EdgePathGroup.one_def]
      rw [hid, map_one, ofMul_one]
    · have hneg : K.edgeChain h = - K.edgeChain h.symm := by rw [edgeChain_symm K h, neg_neg]
      rw [hneg, map_neg, edgeChain_of_lt K h.symm hvu, hβ₀_single,
        show (1 : (ULift.{u} ℤ)).down = 1 from rfl, one_zsmul]
      dsimp only [βcell]
      rw [hcell_eq h.symm hvu]
      have hinv : (edgeLoop h.symm)⁻¹ = edgeLoop h := by
        change EdgePathClass.inv ((γ v).comp ((EdgePathClass.ofEdge h.symm).comp (γ u).inv)) =
          (γ u).comp ((EdgePathClass.ofEdge h).comp (γ v).inv)
        simp [EdgePathClass.inv_comp_distrib, EdgePathClass.comp_assoc]
      rw [← ofMul_inv, ← map_inv, hinv]
  have hβ₀_boundary_two : ∀ y : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 2,
      β₀ (TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 1 y) = 0 := by
    intro y
    induction y using Finsupp.induction with
    | zero => simp
    | single_add τ r y' _ _ ih =>
      rw [map_add, map_add, ih, add_zero]
      have hr : Finsupp.single τ r = r.down • Finsupp.single τ (1 : (ULift.{u} ℤ)) := by
        ext d
        simp [Finsupp.single_apply]
        split_ifs <;> rfl
      rw [hr, map_zsmul, map_zsmul, boundary_cell_two K τ]
      simp only [map_add, map_sub, hβ₀_edgeChain]
      let x₀ := τ.vertexEmbedding 0
      let x₁ := τ.vertexEmbedding 1
      let x₂ := τ.vertexEmbedding 2
      have hx₀₁ : K.IsEdge x₀ x₁ :=
          K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 0,
        τ.vertexEmbedding_mem 1⟩
      have hx₁₂ : K.IsEdge x₁ x₂ :=
          K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 1,
        τ.vertexEmbedding_mem 2⟩
      have hx₀₂ : K.IsEdge x₀ x₂ :=
          K.isEdge_iff.mpr ⟨τ.val.val, τ.val.property, τ.vertexEmbedding_mem 0,
        τ.vertexEmbedding_mem 2⟩
      have htri : K.IsTriangle x₀ x₁ x₂ := K.isTriangle_iff.mpr ⟨τ.val.val, τ.val.property,
        τ.vertexEmbedding_mem 0, τ.vertexEmbedding_mem 1, τ.vertexEmbedding_mem 2⟩
      have hprod : edgeLoop hx₀₁ * edgeLoop hx₁₂ = edgeLoop hx₀₂ := by
        change ((γ x₀).comp ((EdgePathClass.ofEdge hx₀₁).comp (γ x₁).inv)).comp
          ((γ x₁).comp ((EdgePathClass.ofEdge hx₁₂).comp (γ x₂).inv)) =
          (γ x₀).comp ((EdgePathClass.ofEdge hx₀₂).comp (γ x₂).inv)
        simp only [EdgePathClass.comp_assoc]
        rw [← EdgePathClass.comp_assoc (γ x₁).inv (γ x₁), EdgePathClass.inv_comp,
          EdgePathClass.id_comp, ← EdgePathClass.comp_assoc (EdgePathClass.ofEdge hx₀₁),
          EdgePathClass.ofEdge_comp_ofEdge hx₀₁ hx₁₂ hx₀₂ htri]
      have hab_zero :
          Additive.ofMul (Group.Abelianization.of (edgeLoop hx₁₂)) -
            Additive.ofMul (Group.Abelianization.of (edgeLoop hx₀₂)) +
            Additive.ofMul (Group.Abelianization.of (edgeLoop hx₀₁)) = 0 := by
        rw [← hprod, map_mul, ofMul_mul]
        abel
      rw [hab_zero, smul_zero]
  have hsurj := cycleHomologyMap_surjective K
  let β_fun (h : (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1) : A :=
    β₀ (hsurj h).choose.val
  have hβ_eq : ∀ (z : CyclesOne K)
      (h : (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1),
      cycleHomologyMap K z = h → β_fun h = β₀ z.val := by
    intro z h hzh
    dsimp only [β_fun]
    have hdiff : cycleHomologyMap K ((hsurj h).choose - z) = 0 := by
      rw [map_sub, (hsurj h).choose_spec, hzh, sub_self]
    obtain ⟨y, hy⟩ := (cycleHomologyMap_eq_zero_iff K _).mp hdiff
    have hsub : β₀ ((hsurj h).choose.val - z.val) = 0 := by
      change β₀ (((hsurj h).choose - z).val) = 0
      rw [← hy]
      exact hβ₀_boundary_two y
    exact sub_eq_zero.mp (by rwa [← map_sub])
  let β : (TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1 →+ A :=
    { toFun := β_fun
      map_zero' := (hβ_eq 0 0 (map_zero _)).trans (map_zero β₀)
      map_add' := fun h₁ h₂ ↦ by
        obtain ⟨z₁, rfl⟩ := hsurj h₁
        obtain ⟨z₂, rfl⟩ := hsurj h₂
        rw [hβ_eq z₁ _ rfl, hβ_eq z₂ _ rfl, hβ_eq (z₁ + z₂) _ (map_add _ _ _)]
        exact map_add β₀ z₁.val z₂.val }
  have hβ_apply : ∀ z : CyclesOne K, β (cycleHomologyMap K z) = β₀ z.val :=
    fun z ↦ hβ_eq z _ rfl
  have hβ₀_path : ∀ {u v : ι} (p : K.EdgePath u v),
      β₀ (K.edgePathChain p) =
        Additive.ofMul
          (Group.Abelianization.of ((γ u).comp ((EdgePathClass.mk p).comp (γ v).inv))) := by
    intro u v p
    induction p with
    | @nil u' =>
      rw [edgePathChain_nil, map_zero]
      have hid : (γ u').comp ((EdgePathClass.mk .nil).comp (γ u').inv) = 1 := by
        rw [← EdgePathClass.id_def, EdgePathClass.id_comp, EdgePathClass.comp_inv]
        rfl
      rw [hid, map_one, ofMul_one]
    | @cons a b w h p ih =>
      rw [edgePathChain_cons, map_add, hβ₀_edgeChain, ih, ← ofMul_mul, ← map_mul]
      congr 1
      rw [EdgePathGroup.mul_def, EdgePathClass.mk_cons]
      dsimp only [edgeLoop]
      simp only [EdgePathClass.comp_assoc]
      rw [← EdgePathClass.comp_assoc (γ b).inv (γ b), EdgePathClass.inv_comp,
        EdgePathClass.id_comp]
  have hleft : Function.LeftInverse β (K.edgePathGroupToOrderedHomologyOne v₀) := by
    let φ_mul : Group.Abelianization (K.EdgePathGroup v₀) →*
        Group.Abelianization (K.EdgePathGroup v₀) :=
      { toFun := fun g ↦ Additive.toMul
          (β (K.edgePathGroupToOrderedHomologyOne v₀ (Additive.ofMul g)))
        map_one' := by simp
        map_mul' := fun g₁ g₂ ↦ by
          rw [ofMul_mul, map_add, map_add, toMul_add] }
    have hφ_id : φ_mul = MonoidHom.id _ := by
      apply Group.Abelianization.hom_ext
      ext x
      induction x using EdgePathClass.ind with
      | hmk p =>
        dsimp only [MonoidHom.comp_apply, MonoidHom.id_apply, φ_mul, MonoidHom.coe_mk,
          OneHom.coe_mk]
        rw [← EdgePathGroup.mk_def p, edgePathGroupToOrderedHomologyOne_mk, hβ_apply,
          hβ₀_path, hγ_v0, EdgePathClass.inv_id, EdgePathClass.comp_id, EdgePathClass.id_comp,
          EdgePathGroup.mk_def, toMul_ofMul]
    intro a
    obtain ⟨g, rfl⟩ := Additive.ofMul.surjective a
    exact Additive.toMul.injective (by simpa [φ_mul] using DFunLike.congr_fun hφ_id g)
  have hright : Function.RightInverse β (K.edgePathGroupToOrderedHomologyOne v₀) := by
    intro h
    obtain ⟨z, rfl⟩ := hsurj h
    rw [hβ_apply]
    let Φ : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 0 →ₗ[(ULift.{u} ℤ)]
        TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1 :=
      Finsupp.linearCombination (ULift.{u} ℤ)
        fun d ↦ K.edgePathChain (rep (d.vertexEmbedding 0))
    let ψ : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1 →ₗ[(ULift.{u} ℤ)]
        TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1 :=
      Finsupp.linearCombination (ULift.{u} ℤ) fun c ↦ K.edgePathChain (cellPath c)
    have hψ_id : ψ + Φ ∘ₗ TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 =
        LinearMap.id := by
      refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
      simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply,
        Finsupp.lsingle_apply, LinearMap.id_apply]
      have hψc : ψ (Finsupp.single c 1) = K.edgePathChain (cellPath c) := by
        simp [ψ]
      have hlt_c : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
        c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
      have hc_edge : K.IsEdge (c.vertexEmbedding 0) (c.vertexEmbedding 1) :=
        K.isEdge_iff.mpr ⟨c.val.val, c.val.property, c.vertexEmbedding_mem 0,
            c.vertexEmbedding_mem 1⟩
      have hcell_eq_c : edgeCell K hc_edge hlt_c = c := by
        apply RealizationCell.ext
        rw [← c.image_vertexEmbedding]
        ext w
        change w ∈ ({c.vertexEmbedding 0, c.vertexEmbedding 1} : Finset ι) ↔ _
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
        · rintro ⟨⟨_ | _ | i, hi⟩, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · omega
      have hchain_c : K.edgeChain hc_edge = Finsupp.single c 1 := by
        rw [edgeChain_of_lt K hc_edge hlt_c, hcell_eq_c]
      have hpath_c : K.edgePathChain (cellPath c) =
          K.edgePathChain (rep (c.vertexEmbedding 0)) + Finsupp.single c 1 -
            K.edgePathChain (rep (c.vertexEmbedding 1)) := by
        simp only [cellPath, edgePathChain_append, edgePathChain_single, edgePathChain_reverse,
          hchain_c]
        abel
      have hb_c : TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 (Finsupp.single c 1) =
          Finsupp.single (RealizationCell.vertex K (c.vertexEmbedding 1)) 1 -
            Finsupp.single (RealizationCell.vertex K (c.vertexEmbedding 0)) 1 := by
        rw [← hchain_c, boundary_edgeChain]
      have hΦ_v : ∀ w : ι, Φ (Finsupp.single (RealizationCell.vertex K w) 1) =
          K.edgePathChain (rep w) := by
        intro w
        simp only [Φ, Finsupp.linearCombination_single, one_smul]
        rw [RealizationCell.vertexEmbedding_vertex]
      rw [hψc, hpath_c, hb_c, map_sub, hΦ_v, hΦ_v]
      abel
    have hψ_ker : ∀ w : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1,
        TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 (ψ w) = 0 := by
      classical
      intro w
      induction w using Finsupp.induction with
      | zero => simp
      | single_add c r w' _ _ ih =>
        rw [map_add, map_add, ih, add_zero]
        have hr : Finsupp.single c r = r • Finsupp.single c 1 := by simp
        rw [hr, map_smul, map_smul]
        have hψc : ψ (Finsupp.single c 1) = K.edgePathChain (cellPath c) := by simp [ψ]
        rw [hψc, boundary_edgePathChain_loop, smul_zero]
    have hα_β₀ : ∀ w : TauCeti.OrderedSimplicialChain K (ULift.{u} ℤ) 1,
        K.edgePathGroupToOrderedHomologyOne v₀ (β₀ w) =
          cycleHomologyMap K ⟨ψ w, hψ_ker w⟩ := by
      classical
      intro w
      induction w using Finsupp.induction with
      | zero =>
        rw [map_zero, map_zero]
        exact (map_zero (cycleHomologyMap K)).symm
      | single_add c r w' _ _ ih =>
        rw [map_add, map_add, ih, hβ₀_single, map_zsmul, edgePathGroupToOrderedHomologyOne_mk]
        have hlin : cycleHomologyMap K
            ⟨ψ (Finsupp.single c r + w'), hψ_ker (Finsupp.single c r + w')⟩ =
            r.down • cycleHomologyMap K ⟨K.edgePathChain (cellPath c),
              boundary_edgePathChain_loop K (cellPath c)⟩ +
              cycleHomologyMap K ⟨ψ w', hψ_ker w'⟩ := by
          have hr : ψ (Finsupp.single c r) = r.down • K.edgePathChain (cellPath c) := by
            have h1 : Finsupp.single c r = r • Finsupp.single c (1 : (ULift.{u} ℤ)) := by simp
            rw [h1, map_smul]
            have h2 : ψ (Finsupp.single c 1) = K.edgePathChain (cellPath c) := by simp [ψ]
            rw [h2]
            ext d
            rfl
          rw [← map_zsmul, ← map_add]
          congr 1
          apply Subtype.ext
          simp [map_add, hr]
        exact hlin.symm
    rw [hα_β₀ z.val]
    congr 1
    apply Subtype.ext
    dsimp only
    have hz0 : TauCeti.OrderedSimplicialChain.boundary (ULift.{u} ℤ) 0 z.val = 0 := z.property
    have h_app := LinearMap.congr_fun hψ_id z.val
    simpa [hz0] using h_app
  exact
    { toFun := K.edgePathGroupToOrderedHomologyOne v₀
      invFun := β
      left_inv := hleft
      right_inv := hright
      map_add' := (K.edgePathGroupToOrderedHomologyOne v₀).map_add }

end LinearOrder

/-- **Topological Hurewicz isomorphism in degree one for simplicial realizations**: for any
abstract simplicial complex `K` on an arbitrary vertex type `ι : Type u` whose weak geometric
realization `Realization K` is path-connected, the abelianization of
`FundamentalGroup (Realization K) (vertex K v₀)` is isomorphic as an additive group to the first
singular homology group `H₁(Realization K; ULift.{u} ℤ)`. -/
def abelianizationFundamentalGroupAddEquivSingularHomologyOne {ι : Type u}
    (K : AbstractSimplicialComplex ι) [PathConnectedSpace (Realization K)] (v₀ : ι) :
    Additive (Group.Abelianization (FundamentalGroup (Realization K) (vertex K v₀))) ≃+
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of (Realization K))) := by
  let _ : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  have hconn : ∀ v : ι, Nonempty (K.EdgePath v₀ v) :=
    K.nonempty_edgePath_of_pathConnectedSpace_realization v₀
  let e₁ : Additive (Group.Abelianization (FundamentalGroup (Realization K) (vertex K v₀))) ≃+
      Additive (Group.Abelianization (K.EdgePathGroup v₀)) :=
    MulEquiv.toAdditive
      (MulEquiv.abelianizationCongr (K.edgePathGroupMulEquivFundamentalGroup v₀).symm)
  let e₂ := K.abelianizationEdgePathGroupAddEquivOrderedHomologyOne v₀ hconn
  let e₃ : ((TauCeti.orderedSimplicialChainComplex K (ULift.{u} ℤ)).homology 1) ≃+
      (((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} (ULift.{u} ℤ)) 1).obj
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of (Realization K))) :=
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology K (ULift.{u} ℤ) 1).toLinearEquiv
      |>.toAddEquiv
  exact (e₁.trans e₂).trans e₃

end AbstractSimplicialComplex
