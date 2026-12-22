/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphFactor.FractionalMatching
public import PaperLib.Combinatorics.SimpleGraph.FactorCritical
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import PaperLib.Combinatorics.GraphFactor.ParityFactor
import PaperLib.Optimization.IntegerProgramming.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# Fractional Graph Factors and $ID$-Factor-Critical Graphs

This module develops fractional $(g, f)$-factors, fractional $[a, b]$-factors, fractional
$[a, b]$-deleted graphs, $ID$-factor-critical graphs, Anstee's fractional $(g, f)$-factor
characterization, and Tutte's fractional $1$-factor theorem on simple graphs.

## Main declarations

- `SimpleGraph.IsIDFactorCritical`, `SimpleGraph.isIDFactorCritical_def`,
  `SimpleGraph.isIDFactorCritical_iff`, `SimpleGraph.IsIDFactorCritical.mono`,
  `SimpleGraph.Iso.isIDFactorCritical_iff`,
  `SimpleGraph.IsIDFactorCritical.isFactorCritical_of_odd_card`,
  `SimpleGraph.isIDFactorCritical_iff_forall_indepSet_oddComponents_le`: $ID$-factor-critical
  graphs and their Tutte-type deleted-component characterization.
- `SimpleGraph.IsFractionalGFFactor`, `SimpleGraph.HasFractionalGFFactor`,
  `SimpleGraph.HasFractionalABFactor`, `SimpleGraph.IsFractionalABDeleted`: fractional
  $(g, f)$-factors, fractional $[a, b]$-factors, fractional $[a, b]$-deleted graphs, monotonicity,
  isomorphism invariance, and complete-graph sufficiency.
- `SimpleGraph.hasFractionalGFFactor_iff_forall_disjoint_finset`,
  `SimpleGraph.hasFractionalABFactor_iff_forall_disjoint_finset`,
  `SimpleGraph.hasFractionalABFactor_one_one_iff_hasFractionalPerfectMatching`,
  `SimpleGraph.hasFractionalABFactor_one_one_iff_forall_isolatedVertsCard_le`,
  `SimpleGraph.hasFractionalABFactor_one_one_iff_forall_isolated_le`: Anstee's fractional
  $(g, f)$-factor theorem via linear programming duality and the `[1, 1]` specialization derived
  directly from `SimpleGraph.HasFractionalPerfectMatching`.
- Concrete positive and negative witnesses on `Fin 3`, `Fin 4`, and `SimpleGraph.pathGraph`:
  `SimpleGraph.hasFractionalABFactor_top_fin_three`,
  `SimpleGraph.not_hasFractionalABFactor_one_pathGraph_three`,
  `SimpleGraph.isIDFactorCritical_top_fin_four`,
  `SimpleGraph.not_isIDFactorCritical_pathGraph_four`,
  `SimpleGraph.isFractionalABDeleted_one_one_top_fin_four`.

## References

* Tingyan Ma, Ligong Wang, *Distance spectral conditions for $ID$-factor-critical and fractional
  $[a, b]$-factor of graphs*, arXiv:2310.19259 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section IDFactorCritical

variable {V W : Type*}

/-- A graph `G` is **$ID$-factor-critical** if deleting any independent set `I` whose cardinality
has the same parity as `Nat.card V` leaves an induced subgraph `G.induce Iᶜ` admitting a perfect
matching. -/
def IsIDFactorCritical (G : SimpleGraph V) : Prop :=
  ∀ I : Set V, G.IsIndepSet I → (Even I.ncard ↔ Even (Nat.card V)) →
    ∃ M : (G.induce Iᶜ).Subgraph, M.IsPerfectMatching

/-- Definitional equality for `SimpleGraph.IsIDFactorCritical`. -/
theorem isIDFactorCritical_def (G : SimpleGraph V) :
    G.IsIDFactorCritical = ∀ I : Set V, G.IsIndepSet I → (Even I.ncard ↔ Even (Nat.card V)) →
      ∃ M : (G.induce Iᶜ).Subgraph, M.IsPerfectMatching := by
  rfl

@[simp, grind =]
theorem isIDFactorCritical_iff {G : SimpleGraph V} :
    G.IsIDFactorCritical ↔ ∀ I : Set V, G.IsIndepSet I → (Even I.ncard ↔ Even (Nat.card V)) →
      ∃ M : (G.induce Iᶜ).Subgraph, M.IsPerfectMatching := Iff.rfl

private theorem exists_isPerfectMatching_of_iso {α β : Type*}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : H₁ ≃g H₂)
    (h : ∃ M : H₁.Subgraph, M.IsPerfectMatching) :
    ∃ M : H₂.Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M.map e.toHom, (Subgraph.Iso.isMatching_map e).mpr hM.1, fun w ↦ ?_⟩
  exact ⟨e.symm w, hM.2 (e.symm w), e.apply_symm_apply w⟩

/-- Monotonicity of `SimpleGraph.IsIDFactorCritical` under adding edges on the same vertex type.
-/
theorem IsIDFactorCritical.mono {G G' : SimpleGraph V}
    (h : G.IsIDFactorCritical) (hGG' : G ≤ G') : G'.IsIDFactorCritical := by
  intro I hI hpar
  have hIG : G.IsIndepSet I := fun x hx y hy hne hadj ↦ hI hx hy hne (hGG' hadj)
  obtain ⟨M, hM⟩ := h I hIG hpar
  have hle : G.induce Iᶜ ≤ G'.induce Iᶜ := fun _ _ hadj ↦ hGG' hadj
  refine ⟨M.map (SimpleGraph.Hom.ofLE hle), hM.1.map_ofLE hle, fun v ↦ ?_⟩
  simp only [Subgraph.map_verts, Hom.coe_ofLE, id_eq, Set.image_id']
  exact hM.2 v

private def induceComplSetIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') (I' : Set W) :
    G.induce (e ⁻¹' I')ᶜ ≃g G'.induce I'ᶜ where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using h)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  map_rel_iff' := e.map_rel_iff

private theorem isIDFactorCritical_of_iso {α β : Type*} {H₁ : SimpleGraph α} {H₂ : SimpleGraph β}
    (f : H₁ ≃g H₂) (hH₁ : H₁.IsIDFactorCritical) : H₂.IsIDFactorCritical := by
  intro I₂ hI₂ hpar₂
  let I₁ : Set α := f ⁻¹' I₂
  have hI₁ : H₁.IsIndepSet I₁ := fun x hx y hy hne hadj ↦
    hI₂ hx hy (f.injective.ne hne) (f.map_rel_iff.mpr hadj)
  have himg : f '' I₁ = I₂ := Set.image_preimage_eq I₂ f.surjective
  have hnc : I₁.ncard = I₂.ncard := by
    rw [← Set.ncard_image_of_injective I₁ f.injective, himg]
  have hcard : Nat.card α = Nat.card β := Nat.card_congr f.toEquiv
  rw [← hnc, ← hcard] at hpar₂
  exact exists_isPerfectMatching_of_iso (induceComplSetIso f I₂) (hH₁ I₁ hI₁ hpar₂)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsIDFactorCritical`. -/
theorem Iso.isIDFactorCritical_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G') :
    G.IsIDFactorCritical ↔ G'.IsIDFactorCritical :=
  ⟨fun h ↦ isIDFactorCritical_of_iso e h, fun h ↦ isIDFactorCritical_of_iso e.symm h⟩

/-- Every $ID$-factor-critical graph of odd order is factor-critical. -/
theorem IsIDFactorCritical.isFactorCritical_of_odd_card {G : SimpleGraph V}
    (hodd : Odd (Nat.card V)) (h : G.IsIDFactorCritical) : G.IsFactorCritical := by
  intro v
  refine h {v} (Set.pairwise_singleton _ _) ?_
  have hnot : ¬ Even (Nat.card V) := Nat.not_even_iff_odd.mpr hodd
  simp [hnot]

private def deleteVertsInduceComplIso (G : SimpleGraph V) (I S : Set V) :
    ((⊤ : (G.induce Iᶜ).Subgraph).deleteVerts {x : (Iᶜ : Set V) | x.val ∈ S}).coe ≃g
      ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.val.val, ⟨Set.mem_univ _, fun h ↦ h.elim x.val.property
        (fun hs ↦ x.property.2 hs)⟩⟩
      invFun := fun y ↦
        ⟨⟨y.val, fun hi ↦ y.property.2 (Or.inl hi)⟩, ⟨Set.mem_univ _, fun hs ↦ y.property.2
            (Or.inr hs)⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  map_rel_iff' := by
    intro a b
    have h1 : ((⊤ : (G.induce Iᶜ).Subgraph).deleteVerts {x : (Iᶜ : Set V) | x.val ∈ S}).coe.Adj
        a b ↔ G.Adj a.val.val b.val.val := by
      change ((⊤ : (G.induce Iᶜ).Subgraph).deleteVerts _).Adj a.val b.val ↔
          G.Adj a.val.val b.val.val
      rw [Subgraph.deleteVerts_adj]
      exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _, a.property.2, Set.mem_univ _,
          b.property.2, h⟩⟩
    have h2 : ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).coe.Adj
        ⟨a.val.val, ⟨Set.mem_univ _, fun h ↦ h.elim a.val.property (fun hs ↦ a.property.2 hs)⟩⟩
        ⟨b.val.val, ⟨Set.mem_univ _, fun h ↦ h.elim b.val.property (fun hs ↦ b.property.2 hs)⟩⟩ ↔
        G.Adj a.val.val b.val.val := by
      change ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).Adj _ _ ↔ G.Adj a.val.val b.val.val
      rw [Subgraph.deleteVerts_adj]
      exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h, fun h ↦ ⟨Set.mem_univ _,
        fun hmem ↦ hmem.elim a.val.property (fun hs ↦ a.property.2 hs),
        Set.mem_univ _, fun hmem ↦ hmem.elim b.val.property (fun hs ↦ b.property.2 hs), h⟩⟩
    exact h2.trans h1.symm

private theorem supp_connectedComponentEquiv {α β : Type*}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : H₁ ≃g H₂) (C : H₁.ConnectedComponent) :
    (e.connectedComponentEquiv C).supp = e '' C.supp := by
  ext y
  obtain ⟨x, rfl⟩ := e.surjective y
  simp only [ConnectedComponent.mem_supp_iff, Set.mem_image, e.apply_eq_iff_eq]
  change H₂.connectedComponentMk (e x) = e.connectedComponentEquiv C ↔ ∃ z, _
  have hmk : H₂.connectedComponentMk (e x) =
      e.connectedComponentEquiv (H₁.connectedComponentMk x) := rfl
  rw [hmk, e.connectedComponentEquiv.apply_eq_iff_eq]
  exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨_, hz, hzx⟩ ↦ hzx ▸ hz⟩

private theorem ncard_oddComponents_eq_of_iso {α β : Type*}
    {H₁ : SimpleGraph α} {H₂ : SimpleGraph β} (e : H₁ ≃g H₂) :
    H₁.oddComponents.ncard = H₂.oddComponents.ncard := by
  have hmem : ∀ C : H₁.ConnectedComponent,
      e.connectedComponentEquiv C ∈ H₂.oddComponents ↔ C ∈ H₁.oddComponents := fun C ↦ by
    change Odd (e.connectedComponentEquiv C).supp.ncard ↔ Odd C.supp.ncard
    rw [supp_connectedComponentEquiv e C, Set.ncard_image_of_injective _ e.injective]
  have himg : e.connectedComponentEquiv '' H₁.oddComponents = H₂.oddComponents := by
    ext C₂
    obtain ⟨C₁, rfl⟩ := e.connectedComponentEquiv.surjective C₂
    rw [e.connectedComponentEquiv.injective.mem_set_image]
    exact (hmem C₁).symm
  rw [← himg, Set.ncard_image_of_injective _ e.connectedComponentEquiv.injective]

/-- **Tutte-type characterization of $ID$-factor-critical graphs**: a finite graph `G` is
$ID$-factor-critical if and only if deleting any independent set `I` of the same cardinality
parity as `V` together with any disjoint vertex subset `S` leaves at most `S.ncard` odd
connected components. -/
theorem isIDFactorCritical_iff_forall_indepSet_oddComponents_le [Finite V] (G : SimpleGraph V) :
    G.IsIDFactorCritical ↔ ∀ I S : Set V, G.IsIndepSet I → (Even I.ncard ↔ Even (Nat.card V)) →
      Disjoint I S →
      ((⊤ : G.Subgraph).deleteVerts (I ∪ S)).coe.oddComponents.ncard ≤ S.ncard := by
  constructor
  · intro hG I S hI hpar hdisj
    have hpm := hG I hI hpar
    have hno := (SimpleGraph.tutte.mp hpm) {x : (Iᶜ : Set V) | x.val ∈ S}
    simp only [IsTutteViolator, not_lt] at hno
    let S' : Set (Iᶜ : Set V) := {x | x.val ∈ S}
    have hncS : S'.ncard = S.ncard := by
      have himg : Subtype.val '' S' = S := by
        ext v
        refine ⟨fun ⟨x, hx, hxv⟩ ↦ hxv ▸ hx,
          fun hv ↦ ⟨⟨v, Set.disjoint_right.mp hdisj hv⟩, hv, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    rw [ncard_oddComponents_eq_of_iso (deleteVertsInduceComplIso G I S)] at hno
    exact hncS ▸ hno
  · intro hcond I hI hpar
    refine SimpleGraph.tutte.mpr fun U hviol ↦ ?_
    let S : Set V := Subtype.val '' U
    have hdisj : Disjoint I S :=
        Set.disjoint_left.mpr fun v hvI ⟨x, _, hxv⟩ ↦ x.property (hxv ▸ hvI)
    have hUeq : {x : (Iᶜ : Set V) | x.val ∈ S} = U := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hncS : S.ncard = U.ncard := Set.ncard_image_of_injective U Subtype.val_injective
    have hle := hcond I S hI hpar hdisj
    rw [← ncard_oddComponents_eq_of_iso (deleteVertsInduceComplIso G I S), hUeq, hncS] at hle
    exact (not_le_of_gt hviol) hle

end IDFactorCritical

section FractionalFactors

variable {V W : Type*}

/-- A weighting `h : Sym2 V → ℝ` is a **fractional `(g, f)`-factor** of `G` if `0 ≤ h e ≤ 1` for
all `e`, `h e = 0` outside `G.edgeSet`, and every vertex `v` has incident weight sum in
`[g v, f v]`. -/
def IsFractionalGFFactor (G : SimpleGraph V) (g f : V → ℝ) (h : Sym2 V → ℝ) : Prop :=
  (∀ e, 0 ≤ h e ∧ h e ≤ 1) ∧ (∀ e ∉ G.edgeSet, h e = 0) ∧
    ∀ v : V, g v ≤ (∑ᶠ e ∈ G.incidenceSet v, h e) ∧ (∑ᶠ e ∈ G.incidenceSet v, h e) ≤ f v

/-- Definitional equality for `SimpleGraph.IsFractionalGFFactor`. -/
theorem isFractionalGFFactor_def (G : SimpleGraph V) (g f : V → ℝ) (h : Sym2 V → ℝ) :
    G.IsFractionalGFFactor g f h = ((∀ e, 0 ≤ h e ∧ h e ≤ 1) ∧ (∀ e ∉ G.edgeSet, h e = 0) ∧
      ∀ v : V, g v ≤ (∑ᶠ e ∈ G.incidenceSet v, h e) ∧ (∑ᶠ e ∈ G.incidenceSet v, h e) ≤ f v) := by
  rfl

@[simp, grind =]
theorem isFractionalGFFactor_iff {G : SimpleGraph V} {g f : V → ℝ} {h : Sym2 V → ℝ} :
    G.IsFractionalGFFactor g f h ↔ (∀ e, 0 ≤ h e ∧ h e ≤ 1) ∧ (∀ e ∉ G.edgeSet, h e = 0) ∧
      ∀ v : V, g v ≤ (∑ᶠ e ∈ G.incidenceSet v, h e) ∧ (∑ᶠ e ∈ G.incidenceSet v, h e) ≤ f v :=
  Iff.rfl

/-- Lower incident-weight bound at a vertex for a fractional `(g, f)`-factor. -/
theorem IsFractionalGFFactor.sum_incidence_ge {G : SimpleGraph V} {g f : V → ℝ} {h : Sym2 V → ℝ}
    (hh : G.IsFractionalGFFactor g f h) (v : V) : g v ≤ ∑ᶠ e ∈ G.incidenceSet v, h e :=
  (hh.2.2 v).1

/-- Upper incident-weight bound at a vertex for a fractional `(g, f)`-factor. -/
theorem IsFractionalGFFactor.sum_incidence_le {G : SimpleGraph V} {g f : V → ℝ} {h : Sym2 V → ℝ}
    (hh : G.IsFractionalGFFactor g f h) (v : V) : (∑ᶠ e ∈ G.incidenceSet v, h e) ≤ f v :=
  (hh.2.2 v).2

/-- Monotonicity of `SimpleGraph.IsFractionalGFFactor` under adding edges on `V`. -/
theorem IsFractionalGFFactor.mono {G G' : SimpleGraph V} {g f : V → ℝ} {h : Sym2 V → ℝ}
    (hh : G.IsFractionalGFFactor g f h) (hGG' : G ≤ G') : G'.IsFractionalGFFactor g f h := by
  refine ⟨hh.1, fun e he ↦ hh.2.1 e fun heG ↦ he (edgeSet_mono hGG' heG), fun v ↦ ?_⟩
  have hsupp : G'.incidenceSet v ∩ Function.support h = G.incidenceSet v ∩ Function.support h := by
    ext e
    simp only [Set.mem_inter_iff, incidenceSet, Set.mem_ofPred_eq, Function.mem_support, ne_eq]
    constructor
    · rintro ⟨⟨_, hv⟩, hne⟩
      refine ⟨⟨?_, hv⟩, hne⟩
      by_contra hnot
      exact hne (hh.2.1 e hnot)
    · rintro ⟨⟨heG, hv⟩, hne⟩
      exact ⟨⟨edgeSet_mono hGG' heG, hv⟩, hne⟩
  have heq : ∑ᶠ e ∈ G'.incidenceSet v, h e = ∑ᶠ e ∈ G.incidenceSet v, h e := by
    rw [← finsum_mem_inter_support, hsupp, finsum_mem_inter_support]
  rw [heq]
  exact hh.2.2 v

/-- Finite-graph `Finset` characterization of `SimpleGraph.IsFractionalGFFactor`. -/
theorem isFractionalGFFactor_iff_finset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Fintype G.edgeSet] {g f : V → ℝ} {h : Sym2 V → ℝ} :
    G.IsFractionalGFFactor g f h ↔
      (∀ e, 0 ≤ h e ∧ h e ≤ 1) ∧ (∀ e ∉ G.edgeFinset, h e = 0) ∧
        ∀ v : V, g v ≤ (∑ e ∈ G.incidenceFinset v, h e) ∧
          (∑ e ∈ G.incidenceFinset v, h e) ≤ f v := by
  simp only [isFractionalGFFactor_iff]
  refine and_congr_right fun _ ↦ and_congr ?_ (forall_congr' fun v ↦ ?_)
  · simp_rw [mem_edgeFinset]
  · have hsum : ∑ᶠ e ∈ G.incidenceSet v, h e = ∑ e ∈ G.incidenceFinset v, h e := by
      rw [← G.coe_incidenceFinset v, finsum_mem_coe_finset]
    rw [hsum]

/-- A graph `G` **has a fractional `(g, f)`-factor** if there exists a fractional `(g, f)`-factor
`h : Sym2 V → ℝ`. -/
def HasFractionalGFFactor (G : SimpleGraph V) (g f : V → ℝ) : Prop :=
  ∃ h : Sym2 V → ℝ, G.IsFractionalGFFactor g f h

/-- Definitional equality for `SimpleGraph.HasFractionalGFFactor`. -/
theorem hasFractionalGFFactor_def (G : SimpleGraph V) (g f : V → ℝ) :
    G.HasFractionalGFFactor g f = ∃ h : Sym2 V → ℝ, G.IsFractionalGFFactor g f h := by
  rfl

@[simp, grind =]
theorem hasFractionalGFFactor_iff {G : SimpleGraph V} {g f : V → ℝ} :
    G.HasFractionalGFFactor g f ↔ ∃ h : Sym2 V → ℝ, G.IsFractionalGFFactor g f h := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasFractionalGFFactor` under adding edges on `V`. -/
theorem HasFractionalGFFactor.mono {G G' : SimpleGraph V} {g f : V → ℝ}
    (h : G.HasFractionalGFFactor g f) (hGG' : G ≤ G') : G'.HasFractionalGFFactor g f :=
  let ⟨w, hw⟩ := h; ⟨w, hw.mono hGG'⟩

private theorem isFractionalGFFactor_congr {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {g f : V → ℝ} {h : Sym2 V → ℝ} (hh : G.IsFractionalGFFactor g f h) :
    G'.IsFractionalGFFactor (g ∘ e.symm) (f ∘ e.symm) (fun x ↦ h (x.map e.symm)) := by
  refine ⟨fun x ↦ hh.1 _, fun x hx ↦ hh.2.1 _ fun hmem ↦ hx ?_, fun w ↦ ?_⟩
  · have hmem' : (x.map e.symm).map e ∈ G'.edgeSet := e.map_mem_edgeSet_iff.mpr hmem
    simpa [Sym2.map_map] using hmem'
  · have hbij : Set.BijOn (Sym2.map e.symm) (G'.incidenceSet w) (G.incidenceSet (e.symm w)) := by
      refine ⟨fun x hx ↦ ?_, fun x _ y _ hxy ↦ Sym2.map.injective e.symm.injective hxy, ?_⟩
      · refine ⟨e.symm.map_mem_edgeSet_iff.mpr hx.1, Sym2.mem_map.mpr ⟨w, hx.2, rfl⟩⟩
      · intro y hy
        refine ⟨y.map e, ⟨e.map_mem_edgeSet_iff.mpr hy.1, ?_⟩, by simp [Sym2.map_map]⟩
        exact Sym2.mem_map.mpr ⟨e.symm w, hy.2, e.apply_symm_apply w⟩
    have hsum : ∑ᶠ x ∈ G'.incidenceSet w, h (x.map e.symm) =
        ∑ᶠ y ∈ G.incidenceSet (e.symm w), h y :=
      finsum_mem_eq_of_bijOn (Sym2.map e.symm) hbij fun _ _ ↦ rfl
    rw [hsum]
    exact hh.2.2 (e.symm w)

/-- Graph isomorphisms preserve and reflect the existence of a fractional `(g, f)`-factor. -/
theorem Iso.hasFractionalGFFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {g f : V → ℝ} :
    G.HasFractionalGFFactor g f ↔ G'.HasFractionalGFFactor (g ∘ e.symm) (f ∘ e.symm) := by
  constructor
  · rintro ⟨h, hh⟩; exact ⟨_, isFractionalGFFactor_congr e hh⟩
  · rintro ⟨h', hh'⟩
    have hh := isFractionalGFFactor_congr e.symm hh'
    have hg : (g ∘ e.symm) ∘ e.symm.symm = g := funext fun v ↦ by simp
    have hf : (f ∘ e.symm) ∘ e.symm.symm = f := funext fun v ↦ by simp
    rw [hg, hf] at hh
    exact ⟨_, hh⟩

/-- A graph `G` **has a fractional `[a, b]`-factor** if it has a fractional `(g, f)`-factor with
constant lower bound `a` and constant upper bound `b`. -/
def HasFractionalABFactor (G : SimpleGraph V) (a b : ℕ) : Prop :=
  G.HasFractionalGFFactor (fun _ ↦ (a : ℝ)) (fun _ ↦ (b : ℝ))

/-- Definitional equality for `SimpleGraph.HasFractionalABFactor`. -/
theorem hasFractionalABFactor_def (G : SimpleGraph V) (a b : ℕ) :
    G.HasFractionalABFactor a b =
      G.HasFractionalGFFactor (fun _ ↦ (a : ℝ)) (fun _ ↦ (b : ℝ)) := by
  rfl

@[simp, grind =]
theorem hasFractionalABFactor_iff {G : SimpleGraph V} {a b : ℕ} :
    G.HasFractionalABFactor a b ↔ G.HasFractionalGFFactor (fun _ ↦ (a : ℝ)) (fun _ ↦ (b : ℝ)) :=
  Iff.rfl

/-- Monotonicity of `SimpleGraph.HasFractionalABFactor` under adding edges on `V`. -/
theorem HasFractionalABFactor.mono {G G' : SimpleGraph V} {a b : ℕ}
    (h : G.HasFractionalABFactor a b) (hGG' : G ≤ G') : G'.HasFractionalABFactor a b :=
  HasFractionalGFFactor.mono h hGG'

/-- Graph isomorphisms preserve and reflect the existence of a fractional `[a, b]`-factor. -/
theorem Iso.hasFractionalABFactor_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {a b : ℕ} : G.HasFractionalABFactor a b ↔ G'.HasFractionalABFactor a b := by
  simpa [hasFractionalABFactor_iff, Function.comp_def] using
    e.hasFractionalGFFactor_iff (g := fun _ ↦ (a : ℝ)) (f := fun _ ↦ (b : ℝ))

/-- A complete graph on `n` vertices has a fractional `[a, b]`-factor whenever `1 ≤ a ≤ b` and
`a + 1 ≤ n`. -/
theorem hasFractionalABFactor_top_of_le [Fintype V] {a b : ℕ} (hab : a ≤ b) (ha : 1 ≤ a)
    (han : a + 1 ≤ Fintype.card V) : (⊤ : SimpleGraph V).HasFractionalABFactor a b := by
  classical
  let n : ℕ := Fintype.card V
  let c : ℝ := (a : ℝ) / ((n : ℝ) - 1)
  have hden_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    linarith
  have hc_nonneg : 0 ≤ c := div_nonneg (Nat.cast_nonneg a) hden_pos.le
  have hc_le_one : c ≤ 1 := by
    rw [div_le_one hden_pos]
    have h' : ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast han
    push_cast at h'
    linarith
  let h : Sym2 V → ℝ := fun e ↦ if e ∈ (⊤ : SimpleGraph V).edgeFinset then c else 0
  refine ⟨h, (isFractionalGFFactor_iff_finset (G := (⊤ : SimpleGraph V))).mpr ⟨?_, ?_, ?_⟩⟩
  · intro e
    dsimp only [h]
    split_ifs
    · exact ⟨hc_nonneg, hc_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro e he
    dsimp only [h]
    split_ifs
    rfl
  · intro v
    have hsum : ∑ e ∈ (⊤ : SimpleGraph V).incidenceFinset v, h e = (a : ℝ) := by
      have hsub : ∀ e ∈ (⊤ : SimpleGraph V).incidenceFinset v, h e = c := fun e he ↦ by
        dsimp only [h]
        split_ifs with hmem
        · rfl
        · exact absurd ((⊤ : SimpleGraph V).incidenceFinset_subset v he) hmem
      rw [Finset.sum_congr rfl hsub, Finset.sum_const, card_incidenceFinset_eq_degree,
        complete_graph_degree, nsmul_eq_mul]
      have hn1 : ((Fintype.card V - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp [n]
      rw [hn1, mul_div_cancel₀ _ hden_pos.ne']
    have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    rw [hsum]
    exact ⟨le_rfl, hab_real⟩

/-- A graph `G` is **fractional `[a, b]`-deleted** if deleting any single edge of `G` leaves a
graph having a fractional `[a, b]`-factor. -/
def IsFractionalABDeleted (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).HasFractionalABFactor a b

/-- Definitional equality for `SimpleGraph.IsFractionalABDeleted`. -/
theorem isFractionalABDeleted_def (G : SimpleGraph V) (a b : ℕ) :
    G.IsFractionalABDeleted a b =
      ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).HasFractionalABFactor a b := by
  rfl

@[simp, grind =]
theorem isFractionalABDeleted_iff {G : SimpleGraph V} {a b : ℕ} :
    G.IsFractionalABDeleted a b ↔
      ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).HasFractionalABFactor a b := Iff.rfl

private def deleteEdgesSingletonIso {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    (x : Sym2 V) : G.deleteEdges {x} ≃g G'.deleteEdges {x.map e} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have hadj : G'.Adj (e.toEquiv u) (e.toEquiv v) ↔ G.Adj u v := e.map_adj_iff
    have hinj : s(e.toEquiv u, e.toEquiv v) = x.map e ↔ s(u, v) = x := by
      have hmap : s(e.toEquiv u, e.toEquiv v) = s(u, v).map e := rfl
      rw [hmap]
      exact (Sym2.map.injective e.injective).eq_iff
    exact and_congr hadj (not_congr hinj)

/-- Graph isomorphisms preserve and reflect the fractional `[a, b]`-deleted property. -/
theorem Iso.isFractionalABDeleted_iff {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {a b : ℕ} : G.IsFractionalABDeleted a b ↔ G'.IsFractionalABDeleted a b := by
  constructor
  · intro hG x' hx'
    let x := x'.map e.symm
    have hx : x ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr hx'
    have hmap : x.map e = x' := by simp [x, Sym2.map_map]
    exact hmap ▸ (deleteEdgesSingletonIso e x).hasFractionalABFactor_iff.mp (hG x hx)
  · intro hG' x hx
    have hx' : x.map e ∈ G'.edgeSet := e.map_mem_edgeSet_iff.mpr hx
    exact (deleteEdgesSingletonIso e x).hasFractionalABFactor_iff.mpr (hG' (x.map e) hx')

/-- Every fractional `[a, b]`-deleted graph with at least one edge has a fractional `[a, b]`-factor.
-/
theorem IsFractionalABDeleted.hasFractionalABFactor {G : SimpleGraph V} {a b : ℕ}
    (h : G.IsFractionalABDeleted a b) (hne : G.edgeSet.Nonempty) :
    G.HasFractionalABFactor a b :=
  let ⟨e, he⟩ := hne
  (h e he).mono (G.deleteEdges_le {e})

end FractionalFactors

section AnsteeCharacterization

variable {V : Type*}

private theorem sum_incidenceFinset_eq_sum_neighborFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : Sym2 V → ℝ) (v : V) :
    ∑ e ∈ G.incidenceFinset v, h e = ∑ w ∈ G.neighborFinset v, h s(v, w) := by
  symm
  refine Finset.sum_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_ ?_
  · intro w hw
    rw [mem_incidenceFinset, mk'_mem_incidenceSet_left_iff]
    exact (G.mem_neighborFinset v w).mp hw
  · intro w₁ _ w₂ _ hsq; exact Sym2.congr_right.mp hsq
  · intro e he
    rw [mem_incidenceFinset] at he
    induction e using Sym2.ind with | _ u w =>
    rcases he with ⟨huw, hv⟩
    rw [G.mem_edgeSet] at huw
    rw [Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨w, (G.mem_neighborFinset v w).mpr huw, rfl⟩
    · exact ⟨u, (G.mem_neighborFinset v u).mpr huw.symm, Sym2.eq_swap⟩
  · intro _ _; rfl

private theorem sum_edgeFinset_sym2_mul_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ v : V, ∑ w ∈ G.neighborFinset v, f v w := by
  classical
  have h1 : 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e = ∑ d : G.Dart, f d.fst d.snd := by
    have hfib : ∀ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
        f d.fst d.snd = 2 * Sym2.lift ⟨f, hf⟩ e := by
      intro e he
      obtain ⟨u, v⟩ := e
      let d : G.Dart := ⟨(u, v), (G.mem_edgeFinset).mp he⟩
      have hde : d.edge = s(u, v) := rfl
      have hset : Finset.univ.filter (fun d' : G.Dart ↦ d'.edge = s(u, v)) = {d, d.symm} := by
        simpa only [hde] using Dart.edge_fiber d
      rw [hset, Finset.sum_pair d.symm_ne.symm]
      change f u v + f v u = 2 * f u v
      rw [hf v u, two_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ (G.mem_edgeFinset).mpr d.edge_mem) (fun d ↦ f d.fst d.snd), Finset.mul_sum]
    exact Finset.sum_congr rfl fun e he ↦ (hfib e he).symm
  have h2 : ∑ d : G.Dart, f d.fst d.snd = ∑ v : V, ∑ w ∈ G.neighborFinset v, f v w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (t := (Finset.univ : Finset V)) (fun _ _ ↦ Finset.mem_univ _) (fun d ↦ f d.fst d.snd)]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_bij (fun d _ ↦ d.snd) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_filter] at hd; rw [mem_neighborFinset, ← hd.2]; exact d.adj
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [Finset.mem_filter] at hd₁ hd₂
      exact Dart.ext _ _ (Prod.ext (hd₁.2.trans hd₂.2.symm) heq)
    · intro w hw
      rw [mem_neighborFinset] at hw
      exact ⟨⟨(v, w), hw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    · intro d hd; rw [Finset.mem_filter] at hd; rw [hd.2]
  exact h1.trans h2

private noncomputable def threshSign (t c : ℝ) : ℝ :=
  if t < c then 1 else if c < -t then -1 else 0

private theorem threshSign_nonneg {t c : ℝ} (hc : 0 ≤ c) (ht : 0 < t) :
    threshSign t c = if t < c then 1 else 0 := by
  have hnot : ¬ c < -t := by linarith
  simp [threshSign, hnot]

private theorem threshSign_nonpos {t c : ℝ} (hc : c ≤ 0) (ht : 0 < t) :
    threshSign t c = if c < -t then -1 else 0 := by
  have hnot : ¬ t < c := by linarith
  simp [threshSign, hnot]

private theorem sum_breakpoint_indicator {m : ℕ} (pts : Fin (m + 1) ↪o ℝ) (h0 : pts 0 = 0)
    (j : Fin (m + 1)) :
    ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
      (if (pts k.castSucc + pts k.succ) / 2 < pts j then (1 : ℝ) else 0) = pts j := by
  have hiff : ∀ (j : Fin (m + 1)) (k : Fin m),
      (pts k.castSucc + pts k.succ) / 2 < pts j ↔ k.succ ≤ j := fun j k ↦ by
    have hlt : pts k.castSucc < pts k.succ := pts.strictMono (Fin.castSucc_lt_succ (i := k))
    constructor
    · intro h
      by_contra hnot
      have hle : j ≤ k.castSucc := Fin.le_castSucc_iff.mpr (lt_of_not_ge hnot)
      have := pts.monotone hle
      linarith
    · intro h
      have := pts.monotone h
      linarith
  simp_rw [hiff]
  refine Fin.induction ?_ ?_ j
  · simp [h0]
  · intro i ih
    have hstep : ∀ k : Fin m,
        (if k.succ ≤ i.succ then (1 : ℝ) else 0) =
        (if k.succ ≤ i.castSucc then 1 else 0) + if k = i then 1 else 0 := fun k ↦ by
      by_cases hk : k = i
      · subst hk; simp [Fin.succ_le_castSucc_iff]
      · have hle : k.succ ≤ i.succ ↔ k.succ ≤ i.castSucc := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
          have hne : k.val ≠ i.val := fun h ↦ hk (Fin.ext h)
          omega
        simp [hk, hle]
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ih, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    simp only [↓reduceIte]
    ring

private theorem max_pair_breakpoint {m : ℕ} (pts : Fin (m + 1) ↪o ℝ) (h0 : pts 0 = 0)
    {a b : ℝ} (ha : |a| ∈ Set.range pts) (hb : |b| ∈ Set.range pts) :
    ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
      max (threshSign ((pts k.castSucc + pts k.succ) / 2) a +
        threshSign ((pts k.castSucc + pts k.succ) / 2) b) 0 = max (a + b) 0 := by
  have hmid : ∀ k : Fin m, 0 < (pts k.castSucc + pts k.succ) / 2 := fun k ↦ by
    have h1 := pts.monotone (Fin.zero_le k.castSucc)
    have h2 := pts.strictMono (Fin.castSucc_lt_succ (i := k))
    linarith
  have hsum : ∀ {c : ℝ}, 0 ≤ c → c ∈ Set.range pts →
      ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
        (if (pts k.castSucc + pts k.succ) / 2 < c then (1 : ℝ) else 0) = c := by
    rintro c _ ⟨j, rfl⟩; exact sum_breakpoint_indicator pts h0 j
  have hpos_neg : ∀ {u v : ℝ}, 0 ≤ u → v < 0 → u ∈ Set.range pts → (-v) ∈ Set.range pts →
      ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
        max (threshSign ((pts k.castSucc + pts k.succ) / 2) u +
          threshSign ((pts k.castSucc + pts k.succ) / 2) v) 0 = max (u + v) 0 := by
    intro u v hu0 hv0 huR hvR
    by_cases huv : 0 ≤ u + v
    · have hpt : ∀ k : Fin m,
          max (threshSign ((pts k.castSucc + pts k.succ) / 2) u +
            threshSign ((pts k.castSucc + pts k.succ) / 2) v) 0 =
          (if (pts k.castSucc + pts k.succ) / 2 < u then (1 : ℝ) else 0) -
          (if (pts k.castSucc + pts k.succ) / 2 < -v then (1 : ℝ) else 0) := fun k ↦ by
        rw [threshSign_nonneg hu0 (hmid k), threshSign_nonpos hv0.le (hmid k)]
        by_cases h1 : (pts k.castSucc + pts k.succ) / 2 < u <;>
          by_cases h2 : (pts k.castSucc + pts k.succ) / 2 < -v
        · have h2' : v < -((pts k.castSucc + pts k.succ) / 2) := by linarith
          simp [h1, h2, h2']
        · have h2' : ¬ v < -((pts k.castSucc + pts k.succ) / 2) := by linarith
          simp [h1, h2, h2']
        · linarith
        · have h2' : ¬ v < -((pts k.castSucc + pts k.succ) / 2) := by linarith
          simp [h1, h2, h2']
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib, hsum hu0 huR,
        hsum (neg_pos.mpr hv0).le hvR, max_eq_left huv, sub_neg_eq_add]
    · have hpt : ∀ k : Fin m,
          max (threshSign ((pts k.castSucc + pts k.succ) / 2) u +
            threshSign ((pts k.castSucc + pts k.succ) / 2) v) 0 = 0 := fun k ↦ by
        rw [threshSign_nonneg hu0 (hmid k), threshSign_nonpos hv0.le (hmid k)]
        by_cases h1 : (pts k.castSucc + pts k.succ) / 2 < u <;>
          by_cases h2 : v < -((pts k.castSucc + pts k.succ) / 2)
        · simp [h1, h2]
        · linarith
        · simp [h1, h2]
        · simp [h1, h2]
      simp [hpt, max_eq_right (le_of_not_ge huv)]
  rcases le_or_gt 0 a with ha0 | ha0 <;> rcases le_or_gt 0 b with hb0 | hb0
  · have hpt : ∀ k : Fin m,
        max (threshSign ((pts k.castSucc + pts k.succ) / 2) a +
          threshSign ((pts k.castSucc + pts k.succ) / 2) b) 0 =
        (if (pts k.castSucc + pts k.succ) / 2 < a then (1 : ℝ) else 0) +
        (if (pts k.castSucc + pts k.succ) / 2 < b then (1 : ℝ) else 0) := fun k ↦ by
      rw [threshSign_nonneg ha0 (hmid k), threshSign_nonneg hb0 (hmid k)]
      split_ifs <;> norm_num
    simp_rw [hpt, mul_add, Finset.sum_add_distrib,
      hsum ha0 ((abs_of_nonneg ha0) ▸ ha), hsum hb0 ((abs_of_nonneg hb0) ▸ hb),
      max_eq_left (add_nonneg ha0 hb0)]
  · exact hpos_neg ha0 hb0 ((abs_of_nonneg ha0) ▸ ha) ((abs_of_neg hb0) ▸ hb)
  · simpa [add_comm] using hpos_neg hb0 ha0 ((abs_of_nonneg hb0) ▸ hb) ((abs_of_neg ha0) ▸ ha)
  · have hpt : ∀ k : Fin m,
        max (threshSign ((pts k.castSucc + pts k.succ) / 2) a +
          threshSign ((pts k.castSucc + pts k.succ) / 2) b) 0 = 0 := fun k ↦ by
      rw [threshSign_nonpos ha0.le (hmid k), threshSign_nonpos hb0.le (hmid k)]
      split_ifs <;> norm_num
    simp [hpt, max_eq_right (add_nonpos ha0.le hb0.le)]

private theorem anstee_forward [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {g f : V → ℝ} {h : Sym2 V → ℝ} (hh : G.IsFractionalGFFactor g f h)
    (S T : Finset V) :
    ∑ v ∈ T, g v ≤ ∑ v ∈ S, f v + ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
  rw [isFractionalGFFactor_iff_finset] at hh
  have hT_le : ∑ v ∈ T, g v ≤ (∑ v ∈ T, ∑ w ∈ G.neighborFinset v ∩ S, h s(v, w)) +
      (∑ v ∈ T, ∑ w ∈ G.neighborFinset v \ S, h s(v, w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.sum_inter_add_sum_sdiff (G.neighborFinset v) S (fun w ↦ h s(v, w)),
      ← sum_incidenceFinset_eq_sum_neighborFinset]
    exact (hh.2.2 v).1
  have hS_part : ∑ v ∈ T, ∑ w ∈ G.neighborFinset v ∩ S, h s(v, w) ≤ ∑ w ∈ S, f w := by
    have hinner : ∀ v : V, ∑ w ∈ G.neighborFinset v ∩ S, h s(v, w) =
        ∑ w ∈ S, if G.Adj v w then h s(w, v) else 0 := fun v ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun w _ ↦ by rw [Sym2.eq_swap]
      ext w; simp [mem_neighborFinset, and_comm]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun w _ ↦ ?_
    have hle : ∑ v ∈ T, (if G.Adj v w then h s(w, v) else 0) ≤
        ∑ v ∈ G.neighborFinset w, h s(w, v) := by
      have hsub : ∑ v ∈ T, (if G.Adj v w then h s(w, v) else 0) ≤
          ∑ v ∈ G.neighborFinset w, (if v ∈ T then h s(w, v) else 0) := by
        simp_rw [← Finset.sum_filter]
        refine le_of_eq (Finset.sum_congr ?_ fun _ _ ↦ rfl)
        ext v; simp [mem_neighborFinset, adj_comm, and_comm]
      exact hsub.trans (Finset.sum_le_sum fun v _ ↦ by
        split_ifs
        · exact le_rfl
        · exact (hh.1 _).1)
    exact hle.trans (by rw [← sum_incidenceFinset_eq_sum_neighborFinset]; exact (hh.2.2 w).2)
  have hNS_part : ∑ v ∈ T, ∑ w ∈ G.neighborFinset v \ S, h s(v, w) ≤
      ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) :=
    Finset.sum_le_sum fun v _ ↦ (Finset.sum_le_sum fun _ _ ↦ (hh.1 _).2).trans_eq (by simp)
  exact hT_le.trans (add_le_add hS_part hNS_part)

/-- **Anstee's fractional `(g, f)`-factor theorem**: for a finite graph `G` and vertex bounds
`0 ≤ g v ≤ f v`, `G` admits a fractional `(g, f)`-factor if and only if for all disjoint
`S, T : Finset V`, `∑ v ∈ T, g v ≤ ∑ v ∈ S, f v + ∑ v ∈ T, (G.neighborFinset v \ S).card`. -/
theorem hasFractionalGFFactor_iff_forall_disjoint_finset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g f : V → ℝ} (hgf : ∀ v, 0 ≤ g v ∧ g v ≤ f v) :
    G.HasFractionalGFFactor g f ↔
      ∀ S T : Finset V, Disjoint S T →
        ∑ v ∈ T, g v ≤ ∑ v ∈ S, f v + ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
  refine ⟨fun ⟨_, hh⟩ S T _ ↦ anstee_forward hh S T, fun hcond ↦ ?_⟩
  by_contra hno
  let Row := G.edgeFinset ⊕ G.edgeFinset ⊕ V ⊕ V
  let D : Matrix Row G.edgeFinset ℝ := Matrix.of fun i e ↦ match i with
    | .inl e' => if e = e' then -1 else 0
    | .inr (.inl e') => if e = e' then 1 else 0
    | .inr (.inr (.inl v)) => if v ∈ (e : Sym2 V) then -1 else 0
    | .inr (.inr (.inr v)) => if v ∈ (e : Sym2 V) then 1 else 0
  let d : Row → ℝ := fun i ↦ match i with
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr (.inl v)) => -g v
    | .inr (.inr (.inr v)) => f v
  have hno_lp : ¬ ∃ x : G.edgeFinset → ℝ, D.mulVec x ≤ d := by
    rintro ⟨x, hx⟩
    let h : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then x ⟨e, he⟩ else 0
    refine hno ⟨h, (isFractionalGFFactor_iff_finset (G := G)).mpr ⟨?_, ?_, ?_⟩⟩
    · intro e
      dsimp only [h]
      split_ifs with he
      · have h1 := hx (.inl ⟨e, he⟩)
        have h2 := hx (.inr (.inl ⟨e, he⟩))
        simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · intro e he
      dsimp only [h]
      split_ifs
      rfl
    · intro v
      have hinc : ∑ e ∈ G.incidenceFinset v, h e =
          ∑ e : G.edgeFinset, if v ∈ (e : Sym2 V) then x e else 0 := by
        rw [G.incidenceFinset_eq_filter v, Finset.sum_filter,
          ← Finset.sum_coe_sort G.edgeFinset (fun e ↦ if v ∈ e then h e else 0)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [h]
        split_ifs with hv hmem
        · rfl
        · exact absurd e.property hmem
        · rfl
      have h1 := hx (.inr (.inr (.inl v)))
      have h2 := hx (.inr (.inr (.inr v)))
      simp only [D, d, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, neg_mul, one_mul,
        zero_mul] at h1 h2
      rw [hinc]
      have hneg : - ∑ e : G.edgeFinset, (if v ∈ (e : Sym2 V) then x e else 0) =
          ∑ e : G.edgeFinset, (if v ∈ (e : Sym2 V) then -x e else 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
      rw [← hneg] at h1
      exact ⟨by linarith, by linarith⟩
  obtain ⟨w, hw0, hDw, hwd⟩ :=
    not_not.mp ((D.exists_mulVec_le_iff_not_exists_dual d).not.mp hno_lp)
  let α : G.edgeFinset → ℝ := fun e ↦ w (.inl e)
  let β : G.edgeFinset → ℝ := fun e ↦ w (.inr (.inl e))
  let p : V → ℝ := fun v ↦ w (.inr (.inr (.inl v)))
  let q : V → ℝ := fun v ↦ w (.inr (.inr (.inr v)))
  let r : V → ℝ := fun v ↦ p v - q v
  have hβ_ge : ∀ e : G.edgeFinset,
      max (Sym2.lift ⟨fun u v ↦ r u + r v, fun u v ↦ add_comm _ _⟩ e.val) 0 ≤ β e := fun e ↦ by
    have hrow := congrFun hDw e
    dsimp only [Row] at hrow
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, D, Matrix.of_apply,
      Fintype.sum_sum_type, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hrow
    have hα : 0 ≤ α e := hw0 (.inl e)
    have hβ : 0 ≤ β e := hw0 (.inr (.inl e))
    have hrow' : -α e + (β e + ((∑ x : V, if x ∈ e.val then -p x else 0) +
        ∑ x : V, if x ∈ e.val then q x else 0)) = 0 := hrow
    rcases e with ⟨e1, hemem⟩
    induction e1 using Sym2.ind with | _ u v =>
    have hne : u ≠ v := (G.mem_edgeFinset.mp hemem).ne
    have hvsum : (∑ x : V, if x ∈ s(u, v) then -p x else 0) +
        (∑ x : V, if x ∈ s(u, v) then q x else 0) = -(r u + r v) := by
      simp_rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun x : V ↦ x ∈ s(u, v)) = {u, v} := by
        ext x; simp [Sym2.mem_iff]
      rw [hfilt, Finset.sum_pair hne, Finset.sum_pair hne]
      change (-p u + -p v) + (q u + q v) = -(r u + r v)
      simp only [r]; ring
    change -α ⟨s(u, v), hemem⟩ + (β ⟨s(u, v), hemem⟩ + _) = 0 at hrow'
    rw [hvsum] at hrow'
    have hle : r u + r v ≤ β ⟨s(u, v), hemem⟩ := by linarith
    exact max_le hle hβ
  have hvert_ge : ∀ v : V, max (-r v) 0 * f v - max (r v) 0 * g v ≤ q v * f v - p v * g v :=
    fun v ↦ by
      have hp : 0 ≤ p v := hw0 (.inr (.inr (.inl v)))
      have hq : 0 ≤ q v := hw0 (.inr (.inr (.inr v)))
      have hle := (hgf v).2
      rcases le_or_gt 0 (r v) with hr | hr
      · have hnr : -r v ≤ 0 := by linarith
        rw [max_eq_right hnr, max_eq_left hr, zero_mul, zero_sub]
        have : p v - q v = r v := rfl
        nlinarith
      · have hnr : 0 ≤ -r v := by linarith
        rw [max_eq_left hnr, max_eq_right hr.le, zero_mul, sub_zero]
        have : p v - q v = r v := rfl
        nlinarith
  let edgeSum : Sym2 V → (V → ℝ) → ℝ := fun e x ↦
    Sym2.lift ⟨fun u v ↦ x u + x v, fun u v ↦ add_comm _ _⟩ e
  let Ψ : (V → ℝ) → ℝ := fun x ↦
    (∑ e : G.edgeFinset, max (edgeSum e.val x) 0) +
      (∑ v : V, max (-x v) 0 * f v) - (∑ v : V, max (x v) 0 * g v)
  have hΨ_neg : Ψ r < 0 := by
    have hwd' : (∑ e : G.edgeFinset, β e) + ∑ v : V, (q v * f v - p v * g v) < 0 := by
      dsimp only [Row] at hwd
      simp only [dotProduct, d, Fintype.sum_sum_type] at hwd
      have h1 : ∑ e : G.edgeFinset, α e * 0 = 0 := by simp
      have h2 : ∑ e : G.edgeFinset, β e * 1 = ∑ e : G.edgeFinset, β e := by simp
      have h3 : (∑ v : V, p v * -g v) + ∑ v : V, q v * f v = ∑ v : V, (q v * f v - p v * g v) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      change (∑ e, α e * 0) + ((∑ e, β e * 1) + ((∑ v, p v * -g v) + ∑ v, q v * f v)) < 0 at hwd
      linarith
    have hbound : Ψ r ≤ (∑ e : G.edgeFinset, β e) + ∑ v : V, (q v * f v - p v * g v) := by
      have hA : ∑ e : G.edgeFinset, max (edgeSum e.val r) 0 ≤ ∑ e : G.edgeFinset, β e :=
        Finset.sum_le_sum fun e _ ↦ hβ_ge e
      have hB : (∑ v : V, max (-r v) 0 * f v) - (∑ v : V, max (r v) 0 * g v) ≤
          ∑ v : V, (q v * f v - p v * g v) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun v _ ↦ hvert_ge v
      linarith
    exact lt_of_le_of_lt hbound hwd'
  let B : Finset ℝ := insert 0 (Finset.univ.image fun v : V ↦ |r v|)
  have hm_pos : 0 < B.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  let pts : Fin (m + 1) ↪o ℝ := B.orderEmbOfFin hm
  have h0 : pts 0 = 0 := by
    have hmem0 : (0 : ℝ) ∈ Set.range pts := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ := hmem0
    have hnonneg : ∀ y ∈ B, 0 ≤ y := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact le_rfl
      · rcases Finset.mem_image.mp hy' with ⟨v, _, rfl⟩; exact abs_nonneg _
    have hle0 : 0 ≤ pts 0 := hnonneg _ ((Finset.range_orderEmbOfFin B hm).subset ⟨0, rfl⟩)
    have hle_j : pts 0 ≤ pts j := pts.monotone (Fin.zero_le j)
    linarith
  have hrange : ∀ v : V, |r v| ∈ Set.range pts := fun v ↦ by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.mpr
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
  have hΨ_decomp : Ψ r = ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
      Ψ (fun v ↦ threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) := by
    have hmid : ∀ k : Fin m, 0 < (pts k.castSucc + pts k.succ) / 2 := fun k ↦ by
      have := pts.monotone (Fin.zero_le k.castSucc)
      have := pts.strictMono (Fin.castSucc_lt_succ (i := k))
      linarith
    have hE : ∑ e : G.edgeFinset, max (edgeSum e.val r) 0 =
        ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
          ∑ e : G.edgeFinset, max (edgeSum e.val
            (fun v ↦ threshSign ((pts k.castSucc + pts k.succ) / 2) (r v))) 0 := by
      have h1 : ∀ e : G.edgeFinset, max (edgeSum e.val r) 0 =
          ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
            max (edgeSum e.val
              (fun v ↦ threshSign ((pts k.castSucc + pts k.succ) / 2) (r v))) 0 := by
        rintro ⟨⟨u, v⟩, _⟩
        exact (max_pair_breakpoint pts h0 (hrange u) (hrange v)).symm
      simp_rw [h1]
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    have hV1 : ∑ v : V, max (-r v) 0 * f v =
        ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
          ∑ v : V, max (-threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 * f v := by
      have hterm : ∀ v : V, max (-r v) 0 * f v =
          ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
            (max (-threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 * f v) := fun v ↦ by
        by_cases hr : 0 ≤ r v
        · have hpt : ∀ k : Fin m,
              max (-threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 = 0 := fun k ↦ by
            rw [threshSign_nonneg hr (hmid k)]; split_ifs <;> norm_num
          simp [max_eq_right (by linarith : -r v ≤ 0), hpt]
        · have hrlt : r v < 0 := lt_of_not_ge hr
          have hpt : ∀ k : Fin m,
              max (-threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 =
                if (pts k.castSucc + pts k.succ) / 2 < -r v then 1 else 0 := fun k ↦ by
            rw [threshSign_nonpos hrlt.le (hmid k)]
            by_cases hlt : (pts k.castSucc + pts k.succ) / 2 < -r v
            · have hlt' : r v < -((pts k.castSucc + pts k.succ) / 2) := by linarith
              simp [hlt, hlt']
            · have hlt' : ¬ r v < -((pts k.castSucc + pts k.succ) / 2) := by linarith
              simp [hlt, hlt']
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, max_eq_left (neg_pos.mpr hrlt).le]
          congr 1
          simp_rw [hpt]
          obtain ⟨j, hj⟩ := (abs_of_neg hrlt) ▸ hrange v
          exact (hj ▸ sum_breakpoint_indicator pts h0 j).symm
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    have hV2 : ∑ v : V, max (r v) 0 * g v =
        ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
          ∑ v : V, max (threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 * g v := by
      have hterm : ∀ v : V, max (r v) 0 * g v =
          ∑ k : Fin m, (pts k.succ - pts k.castSucc) *
            (max (threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 * g v) := fun v ↦ by
        rcases le_or_gt 0 (r v) with hr | hr
        · have hpt : ∀ k : Fin m,
              max (threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 =
                if (pts k.castSucc + pts k.succ) / 2 < r v then 1 else 0 := fun k ↦ by
            rw [threshSign_nonneg hr (hmid k)]; split_ifs <;> norm_num
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, max_eq_left hr]
          congr 1
          simp_rw [hpt]
          obtain ⟨j, hj⟩ := (abs_of_nonneg hr) ▸ hrange v
          exact (hj ▸ sum_breakpoint_indicator pts h0 j).symm
        · have hpt : ∀ k : Fin m,
              max (threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) 0 = 0 := fun k ↦ by
            rw [threshSign_nonpos hr.le (hmid k)]; split_ifs <;> norm_num
          simp [max_eq_right hr.le, hpt]
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    simp_rw [Ψ, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hE, hV1, hV2]
  have hex : ∃ k : Fin m, Ψ (fun v ↦ threshSign ((pts k.castSucc + pts k.succ) / 2) (r v)) < 0 := by
    by_contra hge
    push Not at hge
    have hsum0 : 0 ≤ Ψ r := by
      rw [hΨ_decomp]
      refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (hge k)
      exact sub_nonneg.mpr (pts.strictMono (Fin.castSucc_lt_succ (i := k))).le
    linarith
  obtain ⟨k, hk⟩ := hex
  let t : ℝ := (pts k.castSucc + pts k.succ) / 2
  have ht_pos : 0 < t := by
    dsimp only [t]
    have := pts.monotone (Fin.zero_le k.castSucc)
    have := pts.strictMono (Fin.castSucc_lt_succ (i := k))
    linarith
  let T : Finset V := Finset.univ.filter fun v ↦ t < r v
  let S : Finset V := Finset.univ.filter fun v ↦ r v < -t
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun v hvS hvT ↦ by
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hvS hvT
    linarith
  let xt : V → ℝ := fun v ↦ threshSign t (r v)
  have hS_sum : ∑ v : V, max (-xt v) 0 * f v = ∑ v ∈ S, f v := by
    have : ∀ v : V, max (-xt v) 0 * f v = if v ∈ S then f v else 0 := fun v ↦ by
      dsimp only [xt, threshSign, S]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : t < r v
      · have h2 : ¬ r v < -t := by linarith
        simp [h1, h2]
      · by_cases h2 : r v < -t <;> simp [h1, h2]
    simp [this]
  have hT_sum : ∑ v : V, max (xt v) 0 * g v = ∑ v ∈ T, g v := by
    have : ∀ v : V, max (xt v) 0 * g v = if v ∈ T then g v else 0 := fun v ↦ by
      dsimp only [xt, threshSign, T]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : t < r v
      · simp [h1]
      · by_cases h2 : r v < -t <;> simp [h1, h2]
    simp [this]
  let F : V → V → ℝ := fun u v ↦
    (if u ∈ T ∧ v ∉ S then (1 : ℝ) else 0) + (if v ∈ T ∧ u ∉ S then (1 : ℝ) else 0)
  have hF_symm : ∀ u v, F u v = F v u := fun u v ↦ add_comm _ _
  have hE_eq : ∀ u v, max (xt u + xt v) 0 = F u v := fun u v ↦ by
    dsimp only [F, xt, threshSign, T, S]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hu1 : t < r u <;> by_cases hu2 : r u < -t <;>
      by_cases hv1 : t < r v <;> by_cases hv2 : r v < -t <;>
      try linarith
    all_goals simp [hu1, hu2, hv1, hv2]
  have hE_sum : ∑ e : G.edgeFinset, max (edgeSum e.val xt) 0 =
      ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
    have h1 : ∑ e : G.edgeFinset, max (edgeSum e.val xt) 0 =
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hF_symm⟩ e := by
      rw [Finset.sum_coe_sort G.edgeFinset (fun e ↦ max (edgeSum e xt) 0)]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      obtain ⟨u, v⟩ := e
      exact hE_eq u v
    have h2 : ∑ v : V, ∑ w ∈ G.neighborFinset v, F v w =
        2 * ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
      have hA : ∑ v : V, ∑ w ∈ G.neighborFinset v, (if v ∈ T ∧ w ∉ S then (1 : ℝ) else 0) =
          ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
        have hstep : ∀ v : V, ∑ w ∈ G.neighborFinset v,
            (if v ∈ T ∧ w ∉ S then (1 : ℝ) else 0) =
            if v ∈ T then ((G.neighborFinset v \ S).card : ℝ) else 0 := fun v ↦ by
          by_cases hv : v ∈ T
          · have hsub : ∑ w ∈ G.neighborFinset v, (if v ∈ T ∧ w ∉ S then (1 : ℝ) else 0) =
                ∑ w ∈ G.neighborFinset v \ S, (1 : ℝ) := by
              rw [Finset.sdiff_eq_filter, Finset.sum_filter]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              simp [hv]
            rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one,
              ite_eq_left_iff.mpr fun h ↦ absurd hv h]
          · simp [hv]
        simp [hstep]
      have hB : ∑ v : V, ∑ w ∈ G.neighborFinset v, (if w ∈ T ∧ v ∉ S then (1 : ℝ) else 0) =
          ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := by
        calc
          ∑ v : V, ∑ w ∈ G.neighborFinset v, (if w ∈ T ∧ v ∉ S then (1 : ℝ) else 0)
            = ∑ v : V, ∑ w : V, if G.Adj v w then
                (if w ∈ T ∧ v ∉ S then (1 : ℝ) else 0) else 0 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              have hfilt : G.neighborFinset v = Finset.univ.filter (fun w ↦ G.Adj v w) := by
                ext w; simp [mem_neighborFinset]
              rw [hfilt, Finset.sum_filter]
          _ = ∑ w : V, ∑ v : V, if G.Adj w v then
                (if w ∈ T ∧ v ∉ S then (1 : ℝ) else 0) else 0 := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun v _ ↦ by
                simp [adj_comm]
          _ = ∑ w : V, ∑ v ∈ G.neighborFinset w, (if w ∈ T ∧ v ∉ S then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              have hfilt : G.neighborFinset w = Finset.univ.filter (fun v ↦ G.Adj w v) := by
                ext v; simp [mem_neighborFinset]
              rw [hfilt, Finset.sum_filter]
          _ = ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) := hA
      simp_rw [F, Finset.sum_add_distrib, hA, hB, two_mul]
    have hmul := sum_edgeFinset_sym2_mul_two G F hF_symm
    linarith
  change Ψ xt < 0 at hk
  dsimp only [Ψ] at hk
  rw [hE_sum, hS_sum, hT_sum] at hk
  have hle := hcond S T hdisj
  linarith

/-- **Anstee's fractional `[a, b]`-factor characterization** in `ℕ`: for `a ≤ b`, a finite graph
`G` has a fractional `[a, b]`-factor if and only if for all disjoint `S, T : Finset V`,
`a * T.card ≤ b * S.card + ∑ v ∈ T, (G.neighborFinset v \ S).card`. -/
theorem hasFractionalABFactor_iff_forall_disjoint_finset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : ℕ} (hab : a ≤ b) :
    G.HasFractionalABFactor a b ↔
      ∀ S T : Finset V, Disjoint S T →
        a * T.card ≤ b * S.card + ∑ v ∈ T, (G.neighborFinset v \ S).card := by
  have hgf : ∀ _ : V, 0 ≤ (a : ℝ) ∧ (a : ℝ) ≤ (b : ℝ) :=
    fun _ ↦ ⟨Nat.cast_nonneg a, by exact_mod_cast hab⟩
  rw [hasFractionalABFactor_iff, G.hasFractionalGFFactor_iff_forall_disjoint_finset hgf]
  refine forall₃_congr fun S T _ ↦ ?_
  have hL : ∑ _ ∈ T, (a : ℝ) = ((a * T.card : ℕ) : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hR : ∑ _ ∈ S, (b : ℝ) + ∑ v ∈ T, ((G.neighborFinset v \ S).card : ℝ) =
      ((b * S.card + ∑ v ∈ T, (G.neighborFinset v \ S).card : ℕ) : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hL, hR]
  exact Nat.cast_le

private lemma sum_edgeSet_ite_eq_finsum_incidenceSet (G : SimpleGraph V)
    [Fintype G.edgeSet] (h : Sym2 V → ℝ) (v : V) :
    (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e.val) 0) =
      ∑ᶠ e ∈ G.incidenceSet v, h e := by
  classical
  have hfin : (G.incidenceSet v).Finite :=
    (Set.toFinite G.edgeSet).subset (G.incidenceSet_subset v)
  have hfilter :
      (∑ e : G.edgeSet, @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e.val) 0) =
        ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ v ∈ (e : Sym2 V)), h e.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    split_ifs <;> rfl
  rw [hfilter, finsum_mem_eq_finite_toFinset_sum h hfin]
  refine Finset.sum_bij (fun e _ ↦ (e : Sym2 V)) (fun e he ↦ ?_)
    (fun _ _ _ _ heq ↦ Subtype.ext heq) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · exact hfin.mem_toFinset.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩
  · have he' := hfin.mem_toFinset.mp he
    exact ⟨⟨e, he'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'.2⟩, rfl⟩

/-- A finite simple graph admits a fractional `[1, 1]`-factor if and only if it admits a
fractional perfect matching (`SimpleGraph.HasFractionalPerfectMatching`). -/
theorem hasFractionalABFactor_one_one_iff_hasFractionalPerfectMatching [Fintype V]
    (G : SimpleGraph V) :
    G.HasFractionalABFactor 1 1 ↔ G.HasFractionalPerfectMatching := by
  classical
  rw [hasFractionalABFactor_iff, hasFractionalGFFactor_iff, hasFractionalPerfectMatching_iff]
  constructor
  · rintro ⟨h, hh_bounds, _, hh_inc⟩
    refine ⟨fun e ↦ h e.val, (isFractionalPerfectMatching_iff).mpr ⟨fun e ↦ hh_bounds e.val, ?_⟩⟩
    intro v
    rw [sum_edgeSet_ite_eq_finsum_incidenceSet]
    simpa using le_antisymm (hh_inc v).2 (hh_inc v).1
  · rintro ⟨h, hh⟩
    rw [isFractionalPerfectMatching_iff] at hh
    let h' : Sym2 V → ℝ := fun e ↦ if he : e ∈ G.edgeSet then h ⟨e, he⟩ else 0
    refine ⟨h', (isFractionalGFFactor_iff).mpr ⟨?_, ?_, ?_⟩⟩
    · intro e
      dsimp only [h']
      split_ifs with he
      · exact hh.1 ⟨e, he⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · intro e he
      simp [h', he]
    · intro v
      have hsum : ∑ᶠ e ∈ G.incidenceSet v, h' e = 1 := by
        rw [← sum_edgeSet_ite_eq_finsum_incidenceSet]
        have hcongr :
            (∑ e : G.edgeSet,
              @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h' e.val) 0) =
            ∑ e : G.edgeSet,
              @ite ℝ (v ∈ (e : Sym2 V)) (Classical.propDecidable _) (h e) 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs with hv
          · simp [h', e.property]
          · rfl
        rw [hcongr]
        exact hh.2 v
      simp [hsum]

/-- **Tutte's fractional `1`-factor theorem** in terms of `SimpleGraph.isolatedVertsCard`:
a finite graph `G` has a fractional `[1, 1]`-factor if and only if
`(G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card` for every `S : Finset V`. -/
theorem hasFractionalABFactor_one_one_iff_forall_isolatedVertsCard_le [Finite V]
    (G : SimpleGraph V) :
    G.HasFractionalABFactor 1 1 ↔
      ∀ S : Finset V, (G.induce (Sᶜ : Set V)).isolatedVertsCard ≤ S.card := by
  let _ := Fintype.ofFinite V
  exact G.hasFractionalABFactor_one_one_iff_hasFractionalPerfectMatching.trans
    G.hasFractionalPerfectMatching_iff_forall_isolatedVertsCard_le

/-- **Tutte's fractional `1`-factor theorem (1953)**: a finite graph `G` has a fractional
`[1, 1]`-factor if and only if for every `S : Finset V`, the number of isolated vertices in `G - S`
is at most `S.card`. -/
theorem hasFractionalABFactor_one_one_iff_forall_isolated_le [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    G.HasFractionalABFactor 1 1 ↔
      ∀ S : Finset V,
        (Finset.univ.filter fun v ↦ v ∉ S ∧ G.neighborFinset v \ S = ∅).card ≤ S.card := by
  rw [G.hasFractionalABFactor_one_one_iff_forall_isolatedVertsCard_le]
  exact forall_congr' fun S ↦ by rw [G.isolatedVertsCard_induce_compl_eq_card_filter S]

end AnsteeCharacterization

section Witnesses

/-- Positive witness: `K₃` has a fractional `[1, 1]`-factor. -/
theorem hasFractionalABFactor_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).HasFractionalABFactor 1 1 :=
  hasFractionalABFactor_top_of_le (le_refl 1) le_rfl (by decide)

/-- Negative witness: the path graph `P₃` does not have a fractional `[1, 1]`-factor. -/
theorem not_hasFractionalABFactor_one_pathGraph_three :
    ¬ (pathGraph 3).HasFractionalABFactor 1 1 := by
  rw [hasFractionalABFactor_one_one_iff_forall_isolated_le]
  intro h
  have hle := h {1}
  have hcard : (Finset.univ.filter fun v : Fin 3 ↦
      v ∉ ({1} : Finset (Fin 3)) ∧ (pathGraph 3).neighborFinset v \ {1} = ∅).card = 2 := by
    decide
  have hS : ({1} : Finset (Fin 3)).card = 1 := rfl
  omega

/-- Positive witness: `K₄` is $ID$-factor-critical. -/
theorem isIDFactorCritical_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsIDFactorCritical := by
  intro I hI hpar
  have hsub : I.Subsingleton := fun x hx y hy ↦ by
    by_contra hne
    exact hI hx hy hne hne
  have hnc_le : I.ncard ≤ 1 := (Set.ncard_le_one (Set.toFinite I)).mpr hsub
  have hev4 : Even (Nat.card (Fin 4)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hevI : Even I.ncard := hpar.mpr hev4
  have hnc0 : I.ncard = 0 := by
    obtain ⟨m, hm⟩ := hevI
    omega
  have hI_empty : I = ∅ := (Set.ncard_eq_zero (Set.toFinite I)).mp hnc0
  subst hI_empty
  let M_graph : SimpleGraph ((∅ : Set (Fin 4))ᶜ : Set (Fin 4)) :=
    { Adj := fun a b ↦ b.val = Fin.rev a.val
      symm := ⟨fun a b h ↦ by simp only [h, Fin.rev_rev]⟩
      loopless := ⟨fun a h ↦ by
        have hne : ∀ x : Fin 4, x ≠ Fin.rev x := by decide
        exact hne a.val h⟩ }
  let H := (⊤ : SimpleGraph (Fin 4)).induce (∅ : Set (Fin 4))ᶜ
  have hle : M_graph ≤ H := fun a b h ↦ by
    have hne : ∀ x : Fin 4, x ≠ Fin.rev x := by decide
    have hab : a.val ≠ b.val := h ▸ hne a.val
    exact fun heq ↦ hab heq
  refine ⟨H.toSubgraph M_graph hle, fun {v} _ ↦ ?_, fun v ↦ Set.mem_univ v⟩
  refine ⟨⟨Fin.rev v.val, Set.mem_compl_iff _ _ |>.mpr (Set.notMem_empty _)⟩, rfl, fun w hw ↦ ?_⟩
  exact Subtype.ext hw

/-- Negative witness: the path graph `P₄` is not $ID$-factor-critical. -/
theorem not_isIDFactorCritical_pathGraph_four :
    ¬ (pathGraph 4).IsIDFactorCritical := by
  rw [isIDFactorCritical_iff_forall_indepSet_oddComponents_le]
  intro h
  have hI : (pathGraph 4).IsIndepSet ({0, 2} : Set (Fin 4)) := by
    intro x hx y hy hne hadj
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [pathGraph_adj] at hne hadj
  have hpar : Even ({0, 2} : Set (Fin 4)).ncard ↔ Even (Nat.card (Fin 4)) := by
    rw [Set.ncard_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  have hle := h {0, 2} ∅ hI hpar (Set.disjoint_empty _)
  have hcomp : ((⊤ : (pathGraph 4).Subgraph).deleteVerts ({0, 2} ∪ ∅)).coe.oddComponents.ncard =
      2 := by
    let e := (pathGraph 4).induceComplIsoDeleteVertsTop ({0, 2} : Set (Fin 4))
    have heq := ncard_oddComponents_eq_of_iso e
    rw [Set.union_empty, ← heq]
    have hbot : (pathGraph 4).induce ({0, 2} : Set (Fin 4))ᶜ = ⊥ := by
      ext a b
      simp only [induce_adj, bot_adj, iff_false]
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      fin_cases a <;> fin_cases b <;> simp [pathGraph_adj] at ha hb ⊢
    rw [hbot]
    have hall : (⊥ : SimpleGraph (({0, 2} : Set (Fin 4))ᶜ : Set (Fin 4))).oddComponents =
        Set.univ := by
      ext c
      obtain ⟨a, rfl⟩ := c.exists_rep
      have hsupp : ((⊥ : SimpleGraph _).connectedComponentMk a).supp = {a} := by
        ext b; simp [ConnectedComponent.mem_supp_iff, SimpleGraph.reachable_bot]
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      change Odd ((⊥ : SimpleGraph _).connectedComponentMk a).supp.ncard
      rw [hsupp, Set.ncard_singleton]
      exact odd_one
    have hbij : Function.Bijective
        (⊥ : SimpleGraph (({0, 2} : Set (Fin 4))ᶜ : Set (Fin 4))).connectedComponentMk := by
      refine ⟨fun a b h ↦ ?_, fun C ↦ C.exists_rep⟩
      obtain ⟨p⟩ := ConnectedComponent.exact h
      cases p with
      | nil => rfl
      | cons hadj _ => cases hadj
    rw [hall, Set.ncard_univ, Nat.card_congr (Equiv.ofBijective _ hbij).symm,
      Nat.card_coe_set_eq]
    have htot := Set.ncard_add_ncard_compl ({0, 2} : Set (Fin 4))
    rw [Set.ncard_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin] at htot
    omega
  rw [Set.ncard_empty] at hle
  omega

/-- Positive witness: `K₄` is fractional `[1, 1]`-deleted. -/
theorem isFractionalABDeleted_one_one_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsFractionalABDeleted 1 1 := by
  intro e _
  rw [hasFractionalABFactor_one_one_iff_forall_isolated_le]
  intro S
  by_cases hS : S.card ≤ 1
  · have hfilt : (Finset.univ.filter fun v : Fin 4 ↦
        v ∉ S ∧ ((⊤ : SimpleGraph (Fin 4)).deleteEdges {e}).neighborFinset v \ S = ∅) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨_, hnil⟩ := (Finset.mem_filter.mp hv).2
      have hsub : ((⊤ : SimpleGraph (Fin 4)).deleteEdges {e}).neighborFinset v ⊆ S :=
        Finset.sdiff_eq_empty_iff_subset.mp hnil
      have hdeg2 : 2 ≤ (((⊤ : SimpleGraph (Fin 4)).deleteEdges {e}).neighborFinset v).card := by
        induction e using Sym2.ind with | _ u w =>
        have hsub2 : Finset.univ.filter (fun a : Fin 4 ↦ a ≠ v ∧ s(v, a) ≠ s(u, w)) ⊆
            ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s(u, w)}).neighborFinset v := fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [mem_neighborFinset, deleteEdges_adj, ha.1.symm, ha.2]
        have hcard2 :
            2 ≤ (Finset.univ.filter (fun a : Fin 4 ↦ a ≠ v ∧ s(v, a) ≠ s(u, w))).card := by
          fin_cases v <;> fin_cases u <;> fin_cases w <;> decide
        exact hcard2.trans (Finset.card_le_card hsub2)
      exact absurd (hdeg2.trans (Finset.card_le_card hsub)) (by omega)
    rw [hfilt, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : Finset.univ.filter (fun v : Fin 4 ↦
        v ∉ S ∧ ((⊤ : SimpleGraph (Fin 4)).deleteEdges {e}).neighborFinset v \ S = ∅) ⊆ Sᶜ :=
      fun v hv ↦ Finset.mem_compl.mpr (Finset.mem_filter.mp hv).2.1
    have hle := Finset.card_le_card hsub
    have hcomp : S.card + Sᶜ.card = 4 := by
      rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega

end Witnesses

end SimpleGraph
