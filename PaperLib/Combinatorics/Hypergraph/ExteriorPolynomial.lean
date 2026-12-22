module

public import PaperLib.Combinatorics.Hypergraph.InteriorPolynomial

/-!
# Valence Transfers, External Activity, and Kálmán's Exterior Polynomial

This module develops valence transfers between hyperedge profiles, external passivity and external
activity under a linear order on hyperedge indices, the unique zero-external-passivity spanning
hypertree, and Kálmán's ordered exterior polynomial `MultiHypergraph.exteriorPoly` for edge-indexed
finite multi-hypergraphs `MultiHypergraph V E`. On the complete `2 × 3` multi-hypergraph `K_{2, 3}`,
`exteriorPoly` equals `1 + X + X ^ 2`, separating `exteriorPoly` from `interiorPoly = 1 + 2 X`.

## Main declarations

- `MultiHypergraph.CanTransferValence`,
  `MultiHypergraph.IsHypertree.canTransferValence_iff_isHypertree`: valence transfer predicate for
  distinct hyperedges and equivalence with hypertree preservation of `elemTransfer` on spanning
  hypertrees.
- `MultiHypergraph.IsExternallyPassive`, `MultiHypergraph.IsExternallyActive`,
  `MultiHypergraph.externalPassivity`, `MultiHypergraph.externalActivity`,
  `MultiHypergraph.exteriorPoly`,
  `MultiHypergraph.isInternallyPassive_iff_exists_canTransferValence`,
  `MultiHypergraph.isInternallyActive_iff_forall_not_canTransferValence`,
  `MultiHypergraph.isExternallyPassive_iff_exists_canTransferValence`,
  `MultiHypergraph.isExternallyActive_iff_forall_not_canTransferValence`: external passivity and
  activity, valence-transfer characterizations of internal and external passivity/activity, and
  Kálmán's ordered exterior polynomial.
- `MultiHypergraph.externalActivity_add_externalPassivity`,
  `MultiHypergraph.externalPassivity_add_one_le_card_edges`,
  `MultiHypergraph.eval_one_exteriorPoly`,
  `MultiHypergraph.existsUnique_isHypertree_externalPassivity_eq_zero`,
  `MultiHypergraph.eval_zero_exteriorPoly`, `MultiHypergraph.exteriorPoly_ne_zero`,
  `MultiHypergraph.degree_exteriorPoly_lt_card_edges`,
  `MultiHypergraph.natDegree_exteriorPoly_add_one_le_card_edges`: external activity partition and
  upper bound, unique zero-external-passivity spanning hypertree, and evaluations and degree bounds
  for `exteriorPoly`.
- `MultiHypergraph.exteriorPoly_completeTwoThree`,
  `MultiHypergraph.interiorPoly_ne_exteriorPoly_completeTwoThree`,
  `MultiHypergraph.completeTwoThree_exterior_witness_spec`: explicit `K_{2, 3}` exterior polynomial
  `1 + X + X ^ 2`, separation from `interiorPoly`, and `[Nontrivial]` positive and negative
  valence-transfer and external-activity witnesses.

## References

* Xiaxia Guan, Xian'an Jin, Tianlong Ma, *A direct and elementary proof of the well-definedness
  of the interior and exterior polynomials of hypergraphs*, arXiv:2201.12496 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Valence transfers on spanning hypertrees -/

section ValenceTransfer
variable {V E : Type*}

/-- A profile `f : E → ℕ` *can transfer valence* from `e` to `e'` in `H` if `e ∈ H.edges`,
`e' ∈ H.edges`, `e ≠ e'`, `1 ≤ f e`, and `elemTransfer f e e'` is a spanning hypertree of `H`. -/
def CanTransferValence (H : MultiHypergraph V E) (f : E → ℕ) (e e' : E) : Prop :=
  e ∈ H.edges ∧ e' ∈ H.edges ∧ e ≠ e' ∧ 1 ≤ f e ∧ H.IsHypertree (elemTransfer f e e')

/-- Definitional unfolding of `H.CanTransferValence f e e'`. -/
lemma canTransferValence_def (H : MultiHypergraph V E) (f : E → ℕ) (e e' : E) :
    H.CanTransferValence f e e' ↔
      e ∈ H.edges ∧ e' ∈ H.edges ∧ e ≠ e' ∧ 1 ≤ f e ∧ H.IsHypertree (elemTransfer f e e') :=
  Iff.rfl

/-- Characterization of valence transfer `H.CanTransferValence f e e'`. -/
@[simp, grind =] lemma canTransferValence_iff {H : MultiHypergraph V E} {f : E → ℕ} {e e' : E} :
    H.CanTransferValence f e e' ↔
      e ∈ H.edges ∧ e' ∈ H.edges ∧ e ≠ e' ∧ 1 ≤ f e ∧ H.IsHypertree (elemTransfer f e e') :=
  Iff.rfl

/-- If `H.CanTransferValence f e e'`, then the source hyperedge `e` belongs to `H.edges`. -/
theorem CanTransferValence.mem_edges_left {H : MultiHypergraph V E} {f : E → ℕ} {e e' : E}
    (h : H.CanTransferValence f e e') : e ∈ H.edges := h.1

/-- If `H.CanTransferValence f e e'`, then the target hyperedge `e'` belongs to `H.edges`. -/
theorem CanTransferValence.mem_edges_right {H : MultiHypergraph V E} {f : E → ℕ} {e e' : E}
    (h : H.CanTransferValence f e e') : e' ∈ H.edges := h.2.1

/-- If `H.CanTransferValence f e e'`, then `e ≠ e'`. -/
theorem CanTransferValence.ne {H : MultiHypergraph V E} {f : E → ℕ} {e e' : E}
    (h : H.CanTransferValence f e e') : e ≠ e' := h.2.2.1

/-- If `H.CanTransferValence f e e'`, then `1 ≤ f e`. -/
theorem CanTransferValence.one_le {H : MultiHypergraph V E} {f : E → ℕ} {e e' : E}
    (h : H.CanTransferValence f e e') : 1 ≤ f e := h.2.2.2.1

/-- If `H.CanTransferValence f e e'`, then `elemTransfer f e e'` is a spanning hypertree of `H`. -/
theorem CanTransferValence.isHypertree_elemTransfer {H : MultiHypergraph V E} {f : E → ℕ}
    {e e' : E} (h : H.CanTransferValence f e e') : H.IsHypertree (elemTransfer f e e') :=
  h.2.2.2.2

/-- No profile `f` can transfer valence from a hyperedge `e` to itself. -/
@[simp high, grind .] theorem not_canTransferValence_self (H : MultiHypergraph V E) (f : E → ℕ)
    (e : E) : ¬ H.CanTransferValence f e e := fun h ↦ h.ne rfl

/-- For a spanning hypertree `f` of `H` and distinct hyperedges `e, e' ∈ H.edges`, `f` can transfer
valence from `e` to `e'` if and only if `elemTransfer f e e'` is a spanning hypertree of `H`
(total valence conservation automatically forces `1 ≤ f e`). -/
theorem IsHypertree.canTransferValence_iff_isHypertree {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) {e e' : E} (he : e ∈ H.edges) (he' : e' ∈ H.edges) (hne : e ≠ e') :
    H.CanTransferValence f e e' ↔ H.IsHypertree (elemTransfer f e e') := by
  refine ⟨CanTransferValence.isHypertree_elemTransfer, fun htr ↦ ⟨he, he', hne, ?_, htr⟩⟩
  by_contra hnot_pos
  have hfe0 : f e = 0 := by omega
  by_cases hV : H.verts.Nonempty
  · classical
    rcases (H.isHypertree_iff_polymatroid hV f).mp hf with ⟨_, hf_sum, _⟩
    rcases (H.isHypertree_iff_polymatroid hV (elemTransfer f e e')).mp htr with ⟨_, htr_sum, _⟩
    have hs1 := Finset.add_sum_erase H.edges (elemTransfer f e e') he'
    have hs2 := Finset.add_sum_erase H.edges f he'
    have hrest : ∑ x ∈ H.edges.erase e', elemTransfer f e e' x = ∑ x ∈ H.edges.erase e', f x :=
      Finset.sum_congr rfl fun x hx ↦ by
        have hx_ne : x ≠ e' := (Finset.mem_erase.mp hx).1
        by_cases hxe : x = e
        · subst hxe; rw [elemTransfer_apply_first hne, hfe0]
        · exact elemTransfer_apply_other hxe hx_ne
    rw [elemTransfer_apply_second hne, hrest] at hs1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    have hzero := congrFun (htr.eq_zero_of_verts_eq_empty hV) e'
    rw [elemTransfer_apply_second hne, Pi.zero_apply] at hzero
    omega

end ValenceTransfer

/-! ### External passivity, external activity, and Kálmán's ordered exterior polynomial -/

section ActivityDefs
variable {V E : Type*} [LinearOrder E]

/-- A hyperedge `e` is internally passive in `f` if and only if `f` can transfer valence from `e`
to some smaller hyperedge `e' ∈ H.edges` with `e' < e`. -/
theorem isInternallyPassive_iff_exists_canTransferValence {H : MultiHypergraph V E} {f : E → ℕ}
    {e : E} :
    H.IsInternallyPassive f e ↔ ∃ e' ∈ H.edges, e' < e ∧ H.CanTransferValence f e e' := by
  rw [isInternallyPassive_iff]
  exact ⟨fun ⟨he, hfe, e', he', hlt, htr⟩ ↦ ⟨e', he', hlt, he, he', ne_of_gt hlt, hfe, htr⟩,
    fun ⟨e', he', hlt, hcv⟩ ↦ ⟨hcv.mem_edges_left, hcv.one_le, e', he', hlt,
      hcv.isHypertree_elemTransfer⟩⟩

/-- A hyperedge `e` is internally active in `f` if and only if `e ∈ H.edges` and `f` cannot
transfer valence from `e` to any smaller hyperedge `e' ∈ H.edges` with `e' < e`. -/
theorem isInternallyActive_iff_forall_not_canTransferValence {H : MultiHypergraph V E} {f : E → ℕ}
    {e : E} :
    H.IsInternallyActive f e ↔
      e ∈ H.edges ∧ ∀ e' ∈ H.edges, e' < e → ¬ H.CanTransferValence f e e' := by
  rw [isInternallyActive_iff, isInternallyPassive_iff_exists_canTransferValence]
  push Not
  rfl

/-- A hyperedge `e` is *externally passive* in `f` with respect to `<` on `E` if `e ∈ H.edges` and
there exists `e' ∈ H.edges` with `e' < e` and `1 ≤ f e'` such that `elemTransfer f e' e` is a
spanning hypertree of `H`. -/
def IsExternallyPassive (H : MultiHypergraph V E) (f : E → ℕ) (e : E) : Prop :=
  e ∈ H.edges ∧ ∃ e' ∈ H.edges, e' < e ∧ 1 ≤ f e' ∧ H.IsHypertree (elemTransfer f e' e)

/-- Definitional unfolding of `H.IsExternallyPassive f e`. -/
lemma isExternallyPassive_def (H : MultiHypergraph V E) (f : E → ℕ) (e : E) :
    H.IsExternallyPassive f e ↔
      e ∈ H.edges ∧ ∃ e' ∈ H.edges, e' < e ∧ 1 ≤ f e' ∧ H.IsHypertree (elemTransfer f e' e) :=
  Iff.rfl

/-- Characterization of external passivity `H.IsExternallyPassive f e`. -/
@[simp, grind =] lemma isExternallyPassive_iff {H : MultiHypergraph V E} {f : E → ℕ} {e : E} :
    H.IsExternallyPassive f e ↔
      e ∈ H.edges ∧ ∃ e' ∈ H.edges, e' < e ∧ 1 ≤ f e' ∧ H.IsHypertree (elemTransfer f e' e) :=
  Iff.rfl

/-- A hyperedge `e` is externally passive in `f` if and only if `f` can transfer valence to `e`
from some smaller hyperedge `e' ∈ H.edges` with `e' < e`. -/
theorem isExternallyPassive_iff_exists_canTransferValence {H : MultiHypergraph V E} {f : E → ℕ}
    {e : E} :
    H.IsExternallyPassive f e ↔ ∃ e' ∈ H.edges, e' < e ∧ H.CanTransferValence f e' e := by
  rw [isExternallyPassive_iff]
  exact ⟨fun ⟨he, e', he', hlt, hfe', htr⟩ ↦ ⟨e', he', hlt, he', he, ne_of_lt hlt, hfe', htr⟩,
    fun ⟨e', he', hlt, hcv⟩ ↦ ⟨hcv.mem_edges_right, e', he', hlt, hcv.one_le,
      hcv.isHypertree_elemTransfer⟩⟩

/-- A hyperedge `e` is *externally active* in `f` with respect to `<` on `E` if `e ∈ H.edges` and
`e` is not externally passive in `f`. -/
def IsExternallyActive (H : MultiHypergraph V E) (f : E → ℕ) (e : E) : Prop :=
  e ∈ H.edges ∧ ¬ H.IsExternallyPassive f e

/-- Definitional unfolding of `H.IsExternallyActive f e`. -/
lemma isExternallyActive_def (H : MultiHypergraph V E) (f : E → ℕ) (e : E) :
    H.IsExternallyActive f e ↔ e ∈ H.edges ∧ ¬ H.IsExternallyPassive f e := Iff.rfl

/-- Characterization of external activity `H.IsExternallyActive f e`. -/
@[simp, grind =] lemma isExternallyActive_iff {H : MultiHypergraph V E} {f : E → ℕ} {e : E} :
    H.IsExternallyActive f e ↔ e ∈ H.edges ∧ ¬ H.IsExternallyPassive f e := Iff.rfl

/-- A hyperedge `e` is externally active in `f` if and only if `e ∈ H.edges` and `f` cannot
transfer valence to `e` from any smaller hyperedge `e' ∈ H.edges` with `e' < e`. -/
theorem isExternallyActive_iff_forall_not_canTransferValence {H : MultiHypergraph V E} {f : E → ℕ}
    {e : E} :
    H.IsExternallyActive f e ↔
      e ∈ H.edges ∧ ∀ e' ∈ H.edges, e' < e → ¬ H.CanTransferValence f e' e := by
  rw [isExternallyActive_iff, isExternallyPassive_iff_exists_canTransferValence]
  push Not
  rfl

/-- The *external passivity* `ε̄_<(f)` of `f` in `H`: the number of externally passive hyperedges
of `H` in `f`. -/
noncomputable def externalPassivity (H : MultiHypergraph V E) (f : E → ℕ) : ℕ :=
  #(@Finset.filter E (H.IsExternallyPassive f) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `H.externalPassivity f`. -/
lemma externalPassivity_def (H : MultiHypergraph V E) (f : E → ℕ) : H.externalPassivity f =
    #(@Finset.filter E (H.IsExternallyPassive f) (Classical.decPred _) H.edges) := rfl

/-- The *external activity* `ε_<(f)` of `f` in `H`: the number of externally active hyperedges
of `H` in `f`. -/
noncomputable def externalActivity (H : MultiHypergraph V E) (f : E → ℕ) : ℕ :=
  #(@Finset.filter E (H.IsExternallyActive f) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `H.externalActivity f`. -/
lemma externalActivity_def (H : MultiHypergraph V E) (f : E → ℕ) : H.externalActivity f =
    #(@Finset.filter E (H.IsExternallyActive f) (Classical.decPred _) H.edges) := rfl

/-- Kálmán's *ordered exterior polynomial* `X_{H, <}(X) = ∑_{f ∈ B_H} X^{ε̄_<(f)} ∈ ℤ[X]`. -/
noncomputable def exteriorPoly (H : MultiHypergraph V E) : Polynomial ℤ :=
  ∑ f ∈ H.hypertrees, Polynomial.X ^ H.externalPassivity f

/-- Definitional unfolding of `H.exteriorPoly`. -/
lemma exteriorPoly_def (H : MultiHypergraph V E) :
    H.exteriorPoly = ∑ f ∈ H.hypertrees, Polynomial.X ^ H.externalPassivity f := rfl

end ActivityDefs

/-! ### Ordered external activity properties and unique zero-external-passivity hypertree -/

section OrderedExternalActivity
variable {V E : Type*} [LinearOrder E]

private lemma sum_elemTransfer_mul_ext {f : E → ℕ} {S : Finset E} {e₁ e₂ : E} (w : E → ℕ)
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hf₁ : 1 ≤ f e₁) :
    (∑ e ∈ S, elemTransfer f e₁ e₂ e * w e) + w e₁ = (∑ e ∈ S, f e * w e) + w e₂ := by
  by_cases h12 : e₁ = e₂
  · subst h12; rw [elemTransfer_self hf₁]
  · have h1 := Finset.add_sum_erase S (fun x ↦ elemTransfer f e₁ e₂ x * w x) he₁
    have h2 := Finset.add_sum_erase S (fun x ↦ f x * w x) he₁
    have he₂_er : e₂ ∈ S.erase e₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, he₂⟩
    have h3 := Finset.add_sum_erase (S.erase e₁) (fun x ↦ elemTransfer f e₁ e₂ x * w x) he₂_er
    have h4 := Finset.add_sum_erase (S.erase e₁) (fun x ↦ f x * w x) he₂_er
    have hrest : ∑ x ∈ (S.erase e₁).erase e₂, elemTransfer f e₁ e₂ x * w x =
        ∑ x ∈ (S.erase e₁).erase e₂, f x * w x := Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx; rw [elemTransfer_apply_other hx.2.1 hx.1]
    rw [elemTransfer_apply_first h12] at h1
    rw [elemTransfer_apply_second h12, add_one_mul, hrest] at h3
    have hm1 : (f e₁ - 1) * w e₁ + w e₁ = f e₁ * w e₁ := by
      rw [← add_one_mul, Nat.sub_add_cancel hf₁]
    omega

/-- External activity and external passivity partition `H.edges` for every `f : E → ℕ`. -/
theorem externalActivity_add_externalPassivity (H : MultiHypergraph V E) (f : E → ℕ) :
    H.externalActivity f + H.externalPassivity f = #H.edges := by
  classical
  rw [externalActivity_def, externalPassivity_def,
    Subsingleton.elim (Classical.decPred (H.IsExternallyActive f)) inferInstance,
    Subsingleton.elim (Classical.decPred (H.IsExternallyPassive f)) inferInstance]
  have hact : H.edges.filter (H.IsExternallyActive f) =
      H.edges.filter (fun e ↦ ¬ H.IsExternallyPassive f e) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter, isExternallyActive_iff]
    exact ⟨fun ⟨he, ha⟩ ↦ ⟨he, ha.2⟩, fun ⟨he, hn⟩ ↦ ⟨he, he, hn⟩⟩
  rw [hact, add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- When `H.edges` is nonempty, every profile `f : E → ℕ` satisfies
`H.externalPassivity f + 1 ≤ #H.edges` (the `<`-minimum hyperedge is never externally passive). -/
theorem externalPassivity_add_one_le_card_edges {H : MultiHypergraph V E} (f : E → ℕ)
    (hE : H.edges.Nonempty) :
    H.externalPassivity f + 1 ≤ #H.edges := by
  classical
  rw [externalPassivity_def,
    Subsingleton.elim (Classical.decPred (H.IsExternallyPassive f)) inferInstance]
  let emin := H.edges.min' hE
  have hnot_pass : ¬ H.IsExternallyPassive f emin := by
    rintro ⟨_, e', he', hlt, _⟩
    exact not_lt_of_ge (Finset.min'_le H.edges e' he') hlt
  have hsub : H.edges.filter (H.IsExternallyPassive f) ⊆ H.edges.erase emin := fun e he ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hnot_pass (h ▸ (Finset.mem_filter.mp he).2),
      (Finset.mem_filter.mp he).1⟩
  exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans_eq
    (Finset.card_erase_add_one (Finset.min'_mem H.edges hE))

/-- Evaluating Kálmán's ordered exterior polynomial at `1` counts the spanning hypertrees of `H`. -/
@[simp, grind =] theorem eval_one_exteriorPoly (H : MultiHypergraph V E) :
    H.exteriorPoly.eval 1 = (#H.hypertrees : ℤ) := by
  rw [exteriorPoly_def, Polynomial.eval_finsetSum]; simp

/-- **Unique zero-external-passivity spanning hypertree.** Whenever `H` admits at least one spanning
hypertree, there exists a unique spanning hypertree `f₀` of `H` with `H.externalPassivity f₀ = 0`.
-/
theorem existsUnique_isHypertree_externalPassivity_eq_zero {H : MultiHypergraph V E}
    (hne : H.hypertrees.Nonempty) :
    ∃! f₀ : E → ℕ, H.IsHypertree f₀ ∧ H.externalPassivity f₀ = 0 := by
  classical
  let wt : (E → ℕ) → ℕ := fun f ↦ ∑ e ∈ H.edges, f e * #(H.edges.filter (· < e))
  obtain ⟨f₀, hf₀_mem, hf₀_max⟩ := Finset.exists_max_image H.hypertrees wt hne
  have hf₀ : H.IsHypertree f₀ := mem_hypertrees_iff.mp hf₀_mem
  have hf₀_pass0 : H.externalPassivity f₀ = 0 := by
    rw [externalPassivity_def,
      Subsingleton.elim (Classical.decPred (H.IsExternallyPassive f₀)) inferInstance,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e he ⟨_, e', he', hlt, hfe', htr⟩
    have hwt_le : wt (elemTransfer f₀ e' e) ≤ wt f₀ := hf₀_max _ (mem_hypertrees_iff.mpr htr)
    have hrk_lt : #(H.edges.filter (· < e')) < #(H.edges.filter (· < e)) :=
      Finset.card_lt_card
        ⟨fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩,
         fun hsub ↦ lt_irrefl e'
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨he', hlt⟩))).2⟩
    have hbal := sum_elemTransfer_mul_ext (fun x ↦ #(H.edges.filter (· < x))) he' he hfe'
    dsimp only [wt] at hwt_le; omega
  have hno_diff : ∀ {f g : E → ℕ}, H.IsHypertree f → H.IsHypertree g →
      H.externalPassivity f = 0 → ∀ e ∈ H.edges,
      (∀ d ∈ H.edges, d < e → f d = g d) → ¬ g e < f e := by
    intro f g hf hg hfp0 e he hmin hlt
    obtain ⟨e₂, he₂, hfg₂, htr⟩ := hf.exists_elemTransfer hg he hlt
    have he_lt : e < e₂ := by
      rcases lt_trichotomy e₂ e with h | rfl | h
      · exact False.elim ((ne_of_lt hfg₂) (hmin e₂ he₂ h))
      · exact False.elim (lt_asymm hlt hfg₂)
      · exact h
    have hpos : 0 < H.externalPassivity f := by
      rw [externalPassivity_def,
        Subsingleton.elim (Classical.decPred (H.IsExternallyPassive f)) inferInstance]
      exact Finset.card_pos.mpr
        ⟨e₂, Finset.mem_filter.mpr ⟨he₂, he₂, e, he, he_lt, by omega, htr⟩⟩
    omega
  refine ⟨f₀, ⟨hf₀, hf₀_pass0⟩, fun g ⟨hg, hgp0⟩ ↦ ?_⟩
  by_contra hne_gf
  let D := H.edges.filter fun e ↦ g e ≠ f₀ e
  have hD_ne : D.Nonempty := by
    by_contra hD_emp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hD_emp
    apply hne_gf; ext e; by_cases he : e ∈ H.edges
    · exact Classical.not_not.mp (hD_emp he)
    · rw [hg.apply_eq_zero_of_notMem he, hf₀.apply_eq_zero_of_notMem he]
  let emin := D.min' hD_ne
  rcases Finset.mem_filter.mp (Finset.min'_mem D hD_ne) with ⟨hemin_E, hemin_ne⟩
  have hmin : ∀ d ∈ H.edges, d < emin → g d = f₀ d := fun d hd hlt ↦ by
    by_contra hne_d
    exact not_lt_of_ge (Finset.min'_le D d (Finset.mem_filter.mpr ⟨hd, hne_d⟩)) hlt
  rcases lt_or_gt_of_ne hemin_ne with hlt | hgt
  · exact hno_diff hf₀ hg hf₀_pass0 emin hemin_E (fun d hd h ↦ (hmin d hd h).symm) hlt
  · exact hno_diff hg hf₀ hgp0 emin hemin_E hmin hgt

/-- Whenever `H` admits at least one spanning hypertree, evaluating Kálmán's ordered exterior
polynomial at `0` yields `1`. -/
theorem eval_zero_exteriorPoly {H : MultiHypergraph V E} (hne : H.hypertrees.Nonempty) :
    H.exteriorPoly.eval 0 = 1 := by
  classical
  obtain ⟨f₀, ⟨hf₀, hf₀_p0⟩, hf₀_uniq⟩ := existsUnique_isHypertree_externalPassivity_eq_zero hne
  have hf₀_mem : f₀ ∈ H.hypertrees := mem_hypertrees_iff.mpr hf₀
  rw [exteriorPoly_def, Polynomial.eval_finsetSum, Finset.sum_eq_single f₀]
  · simp [hf₀_p0]
  · intro f hf hne_f
    have hne0 : H.externalPassivity f ≠ 0 :=
      fun hp0 ↦ hne_f (hf₀_uniq f ⟨mem_hypertrees_iff.mp hf, hp0⟩)
    rw [Polynomial.eval_X_pow, zero_pow hne0]
  · exact fun h ↦ False.elim (h hf₀_mem)

/-- Whenever `H` admits at least one spanning hypertree, its exterior polynomial is nonzero. -/
theorem exteriorPoly_ne_zero {H : MultiHypergraph V E} (hne : H.hypertrees.Nonempty) :
    H.exteriorPoly ≠ 0 := fun h0 ↦ by
  have h1 := eval_zero_exteriorPoly hne; rw [h0, Polynomial.eval_zero] at h1; exact zero_ne_one h1

private lemma degree_exteriorPoly_le {H : MultiHypergraph V E} (hE : H.edges.Nonempty) :
    H.exteriorPoly.degree ≤ ((#H.edges - 1 : ℕ) : WithBot ℕ) := by
  rw [exteriorPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun f _ ↦ ?_)
  rw [Polynomial.degree_X_pow]
  exact Nat.cast_le.mpr (by have := externalPassivity_add_one_le_card_edges f hE; omega)

/-- When `H.edges` is nonempty, the degree (`WithBot ℕ`) of `H.exteriorPoly` is strictly bounded
by `#H.edges` (equivalently `≤ #H.edges - 1`). -/
theorem degree_exteriorPoly_lt_card_edges {H : MultiHypergraph V E} (hE : H.edges.Nonempty) :
    H.exteriorPoly.degree < (#H.edges : WithBot ℕ) :=
  (degree_exteriorPoly_le hE).trans_lt
    (Nat.cast_lt.mpr (Nat.sub_lt (Finset.card_pos.mpr hE) Nat.one_pos))

/-- When `H.edges` is nonempty, the natural degree of `H.exteriorPoly` satisfies
`H.exteriorPoly.natDegree + 1 ≤ #H.edges`. -/
theorem natDegree_exteriorPoly_add_one_le_card_edges {H : MultiHypergraph V E}
    (hE : H.edges.Nonempty) :
    H.exteriorPoly.natDegree + 1 ≤ #H.edges := by
  have hpos : 1 ≤ #H.edges := Finset.card_pos.mpr hE
  have := Polynomial.natDegree_le_of_degree_le (degree_exteriorPoly_le hE)
  omega

end OrderedExternalActivity

/-! ### Exterior polynomial of `K_{2, 3}` and separating `[Nontrivial]` witnesses -/

section CompleteTwoThree

private def extUnitBasis (i : Fin 3) : Fin 3 → ℕ := fun j ↦ if j = i then 1 else 0

private lemma extUnitBasis_injective : Function.Injective extUnitBasis := fun i j h ↦ by
  by_contra hij; have := congrFun h i; simp [extUnitBasis, hij] at this

private lemma hypertrees_completeTwoThree_eq_ext :
    completeTwoThree.hypertrees = {extUnitBasis 0, extUnitBasis 1, extUnitBasis 2} := by
  ext f
  rw [mem_hypertrees_iff, isHypertree_completeTwoThree_iff, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> decide⟩
  by_cases h0 : f 0 = 1
  · left; ext j; fin_cases j <;> simp [extUnitBasis] <;> omega
  · by_cases h1 : f 1 = 1
    · right; left; ext j; fin_cases j <;> simp [extUnitBasis] <;> omega
    · right; right; ext j; fin_cases j <;> simp [extUnitBasis] <;> omega

private lemma elemTransfer_extUnitBasis (i j : Fin 3) :
    elemTransfer (extUnitBasis i) i j = extUnitBasis j := by
  by_cases hij : i = j
  · subst hij; exact elemTransfer_self (by simp [extUnitBasis])
  · ext k; by_cases hki : k = i
    · subst hki; rw [elemTransfer_apply_first hij]; simp [extUnitBasis, hij]
    · by_cases hkj : k = j
      · subst hkj; rw [elemTransfer_apply_second hij]; simp [extUnitBasis, Ne.symm hij]
      · rw [elemTransfer_apply_other hki hkj]; simp [extUnitBasis, hki, hkj]

private lemma isExternallyPassive_extUnitBasis_iff (i e : Fin 3) :
    completeTwoThree.IsExternallyPassive (extUnitBasis i) e ↔ i < e := by
  rw [isExternallyPassive_iff, completeTwoThree_edges]
  refine ⟨?_, fun hlt ↦ ⟨Finset.mem_univ e, i, Finset.mem_univ i, hlt, by simp [extUnitBasis], ?_⟩⟩
  · rintro ⟨_, e', _, hlt, hfe', _⟩
    by_cases he' : e' = i
    · subst he'; exact hlt
    · simp [extUnitBasis, he'] at hfe'
  · rw [elemTransfer_extUnitBasis, isHypertree_completeTwoThree_iff]
    fin_cases e <;> decide

private lemma externalPassivity_extUnitBasis (i : Fin 3) :
    completeTwoThree.externalPassivity (extUnitBasis i) = 2 - i.val := by
  classical
  rw [externalPassivity_def,
    Subsingleton.elim (Classical.decPred (completeTwoThree.IsExternallyPassive (extUnitBasis i)))
      inferInstance]
  have hflt : completeTwoThree.edges.filter
      (completeTwoThree.IsExternallyPassive (extUnitBasis i)) =
      Finset.univ.filter (fun e : Fin 3 ↦ i < e) := by
    ext e
    rw [Finset.mem_filter, Finset.mem_filter, completeTwoThree_edges,
      isExternallyPassive_extUnitBasis_iff]
  rw [hflt]
  fin_cases i <;> decide

/-- Kálmán's ordered exterior polynomial of `K_{2, 3}` is `1 + X + X ^ 2`. -/
theorem exteriorPoly_completeTwoThree :
    completeTwoThree.exteriorPoly = 1 + Polynomial.X + Polynomial.X ^ 2 := by
  have h01 : extUnitBasis 0 ≠ extUnitBasis 1 := fun h ↦ by simpa using extUnitBasis_injective h
  have h02 : extUnitBasis 0 ≠ extUnitBasis 2 := fun h ↦ by simpa using extUnitBasis_injective h
  have h12 : extUnitBasis 1 ≠ extUnitBasis 2 := fun h ↦ by simpa using extUnitBasis_injective h
  rw [exteriorPoly_def, hypertrees_completeTwoThree_eq_ext,
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton,
    externalPassivity_extUnitBasis 0, externalPassivity_extUnitBasis 1,
    externalPassivity_extUnitBasis 2]
  change Polynomial.X ^ 2 + (Polynomial.X ^ 1 + Polynomial.X ^ 0) =
    1 + Polynomial.X + Polynomial.X ^ 2
  rw [pow_one, pow_zero, add_comm Polynomial.X 1, add_comm (Polynomial.X ^ 2)]

/-- Kálmán's ordered interior and exterior polynomials are distinct on `K_{2, 3}`
(`1 + 2 X ≠ 1 + X + X ^ 2`). -/
theorem interiorPoly_ne_exteriorPoly_completeTwoThree :
    completeTwoThree.interiorPoly ≠ completeTwoThree.exteriorPoly := by
  intro h
  have hev := congrArg (Polynomial.eval (-1)) h
  rw [interiorPoly_completeTwoThree, exteriorPoly_completeTwoThree] at hev
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, Polynomial.eval_pow] at hev
  omega

/-- Explicit `[Nontrivial]` positive and negative witnesses on `completeTwoThree` (`Fin 2` and
`Fin 3`) for `CanTransferValence`, `IsExternallyPassive`, and `IsExternallyActive`. -/
theorem completeTwoThree_exterior_witness_spec :
    (∃ f e e', completeTwoThree.IsHypertree f ∧ completeTwoThree.CanTransferValence f e e') ∧
      (∃ f e e', completeTwoThree.IsHypertree f ∧ e ≠ e' ∧
        ¬ completeTwoThree.CanTransferValence f e e') ∧
      (∃ f e, completeTwoThree.IsHypertree f ∧ completeTwoThree.IsExternallyPassive f e ∧
        ¬ completeTwoThree.IsExternallyActive f e) ∧
      (∃ f e, completeTwoThree.IsHypertree f ∧ completeTwoThree.IsExternallyActive f e ∧
        ¬ completeTwoThree.IsExternallyPassive f e) := by
  have hf0 : completeTwoThree.IsHypertree (extUnitBasis 0) := by
    rw [isHypertree_completeTwoThree_iff]; decide
  have htr01 : completeTwoThree.CanTransferValence (extUnitBasis 0) 0 1 := by
    refine ⟨Finset.mem_univ 0, Finset.mem_univ 1, by decide, by simp [extUnitBasis], ?_⟩
    rw [elemTransfer_extUnitBasis, isHypertree_completeTwoThree_iff]; decide
  have hnot_tr12 : ¬ completeTwoThree.CanTransferValence (extUnitBasis 0) 1 2 := fun h ↦ by
    have h1 := h.one_le; simp [extUnitBasis] at h1
  have hp1 : completeTwoThree.IsExternallyPassive (extUnitBasis 0) 1 :=
    (isExternallyPassive_extUnitBasis_iff 0 1).mpr (by decide)
  have hnot_p0 : ¬ completeTwoThree.IsExternallyPassive (extUnitBasis 0) 0 :=
    (isExternallyPassive_extUnitBasis_iff 0 0).not.mpr (by decide)
  exact ⟨⟨extUnitBasis 0, 0, 1, hf0, htr01⟩,
    ⟨extUnitBasis 0, 1, 2, hf0, by decide, hnot_tr12⟩,
    ⟨extUnitBasis 0, 1, hf0, hp1, fun ha ↦ ha.2 hp1⟩,
    ⟨extUnitBasis 0, 0, hf0, ⟨Finset.mem_univ 0, hnot_p0⟩, hnot_p0⟩⟩

end CompleteTwoThree

end MultiHypergraph
