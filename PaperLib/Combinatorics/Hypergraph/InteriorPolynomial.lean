module

public import PaperLib.Combinatorics.Hypergraph.Hypertree
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Hypertree Basis Exchange, Internal Activity, and Kálmán's Interior Polynomial

This module develops elementary transfers between spanning hypertrees, polymatroid basis exchange,
internal passivity and activity under a linear order on hyperedge indices, the unique
zero-passivity spanning hypertree, and Kálmán's ordered interior polynomial
`MultiHypergraph.interiorPoly` for edge-indexed finite multi-hypergraphs `MultiHypergraph V E`.

## Main declarations

- `MultiHypergraph.elemTransfer`, `MultiHypergraph.IsInternallyPassive`,
  `MultiHypergraph.IsInternallyActive`, `MultiHypergraph.internalPassivity`,
  `MultiHypergraph.internalActivity`, `MultiHypergraph.interiorPoly`: elementary transfers,
  internal passivity and activity under a linear order on `E`, and Kálmán's ordered interior
  polynomial.
- `MultiHypergraph.IsHypertree.exists_elemTransfer`,
  `MultiHypergraph.internalActivity_add_internalPassivity`,
  `MultiHypergraph.IsHypertree.internalPassivity_add_one_le_min`,
  `MultiHypergraph.eval_one_interiorPoly`,
  `MultiHypergraph.existsUnique_isHypertree_internalPassivity_eq_zero`,
  `MultiHypergraph.eval_zero_interiorPoly`, `MultiHypergraph.interiorPoly_ne_zero`,
  `MultiHypergraph.degree_interiorPoly_lt_min`,
  `MultiHypergraph.natDegree_interiorPoly_add_one_le_min`: polymatroid basis exchange, activity
  bounds, unique zero-passivity hypertree, and evaluations and degree bounds for `interiorPoly`.
- `MultiHypergraph.card_hypertrees_completeTwoThree`,
  `MultiHypergraph.interiorPoly_completeTwoThree`, `MultiHypergraph.completeTwoThree_witness_spec`:
  explicit `K_{2, 3}` hypertree count, interior polynomial `1 + 2 X`, and `[Nontrivial]` positive
  and negative activity witnesses.

## References

* Xiaxia Guan, Xian'an Jin, Tianlong Ma, *A direct and elementary proof of the well-definedness
  of the interior and exterior polynomials of hypergraphs*, arXiv:2201.12496 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace MultiHypergraph

/-! ### Elementary transfers, internal passivity/activity, and interior polynomials -/

section TransferDefs
variable {V E : Type*}

/-- The *elementary transfer* `elemTransfer f e₁ e₂` (`T_{e₁ → e₂}(f)`) obtained by first replacing
`f e₁` by `f e₁ - 1` (with `0 - 1 = 0` in `ℕ`) and then adding `1` at `e₂`. -/
noncomputable def elemTransfer (f : E → ℕ) (e₁ e₂ : E) : E → ℕ :=
  let f₁ := @Function.update E _ (Classical.decEq E) f e₁ (f e₁ - 1)
  @Function.update E _ (Classical.decEq E) f₁ e₂ (f₁ e₂ + 1)

/-- Definitional unfolding of `elemTransfer f e₁ e₂`. -/
lemma elemTransfer_def (f : E → ℕ) (e₁ e₂ : E) : elemTransfer f e₁ e₂ =
    let f₁ := @Function.update E _ (Classical.decEq E) f e₁ (f e₁ - 1)
    @Function.update E _ (Classical.decEq E) f₁ e₂ (f₁ e₂ + 1) := rfl

private lemma elemTransfer_eq_update [DecidableEq E] (f : E → ℕ) (e₁ e₂ : E) :
    elemTransfer f e₁ e₂ =
      let f₁ := Function.update f e₁ (f e₁ - 1); Function.update f₁ e₂ (f₁ e₂ + 1) := by
  rw [elemTransfer_def, Subsingleton.elim (Classical.decEq E) inferInstance]

/-- Transferring one unit from `e` to itself leaves `f` unchanged when `1 ≤ f e`. -/
@[simp, grind =] lemma elemTransfer_self {f : E → ℕ} {e : E} (h : 1 ≤ f e) :
    elemTransfer f e e = f := by
  classical ext x; rw [elemTransfer_eq_update]
  by_cases hx : x = e <;> [(subst hx; simp; omega); simp [hx]]

/-- Evaluating `elemTransfer f e₁ e₂` at the source `e₁ ≠ e₂` yields `f e₁ - 1`. -/
@[grind =] lemma elemTransfer_apply_first {f : E → ℕ} {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    elemTransfer f e₁ e₂ e₁ = f e₁ - 1 := by classical rw [elemTransfer_eq_update]; simp [hne]

/-- Evaluating `elemTransfer f e₁ e₂` at the target `e₂` (`e₁ ≠ e₂`) yields `f e₂ + 1`. -/
@[simp, grind =] lemma elemTransfer_apply_second {f : E → ℕ} {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    elemTransfer f e₁ e₂ e₂ = f e₂ + 1 := by classical rw [elemTransfer_eq_update]; simp [hne.symm]

/-- Evaluating `elemTransfer f e₁ e₂` at any index `e` distinct from `e₁` and `e₂` yields `f e`. -/
@[grind =] lemma elemTransfer_apply_other {f : E → ℕ} {e₁ e₂ e : E}
    (he₁ : e ≠ e₁) (he₂ : e ≠ e₂) :
    elemTransfer f e₁ e₂ e = f e := by classical rw [elemTransfer_eq_update]; simp [he₁, he₂]

private lemma sum_elemTransfer_mul {f : E → ℕ} {S : Finset E} {e₁ e₂ : E} (w : E → ℕ)
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hf₁ : 1 ≤ f e₁) :
    (∑ e ∈ S, elemTransfer f e₁ e₂ e * w e) + w e₁ = (∑ e ∈ S, f e * w e) + w e₂ := by
  classical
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

/-- An elementary transfer from `e₁ ∈ S` to `e₂ ∈ S` with `1 ≤ f e₁` preserves the sum over `S`. -/
theorem sum_elemTransfer {f : E → ℕ} {S : Finset E} {e₁ e₂ : E}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hf₁ : 1 ≤ f e₁) :
    ∑ e ∈ S, elemTransfer f e₁ e₂ e = ∑ e ∈ S, f e := by
  simpa using sum_elemTransfer_mul (fun _ ↦ 1) he₁ he₂ hf₁


end TransferDefs

section ActivityDefs
variable {V E : Type*} [LinearOrder E]

/-- A hyperedge `e` is *internally passive* in `f` with respect to `<` on `E` if `e ∈ H.edges`,
`1 ≤ f e`, and there exists `e' ∈ H.edges` with `e' < e` such that `elemTransfer f e e'` is a
spanning hypertree of `H`. -/
def IsInternallyPassive (H : MultiHypergraph V E) (f : E → ℕ) (e : E) : Prop :=
  e ∈ H.edges ∧ 1 ≤ f e ∧ ∃ e' ∈ H.edges, e' < e ∧ H.IsHypertree (elemTransfer f e e')

/-- Definitional unfolding of `H.IsInternallyPassive f e`. -/
lemma isInternallyPassive_def (H : MultiHypergraph V E) (f : E → ℕ) (e : E) :
    H.IsInternallyPassive f e ↔
      e ∈ H.edges ∧ 1 ≤ f e ∧ ∃ e' ∈ H.edges, e' < e ∧ H.IsHypertree (elemTransfer f e e') :=
  Iff.rfl

/-- Characterization of internal passivity `H.IsInternallyPassive f e`. -/
@[simp, grind =] lemma isInternallyPassive_iff {H : MultiHypergraph V E} {f : E → ℕ} {e : E} :
    H.IsInternallyPassive f e ↔
      e ∈ H.edges ∧ 1 ≤ f e ∧ ∃ e' ∈ H.edges, e' < e ∧ H.IsHypertree (elemTransfer f e e') :=
  Iff.rfl

/-- A hyperedge `e` is *internally active* in `f` with respect to `<` on `E` if `e ∈ H.edges` and
`e` is not internally passive in `f`. -/
def IsInternallyActive (H : MultiHypergraph V E) (f : E → ℕ) (e : E) : Prop :=
  e ∈ H.edges ∧ ¬ H.IsInternallyPassive f e

/-- Definitional unfolding of `H.IsInternallyActive f e`. -/
lemma isInternallyActive_def (H : MultiHypergraph V E) (f : E → ℕ) (e : E) :
    H.IsInternallyActive f e ↔ e ∈ H.edges ∧ ¬ H.IsInternallyPassive f e := Iff.rfl

/-- Characterization of internal activity `H.IsInternallyActive f e`. -/
@[simp, grind =] lemma isInternallyActive_iff {H : MultiHypergraph V E} {f : E → ℕ} {e : E} :
    H.IsInternallyActive f e ↔ e ∈ H.edges ∧ ¬ H.IsInternallyPassive f e := Iff.rfl

/-- The *internal passivity* `ī_<(f)` of `f` in `H`: the number of internally passive hyperedges
of `H` in `f`. -/
noncomputable def internalPassivity (H : MultiHypergraph V E) (f : E → ℕ) : ℕ :=
  #(@Finset.filter E (H.IsInternallyPassive f) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `H.internalPassivity f`. -/
lemma internalPassivity_def (H : MultiHypergraph V E) (f : E → ℕ) : H.internalPassivity f =
    #(@Finset.filter E (H.IsInternallyPassive f) (Classical.decPred _) H.edges) := rfl

/-- The *internal activity* `ι_<(f)` of `f` in `H`: the number of internally active hyperedges
of `H` in `f`. -/
noncomputable def internalActivity (H : MultiHypergraph V E) (f : E → ℕ) : ℕ :=
  #(@Finset.filter E (H.IsInternallyActive f) (Classical.decPred _) H.edges)

/-- Definitional unfolding of `H.internalActivity f`. -/
lemma internalActivity_def (H : MultiHypergraph V E) (f : E → ℕ) : H.internalActivity f =
    #(@Finset.filter E (H.IsInternallyActive f) (Classical.decPred _) H.edges) := rfl

/-- Kálmán's *ordered interior polynomial* `I_{H, <}(X) = ∑_{f ∈ B_H} X^{ī_<(f)} ∈ ℤ[X]`. -/
noncomputable def interiorPoly (H : MultiHypergraph V E) : Polynomial ℤ :=
  ∑ f ∈ H.hypertrees, Polynomial.X ^ H.internalPassivity f

/-- Definitional unfolding of `H.interiorPoly`. -/
lemma interiorPoly_def (H : MultiHypergraph V E) :
    H.interiorPoly = ∑ f ∈ H.hypertrees, Polynomial.X ^ H.internalPassivity f := rfl

end ActivityDefs

section ExchangeAndActivity
variable {V E : Type*}

/-- **Basis exchange for spanning hypertrees.** For any spanning hypertrees `f` and `g` of `H` and
any `e₁ ∈ H.edges` with `g e₁ < f e₁`, there exists `e₂ ∈ H.edges` with `f e₂ < g e₂` such that
`elemTransfer f e₁ e₂` is a spanning hypertree of `H`. -/
theorem IsHypertree.exists_elemTransfer {H : MultiHypergraph V E} {f g : E → ℕ}
    (hf : H.IsHypertree f) (hg : H.IsHypertree g) {e₁ : E} (he₁ : e₁ ∈ H.edges)
    (hlt : g e₁ < f e₁) :
    ∃ e₂ ∈ H.edges, f e₂ < g e₂ ∧ H.IsHypertree (elemTransfer f e₁ e₂) := by
  classical
  by_cases hV : H.verts.Nonempty
  · rcases (H.isHypertree_iff_polymatroid hV f).mp hf with ⟨hf_zero, hf_sum, hf_poly⟩
    rcases (H.isHypertree_iff_polymatroid hV g).mp hg with ⟨_, hg_sum, hg_poly⟩
    have hf₁ : 1 ≤ f e₁ := by omega
    let f' : E → ℕ := Function.update f e₁ (f e₁ - 1)
    have hf'_le : ∀ e : E, f' e ≤ f e := fun e ↦ by
      by_cases he : e = e₁ <;> [(subst he; simp [f']); simp [f', he]]
    have hf'_poly : ∀ S ⊆ H.edges, S.Nonempty → (∑ e ∈ S, f' e) + 1 ≤ H.edgeUnionCard S :=
      fun S hS hSne ↦
        (Nat.add_le_add_right (Finset.sum_le_sum fun e _ ↦ hf'_le e) 1).trans (hf_poly S hS hSne)
    by_contra hno; push Not at hno
    let tightFam : Finset (Finset E) :=
      H.edges.powerset.filter fun S ↦ S.Nonempty ∧ (∑ e ∈ S, f' e) + 1 = H.edgeUnionCard S
    let maxFam : Finset (Finset E) := tightFam.filter fun M ↦ ∀ T ∈ tightFam, M ⊆ T → T = M
    have hdisj : (maxFam : Set (Finset E)).PairwiseDisjoint id := by
      intro M₁ hM₁ M₂ hM₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro e he₁M he₂M
      rcases Finset.mem_filter.mp hM₁ with ⟨hM₁_t, hM₁_max⟩
      rcases Finset.mem_filter.mp hM₂ with ⟨hM₂_t, hM₂_max⟩
      rcases Finset.mem_filter.mp hM₁_t with ⟨hM₁_p, hM₁_ne, hM₁_eq⟩
      rcases Finset.mem_filter.mp hM₂_t with ⟨hM₂_p, _, hM₂_eq⟩
      have hinc_pos : 1 ≤ #(H.inc e) := by
        have h := hf_poly {e} (Finset.singleton_subset_iff.mpr (Finset.mem_powerset.mp hM₁_p he₁M))
          (Finset.singleton_nonempty e)
        rw [H.edgeUnionCard_singleton] at h; omega
      rcases Finset.card_pos.mp hinc_pos with ⟨v, hv⟩
      have hu_eq := isTight_union_of_inter_nonempty hf'_poly
        (Finset.mem_powerset.mp hM₁_p) (Finset.mem_powerset.mp hM₂_p) hM₁_eq hM₂_eq
        ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨e, he₁M, hv⟩, Finset.mem_biUnion.mpr ⟨e, he₂M, hv⟩⟩⟩
      have hu_mem : M₁ ∪ M₂ ∈ tightFam := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp hM₁_p) (Finset.mem_powerset.mp hM₂_p)),
         hM₁_ne.mono Finset.subset_union_left, hu_eq⟩
      exact hne ((hM₁_max (M₁ ∪ M₂) hu_mem Finset.subset_union_left).symm.trans
        (hM₂_max (M₁ ∪ M₂) hu_mem Finset.subset_union_right))
    let M := maxFam.biUnion id
    have hM_sub : M ⊆ H.edges := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨B, hB, heB⟩
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1 heB
    have hU_in_M : ∀ e₂ ∈ H.edges, f e₂ < g e₂ → e₂ ∈ M := by
      intro e₂ he₂ hfg₂
      have hnot_ht := (H.isHypertree_iff_polymatroid hV _).not.mp (hno e₂ he₂ hfg₂)
      have hzero_tr : ∀ e ∉ H.edges, elemTransfer f e₁ e₂ e = 0 := fun e he ↦ by
        have hne1 : e ≠ e₁ := fun h ↦ he (h ▸ he₁); have hne2 : e ≠ e₂ := fun h ↦ he (h ▸ he₂)
        rw [elemTransfer_apply_other hne1 hne2, hf_zero e he]
      have hsum_tr : (∑ e ∈ H.edges, elemTransfer f e₁ e₂ e) + 1 = #H.verts := by
        rw [sum_elemTransfer he₁ he₂ hf₁, hf_sum]
      have hnot_poly : ¬ ∀ S ⊆ H.edges, S.Nonempty →
          (∑ e ∈ S, elemTransfer f e₁ e₂ e) + 1 ≤ H.edgeUnionCard S :=
        fun hp ↦ hnot_ht ⟨hzero_tr, hsum_tr, hp⟩
      push Not at hnot_poly; rcases hnot_poly with ⟨S, hS_sub, hS_ne, hS_gt⟩
      have htr_eq : elemTransfer f e₁ e₂ = Function.update f' e₂ (f' e₂ + 1) := by
        rw [elemTransfer_eq_update]
      have he₂S : e₂ ∈ S := by
        by_contra he₂_not
        have hsum_eq : ∑ e ∈ S, elemTransfer f e₁ e₂ e = ∑ e ∈ S, f' e :=
          Finset.sum_congr rfl fun e he ↦ by
            rw [htr_eq, Function.update_of_ne (show e ≠ e₂ from fun h ↦ he₂_not (h ▸ he))]
        have := hf'_poly S hS_sub hS_ne; omega
      have hs1 := Finset.add_sum_erase S (elemTransfer f e₁ e₂) he₂S
      have hs2 := Finset.add_sum_erase S f' he₂S
      have hrest : ∑ e ∈ S.erase e₂, elemTransfer f e₁ e₂ e = ∑ e ∈ S.erase e₂, f' e :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [htr_eq, Function.update_of_ne (Finset.mem_erase.mp he).1]
      have hs_self : elemTransfer f e₁ e₂ e₂ = f' e₂ + 1 := by rw [htr_eq, Function.update_self]
      have hle_f' := hf'_poly S hS_sub hS_ne
      have hS_t : S ∈ tightFam :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_ne, by omega⟩
      obtain ⟨B, hB, hBmax⟩ := Finset.exists_max_image (tightFam.filter fun T ↦ S ⊆ T) Finset.card
        ⟨S, Finset.mem_filter.mpr ⟨hS_t, Finset.Subset.rfl⟩⟩
      rcases Finset.mem_filter.mp hB with ⟨hBt, hSB⟩
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hBt, fun T hTt hBT ↦
        (Finset.eq_of_subset_of_card_le hBT
          (hBmax T (Finset.mem_filter.mpr ⟨hTt, hSB.trans hBT⟩))).symm⟩, hSB he₂S⟩
    have hsum_M_le : ∑ e ∈ M, g e ≤ ∑ e ∈ M, f' e := by
      rw [Finset.sum_biUnion hdisj, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun B hB ↦ ?_
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hB).1 with ⟨hBp, hBne, hBeq⟩
      have hgB := hg_poly B (Finset.mem_powerset.mp hBp) hBne
      change ∑ e ∈ B, g e ≤ ∑ e ∈ B, f' e; omega
    have hout_le : ∀ e ∈ H.edges \ M, g e ≤ f e := fun e he ↦ by
      rw [Finset.mem_sdiff] at he; by_contra hlt_e
      exact he.2 (hU_in_M e he.1 (Nat.lt_of_not_ge hlt_e))
    have hsplit_g := (Finset.sum_sdiff hM_sub (f := g)).symm
    have hsplit_f := (Finset.sum_sdiff hM_sub (f := f)).symm
    by_cases he₁M : e₁ ∈ M
    · have hf'_M : ∑ e ∈ M, f' e = (f e₁ - 1) + ∑ e ∈ M \ {e₁}, f e :=
        Finset.sum_update_of_mem he₁M f (f e₁ - 1)
      have hf_M := Finset.sum_eq_add_sum_sdiff_singleton_of_mem he₁M f
      have hsdiff_le := Finset.sum_le_sum hout_le; omega
    · have hf'_M : ∑ e ∈ M, f' e = ∑ e ∈ M, f e :=
        Finset.sum_update_of_notMem he₁M f (f e₁ - 1)
      have he₁_sdiff : e₁ ∈ H.edges \ M := Finset.mem_sdiff.mpr ⟨he₁, he₁M⟩
      have hs1 := Finset.add_sum_erase (H.edges \ M) g he₁_sdiff
      have hs2 := Finset.add_sum_erase (H.edges \ M) f he₁_sdiff
      have hr : ∑ e ∈ (H.edges \ M).erase e₁, g e ≤ ∑ e ∈ (H.edges \ M).erase e₁, f e :=
        Finset.sum_le_sum fun e he ↦ hout_le e (Finset.erase_subset _ _ he)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hV
    rw [hf.eq_zero_of_verts_eq_empty hV, hg.eq_zero_of_verts_eq_empty hV] at hlt
    exact False.elim (lt_irrefl 0 hlt)

end ExchangeAndActivity

section OrderedActivity
variable {V E : Type*} [LinearOrder E]

/-- Internal activity and internal passivity partition `H.edges` for every `f : E → ℕ`. -/
theorem internalActivity_add_internalPassivity (H : MultiHypergraph V E) (f : E → ℕ) :
    H.internalActivity f + H.internalPassivity f = #H.edges := by
  classical
  rw [internalActivity_def, internalPassivity_def,
    Subsingleton.elim (Classical.decPred (H.IsInternallyActive f)) inferInstance,
    Subsingleton.elim (Classical.decPred (H.IsInternallyPassive f)) inferInstance]
  have hact : H.edges.filter (H.IsInternallyActive f) =
      H.edges.filter (fun e ↦ ¬ H.IsInternallyPassive f e) := by ext e; simp [IsInternallyActive]
  rw [hact, add_comm]; exact Finset.card_filter_add_card_filter_not _

/-- When `H.verts` and `H.edges` are nonempty, every spanning hypertree `f` of `H` satisfies
`H.internalPassivity f + 1 ≤ min #H.edges #H.verts`. -/
theorem IsHypertree.internalPassivity_add_one_le_min {H : MultiHypergraph V E} {f : E → ℕ}
    (hf : H.IsHypertree f) (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    H.internalPassivity f + 1 ≤ min #H.edges #H.verts := by
  classical
  have hPass_eq : H.internalPassivity f = #(H.edges.filter (H.IsInternallyPassive f)) := by
    rw [internalPassivity_def,
      Subsingleton.elim (Classical.decPred (H.IsInternallyPassive f)) inferInstance]
  rw [hPass_eq, le_min_iff]
  constructor
  · let emin := H.edges.min' hE
    have hnot_pass : ¬ H.IsInternallyPassive f emin := by
      rintro ⟨_, _, e', he', hlt, _⟩; exact not_lt_of_ge (Finset.min'_le H.edges e' he') hlt
    have hsub : H.edges.filter (H.IsInternallyPassive f) ⊆ H.edges.erase emin := fun e he ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnot_pass (h ▸ (Finset.mem_filter.mp he).2),
        (Finset.mem_filter.mp he).1⟩
    exact (Nat.add_le_add_right (Finset.card_le_card hsub) 1).trans_eq
      (Finset.card_erase_add_one (Finset.min'_mem H.edges hE))
  · rcases (H.isHypertree_iff_polymatroid hV f).mp hf with ⟨_, hsum, _⟩
    have hle_sum : #(H.edges.filter (H.IsInternallyPassive f)) ≤ ∑ e ∈ H.edges, f e := by
      calc
        #(H.edges.filter (H.IsInternallyPassive f))
          = ∑ _ ∈ H.edges.filter (H.IsInternallyPassive f), 1 := by simp
        _ ≤ ∑ e ∈ H.edges.filter (H.IsInternallyPassive f), f e :=
            Finset.sum_le_sum fun e he ↦ (Finset.mem_filter.mp he).2.2.1
        _ ≤ ∑ e ∈ H.edges, f e := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega

/-- Evaluating Kálmán's ordered interior polynomial at `1` counts the spanning hypertrees of `H`. -/
@[simp, grind =] theorem eval_one_interiorPoly (H : MultiHypergraph V E) :
    H.interiorPoly.eval 1 = (#H.hypertrees : ℤ) := by
  rw [interiorPoly_def, Polynomial.eval_finsetSum]; simp

/-- **Unique zero-passivity spanning hypertree.** Whenever `H` admits at least one spanning
hypertree, there exists a unique spanning hypertree `f₀` of `H` with `H.internalPassivity f₀ = 0`.
-/
theorem existsUnique_isHypertree_internalPassivity_eq_zero {H : MultiHypergraph V E}
    (hne : H.hypertrees.Nonempty) :
    ∃! f₀ : E → ℕ, H.IsHypertree f₀ ∧ H.internalPassivity f₀ = 0 := by
  classical
  let wt : (E → ℕ) → ℕ := fun f ↦ ∑ e ∈ H.edges, f e * #(H.edges.filter (· < e))
  obtain ⟨f₀, hf₀_mem, hf₀_min⟩ := Finset.exists_min_image H.hypertrees wt hne
  have hf₀ : H.IsHypertree f₀ := mem_hypertrees_iff.mp hf₀_mem
  have hf₀_pass0 : H.internalPassivity f₀ = 0 := by
    rw [internalPassivity_def,
      Subsingleton.elim (Classical.decPred (H.IsInternallyPassive f₀)) inferInstance,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro e he ⟨_, hfe, e', he', hlt, htr⟩
    have hwt_le : wt f₀ ≤ wt (elemTransfer f₀ e e') := hf₀_min _ (mem_hypertrees_iff.mpr htr)
    have hrk_lt : #(H.edges.filter (· < e')) < #(H.edges.filter (· < e)) :=
      Finset.card_lt_card
        ⟨fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hlt⟩,
         fun hsub ↦ lt_irrefl e'
          (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨he', hlt⟩))).2⟩
    have hbal := sum_elemTransfer_mul (fun x ↦ #(H.edges.filter (· < x))) he he' hfe
    dsimp only [wt] at hwt_le; omega
  have hno_diff : ∀ {f g : E → ℕ}, H.IsHypertree f → H.IsHypertree g →
      H.internalPassivity f = 0 → ∀ e ∈ H.edges,
      (∀ d ∈ H.edges, e < d → f d = g d) → ¬ g e < f e := by
    intro f g hf hg hfp0 e he hmax hlt
    obtain ⟨e₂, he₂, hfg₂, htr⟩ := hf.exists_elemTransfer hg he hlt
    have he₂_lt : e₂ < e := by
      rcases lt_trichotomy e₂ e with h | rfl | h
      · exact h
      · exact False.elim (lt_asymm hlt hfg₂)
      · exact False.elim ((ne_of_lt hfg₂) (hmax e₂ he₂ h))
    have hpos : 0 < H.internalPassivity f := by
      rw [internalPassivity_def,
        Subsingleton.elim (Classical.decPred (H.IsInternallyPassive f)) inferInstance]
      exact Finset.card_pos.mpr
        ⟨e, Finset.mem_filter.mpr ⟨he, he, by omega, e₂, he₂, he₂_lt, htr⟩⟩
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
  let emax := D.max' hD_ne
  rcases Finset.mem_filter.mp (Finset.max'_mem D hD_ne) with ⟨hemax_E, hemax_ne⟩
  have hmax : ∀ d ∈ H.edges, emax < d → g d = f₀ d := fun d hd hlt ↦ by
    by_contra hne_d
    exact not_lt_of_ge (Finset.le_max' D d (Finset.mem_filter.mpr ⟨hd, hne_d⟩)) hlt
  rcases lt_or_gt_of_ne hemax_ne with hlt | hgt
  · exact hno_diff hf₀ hg hf₀_pass0 emax hemax_E (fun d hd h ↦ (hmax d hd h).symm) hlt
  · exact hno_diff hg hf₀ hgp0 emax hemax_E hmax hgt

/-- Whenever `H` admits at least one spanning hypertree, evaluating Kálmán's ordered interior
polynomial at `0` yields `1`. -/
theorem eval_zero_interiorPoly {H : MultiHypergraph V E} (hne : H.hypertrees.Nonempty) :
    H.interiorPoly.eval 0 = 1 := by
  classical
  obtain ⟨f₀, ⟨hf₀, hf₀_p0⟩, hf₀_uniq⟩ := existsUnique_isHypertree_internalPassivity_eq_zero hne
  have hf₀_mem : f₀ ∈ H.hypertrees := mem_hypertrees_iff.mpr hf₀
  rw [interiorPoly_def, Polynomial.eval_finsetSum, Finset.sum_eq_single f₀]
  · simp [hf₀_p0]
  · intro f hf hne_f
    have hne0 : H.internalPassivity f ≠ 0 :=
      fun hp0 ↦ hne_f (hf₀_uniq f ⟨mem_hypertrees_iff.mp hf, hp0⟩)
    rw [Polynomial.eval_X_pow, zero_pow hne0]
  · exact fun h ↦ False.elim (h hf₀_mem)

/-- Whenever `H` admits at least one spanning hypertree, its interior polynomial is nonzero. -/
theorem interiorPoly_ne_zero {H : MultiHypergraph V E} (hne : H.hypertrees.Nonempty) :
    H.interiorPoly ≠ 0 := fun h0 ↦ by
  have h1 := eval_zero_interiorPoly hne; rw [h0, Polynomial.eval_zero] at h1; exact zero_ne_one h1

private lemma degree_interiorPoly_le {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    H.interiorPoly.degree ≤ ((min #H.edges #H.verts - 1 : ℕ) : WithBot ℕ) := by
  rw [interiorPoly_def]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun f hf ↦ ?_)
  rw [Polynomial.degree_X_pow]
  exact Nat.cast_le.mpr (by
    have := (mem_hypertrees_iff.mp hf).internalPassivity_add_one_le_min hV hE; omega)

/-- When `H.verts` and `H.edges` are nonempty, the degree (`WithBot ℕ`) of `H.interiorPoly` is
strictly bounded by `min #H.edges #H.verts` (equivalently `≤ min #H.edges #H.verts - 1`). -/
theorem degree_interiorPoly_lt_min {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    H.interiorPoly.degree < ((min #H.edges #H.verts : ℕ) : WithBot ℕ) := by
  have hpos : 0 < min #H.edges #H.verts :=
    lt_min (Finset.card_pos.mpr hE) (Finset.card_pos.mpr hV)
  exact (degree_interiorPoly_le hV hE).trans_lt (Nat.cast_lt.mpr (Nat.sub_lt hpos Nat.one_pos))

/-- When `H.verts` and `H.edges` are nonempty, the natural degree of `H.interiorPoly` satisfies
`H.interiorPoly.natDegree + 1 ≤ min #H.edges #H.verts`. -/
theorem natDegree_interiorPoly_add_one_le_min {H : MultiHypergraph V E}
    (hV : H.verts.Nonempty) (hE : H.edges.Nonempty) :
    H.interiorPoly.natDegree + 1 ≤ min #H.edges #H.verts := by
  have hpos : 1 ≤ min #H.edges #H.verts :=
    le_min (Finset.card_pos.mpr hE) (Finset.card_pos.mpr hV)
  have := Polynomial.natDegree_le_of_degree_le (degree_interiorPoly_le hV hE); omega

end OrderedActivity

/-! ### Interior polynomial of `K_{2, 3}` and `[Nontrivial]` activity witnesses -/

section CompleteTwoThree

private def unitBasis (i : Fin 3) : Fin 3 → ℕ := fun j ↦ if j = i then 1 else 0

private lemma unitBasis_injective : Function.Injective unitBasis := fun i j h ↦ by
  by_contra hij; have := congrFun h i; simp [unitBasis, hij] at this

private lemma hypertrees_completeTwoThree_eq :
    completeTwoThree.hypertrees = {unitBasis 0, unitBasis 1, unitBasis 2} := by
  ext f
  rw [mem_hypertrees_iff, isHypertree_completeTwoThree_iff, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> decide⟩
  by_cases h0 : f 0 = 1
  · left; ext j; fin_cases j <;> simp [unitBasis] <;> omega
  · by_cases h1 : f 1 = 1
    · right; left; ext j; fin_cases j <;> simp [unitBasis] <;> omega
    · right; right; ext j; fin_cases j <;> simp [unitBasis] <;> omega

/-- The complete `2 × 3` multi-hypergraph `K_{2, 3}` has exactly `3` spanning hypertrees. -/
@[simp, grind =] theorem card_hypertrees_completeTwoThree :
    #completeTwoThree.hypertrees = 3 := by
  rw [hypertrees_completeTwoThree_eq]
  have h01 : unitBasis 0 ≠ unitBasis 1 := fun h ↦ by simpa using unitBasis_injective h
  have h02 : unitBasis 0 ≠ unitBasis 2 := fun h ↦ by simpa using unitBasis_injective h
  have h12 : unitBasis 1 ≠ unitBasis 2 := fun h ↦ by simpa using unitBasis_injective h
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

private lemma elemTransfer_unitBasis (i j : Fin 3) :
    elemTransfer (unitBasis i) i j = unitBasis j := by
  by_cases hij : i = j
  · subst hij; exact elemTransfer_self (by simp [unitBasis])
  · ext k; by_cases hki : k = i
    · subst hki; rw [elemTransfer_apply_first hij]; simp [unitBasis, hij]
    · by_cases hkj : k = j
      · subst hkj; rw [elemTransfer_apply_second hij]; simp [unitBasis, Ne.symm hij]
      · rw [elemTransfer_apply_other hki hkj]; simp [unitBasis, hki, hkj]

private lemma isInternallyPassive_unitBasis_self {i : Fin 3} (hi : 0 < i) :
    completeTwoThree.IsInternallyPassive (unitBasis i) i := by
  refine ⟨Finset.mem_univ i, by simp [unitBasis], 0, Finset.mem_univ 0, hi, ?_⟩
  rw [elemTransfer_unitBasis, isHypertree_completeTwoThree_iff]; decide

private lemma not_isInternallyPassive_unitBasis_of_ne {i e : Fin 3} (he : e ≠ i) :
    ¬ completeTwoThree.IsInternallyPassive (unitBasis i) e := by
  rintro ⟨_, hfe, _⟩; simp [unitBasis, he] at hfe

private lemma internalPassivity_unitBasis (i : Fin 3) :
    completeTwoThree.internalPassivity (unitBasis i) = if i = 0 then 0 else 1 := by
  classical
  rw [internalPassivity_def,
    Subsingleton.elim (Classical.decPred (completeTwoThree.IsInternallyPassive (unitBasis i)))
      inferInstance]
  by_cases hi0 : i = 0
  · subst hi0; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    rintro e _ ⟨_, hfe, e', _, hlt, _⟩
    fin_cases e
    · exact False.elim (Fin.not_lt_zero e' hlt)
    · simp [unitBasis] at hfe
    · simp [unitBasis] at hfe
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hi0 h)]
    have hflt : completeTwoThree.edges.filter
        (completeTwoThree.IsInternallyPassive (unitBasis i)) = {i} := by
      ext e; simp only [completeTwoThree_edges, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun hp ↦ by by_contra hne; exact not_isInternallyPassive_unitBasis_of_ne hne hp,
        fun h ↦ by subst h; exact isInternallyPassive_unitBasis_self (Fin.pos_iff_ne_zero.mpr hi0)⟩
    rw [hflt, Finset.card_singleton]

/-- Kálmán's ordered interior polynomial of `K_{2, 3}` is `1 + 2 X`. -/
theorem interiorPoly_completeTwoThree :
    completeTwoThree.interiorPoly = 1 + 2 * Polynomial.X := by
  have h01 : unitBasis 0 ≠ unitBasis 1 := fun h ↦ by simpa using unitBasis_injective h
  have h02 : unitBasis 0 ≠ unitBasis 2 := fun h ↦ by simpa using unitBasis_injective h
  have h12 : unitBasis 1 ≠ unitBasis 2 := fun h ↦ by simpa using unitBasis_injective h
  rw [interiorPoly_def, hypertrees_completeTwoThree_eq,
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]), Finset.sum_singleton,
    internalPassivity_unitBasis 0, internalPassivity_unitBasis 1, internalPassivity_unitBasis 2]
  simp [two_mul]

/-- Explicit `[Nontrivial]` positive and negative witnesses on `completeTwoThree` (`Fin 2` and
`Fin 3`) for `IsSpanningTreeOfLevi`, `IsHypertree`, `IsInternallyPassive`, and
`IsInternallyActive`. -/
theorem completeTwoThree_witness_spec :
    (∃ T, completeTwoThree.IsSpanningTreeOfLevi T) ∧
      (∃ T, ¬ completeTwoThree.IsSpanningTreeOfLevi T) ∧
      (∃ f, completeTwoThree.IsHypertree f) ∧
      (∃ f, ¬ completeTwoThree.IsHypertree f) ∧
      (∃ f e, completeTwoThree.IsHypertree f ∧ completeTwoThree.IsInternallyPassive f e ∧
        ¬ completeTwoThree.IsInternallyActive f e) ∧
      (∃ f e, completeTwoThree.IsHypertree f ∧ completeTwoThree.IsInternallyActive f e ∧
        ¬ completeTwoThree.IsInternallyPassive f e) := by
  have hf1 : completeTwoThree.IsHypertree (unitBasis 1) := by
    rw [isHypertree_completeTwoThree_iff]; decide
  rcases hf1 with ⟨T₀, hT₀, hdeg₀⟩
  have hf1' : completeTwoThree.IsHypertree (unitBasis 1) := ⟨T₀, hT₀, hdeg₀⟩
  have hnot_tree : ¬ completeTwoThree.IsSpanningTreeOfLevi ⊥ := by
    rintro ⟨_, hbot⟩
    rcases hbot.connected (Sum.inl ⟨0, Finset.mem_univ _⟩) (Sum.inr ⟨0, Finset.mem_univ _⟩) with ⟨w⟩
    exact w.adj_snd (SimpleGraph.Walk.not_nil_of_ne (by simp))
  have hp1 : completeTwoThree.IsInternallyPassive (unitBasis 1) 1 :=
    isInternallyPassive_unitBasis_self (by decide : (0 : Fin 3) < 1)
  have hnot_p0 : ¬ completeTwoThree.IsInternallyPassive (unitBasis 1) 0 :=
    not_isInternallyPassive_unitBasis_of_ne (by decide : (0 : Fin 3) ≠ 1)
  exact ⟨⟨T₀, hT₀⟩, ⟨⊥, hnot_tree⟩, ⟨unitBasis 1, hf1'⟩,
    ⟨0, by rw [isHypertree_completeTwoThree_iff]; decide⟩,
    ⟨unitBasis 1, 1, hf1', hp1, fun ha ↦ ha.2 hp1⟩,
    ⟨unitBasis 1, 0, hf1', ⟨Finset.mem_univ 0, hnot_p0⟩, hnot_p0⟩⟩

end CompleteTwoThree

end MultiHypergraph
