module

public import PaperLib.Combinatorics.Hypergraph.FractionalMatching

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Füredi's Fractional Ryser Bound and Slot-Family Padding

This module proves Füredi's (1981) unconditional fractional Ryser bound `(r - 1) * ν(H)` for finite
`r`-partite hypergraphs (`2 ≤ r`) under standard Lean axioms, transfers the bound via private
dummy-vertex fiber padding to general finite nonempty-edge `d`-slot families and edge-injectively
colored hypergraphs, and constructs the `6`-vertex, `4`-hyperedge `3`-partite truncated Fano
sharpness witness (`Hypergraph.truncatedFanoHypergraph`).

## Main declarations

- `Hypergraph.IsPartite.fracMatchingWeight_le_of_matchingNum_le`,
  `Hypergraph.IsPartite.exists_isFracVertexCover_cost_le_of_matchingNum_le`,
  `Hypergraph.IsPartite.fracMatchingWeight_le_toNat_matchingNum`,
  `Hypergraph.IsPartite.exists_isFracVertexCover_cost_le_toNat_matchingNum`: Füredi's (1981)
  fractional Ryser theorem on finite `r`-partite hypergraphs (`2 ≤ r`).
- `Hypergraph.exists_nonneg_slot_cover_of_partite`,
  `Hypergraph.HasNonemptyEdges.exists_isFracVertexCover_cost_le_of_injOn_edgeSet`,
  `Hypergraph.HasNonemptyEdges.fracMatchingWeight_le_of_injOn_edgeSet`: general nonempty-edge
  `d`-slot-family and edge-injectively colored fractional Ryser bounds via dummy-vertex padding.
- `Hypergraph.truncatedFanoHypergraph`, `Hypergraph.isPartite_truncatedFanoHypergraph`,
  `Hypergraph.matchingNum_truncatedFanoHypergraph`, `Hypergraph.truncatedFanoHalfMatching`,
  `Hypergraph.isFracMatching_truncatedFanoHalfMatching`,
  `Hypergraph.fracMatchingWeight_truncatedFanoHalfMatching`: `6`-vertex `3`-partite truncated Fano
  hypergraph with `ν = 1` and fractional matching weight `2 = (3 - 1) * 1`.

## References

* Shira Zerbib, *Bounds on piercing and line-piercing numbers in families of convex sets in the
  plane*, arXiv:2303.16240 (2023) (source licensed under CC0 1.0).
-/

public section

open scoped Finset

namespace Hypergraph

private lemma sum_incEdges_eq_sum_edgeSet_ite {V : Type*} [Finite V]
    (H : Hypergraph V) (w : Set V → ℝ) (v : V) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset, w e =
      ∑ e ∈ (Set.toFinite E(H)).toFinset,
        @ite ℝ (v ∈ e) (Classical.propDecidable _) (w e) 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext e
  simp [mem_incEdges_iff, and_comm]

section FurediFractionalRyser

variable {V : Type*} [Fintype V]

private lemma card_eq_and_subset_tightVerts_of_forall_lt {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hu : H.IsUniform r) {w : Set V → ℝ} (hw : H.IsFracMatching' w)
    (hli : LinearIndependent ℝ (H.tightIncVec w))
    (hall_lt : ∀ f ∈ H.posEdgesFinset w, ((r - 1 : ℕ) : ℝ) * w f < 1) :
    (H.posEdgesFinset w).card = (H.tightVertsFinset w).card ∧
      ∀ e ∈ H.posEdgesFinset w, ∀ v ∈ e, v ∈ H.tightVertsFinset w := by
  classical
  let Epos := H.posEdgesFinset w
  let T := H.tightVertsFinset w
  have hcard_le : Epos.card ≤ T.card := card_posEdgesFinset_le_card_tightVertsFinset hli
  have hdeg_ge : ∀ v ∈ T, r ≤ (Epos.filter (v ∈ ·)).card := fun v hvT ↦ by
    have hload1 : H.vertexLoad w v = 1 := (mem_tightVertsFinset_iff.mp hvT).2
    set Ev := Epos.filter (v ∈ ·)
    have hsum_Ev : ∑ e ∈ Ev, w e = 1 := by
      rw [← hload1, vertexLoad_apply]
      have hsub : Ev ⊆ (Set.toFinite (H.incEdges v)).toFinset := fun e he ↦ by
        obtain ⟨he_pos, hve⟩ := Finset.mem_filter.mp he
        exact (Set.Finite.mem_toFinset _).mpr
          (mem_incEdges_iff.mpr ⟨(mem_posEdgesFinset_iff.mp he_pos).1, hve⟩)
      refine Finset.sum_subset hsub fun e he_inc he_nEv ↦ ?_
      rw [Set.Finite.mem_toFinset, mem_incEdges_iff] at he_inc
      have he_npos : e ∉ Epos := fun h ↦ he_nEv (Finset.mem_filter.mpr ⟨h, he_inc.2⟩)
      exact le_antisymm
        (not_lt.mp fun hpos ↦ he_npos (mem_posEdgesFinset_iff.mpr ⟨he_inc.1, hpos⟩)) (hw.nonneg e)
    by_contra hlt_r
    have hcard_r1 : Ev.card ≤ r - 1 := by omega
    rcases Ev.eq_empty_or_nonempty with hEv_emp | hEv_ne
    · rw [hEv_emp] at hsum_Ev; simp at hsum_Ev
    · have hmul_lt : ∑ e ∈ Ev, (((r - 1 : ℕ) : ℝ) * w e) < ∑ _ ∈ Ev, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty hEv_ne fun e he ↦ hall_lt e (Finset.mem_of_mem_filter e he)
      rw [← Finset.mul_sum, hsum_Ev, mul_one, Finset.sum_const, nsmul_eq_mul, mul_one] at hmul_lt
      have hcard_cast : (Ev.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_r1
      linarith
  have he_card : ∀ e ∈ Epos, ((Set.toFinite e).toFinset).card = r := fun e he ↦ by
    rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
    exact hu.ncard_eq (mem_posEdgesFinset_iff.mp he).1
  have he_inter_le : ∀ e ∈ Epos, (T.filter (· ∈ e)).card ≤ r := fun e he ↦ by
    rw [← he_card e he]
    exact Finset.card_le_card fun v hv ↦
      (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hv).2
  have hdouble : ∑ v ∈ T, (Epos.filter (v ∈ ·)).card = ∑ e ∈ Epos, (T.filter (· ∈ e)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hsum_ge : r * T.card ≤ ∑ v ∈ T, (Epos.filter (v ∈ ·)).card :=
    (show r * T.card = ∑ _ ∈ T, r by simp [mul_comm]).trans_le (Finset.sum_le_sum hdeg_ge)
  have hsum_le : ∑ e ∈ Epos, (T.filter (· ∈ e)).card ≤ r * Epos.card :=
    (Finset.sum_le_sum he_inter_le).trans_eq (by simp [mul_comm])
  have hcard_eq : Epos.card = T.card :=
    le_antisymm hcard_le (Nat.le_of_mul_le_mul_left ((hsum_ge.trans_eq hdouble).trans hsum_le)
      (by omega))
  have hsum_inter_eq : ∑ e ∈ Epos, (T.filter (· ∈ e)).card = ∑ _ ∈ Epos, r := by
    rw [show ∑ _ ∈ Epos, r = r * Epos.card by simp [mul_comm]]
    exact le_antisymm hsum_le (by rwa [← hcard_eq, hdouble] at hsum_ge)
  refine ⟨hcard_eq, fun e he v hve ↦ ?_⟩
  have hcard_inter_eq : (T.filter (· ∈ e)).card = r := by
    by_contra hne_r
    exact (Finset.sum_lt_sum he_inter_le ⟨e, he, lt_of_le_of_ne (he_inter_le e he) hne_r⟩).ne
      hsum_inter_eq
  have hfin_eq : T.filter (· ∈ e) = (Set.toFinite e).toFinset :=
    Finset.eq_of_subset_of_card_le
      (fun u hu ↦ (Set.Finite.mem_toFinset _).mpr (Finset.mem_filter.mp hu).2)
      (by rw [he_card e he, hcard_inter_eq])
  exact (Finset.mem_filter.mp (hfin_eq ▸ (Set.Finite.mem_toFinset _).mpr hve)).1

private lemma exists_heavy_edge_of_linearIndependent_tightIncVec {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hp : H.IsPartite r) {w : Set V → ℝ} (hw : H.IsFracMatching' w)
    (hli : LinearIndependent ℝ (H.tightIncVec w))
    (hne_pos : (H.posEdgesFinset w).Nonempty) :
    ∃ f ∈ H.posEdgesFinset w, 1 ≤ ((r - 1 : ℕ) : ℝ) * w f := by
  classical
  by_contra! hall_lt
  obtain ⟨hcard_eq, he_sub_T⟩ :=
    card_eq_and_subset_tightVerts_of_forall_lt hr hp.isUniform hw hli hall_lt
  let Epos := H.posEdgesFinset w
  let T := H.tightVertsFinset w
  obtain ⟨col, hcol⟩ := isPartite_iff_exists_coloring.mp hp
  let toVH : ↥T → V(H) := fun v ↦ ⟨v.val, (mem_tightVertsFinset_iff.mp v.property).1⟩
  have hcol_sum : ∀ (e : ↥Epos) (i : Fin r),
      ∑ v : ↥T, (if col (toVH v) = i then (1 : ℝ) else 0) * H.tightIncVec w e v = 1 :=
    fun e i ↦ by
      have heE : e.val ∈ E(H) := (mem_posEdgesFinset_iff.mp e.property).1
      obtain ⟨u, ⟨hue, huc⟩, hu_uniq⟩ := hcol e.val heE i
      let t : ↥T := ⟨u.val, he_sub_T e.val e.property u.val hue⟩
      have hterm : ∀ v : ↥T,
          (if col (toVH v) = i then (1 : ℝ) else 0) * H.tightIncVec w e v =
            if v = t then 1 else 0 := fun v ↦ by
        have hv_iff : (col (toVH v) = i ∧ (v : V) ∈ (e : Set V)) ↔ v = t :=
          ⟨fun ⟨hc, hv⟩ ↦ Subtype.ext (congrArg (fun x : V(H) ↦ x.val) (hu_uniq (toVH v) ⟨hv, hc⟩)),
            fun h ↦ by subst h; exact ⟨(show toVH t = u from Subtype.ext rfl).symm ▸ huc, hue⟩⟩
        rw [tightIncVec_apply]
        by_cases hvt : v = t
        · rcases hv_iff.mpr hvt with ⟨hc, hv⟩; split_ifs; norm_num
        · have hnot : ¬ (col (toVH v) = i ∧ (v : V) ∈ (e : Set V)) := mt hv_iff.mp hvt
          split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_ite_eq' Finset.univ t]
      simp
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let z : ↥T → ℝ := fun v ↦
    (if col (toVH v) = i₀ then 1 else 0) - (if col (toVH v) = i₁ then 1 else 0)
  let φ : (↥T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ v : ↥T, z v * x v
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hker : ∀ e : ↥Epos, H.tightIncVec w e ∈ LinearMap.ker φ := fun e ↦ by
    rw [LinearMap.mem_ker]
    change ∑ v : ↥T, z v * H.tightIncVec w e v = 0
    simp only [z, sub_mul, Finset.sum_sub_distrib, hcol_sum e i₀, hcol_sum e i₁, sub_self]
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    obtain ⟨e₀, he₀⟩ := hne_pos
    have he₀E : e₀ ∈ E(H) := (mem_posEdgesFinset_iff.mp he₀).1
    obtain ⟨u₀, ⟨hu₀e, hu₀c⟩, -⟩ := hcol e₀ he₀E i₀
    let t₀ : ↥T := ⟨u₀.val, he_sub_T e₀ he₀ u₀.val hu₀e⟩
    have hzt0 : z t₀ = 1 := by
      have : toVH t₀ = u₀ := Subtype.ext rfl
      simp [z, this, hu₀c, hi01]
    let x₀ : ↥T → ℝ := fun v ↦ if v = t₀ then 1 else 0
    have hφx0 : φ x₀ = 1 := by
      change ∑ v : ↥T, z v * (if v = t₀ then (1 : ℝ) else 0) = 1
      have h1 : (∑ v : ↥T, z v * if v = t₀ then (1 : ℝ) else 0) =
          ∑ v : ↥T, if v = t₀ then z v else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      rw [h1, Finset.sum_ite_eq' Finset.univ t₀]; simp [hzt0]
    intro htop
    have hx0_ker : x₀ ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hφx0] at hx0_ker
    exact one_ne_zero hx0_ker
  let S_span : Submodule ℝ (↥T → ℝ) := Submodule.span ℝ (Set.range (H.tightIncVec w))
  have hspan_ne_top : S_span ≠ ⊤ := fun htop ↦
    hker_ne_top (top_unique (htop ▸ Submodule.span_le.mpr (by rintro _ ⟨e, rfl⟩; exact hker e)))
  have hlt_dim : Module.finrank ℝ S_span < Module.finrank ℝ (↥T → ℝ) :=
    Submodule.finrank_lt hspan_ne_top
  rw [finrank_span_eq_card hli, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
    Fintype.card_coe] at hlt_dim
  exact absurd hcard_eq hlt_dim.ne

/-- **Füredi's Fractional Ryser Theorem (`IsFracMatching` form).** For `2 ≤ r` and any `p : ℕ`,
every `r`-partite hypergraph `H` on a finite ground type `V` with `H.matchingNum ≤ p` satisfies
`H.fracMatchingWeight w ≤ ((r - 1) * p : ℕ)` for every fractional matching `w` of `H`. -/
theorem IsPartite.fracMatchingWeight_le_of_matchingNum_le {r p : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hp : H.IsPartite r) (hν : H.matchingNum ≤ (p : ℕ∞))
    {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r - 1) * p : ℕ) := by
  classical
  induction p generalizing H w with
  | zero =>
    have hemp : E(H) = ∅ := by
      by_contra hne_E
      have hpos : 0 < H.matchingNum :=
        H.matchingNum_pos_iff_edgeSet_nonempty.mpr (Set.ne_empty_iff_nonempty.mp hne_E)
      exact (not_lt_of_ge hν) (by simpa using hpos)
    have hfin_emp : (Set.toFinite E(H)).toFinset = ∅ := by ext e; simp [hemp]
    rw [fracMatchingWeight_def, hfin_emp]; simp
  | succ p ih =>
    have hne : H.HasNonemptyEdges := hp.hasNonemptyEdges (by omega)
    obtain ⟨w₁, hw₁, hw₀_le, hli⟩ := hne.exists_linearIndependent_tightIncVec_of_isFracMatching hw
    let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
    rcases (H.posEdgesFinset w₁).eq_empty_or_nonempty with hemp_pos | hne_pos
    · have hw₁_zero : H.fracMatchingWeight w₁ = 0 := by
        rw [fracMatchingWeight_def]
        refine Finset.sum_eq_zero fun e he ↦ le_antisymm (not_lt.mp fun hpos ↦ ?_) (hw₁.nonneg e)
        exact Finset.notMem_empty e
          (hemp_pos ▸ mem_posEdgesFinset_iff.mpr ⟨(Set.Finite.mem_toFinset _).mp he, hpos⟩)
      exact hw₀_le.trans (hw₁_zero.trans_le (Nat.cast_nonneg _))
    · obtain ⟨f, hf_pos, hwf⟩ :=
        exists_heavy_edge_of_linearIndependent_tightIncVec hr hp hw₁ hli hne_pos
      have hfE : f ∈ E(H) := (mem_posEdgesFinset_iff.mp hf_pos).1
      have hf_ne : f.Nonempty := (hasNonemptyEdges_def H).mp hne f hfE
      let H' : Hypergraph V := H.deleteVertices f
      have hν' : H'.matchingNum ≤ (p : ℕ∞) := by
        rw [matchingNum_def]
        refine sSup_le ?_
        rintro _ ⟨M, hM, rfl⟩
        rw [Set.mem_ofPred_eq, isMatching_iff] at hM
        have hf_notMem_M : f ∉ M := fun hfM ↦ by
          obtain ⟨x, hxf⟩ := hf_ne
          exact Set.disjoint_left.mp (mem_deleteVertices_edgeSet_iff.mp (hM.1 hfM)).2 hxf hxf
        have hM_ins : H.IsMatching (insert f M) := by
          rw [isMatching_iff]
          refine ⟨Set.insert_subset hfE
            (fun e he ↦ (mem_deleteVertices_edgeSet_iff.mp (hM.1 he)).1), ?_⟩
          rw [Set.pairwise_insert_of_symm]
          exact ⟨hM.2, fun e he _ ↦ (mem_deleteVertices_edgeSet_iff.mp (hM.1 he)).2.symm⟩
        have hins_le : (insert f M).encard ≤ ((p + 1 : ℕ) : ℕ∞) :=
          hM_ins.encard_le_matchingNum.trans hν
        rw [Set.encard_insert_of_notMem hf_notMem_M] at hins_le
        have hMf : M.Finite := Set.toFinite M
        rw [hMf.encard_eq_coe_toFinset_card] at hins_le ⊢
        have hcard_le : hMf.toFinset.card + 1 ≤ p + 1 := by exact_mod_cast hins_le
        exact Nat.cast_le.mpr (by omega)
      obtain ⟨hw₁_ind, hw₁_ind_wt⟩ :=
        (H.isSubhypergraph_deleteVertices f).isFracMatching_indicator hw₁
      have hdisj_bound :
          ∑ e ∈ E₀.filter (fun e ↦ Disjoint e f), w₁ e ≤ ((r - 1) * p : ℕ) := by
        have hfin_eq : (Set.toFinite E(H')).toFinset = E₀.filter (fun e ↦ Disjoint e f) := by
          ext e; simp [H', E₀, mem_deleteVertices_edgeSet_iff]
        rw [← hfin_eq, ← hw₁_ind_wt]
        exact ih (hp.deleteVertices f) hν' hw₁_ind
      let E_hit : Finset (Set V) := E₀.filter fun e ↦ ¬ Disjoint e f
      have hf_in_hit : f ∈ E_hit := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hfE,
          let ⟨x, hxf⟩ := hf_ne; Set.not_disjoint_iff.mpr ⟨x, hxf, hxf⟩⟩
      let f₀ : Finset V := (Set.toFinite f).toFinset
      have hf₀_card : f₀.card = r := by
        rw [← Set.ncard_eq_toFinset_card f (Set.toFinite f)]
        exact hp.isUniform.ncard_eq hfE
      have hr_split : (1 : ℝ) + ((r - 1 : ℕ) : ℝ) = (r : ℝ) := by
        exact_mod_cast (show 1 + (r - 1) = r by omega)
      have hload_f_eq :
          ∑ v ∈ f₀, H.vertexLoad w₁ v = ∑ e ∈ E₀, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e := by
        simp only [vertexLoad_apply]
        rw [Finset.sum_congr rfl (fun v _ ↦ H.sum_incEdges_eq_sum_edgeSet_ite w₁ v),
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [show (∑ v ∈ f₀, if v ∈ e then w₁ e else 0) =
            ∑ v ∈ f₀, (if v ∈ e then (1 : ℝ) else 0) * w₁ e from
          Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
          ← Finset.sum_mul, Finset.card_filter]
        push_cast; rfl
      have hhit_term : ∀ e ∈ E_hit,
          (1 + if e = f then ((r - 1 : ℕ) : ℝ) else 0) * w₁ e ≤
            ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e := fun e he ↦ by
        by_cases hef : e = f
        · subst hef
          have hfilt_self : f₀.filter (· ∈ e) = f₀ :=
            Finset.filter_eq_self.mpr fun v hv ↦ (Set.Finite.mem_toFinset _).mp hv
          simp [hfilt_self, hf₀_card, hr_split]
        · simp only [hef, ite_false, add_zero, one_mul]
          obtain ⟨x, hxe, hxf⟩ := Set.not_disjoint_iff.mp (Finset.mem_filter.mp he).2
          have hcard1 : (1 : ℝ) ≤ ((f₀.filter (· ∈ e)).card : ℝ) := by
            exact_mod_cast Finset.card_pos.mpr
              ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hxf, hxe⟩⟩
          exact le_mul_of_one_le_left (hw₁.nonneg e) hcard1
      have hhit_sum_le : (∑ e ∈ E_hit, w₁ e) + ((r - 1 : ℕ) : ℝ) * w₁ f ≤ (r : ℝ) := by
        have hsplit_hit :
            ∑ e ∈ E_hit, (1 + if e = f then ((r - 1 : ℕ) : ℝ) else 0) * w₁ e =
              (∑ e ∈ E_hit, w₁ e) + ((r - 1 : ℕ) : ℝ) * w₁ f := by
          have hcongr : ∀ e ∈ E_hit,
              (1 + if e = f then ((r - 1 : ℕ) : ℝ) else 0) * w₁ e =
                w₁ e + (if e = f then ((r - 1 : ℕ) : ℝ) * w₁ e else 0) :=
            fun _ _ ↦ by split_ifs <;> ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq' E_hit f]
          simp [hf_in_hit]
        calc
          (∑ e ∈ E_hit, w₁ e) + ((r - 1 : ℕ) : ℝ) * w₁ f
            = ∑ e ∈ E_hit, (1 + if e = f then ((r - 1 : ℕ) : ℝ) else 0) * w₁ e := hsplit_hit.symm
          _ ≤ ∑ e ∈ E_hit, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e := Finset.sum_le_sum hhit_term
          _ ≤ ∑ e ∈ E₀, ((f₀.filter (· ∈ e)).card : ℝ) * w₁ e :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
                mul_nonneg (Nat.cast_nonneg _) (hw₁.nonneg e)
          _ = ∑ v ∈ f₀, H.vertexLoad w₁ v := hload_f_eq.symm
          _ ≤ ∑ _ ∈ f₀, (1 : ℝ) := Finset.sum_le_sum fun v _ ↦ by
              rw [vertexLoad_apply]; exact hw₁.sum_incEdges_le_one v
          _ = (r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hf₀_card]
      have htotal_w₁ : H.fracMatchingWeight w₁ ≤ ((r - 1) * (p + 1) : ℕ) := by
        rw [fracMatchingWeight_def,
          ← Finset.sum_filter_add_sum_filter_not E₀ (fun e ↦ Disjoint e f)]
        have hnat : (((r - 1) * p : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) =
            (((r - 1) * (p + 1) : ℕ) : ℝ) := by push_cast; ring
        linarith
      exact hw₀_le.trans htotal_w₁

/-- **Füredi's Fractional Ryser Theorem (`IsFracVertexCover` form).** For `2 ≤ r` and any `p : ℕ`,
every `r`-partite hypergraph `H` on a finite ground type `V` with `H.matchingNum ≤ p` admits a
fractional vertex cover `y : V → ℝ` satisfying `fracVertexCoverCost y ≤ ((r - 1) * p : ℕ)`. -/
theorem IsPartite.exists_isFracVertexCover_cost_le_of_matchingNum_le {r p : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hp : H.IsPartite r) (hν : H.matchingNum ≤ (p : ℕ∞)) :
    ∃ y : V → ℝ, H.IsFracVertexCover y ∧ fracVertexCoverCost y ≤ ((r - 1) * p : ℕ) :=
  ((hp.hasNonemptyEdges (by omega)).exists_isFracVertexCover_cost_le_iff _).mpr
    fun _ hw ↦ hp.fracMatchingWeight_le_of_matchingNum_le hr hν hw

/-- **Füredi's Fractional Ryser Bound in terms of `H.matchingNum.toNat`.** For `2 ≤ r`, every
fractional matching `w` of an `r`-partite hypergraph `H` on a finite ground type `V` satisfies
`H.fracMatchingWeight w ≤ ((r - 1) * H.matchingNum.toNat : ℕ)`. -/
theorem IsPartite.fracMatchingWeight_le_toNat_matchingNum {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hp : H.IsPartite r) {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r - 1) * H.matchingNum.toNat : ℕ) := by
  have hlt : H.matchingNum < ⊤ := H.matchingNum_lt_top (Set.toFinite _)
  exact hp.fracMatchingWeight_le_of_matchingNum_le hr (ENat.natCast_toNat hlt.ne).ge hw

/-- **Füredi's Fractional Transversal Bound in terms of `H.matchingNum.toNat`.** For `2 ≤ r`, every
`r`-partite hypergraph `H` on a finite ground type `V` admits a fractional vertex cover of cost at
most `((r - 1) * H.matchingNum.toNat : ℕ)`. -/
theorem IsPartite.exists_isFracVertexCover_cost_le_toNat_matchingNum {r : ℕ} (hr : 2 ≤ r)
    {H : Hypergraph V} (hp : H.IsPartite r) :
    ∃ y : V → ℝ,
      H.IsFracVertexCover y ∧ fracVertexCoverCost y ≤ ((r - 1) * H.matchingNum.toNat : ℕ) := by
  have hlt : H.matchingNum < ⊤ := H.matchingNum_lt_top (Set.toFinite _)
  exact hp.exists_isFracVertexCover_cost_le_of_matchingNum_le hr (ENat.natCast_toNat hlt.ne).ge

end FurediFractionalRyser

section SlotFamilyPadding

/-- **Finite `d`-slot-family fractional Ryser theorem (dummy-vertex padding corollary).** Given
`2 ≤ d`, a finite index type `α`, and a finite collection `E` of nonempty subsets of `Fin d × α`
meeting each slot fiber `{j} × α` (`j : Fin d`) in at most `1` element such that every pairwise
disjoint subfamily `M ⊆ E` has cardinality `M.card ≤ p`, there exists a nonnegative weight
`y : Fin d × α → ℝ` covering every `e ∈ E` (`1 ≤ ∑ v ∈ e, y v`) with total weight
`∑ v : Fin d × α, y v ≤ ((d - 1) * p : ℕ)`. -/
theorem exists_nonneg_slot_cover_of_partite {d p : ℕ} (hd : 2 ≤ d)
    {α : Type*} [Fintype α] (E : Finset (Finset (Fin d × α)))
    (hne : ∀ e ∈ E, e.Nonempty)
    (hpart : ∀ e ∈ E, ∀ j : Fin d, (e.filter fun v ↦ v.1 = j).card ≤ 1)
    (hmatch : ∀ M ⊆ E, (M : Set (Finset (Fin d × α))).Pairwise Disjoint → M.card ≤ p) :
    ∃ y : Fin d × α → ℝ, (∀ v, 0 ≤ y v) ∧ (∀ e ∈ E, 1 ≤ ∑ v ∈ e, y v) ∧
      ∑ v : Fin d × α, y v ≤ ((d - 1) * p : ℕ) := by
  classical
  let V_pad := Fin d × (α ⊕ ↥E)
  let pad : ↥E → Set V_pad := fun e_sub ↦
    {w : V_pad |
      match w.2 with
      | Sum.inl a => (w.1, a) ∈ e_sub.val
      | Sum.inr e' => e' = e_sub ∧ (e_sub.val.filter fun v ↦ v.1 = w.1) = ∅}
  have hinj_pad : Function.Injective pad := fun e₁ e₂ heq ↦
    Subtype.ext <| Finset.ext fun ⟨j, a⟩ ↦ by
      change ((j, Sum.inl a) : V_pad) ∈ pad e₁ ↔ ((j, Sum.inl a) : V_pad) ∈ pad e₂
      rw [heq]
  have hdisj_pad : ∀ {e₁ e₂ : ↥E}, Disjoint (pad e₁) (pad e₂) → Disjoint e₁.val e₂.val :=
    fun hdisj ↦ Finset.disjoint_left.mpr fun ⟨j, a⟩ h1 h2 ↦
      Set.disjoint_left.mp hdisj (show ((j, Sum.inl a) : V_pad) ∈ pad _ from h1)
        (show ((j, Sum.inl a) : V_pad) ∈ pad _ from h2)
  let H_pad : Hypergraph V_pad :=
    { vertexSet := Set.univ
      edgeSet := Set.range pad
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hp_pad : H_pad.IsPartite d := by
    rw [isPartite_def]
    refine ⟨fun j ↦ {w : V_pad | w.1 = j},
      fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.symm.trans h2),
      by ext w; simp [H_pad], ?_⟩
    rintro _ ⟨e_sub, rfl⟩ j
    let F := e_sub.val.filter fun v ↦ v.1 = j
    rcases F.eq_empty_or_nonempty with hF_emp | hF_ne
    · refine ⟨(j, Sum.inr e_sub), ⟨⟨rfl, hF_emp⟩, rfl⟩, ?_⟩
      rintro ⟨j', a | e'⟩ ⟨hmem, hj'⟩
      · dsimp only at hj'; subst hj'
        have hmemF : (j', a) ∈ F := Finset.mem_filter.mpr ⟨hmem, rfl⟩
        rw [hF_emp] at hmemF; exact (Finset.notMem_empty _ hmemF).elim
      · dsimp only at hj'; subst hj'
        exact congrArg (fun x ↦ (j', Sum.inr x)) hmem.1
    · obtain ⟨v₀, hv₀F⟩ := Finset.card_eq_one.mp
        (le_antisymm (hpart e_sub.val e_sub.property j) (Finset.card_pos.mpr hF_ne))
      obtain ⟨hv₀_e, hv₀_j⟩ := Finset.mem_filter.mp (hv₀F ▸ Finset.mem_singleton_self v₀)
      refine ⟨(j, Sum.inl v₀.2),
        ⟨(Prod.ext hv₀_j.symm rfl : (j, v₀.2) = v₀).symm ▸ hv₀_e, rfl⟩, ?_⟩
      rintro ⟨j', a | e'⟩ ⟨hmem, hj'⟩
      · dsimp only at hj'; subst hj'
        have haF : (j', a) = v₀ :=
          Finset.mem_singleton.mp (hv₀F ▸ Finset.mem_filter.mpr ⟨hmem, rfl⟩)
        have ha_eq : a = v₀.2 := congrArg Prod.snd haF
        simp [ha_eq]
      · dsimp only at hj'; subst hj'
        exact absurd hmem.2 hF_ne.ne_empty
  have hν_pad : H_pad.matchingNum ≤ (p : ℕ∞) := by
    rw [matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M_pad, hM_pad, rfl⟩
    rw [Set.mem_ofPred_eq, isMatching_iff] at hM_pad
    let S_sub : Finset ↥E := Finset.univ.filter fun e_sub ↦ pad e_sub ∈ M_pad
    have himg_pad : pad '' (S_sub : Set ↥E) = M_pad := by
      ext f
      simp only [S_sub, Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hmem, heq⟩ ↦ heq ▸ hmem, fun hfM ↦ let ⟨e_sub, he⟩ := hM_pad.1 hfM;
        ⟨e_sub, he ▸ hfM, he⟩⟩
    let M₀ : Finset (Finset (Fin d × α)) := S_sub.image Subtype.val
    have hM₀_sub : M₀ ⊆ E := fun _ he ↦
      let ⟨e_sub, _, h⟩ := Finset.mem_image.mp he
      h ▸ e_sub.property
    have hM₀_disj : (M₀ : Set (Finset (Fin d × α))).Pairwise Disjoint := by
      intro s₁ hs₁ s₂ hs₂ hne_val
      obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hs₂
      exact hdisj_pad (hM_pad.2 (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
        fun heq ↦ hne_val (congrArg Subtype.val (hinj_pad heq)))
    rw [← himg_pad, hinj_pad.encard_image, Set.encard_coe_eq_coe_finsetCard,
      ← Finset.card_image_of_injective S_sub Subtype.val_injective]
    exact Nat.cast_le.mpr (hmatch M₀ hM₀_sub hM₀_disj)
  obtain ⟨y_pad, hy_pad, hcost_pad⟩ :=
    hp_pad.exists_isFracVertexCover_cost_le_of_matchingNum_le hd hν_pad
  let rep : ↥E → Fin d × α := fun e_sub ↦ (hne e_sub.val e_sub.property).choose
  have hrep : ∀ e_sub : ↥E, rep e_sub ∈ e_sub.val :=
      fun e_sub ↦ (hne e_sub.val e_sub.property).choose_spec
  let y : Fin d × α → ℝ := fun v ↦
    y_pad (v.1, Sum.inl v.2) +
      ∑ e_sub : ↥E, if v = rep e_sub then ∑ k : Fin d, y_pad (k, Sum.inr e_sub) else 0
  refine ⟨y, fun v ↦ add_nonneg (hy_pad.nonneg _) (Finset.sum_nonneg fun _ _ ↦ by
      split_ifs; exacts [Finset.sum_nonneg fun _ _ ↦ hy_pad.nonneg _, le_rfl]), fun e he ↦ ?_, ?_⟩
  · let e_sub : ↥E := ⟨e, he⟩
    have hcov_pad : 1 ≤ ∑ w ∈ (Set.toFinite (pad e_sub)).toFinset, y_pad w :=
      hy_pad.one_le_sum_toFinset ⟨e_sub, rfl⟩
    let inlFin : Finset V_pad := e.image fun v ↦ (v.1, Sum.inl v.2)
    let inrFin : Finset V_pad := Finset.univ.image fun k : Fin d ↦ (k, Sum.inr e_sub)
    have hsub_union : (Set.toFinite (pad e_sub)).toFinset ⊆ inlFin ∪ inrFin := by
      rintro ⟨j, a | e'⟩ hw
      · have hw_pad : ((j, Sum.inl a) : V_pad) ∈ pad e_sub := (Set.Finite.mem_toFinset _).mp hw
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, a), hw_pad, rfl⟩)
      · have hw_pad : ((j, Sum.inr e') : V_pad) ∈ pad e_sub := (Set.Finite.mem_toFinset _).mp hw
        rw [hw_pad.1]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have hdisj_in : Disjoint inlFin inrFin := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
      exact Sum.inl_ne_inr (congrArg Prod.snd heq).symm
    have hinj_inl : Function.Injective (fun v : Fin d × α ↦ ((v.1, Sum.inl v.2) : V_pad)) := by
      intro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ h
      exact Prod.ext (congrArg (fun x : V_pad ↦ x.1) h)
        (Sum.inl.inj (congrArg (fun x : V_pad ↦ x.2) h))
    have hinj_inr : Function.Injective (fun k : Fin d ↦ ((k, Sum.inr e_sub) : V_pad)) :=
      fun _ _ h ↦ congrArg (fun x : V_pad ↦ x.1) h
    have hpad_le : ∑ w ∈ (Set.toFinite (pad e_sub)).toFinset, y_pad w ≤
        (∑ v ∈ e, y_pad (v.1, Sum.inl v.2)) + ∑ k : Fin d, y_pad (k, Sum.inr e_sub) := by
      calc
        ∑ w ∈ (Set.toFinite (pad e_sub)).toFinset, y_pad w
          ≤ ∑ w ∈ inlFin ∪ inrFin, y_pad w :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union fun w _ _ ↦ hy_pad.nonneg w
        _ = (∑ w ∈ inlFin, y_pad w) + ∑ w ∈ inrFin, y_pad w := Finset.sum_union hdisj_in
        _ = (∑ v ∈ e, y_pad (v.1, Sum.inl v.2)) + ∑ k : Fin d, y_pad (k, Sum.inr e_sub) := by
            rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj_inl h),
              Finset.sum_image (fun _ _ _ _ h ↦ hinj_inr h)]
    have hdum_le : ∑ k : Fin d, y_pad (k, Sum.inr e_sub) ≤
        ∑ v ∈ e, ∑ e' : ↥E, if v = rep e' then ∑ k : Fin d, y_pad (k, Sum.inr e') else 0 := by
      have h1 : ∑ k : Fin d, y_pad (k, Sum.inr e_sub) =
          ∑ v ∈ e, if v = rep e_sub then ∑ k : Fin d, y_pad (k, Sum.inr e_sub) else 0 := by
        rw [Finset.sum_ite_eq' e (rep e_sub)]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd (hrep e_sub) h).symm
      rw [h1]
      refine Finset.sum_le_sum fun v _ ↦ Finset.single_le_sum
        (f := fun e' : ↥E ↦ if v = rep e' then ∑ k : Fin d, y_pad (k, Sum.inr e') else 0)
        (fun _ _ ↦ by split_ifs; exacts [Finset.sum_nonneg fun _ _ ↦ hy_pad.nonneg _, le_rfl])
        (Finset.mem_univ e_sub)
    linarith [show ∑ v ∈ e, y v = (∑ v ∈ e, y_pad (v.1, Sum.inl v.2)) +
      ∑ v ∈ e, ∑ e' : ↥E, if v = rep e' then ∑ k : Fin d, y_pad (k, Sum.inr e') else 0 from
      Finset.sum_add_distrib]
  · have htot_eq : ∑ v : Fin d × α, y v = fracVertexCoverCost y_pad := by
      dsimp only [y]
      rw [Finset.sum_add_distrib, Finset.sum_comm]
      have hdum_tot :
          (∑ e_sub : ↥E, ∑ v : Fin d × α,
            if v = rep e_sub then ∑ k : Fin d, y_pad (k, Sum.inr e_sub) else 0) =
            ∑ k : Fin d, ∑ e_sub : ↥E, y_pad (k, Sum.inr e_sub) := by
        have h1 : ∀ e_sub : ↥E,
            (∑ v : Fin d × α,
              if v = rep e_sub then ∑ k : Fin d, y_pad (k, Sum.inr e_sub) else 0) =
              ∑ k : Fin d, y_pad (k, Sum.inr e_sub) := fun e_sub ↦ by
          simp [Finset.sum_ite_eq' Finset.univ (rep e_sub)]
        rw [Finset.sum_congr rfl fun e_sub _ ↦ h1 e_sub, Finset.sum_comm]
      rw [hdum_tot, fracVertexCoverCost_def, Fintype.sum_prod_type (f := y_pad),
        Fintype.sum_prod_type]
      simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    exact htot_eq.trans_le hcost_pad

/-- **Non-uniform edge-injectively colored fractional Ryser theorem (`IsFracVertexCover` form).**
On a finite ground type `V`, if `2 ≤ r`, `H` has nonempty hyperedges, `H.matchingNum ≤ p`, and
`c : V → Fin r` is injective on every hyperedge `e ∈ E(H)`, then `H` admits a fractional vertex
cover of cost at most `((r - 1) * p : ℕ)`. -/
theorem HasNonemptyEdges.exists_isFracVertexCover_cost_le_of_injOn_edgeSet
    {V : Type*} [Fintype V] {r p : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hν : H.matchingNum ≤ (p : ℕ∞))
    {c : V → Fin r} (hcol : ∀ e ∈ E(H), Set.InjOn c e) :
    ∃ y : V → ℝ, H.IsFracVertexCover y ∧ fracVertexCoverCost y ≤ ((r - 1) * p : ℕ) := by
  classical
  let E₀ : Finset (Set V) := (Set.toFinite E(H)).toFinset
  let liftEdge : Set V → Finset (Fin r × V) :=
    fun e ↦ ((Set.toFinite e).toFinset).image fun v ↦ (c v, v)
  have hinj_lift : Function.Injective liftEdge := fun e₁ e₂ heq ↦ by
    ext v
    have hmem : ((c v, v) : Fin r × V) ∈ liftEdge e₁ ↔ ((c v, v) : Fin r × V) ∈ liftEdge e₂ := by
      rw [heq]
    simpa [liftEdge] using hmem
  let E_slot : Finset (Finset (Fin r × V)) := E₀.image liftEdge
  have hne_slot : ∀ s ∈ E_slot, s.Nonempty := fun s hs ↦ by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨v, hv⟩ := (hasNonemptyEdges_def H).mp hne e ((Set.Finite.mem_toFinset _).mp he)
    exact ⟨(c v, v), Finset.mem_image.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv, rfl⟩⟩
  have hpart_slot : ∀ s ∈ E_slot, ∀ j : Fin r, (s.filter fun x ↦ x.1 = j).card ≤ 1 := by
    intro s hs j
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
    have heE : e ∈ E(H) := (Set.Finite.mem_toFinset _).mp he
    refine Finset.card_le_one_iff.mpr fun {x₁ x₂} hx₁ hx₂ ↦ ?_
    obtain ⟨hx₁s, hx₁j⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂s, hx₂j⟩ := Finset.mem_filter.mp hx₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx₁s
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hx₂s
    rw [hcol e heE ((Set.Finite.mem_toFinset _).mp hv₁)
      ((Set.Finite.mem_toFinset _).mp hv₂) (hx₁j.trans hx₂j.symm)]
  have hmatch_slot :
      ∀ M ⊆ E_slot, (M : Set (Finset (Fin r × V))).Pairwise Disjoint → M.card ≤ p := by
    intro M hM_sub hM_disj
    let M_orig : Finset (Set V) := E₀.filter fun e ↦ liftEdge e ∈ M
    have himg_M : M_orig.image liftEdge = M := by
      ext s
      simp only [M_orig, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, heM⟩, heq⟩ ↦ heq ▸ heM, fun hsM ↦ ?_⟩
      obtain ⟨e, heE₀, heq⟩ := Finset.mem_image.mp (hM_sub hsM)
      exact ⟨e, ⟨heE₀, heq ▸ hsM⟩, heq⟩
    have hM_H : H.IsMatching (M_orig : Set (Set V)) := by
      rw [isMatching_iff]
      refine ⟨fun e he ↦ (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp he).1, ?_⟩
      intro e₁ he₁ e₂ he₂ hne_e
      have hdisj := hM_disj (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
        fun heq ↦ hne_e (hinj_lift heq)
      exact Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ Finset.disjoint_left.mp hdisj
        (Finset.mem_image.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv₁, rfl⟩)
        (Finset.mem_image.mpr ⟨v, (Set.Finite.mem_toFinset _).mpr hv₂, rfl⟩)
    have hencard : ((M_orig : Set (Set V)).encard) ≤ (p : ℕ∞) :=
      hM_H.encard_le_matchingNum.trans hν
    rw [Set.encard_coe_eq_coe_finsetCard] at hencard
    rw [← himg_M, Finset.card_image_of_injective _ hinj_lift]
    exact Nat.cast_le.mp hencard
  obtain ⟨y_slot, hy_nonneg, hy_cov, hy_tot⟩ :=
    exists_nonneg_slot_cover_of_partite hr E_slot hne_slot hpart_slot hmatch_slot
  refine ⟨fun v ↦ ∑ j : Fin r, y_slot (j, v), ?_, ?_⟩
  · rw [isFracVertexCover_iff_sum_toFinset]
    refine ⟨fun v ↦ Finset.sum_nonneg fun j _ ↦ hy_nonneg (j, v), fun e he ↦ ?_⟩
    have h1 := hy_cov (liftEdge e)
      (Finset.mem_image_of_mem liftEdge ((Set.Finite.mem_toFinset _).mpr he))
    rw [Finset.sum_image (fun _ _ _ _ h ↦ congrArg Prod.snd h)] at h1
    exact h1.trans (Finset.sum_le_sum fun v _ ↦
      Finset.single_le_sum (fun j _ ↦ hy_nonneg (j, v)) (Finset.mem_univ (c v)))
  · rw [fracVertexCoverCost_def, Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hy_tot

/-- **Non-uniform edge-injectively colored fractional Ryser theorem (`IsFracMatching` form).**
On a finite ground type `V`, if `2 ≤ r`, `H` has nonempty hyperedges, `H.matchingNum ≤ p`, and
`c : V → Fin r` is injective on every hyperedge `e ∈ E(H)`, then every fractional matching `w` of
`H` satisfies `H.fracMatchingWeight w ≤ ((r - 1) * p : ℕ)`. -/
theorem HasNonemptyEdges.fracMatchingWeight_le_of_injOn_edgeSet
    {V : Type*} [Fintype V] {r p : ℕ} (hr : 2 ≤ r) {H : Hypergraph V}
    (hne : H.HasNonemptyEdges) (hν : H.matchingNum ≤ (p : ℕ∞))
    {c : V → Fin r} (hcol : ∀ e ∈ E(H), Set.InjOn c e)
    {w : Set V → ℝ} (hw : H.IsFracMatching' w) :
    H.fracMatchingWeight w ≤ ((r - 1) * p : ℕ) := by
  obtain ⟨y, hy, hy_cost⟩ := hne.exists_isFracVertexCover_cost_le_of_injOn_edgeSet hr hν hcol
  exact (hw.fracMatchingWeight_le_fracVertexCoverCost hy).trans hy_cost

end SlotFamilyPadding

section TruncatedFanoSharpness

private lemma sum_incEdges_indicator_half_le_one {V : Type*} [Finite V] {H : Hypergraph V} {v : V}
    {a b : Set V} (hab : a ≠ b) (ha : a ∈ E(H)) (hb : b ∈ E(H))
    (hiff : ∀ e ∈ E(H), v ∈ e → e = a ∨ e = b) (hva : v ∈ a) (hvb : v ∈ b) :
    ∑ e ∈ (Set.toFinite (H.incEdges v)).toFinset,
      E(H).indicator (fun _ ↦ (1 / 2 : ℝ)) e ≤ 1 := by
  classical
  have hinc : (Set.toFinite (H.incEdges v)).toFinset = {a, b} := by
    ext e
    simp only [Set.Finite.mem_toFinset, mem_incEdges_iff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨he, hv⟩ ↦ hiff e he hv,
      by rintro (rfl | rfl); exacts [⟨ha, hva⟩, ⟨hb, hvb⟩]⟩
  rw [hinc, Finset.sum_pair hab, Set.indicator_of_mem ha, Set.indicator_of_mem hb]
  norm_num

/-- The `6`-vertex, `4`-hyperedge `3`-partite *truncated Fano hypergraph* (Pasch configuration) on
`Fin 6` with parts `{0, 3}`, `{1, 4}`, `{2, 5}` and hyperedges
`{{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}}`. -/
def truncatedFanoHypergraph : Hypergraph (Fin 6) where
  vertexSet := Set.univ
  edgeSet := {{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem truncatedFanoHypergraph_vertexSet : V(truncatedFanoHypergraph) = Set.univ := by rfl

@[simp]
theorem truncatedFanoHypergraph_edgeSet :
    E(truncatedFanoHypergraph) = {{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}} := by rfl

/-- `truncatedFanoHypergraph` is `3`-partite (partitioned by residue modulo `3`). -/
theorem isPartite_truncatedFanoHypergraph : truncatedFanoHypergraph.IsPartite 3 := by
  rw [isPartite_iff_exists_coloring]
  refine ⟨fun v ↦ ⟨v.val.val % 3, Nat.mod_lt _ (by decide)⟩, ?_⟩
  have mkU : ∀ (x : Fin 6) {e : Set (Fin 6)} {i : Fin 3},
      x ∈ e → (⟨x.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i →
      (∀ w : Fin 6, w ∈ e → (⟨w.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i → w = x) →
      ∃! v : V(truncatedFanoHypergraph),
        (v : Fin 6) ∈ e ∧ (⟨v.val.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3) = i :=
    fun x {e} {i} hx hcx huniq ↦
      ⟨⟨x, Set.mem_univ _⟩, ⟨hx, hcx⟩, fun ⟨w, _⟩ ⟨hw, hcw⟩ ↦ Subtype.ext (huniq w hw hcw)⟩
  rintro e (rfl | rfl | rfl | rfl) i
  · fin_cases i
    exacts [mkU 0 (by simp) rfl (by decide), mkU 1 (by simp) rfl (by decide),
      mkU 2 (by simp) rfl (by decide)]
  · fin_cases i
    exacts [mkU 0 (by simp) rfl (by decide), mkU 4 (by simp) rfl (by decide),
      mkU 5 (by simp) rfl (by decide)]
  · fin_cases i
    exacts [mkU 3 (by simp) rfl (by decide), mkU 1 (by simp) rfl (by decide),
      mkU 5 (by simp) rfl (by decide)]
  · fin_cases i
    exacts [mkU 3 (by simp) rfl (by decide), mkU 4 (by simp) rfl (by decide),
      mkU 2 (by simp) rfl (by decide)]

/-- Every two hyperedges of `truncatedFanoHypergraph` intersect, so its matching number is `1`. -/
@[simp]
theorem matchingNum_truncatedFanoHypergraph : truncatedFanoHypergraph.matchingNum = 1 := by
  refine le_antisymm ?_ ?_
  · rw [matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    rw [Set.mem_ofPred_eq, isMatching_iff] at hM
    refine Set.encard_le_one_iff_subsingleton.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    by_contra hne
    have hd : ∀ x : Fin 6, x ∈ e₁ → x ∈ e₂ → False := Set.disjoint_left.mp (hM.2 he₁ he₂ hne)
    rcases hM.1 he₁ with rfl | rfl | rfl | rfl <;> rcases hM.1 he₂ with rfl | rfl | rfl | rfl <;>
      first
      | exact hne rfl
      | exact hd 0 (by decide) (by decide)
      | exact hd 1 (by decide) (by decide)
      | exact hd 2 (by decide) (by decide)
      | exact hd 3 (by decide) (by decide)
      | exact hd 4 (by decide) (by decide)
      | exact hd 5 (by decide) (by decide)
  · have hM : truncatedFanoHypergraph.IsMatching {{0, 1, 2}} := by
      rw [isMatching_iff]
      exact ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩
    simpa using hM.encard_le_matchingNum

/-- The uniform `1 / 2` hyperedge weight on `truncatedFanoHypergraph`. -/
noncomputable def truncatedFanoHalfMatching : Set (Fin 6) → ℝ :=
  E(truncatedFanoHypergraph).indicator fun _ ↦ (1 / 2 : ℝ)

lemma truncatedFanoHalfMatching_def :
    truncatedFanoHalfMatching = E(truncatedFanoHypergraph).indicator fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp]
theorem truncatedFanoHalfMatching_apply (e : Set (Fin 6)) :
    truncatedFanoHalfMatching e = E(truncatedFanoHypergraph).indicator (fun _ ↦ (1 / 2 : ℝ)) e := by
  rfl

private lemma fano_edges_ne :
    ({0, 1, 2} : Set (Fin 6)) ≠ {0, 4, 5} ∧ ({0, 1, 2} : Set (Fin 6)) ≠ {3, 1, 5} ∧
      ({0, 1, 2} : Set (Fin 6)) ≠ {3, 4, 2} ∧ ({0, 4, 5} : Set (Fin 6)) ≠ {3, 1, 5} ∧
      ({0, 4, 5} : Set (Fin 6)) ≠ {3, 4, 2} ∧ ({3, 1, 5} : Set (Fin 6)) ≠ {3, 4, 2} :=
  ⟨fun h ↦ by have : (1 : Fin 6) ∈ ({0, 4, 5} : Set (Fin 6)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (0 : Fin 6) ∈ ({3, 1, 5} : Set (Fin 6)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (0 : Fin 6) ∈ ({3, 4, 2} : Set (Fin 6)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (0 : Fin 6) ∈ ({3, 1, 5} : Set (Fin 6)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (0 : Fin 6) ∈ ({3, 4, 2} : Set (Fin 6)) := h ▸ (by simp); simp at this,
    fun h ↦ by have : (1 : Fin 6) ∈ ({3, 4, 2} : Set (Fin 6)) := h ▸ (by simp); simp at this⟩

/-- `truncatedFanoHalfMatching` is a fractional matching of `truncatedFanoHypergraph` (each of the
`6` vertices lies in exactly `2` of the `4` hyperedges). -/
theorem isFracMatching_truncatedFanoHalfMatching :
    truncatedFanoHypergraph.IsFracMatching' truncatedFanoHalfMatching := by
  classical
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := fano_edges_ne
  refine isFracMatching_iff'.mpr ⟨fun e ↦ by
      rw [truncatedFanoHalfMatching_apply, Set.indicator_apply]; split_ifs <;> norm_num,
    fun e he ↦ by rw [truncatedFanoHalfMatching_apply]; exact Set.indicator_of_notMem he _,
    fun v ↦ ?_⟩
  rw [truncatedFanoHalfMatching_def]
  fin_cases v
  · exact sum_incEdges_indicator_half_le_one hne01 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one hne02 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one hne03 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one hne23 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one hne13 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)
  · exact sum_incEdges_indicator_half_le_one hne12 (by simp) (by simp)
      (by rintro e (rfl | rfl | rfl | rfl) h <;> simp_all) (by simp) (by simp)

/-- On `truncatedFanoHypergraph` (`r = 3`, `ν = 1`), `truncatedFanoHalfMatching` achieves total
weight `2 = (3 - 1) * 1`, proving sharpness of Füredi's `(r - 1) * ν(H)` bound at `r = 3`. -/
@[simp]
theorem fracMatchingWeight_truncatedFanoHalfMatching :
    truncatedFanoHypergraph.fracMatchingWeight truncatedFanoHalfMatching = 2 := by
  obtain ⟨hne01, hne02, hne03, hne12, hne13, hne23⟩ := fano_edges_ne
  have hE : (Set.toFinite E(truncatedFanoHypergraph)).toFinset =
      {{0, 1, 2}, {0, 4, 5}, {3, 1, 5}, {3, 4, 2}} := by
    ext e; simp [truncatedFanoHypergraph_edgeSet]
  rw [fracMatchingWeight_def, hE,
    Finset.sum_insert (by simp [hne01, hne02, hne03]),
    Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_pair hne23]
  norm_num [truncatedFanoHalfMatching_def, truncatedFanoHypergraph_edgeSet]

end TruncatedFanoSharpness

end Hypergraph
