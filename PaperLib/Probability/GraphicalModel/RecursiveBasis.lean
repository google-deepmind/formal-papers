module

public import PaperLib.Probability.GraphicalModel.SemiGraphoidClosure
public import Mathlib.Data.List.TFAE

import PaperLib.Probability.GraphicalModel.ColliderWalk
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Recursive Basis and Three-Way Completeness of d-Separation

Linear-algebraic polymatroid completeness of d-separation via directed-path basis vectors over `ℚ`
and Geiger–Verma–Pearl's three-way equivalence between d-separation, semi-graphoid derivability from
the recursive basis, and polymatroid conditional mutual information vanishing, together with a
non-trivial collider-descendant witness on `Fin 4`.

## Main declarations

- `ProbabilityTheory.not_dSeparated_imp_exists_polymatroidRank_condMutualInfo_ne_zero`
- `ProbabilityTheory.tfae_recursiveBasis_dSeparated`
- `ProbabilityTheory.dSeparated_iff_semiGraphoidClosure_recursiveBasis`
- `ProbabilityTheory.dSeparated_iff_forall_isPolymatroidRank_condMutualInfo_eq_zero`
- `ProbabilityTheory.semiGraphoidClosure_recursiveBasis_iff_forall_isPolymatroidRank`
- `ProbabilityTheory.exists_nontrivial_recursiveBasis_witnesses`

## References

* Batya Kenig, *Approximate Implication for Probabilistic Graphical Models*, arXiv:2310.13942
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Function Relation
open scoped BigOperators

namespace ProbabilityTheory

section LinearCompleteness

variable {V : Type*}

private def spanVec (vec : V → (V → ℚ)) (S : Finset V) : Submodule ℚ (V → ℚ) :=
  Submodule.span ℚ (vec '' (S : Set V))

private instance instFiniteDimensionalSpanVec (vec : V → (V → ℚ)) (S : Finset V) :
    FiniteDimensional ℚ (spanVec vec S) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (S.finite_toSet.image vec))

private def finrankSpanVec (vec : V → (V → ℚ)) (S : Finset V) : ℝ :=
  (Module.finrank ℚ (spanVec vec S) : ℝ)

private lemma isPolymatroidRank_finrankSpanVec [DecidableEq V] (vec : V → (V → ℚ)) :
    InformationTheory.IsPolymatroidRank (finrankSpanVec vec) := by
  refine ⟨Nat.cast_eq_zero.mpr
      ((congr_arg (fun p : Submodule ℚ (V → ℚ) ↦ Module.finrank ℚ p)
        (by simp [spanVec])).trans (finrank_bot ℚ (V → ℚ))),
    fun S T hST ↦ Nat.cast_le.mpr (Submodule.finrank_mono
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST)))), fun S T ↦ ?_⟩
  have hsup : spanVec vec (S ∪ T) = spanVec vec S ⊔ spanVec vec T := by
    simp [spanVec, Finset.coe_union, Set.image_union, Submodule.span_union]
  have hinf : spanVec vec (S ∩ T) ≤ spanVec vec S ⊓ spanVec vec T :=
    le_inf (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
      (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)))
  have h1 : Module.finrank ℚ (spanVec vec (S ∩ T)) ≤
      Module.finrank ℚ (↥(spanVec vec S ⊓ spanVec vec T)) := Submodule.finrank_mono hinf
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (spanVec vec S) (spanVec vec T)
  rw [← hsup] at h2; simp only [finrankSpanVec]
  exact_mod_cast (by omega : Module.finrank ℚ (spanVec vec (S ∪ T)) +
    Module.finrank ℚ (spanVec vec (S ∩ T)) ≤
    Module.finrank ℚ (spanVec vec S) + Module.finrank ℚ (spanVec vec T))

private lemma condMutualInfo_finrankSpanVec_eq_zero_of_parent [Fintype V] [DecidableEq V]
    {H : Digraph V} {σ : Fin (Fintype.card V) ≃ V}
    (vec : V → (V → ℚ))
    (hvec : ∀ v, vec v = if H.parentFinset v = ∅ then (fun u ↦ if u = v then 1 else 0)
      else ∑ p ∈ H.parentFinset v, vec p)
    (hsupp : ∀ v w, (σ.symm v).val < (σ.symm w).val → vec v w = 0)
    {v : V} {R P : Finset V} (hHP : H.parentFinset v ⊆ P)
    (hRP_lt : ∀ w ∈ R ∪ P, (σ.symm w).val < (σ.symm v).val) :
    InformationTheory.condMutualInfo (finrankSpanVec vec) {v} R P = 0 := by
  classical
  have hspan_ins : ∀ S : Finset V, spanVec vec ({v} ∪ S) = (ℚ ∙ vec v) ⊔ spanVec vec S := by
    intro S; dsimp only [spanVec]; rw [Finset.coe_union, Set.image_union, Submodule.span_union]
    simp
  by_cases hpa : H.parentFinset v = ∅
  · have hv_eq : vec v = fun u ↦ if u = v then 1 else 0 := by
      have h := hvec v; split_ifs at h; exact h
    have hv_ne : vec v ≠ 0 := fun h0 ↦ by
      have := congrFun h0 v; rw [hv_eq] at this; simp at this
    have hv_not_RP : vec v ∉ spanVec vec (R ∪ P) := by
      intro hmem
      have hle : spanVec vec (R ∪ P) ≤ LinearMap.ker (LinearMap.proj (R := ℚ) v) := by
        refine Submodule.span_le.mpr ?_; rintro _ ⟨w, hw, rfl⟩
        exact hsupp w v (hRP_lt w (Finset.mem_coe.mp hw))
      have := LinearMap.mem_ker.mp (hle hmem)
      simp only [LinearMap.proj_apply, hv_eq, ↓reduceIte] at this; exact one_ne_zero this
    have hv_not_P : vec v ∉ spanVec vec P := fun hmem ↦
      hv_not_RP (Submodule.span_mono (Set.image_mono
        (Finset.coe_subset.mpr Finset.subset_union_right)) hmem)
    have hadd : ∀ U : Submodule ℚ (V → ℚ), vec v ∉ U →
        Module.finrank ℚ (↥((ℚ ∙ vec v) ⊔ U)) = Module.finrank ℚ U + 1 := by
      intro U hvU
      have hdisj : (ℚ ∙ vec v) ⊓ U = ⊥ := by
        rw [eq_bot_iff]; intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx.1
        by_cases hc : c = 0
        · simp [hc]
        · exact (hvU (by simpa [hc] using U.smul_mem c⁻¹ hx.2)).elim
      have h := Submodule.finrank_sup_add_finrank_inf_eq (ℚ ∙ vec v) U
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv_ne] at h; omega
    have h1 : finrankSpanVec vec ({v} ∪ P) = finrankSpanVec vec P + 1 := by
      dsimp only [finrankSpanVec]; rw [hspan_ins]; exact_mod_cast hadd _ hv_not_P
    have h2 : finrankSpanVec vec ({v} ∪ R ∪ P) = finrankSpanVec vec (R ∪ P) + 1 := by
      have heq : {v} ∪ R ∪ P = {v} ∪ (R ∪ P) := Finset.union_assoc {v} R P
      dsimp only [finrankSpanVec]; rw [heq, hspan_ins]; exact_mod_cast hadd _ hv_not_RP
    simp only [InformationTheory.condMutualInfo_apply, h1, h2]; ring
  · have hv_eq : vec v = ∑ p ∈ H.parentFinset v, vec p := by
      have h := hvec v; split_ifs at h; exact h
    have hv_in_P : vec v ∈ spanVec vec P := by
      rw [hv_eq]; exact Submodule.sum_mem _ fun p hp ↦
        Submodule.subset_span ⟨p, Finset.mem_coe.mpr (hHP hp), rfl⟩
    have hv_in_RP : vec v ∈ spanVec vec (R ∪ P) :=
      Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)) hv_in_P
    have h1 : spanVec vec ({v} ∪ P) = spanVec vec P := by
      rw [hspan_ins, sup_eq_right]
      exact (Submodule.span_singleton_le_iff_mem (vec v) (spanVec vec P)).mpr hv_in_P
    have h2 : spanVec vec ({v} ∪ R ∪ P) = spanVec vec (R ∪ P) := by
      rw [Finset.union_assoc, hspan_ins, sup_eq_right]
      exact (Submodule.span_singleton_le_iff_mem (vec v) (spanVec vec (R ∪ P))).mpr hv_in_RP
    simp only [InformationTheory.condMutualInfo_apply, finrankSpanVec]; rw [h1, h2]; ring

private lemma condMutualInfo_finrankSpanVec_ne_zero [DecidableEq V]
    (vec : V → (V → ℚ)) (A B C : Finset V) {w : V → ℚ}
    (hwA : w ∈ spanVec vec (A ∪ C)) (hwB : w ∈ spanVec vec (B ∪ C)) (hwC : w ∉ spanVec vec C) :
    InformationTheory.condMutualInfo (finrankSpanVec vec) A B C ≠ 0 := by
  have hlt : spanVec vec C < spanVec vec (A ∪ C) ⊓ spanVec vec (B ∪ C) :=
    lt_of_le_of_ne
      (le_inf
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right)))
        (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.subset_union_right))))
      (fun heq ↦ hwC (heq ▸ ⟨hwA, hwB⟩))
  have hfin_lt : Module.finrank ℚ (spanVec vec C) <
      Module.finrank ℚ (↥(spanVec vec (A ∪ C) ⊓ spanVec vec (B ∪ C))) :=
    Submodule.finrank_lt_finrank_of_lt hlt
  have hsup : spanVec vec (A ∪ B ∪ C) = spanVec vec (A ∪ C) ⊔ spanVec vec (B ∪ C) := by
    have heq : A ∪ B ∪ C = (A ∪ C) ∪ (B ∪ C) := by ext x; simp
    dsimp only [spanVec]; rw [heq, Finset.coe_union, Set.image_union, Submodule.span_union]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (spanVec vec (A ∪ C)) (spanVec vec (B ∪ C))
  rw [← hsup] at hadd
  simp only [InformationTheory.condMutualInfo_apply, finrankSpanVec]
  have hreal : (Module.finrank ℚ (spanVec vec (A ∪ B ∪ C)) : ℝ) +
      (Module.finrank ℚ (spanVec vec C) : ℝ) <
      (Module.finrank ℚ (spanVec vec (A ∪ C)) : ℝ) +
      (Module.finrank ℚ (spanVec vec (B ∪ C)) : ℝ) := by exact_mod_cast (by omega)
  linarith

private lemma exists_vec_of_minTrail [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hnot : ¬ D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    ∃ (H : Digraph V) (vec : V → (V → ℚ)),
      (∀ u w, H.Adj u w → D.Adj u w) ∧
      (∀ v, vec v = if H.parentFinset v = ∅ then (fun u ↦ if u = v then 1 else 0)
        else ∑ p ∈ H.parentFinset v, vec p) ∧
      (∀ v w, (σ.symm v).val < (σ.symm w).val → vec v w = 0) ∧
      ∃ w : V → ℚ, w ∈ spanVec vec (A ∪ C) ∧ w ∈ spanVec vec (B ∪ C) ∧ w ∉ spanVec vec C := by
  classical
  obtain ⟨a, ha, b, hb, P, hP, hmin⟩ := Digraph.exists_min_trailScore hnot
  have hP_pos : 0 < P.length := Nat.pos_of_ne_zero fun h0 ↦ by
    have hab : a = b := by
      have h1 := P.getVert_zero; have h2 := P.getVert_length; rw [h0] at h2; exact h1.symm.trans h2
    exact Finset.disjoint_left.mp hAB ha (hab ▸ hb)
  let m := (Digraph.colliderIndices D P).card
  let col : Fin m ↪o ℕ := (Digraph.colliderIndices D P).orderEmbOfFin rfl
  have hcol_mem : ∀ r : Fin m, col r ∈ Digraph.colliderIndices D P := fun r ↦
    Finset.orderEmbOfFin_mem (Digraph.colliderIndices D P) rfl r
  have hcol_surj : ∀ k ∈ Digraph.colliderIndices D P, ∃ r : Fin m, col r = k := fun k hk ↦
    Set.mem_range.mp (Finset.range_orderEmbOfFin (Digraph.colliderIndices D P) rfl ▸ hk)
  have hcol_anc : ∀ r : Fin m, P.getVert (col r) ∈ D.ancestralClosure (C : Set V) := fun r ↦ by
    have hm := Digraph.mem_colliderIndices_iff.mp (hcol_mem r)
    have h := (hP.1.2.2 (col r - 1) (by omega)).1
    rw [show col r - 1 + 1 = col r by omega, show col r - 1 + 2 = col r + 1 by omega] at h
    exact h hm.2.2
  let c_end : Fin m → V := fun r ↦ (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose
  have hc_end : ∀ r : Fin m, c_end r ∈ C := fun r ↦
    (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose_spec.1
  let Q : ∀ r : Fin m, D.toSimpleGraphInclusive.Walk (P.getVert (col r)) (c_end r) := fun r ↦
    (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose_spec.2.choose
  have hQ_dir : ∀ r : Fin m, Digraph.IsDirWalk (Q r) := fun r ↦
    (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose_spec.2.choose_spec.1
  have hQ_len : ∀ r : Fin m, (Q r).length = Digraph.colliderDist D C (P.getVert (col r)) := fun r ↦
    (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose_spec.2.choose_spec.2.1
  have hQ_notC : ∀ r : Fin m, ∀ s < (Q r).length, (Q r).getVert s ∉ C := fun r ↦
    (hD.exists_shortest_dirWalk_to_C C (hcol_anc r)).choose_spec.2.choose_spec.2.2
  have hQP_inter : ∀ (r : Fin m) {t j : ℕ}, t ≤ (Q r).length → j ≤ P.length →
      (Q r).getVert t = P.getVert j → t = 0 ∧ j = col r := fun r {_ _} ht hj heq ↦
    hD.minTrail_dirWalk_inter_eq_start hσ ha hb hP hmin (hcol_mem r) (hc_end r) (hQ_dir r)
      (hQ_len r) (hQ_notC r) ht hj heq
  have hQQ_disj : ∀ {r₁ r₂ : Fin m}, r₁ ≠ r₂ → ∀ {t₁ t₂ : ℕ}, t₁ ≤ (Q r₁).length →
      t₂ ≤ (Q r₂).length → (Q r₁).getVert t₁ ≠ (Q r₂).getVert t₂ := by
    intro r₁ r₂ hr t₁ t₂ ht₁ ht₂ heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hr) with hlt | hgt
    · exact hD.minTrail_dirWalk_disjoint_of_lt hσ ha hb hP hmin (hcol_mem r₁) (hcol_mem r₂)
        (col.strictMono hlt) (hc_end r₁) (hc_end r₂) (hQ_dir r₁) (hQ_len r₁) (hQ_notC r₁)
        (hQ_dir r₂) (hQ_len r₂) (hQ_notC r₂) ht₁ heq
    · exact hD.minTrail_dirWalk_disjoint_of_lt hσ ha hb hP hmin (hcol_mem r₂) (hcol_mem r₁)
        (col.strictMono hgt) (hc_end r₂) (hc_end r₁) (hQ_dir r₂) (hQ_len r₂) (hQ_notC r₂)
        (hQ_dir r₁) (hQ_len r₁) (hQ_notC r₁) ht₂ heq.symm
  let segLo : Fin (m + 1) → ℕ := fun r ↦ if h : r.val = 0 then 0 else col ⟨r.val - 1, by omega⟩
  let segHi : Fin (m + 1) → ℕ := fun r ↦ if h : r.val = m then P.length else col ⟨r.val, by omega⟩
  have hseg_lt : ∀ r : Fin (m + 1), segLo r < segHi r ∧ segHi r ≤ P.length := by
    intro r; dsimp only [segLo, segHi]; split_ifs with h0 hm hm
    · exact ⟨hP_pos, le_rfl⟩
    · exact ⟨(Digraph.mem_colliderIndices_iff.mp (hcol_mem _)).1,
        le_of_lt (Digraph.mem_colliderIndices_iff.mp (hcol_mem _)).2.1⟩
    · exact ⟨(Digraph.mem_colliderIndices_iff.mp (hcol_mem _)).2.1, le_rfl⟩
    · exact ⟨col.strictMono (by rw [Fin.lt_def]; dsimp; omega),
        le_of_lt (Digraph.mem_colliderIndices_iff.mp (hcol_mem _)).2.1⟩
  have hseg_nocol : ∀ (r : Fin (m + 1)) (k : ℕ), segLo r < k → k < segHi r →
      k ∉ Digraph.colliderIndices D P := by
    intro r k hk1 hk2 hk; obtain ⟨j, rfl⟩ := hcol_surj k hk
    by_cases hj : j.val < r.val
    · have hle : col j ≤ segLo r := by
        dsimp only [segLo]; split_ifs with h
        · omega
        · exact col.monotone (by simp [Fin.le_def]; omega)
      omega
    · have hge : segHi r ≤ col j := by
        dsimp only [segHi]; split_ifs with h
        · omega
        · exact col.monotone (by simp [Fin.le_def]; omega)
      omega
  have hP_edge : ∀ k < P.length,
      D.Adj (P.getVert k) (P.getVert (k + 1)) ∨ D.Adj (P.getVert (k + 1)) (P.getVert k) :=
    fun k hk ↦ by
      have h := P.adj_getVert_succ hk
      simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h
      exact h.2
  have hseg_mono : ∀ (r : Fin (m + 1)) {k₁ k₂ : ℕ}, segLo r ≤ k₁ → k₁ < k₂ → k₂ < segHi r →
      D.Adj (P.getVert k₁) (P.getVert (k₁ + 1)) → D.Adj (P.getVert k₂) (P.getVert (k₂ + 1)) := by
    intro r k₁ k₂ h1 h12 h2 hadj
    have hhi_le := (hseg_lt r).2
    induction k₂ with
    | zero => omega
    | succ k' ih =>
      have hk'_fwd : D.Adj (P.getVert k') (P.getVert (k' + 1)) := by
        by_cases heq : k₁ = k'
        · subst heq; exact hadj
        · exact ih (by omega) (by omega)
      rcases hP_edge (k' + 1) (by omega) with hfwd | hbwd
      · exact hfwd
      · exact (hseg_nocol r (k' + 1) (by omega) h2
          (Digraph.mem_colliderIndices_iff.mpr ⟨by omega, by omega, hk'_fwd, hbwd⟩)).elim
  let srcIdx : Fin (m + 1) → ℕ := fun r ↦
    if h : ∃ k, segLo r ≤ k ∧ k < segHi r ∧ D.Adj (P.getVert k) (P.getVert (k + 1))
    then Nat.find h else segHi r
  have hsrc_bounds : ∀ r : Fin (m + 1), segLo r ≤ srcIdx r ∧ srcIdx r ≤ segHi r := by
    intro r; dsimp only [srcIdx]; split_ifs with h
    · exact ⟨(Nat.find_spec h).1, le_of_lt (Nat.find_spec h).2.1⟩
    · exact ⟨le_of_lt (hseg_lt r).1, le_rfl⟩
  have hsrc_left : ∀ (r : Fin (m + 1)) (k : ℕ), segLo r ≤ k → k < srcIdx r →
      D.Adj (P.getVert (k + 1)) (P.getVert k) := by
    intro r k h1 h2
    have hhi_le := (hseg_lt r).2; have hsrc_le := (hsrc_bounds r).2
    have hnot : ¬ D.Adj (P.getVert k) (P.getVert (k + 1)) := by
      dsimp only [srcIdx] at h2; split_ifs at h2 with h
      · exact fun hadj ↦ Nat.find_min h h2 ⟨h1, lt_trans h2 (Nat.find_spec h).2.1, hadj⟩
      · exact fun hadj ↦ h ⟨k, h1, h2, hadj⟩
    exact (hP_edge k (by omega)).resolve_left hnot
  have hsrc_right : ∀ (r : Fin (m + 1)) (k : ℕ), srcIdx r ≤ k → k < segHi r →
      D.Adj (P.getVert k) (P.getVert (k + 1)) := by
    intro r k h1 h2
    have hsrc_fwd : D.Adj (P.getVert (srcIdx r)) (P.getVert (srcIdx r + 1)) := by
      have hsrc_lt : srcIdx r < segHi r := lt_of_le_of_lt h1 h2
      dsimp only [srcIdx] at hsrc_lt ⊢; split_ifs at hsrc_lt ⊢ with h
      · exact (Nat.find_spec h).2.2
      · exact (Nat.lt_irrefl _ hsrc_lt).elim
    by_cases heq : srcIdx r = k
    · subst heq; exact hsrc_fwd
    · exact hseg_mono r (hsrc_bounds r).1 (by omega) h2 hsrc_fwd
  have hsrc_ne_col : ∀ (r : Fin (m + 1)) (r' : Fin m), srcIdx r ≠ col r' := by
    intro r r' heq
    have hbounds := hsrc_bounds r; have hlt_seg := (hseg_lt r).1
    rcases lt_trichotomy (srcIdx r) (segLo r) with hlt1 | heq1 | hgt1
    · omega
    · by_cases hr0 : r.val = 0
      · have hlo0 : segLo r = 0 := by dsimp [segLo]; split_ifs; rfl
        rw [hlo0] at heq1; have := (Digraph.mem_colliderIndices_iff.mp (hcol_mem r')).1; omega
      · have hlo_eq : segLo r = col ⟨r.val - 1, by omega⟩ := by
          dsimp [segLo]; split_ifs; rfl
        have hcol_bwd := (Digraph.mem_colliderIndices_iff.mp (hcol_mem ⟨r.val - 1, by omega⟩)).2.2.2
        have hfwd := hsrc_right r (segLo r) (by omega) hlt_seg
        rw [hlo_eq] at hfwd
        exact hD.isOriented.not_adj_symm hfwd hcol_bwd
    · rcases lt_trichotomy (srcIdx r) (segHi r) with hlt2 | heq2 | hgt2
      · exact hseg_nocol r (srcIdx r) hgt1 hlt2 (heq ▸ hcol_mem r')
      · by_cases hrm : r.val = m
        · have hhi_eq : segHi r = P.length := by dsimp [segHi]; split_ifs; rfl
          rw [hhi_eq] at heq2; have := (Digraph.mem_colliderIndices_iff.mp (hcol_mem r')).2.1; omega
        · have hhi_eq : segHi r = col ⟨r.val, by omega⟩ := by
            dsimp [segHi]; split_ifs; rfl
          have hcol_fwd := (Digraph.mem_colliderIndices_iff.mp (hcol_mem ⟨r.val, by omega⟩)).2.2.1
          have hbwd := hsrc_left r (segHi r - 1) (by omega) (by omega)
          rw [hhi_eq] at hbwd
          rw [show col ⟨r.val, by omega⟩ - 1 + 1 = col ⟨r.val, by omega⟩ by omega] at hbwd
          exact hD.isOriented.not_adj_symm hcol_fwd hbwd
      · omega
  let H : Digraph V :=
    { Adj := fun u w ↦ D.Adj u w ∧
        ((∃ k < P.length, (P.getVert k = u ∧ P.getVert (k + 1) = w) ∨
          (P.getVert (k + 1) = u ∧ P.getVert k = w)) ∨
         (∃ (r : Fin m) (t : ℕ), t < (Q r).length ∧
           (Q r).getVert t = u ∧ (Q r).getVert (t + 1) = w)) }
  have hH_sub : ∀ u w, H.Adj u w → (σ.symm u).val < (σ.symm w).val := fun u w huw ↦
    Fin.lt_def.mp ((hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) huw.1)
  let basisVec : V → (V → ℚ) := fun v u ↦ if u = v then 1 else 0
  let vecStep : (n : ℕ) → ((m : ℕ) → m < n → m < Fintype.card V → (V → ℚ)) →
      n < Fintype.card V → (V → ℚ) := fun n ih hn ↦
    let v := σ ⟨n, hn⟩
    if H.parentFinset v = ∅ then basisVec v
    else ∑ p ∈ H.parentFinset v,
      if hp : (σ.symm p).val < n then ih (σ.symm p).val hp (σ.symm p).isLt else 0
  let vecAux : (n : ℕ) → n < Fintype.card V → (V → ℚ) :=
    WellFounded.fix Nat.lt_wfRel.wf vecStep
  let vec : V → (V → ℚ) := fun v ↦ vecAux (σ.symm v).val (σ.symm v).isLt
  have hvec_eq : ∀ v, vec v = if H.parentFinset v = ∅ then basisVec v
      else ∑ p ∈ H.parentFinset v, vec p := by
    intro v; dsimp only [vec, vecAux]; rw [WellFounded.fix_eq]; dsimp only [vecStep]
    have hv : σ ⟨(σ.symm v).val, (σ.symm v).isLt⟩ = v := by simp
    rw [hv]; split_ifs with h0
    · rfl
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hlt : (σ.symm p).val < (σ.symm v).val :=
        hH_sub p v (Digraph.mem_parentFinset_iff.mp hp)
      split_ifs; rfl
  have hvec_supp : ∀ v w, (σ.symm v).val < (σ.symm w).val → vec v w = 0 := by
    suffices h : ∀ n (hn : n < Fintype.card V) w, n < (σ.symm w).val →
        vecAux n hn w = 0 from fun v w hvw ↦ h _ _ w hvw
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn w hnw; dsimp only [vecAux]; rw [WellFounded.fix_eq]; dsimp only [vecStep]
      split_ifs with h0
      · dsimp only [basisVec]; split_ifs with heq
        · subst heq; rw [Equiv.symm_apply_apply] at hnw; exact (Nat.lt_irrefl _ hnw).elim
        · rfl
      · rw [Finset.sum_apply]; refine Finset.sum_eq_zero fun p hp ↦ ?_
        split_ifs with hp_lt
        · exact ih (σ.symm p).val hp_lt (σ.symm p).isLt w (lt_trans hp_lt hnw)
        · rfl
  have hpa_src : ∀ r : Fin (m + 1), H.parentFinset (P.getVert (srcIdx r)) = ∅ := by
    intro r; ext u; simp only [Digraph.mem_parentFinset_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hadj, ⟨k, hk, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨r', t, ht, rfl, heq⟩⟩
    · have hk_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; exact le_trans (hsrc_bounds r).2 (hseg_lt r).2) heq
      have hlo_le : segLo r ≤ k := by
        by_cases hr0 : r.val = 0
        · dsimp only [segLo]; split_ifs; omega
        · rcases lt_or_eq_of_le (hsrc_bounds r).1 with hlt | heq2
          · omega
          · exact (hsrc_ne_col r ⟨r.val - 1, by omega⟩
              (by dsimp [segLo] at heq2; split_ifs at heq2; exact heq2.symm)).elim
      have hbwd := hsrc_left r k hlo_le (by omega)
      rw [hk_eq] at hbwd
      exact hD.isOriented.not_adj_symm hadj hbwd
    · have hk_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; exact le_trans (hsrc_bounds r).2 (hseg_lt r).2) heq
      have hlt_hi : srcIdx r < segHi r := by
        rcases lt_or_eq_of_le (hsrc_bounds r).2 with hlt | heq2
        · exact hlt
        · by_cases hrm : r.val = m
          · dsimp only [segHi] at heq2; split_ifs at heq2; omega
          · exact (hsrc_ne_col r ⟨r.val, by omega⟩
              (by dsimp [segHi] at heq2; split_ifs at heq2; exact heq2)).elim
      have hfwd := hsrc_right r (srcIdx r) le_rfl hlt_hi
      rw [← hk_eq] at hfwd hadj
      exact hD.isOriented.not_adj_symm hfwd hadj
    · have := hQP_inter r' (by omega) (le_trans (hsrc_bounds r).2 (hseg_lt r).2) heq
      omega
  have hpa_left : ∀ (r : Fin (m + 1)) (k : ℕ), segLo r ≤ k → k < srcIdx r →
      (∀ r' : Fin m, k ≠ col r') → H.parentFinset (P.getVert k) = {P.getVert (k + 1)} := by
    intro r k hk1 hk2 hne_col; ext u
    simp only [Digraph.mem_parentFinset_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, ⟨j, hj, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨r', t, ht, rfl, heq⟩⟩
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by
            rw [Set.mem_Iic]
            exact le_trans (le_of_lt (lt_of_lt_of_le hk2 (hsrc_bounds r).2)) (hseg_lt r).2) heq
        have hlo_j : segLo r ≤ j := by
          by_cases hr0 : r.val = 0
          · have hlo0 : segLo r = 0 := by dsimp [segLo]; split_ifs; rfl
            rw [hlo0]; exact Nat.zero_le j
          · have hlo_eq : segLo r = col ⟨r.val - 1, by omega⟩ := by
              dsimp [segLo]; split_ifs; rfl
            have := hne_col ⟨r.val - 1, by omega⟩; omega
        have hbwd := hsrc_left r j hlo_j (by omega)
        rw [hj_eq] at hbwd
        exact (hD.isOriented.not_adj_symm hadj hbwd).elim
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by
            rw [Set.mem_Iic]
            exact le_trans (le_of_lt (lt_of_lt_of_le hk2 (hsrc_bounds r).2)) (hseg_lt r).2) heq
        rw [hj_eq]
      · have := hQP_inter r' (by omega)
          (le_trans (le_of_lt (lt_of_lt_of_le hk2 (hsrc_bounds r).2)) (hseg_lt r).2) heq
        omega
    · rintro rfl
      have hhi_le := (hseg_lt r).2; have hsrc_le := (hsrc_bounds r).2
      exact ⟨hsrc_left r k hk1 hk2, .inl ⟨k, by omega, .inr ⟨rfl, rfl⟩⟩⟩
  have hpa_right : ∀ (r : Fin (m + 1)) (k : ℕ), srcIdx r < k → k ≤ segHi r →
      (∀ r' : Fin m, k ≠ col r') → H.parentFinset (P.getVert k) = {P.getVert (k - 1)} := by
    intro r k hk1 hk2 hne_col; ext u
    have hhi_le := (hseg_lt r).2
    simp only [Digraph.mem_parentFinset_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, ⟨j, hj, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨r', t, ht, rfl, heq⟩⟩
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; exact le_trans hk2 hhi_le) heq
        congr 1; omega
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; exact le_trans hk2 hhi_le) heq
        have hj_hi : j < segHi r := by
          by_cases hrm : r.val = m
          · have hhi_eq : segHi r = P.length := by dsimp [segHi]; split_ifs; rfl
            omega
          · have hhi_eq : segHi r = col ⟨r.val, by omega⟩ := by
              dsimp [segHi]; split_ifs; rfl
            have := hne_col ⟨r.val, by omega⟩; omega
        have hfwd := hsrc_right r j (by omega) hj_hi
        rw [← hj_eq] at hadj
        exact (hD.isOriented.not_adj_symm hfwd hadj).elim
      · have := hQP_inter r' (by omega) (le_trans hk2 hhi_le) heq
        omega
    · rintro rfl
      have hfwd := hsrc_right r (k - 1) (by omega) (by omega)
      rw [show k - 1 + 1 = k by omega] at hfwd
      exact ⟨hfwd, .inl ⟨k - 1, by omega, .inl ⟨rfl, by rw [show k - 1 + 1 = k by omega]⟩⟩⟩
  have hpa_col : ∀ r : Fin m,
      H.parentFinset (P.getVert (col r)) = {P.getVert (col r - 1), P.getVert (col r + 1)} := by
    intro r; have hm := Digraph.mem_colliderIndices_iff.mp (hcol_mem r); ext u
    simp only [Digraph.mem_parentFinset_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, ⟨j, hj, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨r', t, ht, rfl, heq⟩⟩
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; exact le_of_lt hm.2.1) heq
        exact .inl (congrArg P.getVert (by omega))
      · have hj_eq := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; exact le_of_lt hm.2.1) heq
        exact .inr (congrArg P.getVert (by omega))
      · have := hQP_inter r' (by omega) (le_of_lt hm.2.1) heq
        omega
    · rintro (rfl | rfl)
      · exact ⟨by convert hm.2.2.1 using 2, .inl ⟨col r - 1, by omega,
          .inl ⟨rfl, by rw [show col r - 1 + 1 = col r by omega]⟩⟩⟩
      · exact ⟨hm.2.2.2, .inl ⟨col r, hm.2.1, .inr ⟨rfl, rfl⟩⟩⟩
  have hpa_Q : ∀ (r : Fin m) (t : ℕ), t < (Q r).length →
      H.parentFinset ((Q r).getVert (t + 1)) = {(Q r).getVert t} := by
    intro r t ht; ext u
    simp only [Digraph.mem_parentFinset_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hadj, ⟨j, hj, ⟨rfl, heq⟩ | ⟨rfl, heq⟩⟩ | ⟨r', t', ht', rfl, heq⟩⟩
      · have := hQP_inter r (by omega) (by omega) heq.symm; omega
      · have := hQP_inter r (by omega) (by omega) heq.symm; omega
      · by_cases hrr : r' = r
        · subst r'
          have ht_eq := ((hQ_dir r).isPath hD hσ).getVert_injOn
            (by rw [Set.mem_Iic]; omega) (by rw [Set.mem_Iic]; omega) heq
          congr 1; omega
        · exact (hQQ_disj hrr (by omega) (by omega) heq).elim
    · rintro rfl
      exact ⟨hQ_dir r t ht, .inr ⟨r, t, ht, rfl, rfl⟩⟩
  have hpa_out : ∀ v, v ∉ P.support → (∀ r : Fin m, v ∉ (Q r).support) →
      H.parentFinset v = ∅ := by
    intro v hvP hvQ; ext u
    simp only [Digraph.mem_parentFinset_iff, Finset.notMem_empty, iff_false]
    rintro ⟨_, ⟨k, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨r, t, _, _, rfl⟩⟩
    · exact hvP (P.getVert_mem_support (k + 1))
    · exact hvP (P.getVert_mem_support k)
    · exact hvQ r ((Q r).getVert_mem_support (t + 1))
  let s : Fin (m + 1) → V := fun r ↦ P.getVert (srcIdx r)
  have hs_inj : Function.Injective s := by
    intro r₁ r₂ heq
    have hidx := hP.2.getVert_injOn
      (by rw [Set.mem_Iic]; exact le_trans (hsrc_bounds r₁).2 (hseg_lt r₁).2)
      (by rw [Set.mem_Iic]; exact le_trans (hsrc_bounds r₂).2 (hseg_lt r₂).2) heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 := (hsrc_bounds r₁).2
      have h2 := (hsrc_bounds r₂).1
      have hhi : segHi r₁ = col ⟨r₁.val, by omega⟩ := by
        dsimp only [segHi]; split_ifs with h
        · omega
        · rfl
      have hlo : segLo r₂ = col ⟨r₂.val - 1, by omega⟩ := by
        dsimp only [segLo]; split_ifs with h
        · omega
        · rfl
      have hcol_le : col ⟨r₁.val, by omega⟩ ≤ col ⟨r₂.val - 1, by omega⟩ :=
        col.monotone (by simp [Fin.le_def]; omega)
      have hne_c := hsrc_ne_col r₁ ⟨r₁.val, by omega⟩
      omega
    · have h1 := (hsrc_bounds r₂).2
      have h2 := (hsrc_bounds r₁).1
      have hhi : segHi r₂ = col ⟨r₂.val, by omega⟩ := by
        dsimp only [segHi]; split_ifs with h
        · omega
        · rfl
      have hlo : segLo r₁ = col ⟨r₁.val - 1, by omega⟩ := by
        dsimp only [segLo]; split_ifs with h
        · omega
        · rfl
      have hcol_le : col ⟨r₂.val, by omega⟩ ≤ col ⟨r₁.val - 1, by omega⟩ :=
        col.monotone (by simp [Fin.le_def]; omega)
      have hne_c := hsrc_ne_col r₂ ⟨r₂.val, by omega⟩
      omega
  have hvec_src : ∀ r : Fin (m + 1), vec (s r) = basisVec (s r) := fun r ↦ by
    rw [hvec_eq]; split_ifs with h0
    · rfl
    · exact (h0 (hpa_src r)).elim
  have hvec_left : ∀ (r : Fin (m + 1)) (k : ℕ), segLo r ≤ k → k ≤ srcIdx r →
      (r.val = 0 ∨ segLo r < k) → vec (P.getVert k) = basisVec (s r) := by
    intro r k hk1 hk2 hcond
    obtain ⟨d, hd⟩ : ∃ d, srcIdx r - k = d := ⟨_, rfl⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = srcIdx r := by omega
      subst hk_eq; exact hvec_src r
    | succ d ih =>
      have hk_lt : k < srcIdx r := by omega
      have hne_col : ∀ r' : Fin m, k ≠ col r' := by
        intro r' heq
        rcases hcond with hr0 | hgt
        · have hk_hi : k < segHi r := lt_of_lt_of_le hk_lt (hsrc_bounds r).2
          have hm_pos : 0 < m := Nat.zero_lt_of_lt r'.isLt
          have hhi : segHi r = col ⟨0, hm_pos⟩ := by
            dsimp only [segHi]; split_ifs with h
            · omega
            · congr 1; exact Fin.ext hr0
          have hle : col ⟨0, hm_pos⟩ ≤ col r' := col.monotone (Nat.zero_le _)
          omega
        · exact hseg_nocol r k hgt (lt_of_lt_of_le hk_lt (hsrc_bounds r).2) (heq ▸ hcol_mem r')
      rw [hvec_eq]; split_ifs with h0
      · rw [hpa_left r k hk1 hk_lt hne_col] at h0; simp at h0
      · rw [hpa_left r k hk1 hk_lt hne_col, Finset.sum_singleton]
        exact ih (k + 1) (by omega) (by omega) (.inr (by omega)) (by omega)
  have hvec_right : ∀ (r : Fin (m + 1)) (k : ℕ), srcIdx r ≤ k → k ≤ segHi r →
      (r.val = m ∨ k < segHi r) → vec (P.getVert k) = basisVec (s r) := by
    intro r k hk1 hk2 hcond
    obtain ⟨d, hd⟩ : ∃ d, k - srcIdx r = d := ⟨_, rfl⟩
    induction d generalizing k with
    | zero =>
      have hk_eq : k = srcIdx r := by omega
      subst hk_eq; exact hvec_src r
    | succ d ih =>
      have hk_gt : srcIdx r < k := by omega
      have hne_col : ∀ r' : Fin m, k ≠ col r' := by
        intro r' heq
        rcases hcond with hrm | hlt
        · have hk_lo : segLo r < k := lt_of_le_of_lt (hsrc_bounds r).1 hk_gt
          have hm_pos : 0 < m := Nat.zero_lt_of_lt r'.isLt
          have hlo : segLo r = col ⟨m - 1, by omega⟩ := by
            dsimp only [segLo]; split_ifs with h
            · omega
            · congr 1; apply Fin.ext; dsimp only; omega
          have hle : col r' ≤ col ⟨m - 1, by omega⟩ :=
            col.monotone (by rw [Fin.le_def]; dsimp; omega)
          omega
        · exact hseg_nocol r k (lt_of_le_of_lt (hsrc_bounds r).1 hk_gt) hlt (heq ▸ hcol_mem r')
      rw [hvec_eq]; split_ifs with h0
      · rw [hpa_right r k hk_gt hk2 hne_col] at h0; simp at h0
      · rw [hpa_right r k hk_gt hk2 hne_col, Finset.sum_singleton]
        exact ih (k - 1) (by omega) (by omega) (.inr (by omega)) (by omega)
  have hvec_a : vec a = basisVec (s ⟨0, Nat.zero_lt_succ m⟩) := by
    rw [← P.getVert_zero]
    have hlo : segLo ⟨0, Nat.zero_lt_succ m⟩ = 0 := rfl
    have h1 := (hsrc_bounds ⟨0, Nat.zero_lt_succ m⟩).1; rw [hlo] at h1
    exact hvec_left ⟨0, Nat.zero_lt_succ m⟩ 0 (by omega) h1 (.inl rfl)
  have hvec_b : vec b = basisVec (s ⟨m, Nat.lt_succ_self m⟩) := by
    rw [← P.getVert_length]
    have hhi : segHi ⟨m, Nat.lt_succ_self m⟩ = P.length := by
      dsimp only [segHi]; split_ifs with h
      · rfl
      · exact (h rfl).elim
    have h2 := (hsrc_bounds ⟨m, Nat.lt_succ_self m⟩).2; rw [hhi] at h2
    exact hvec_right ⟨m, Nat.lt_succ_self m⟩ P.length h2 (by rw [hhi]) (.inl rfl)
  have hvec_col : ∀ r : Fin m,
      vec (P.getVert (col r)) = basisVec (s r.castSucc) + basisVec (s r.succ) := by
    intro r; have hm := Digraph.mem_colliderIndices_iff.mp (hcol_mem r)
    have hne : P.getVert (col r - 1) ≠ P.getVert (col r + 1) := fun heq ↦ by
      have := hP.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) heq; omega
    rw [hvec_eq]; split_ifs with h0
    · rw [hpa_col r] at h0; simp at h0
    · rw [hpa_col r, Finset.sum_pair hne]
      have h1 : vec (P.getVert (col r - 1)) = basisVec (s r.castSucc) := by
        have hhi : segHi r.castSucc = col r := by
          dsimp only [segHi]; split_ifs with h
          · exact (Nat.ne_of_lt r.isLt h).elim
          · rfl
        have hsrc_lt : srcIdx r.castSucc < col r :=
          lt_of_le_of_ne (hhi ▸ (hsrc_bounds r.castSucc).2) (hsrc_ne_col r.castSucc r)
        exact hvec_right r.castSucc (col r - 1) (by omega) (by omega) (.inr (by omega))
      have h2 : vec (P.getVert (col r + 1)) = basisVec (s r.succ) := by
        have hlo : segLo r.succ = col r := by
          dsimp only [segLo]; split_ifs with h
          · simp at h
          · rfl
        have hsrc_gt : col r < srcIdx r.succ :=
          lt_of_le_of_ne (hlo ▸ (hsrc_bounds r.succ).1) (hsrc_ne_col r.succ r).symm
        exact hvec_left r.succ (col r + 1) (by omega) (by omega) (.inr (by omega))
      rw [h1, h2]
  have hvec_Q : ∀ (r : Fin m) (t : ℕ), t ≤ (Q r).length →
      vec ((Q r).getVert t) = basisVec (s r.castSucc) + basisVec (s r.succ) := by
    intro r t ht; induction t with
    | zero => rw [SimpleGraph.Walk.getVert_zero]; exact hvec_col r
    | succ t ih =>
      rw [hvec_eq]; split_ifs with h0
      · rw [hpa_Q r t (by omega)] at h0; simp at h0
      · rw [hpa_Q r t (by omega), Finset.sum_singleton]; exact ih (by omega)
  have hvec_cend : ∀ r : Fin m,
      vec (c_end r) = basisVec (s r.castSucc) + basisVec (s r.succ) := fun r ↦ by
    have h := hvec_Q r (Q r).length le_rfl
    rwa [SimpleGraph.Walk.getVert_length] at h
  let w : V → ℚ := basisVec (s ⟨0, Nat.zero_lt_succ m⟩)
  have hwA : w ∈ spanVec vec (A ∪ C) := by
    dsimp only [w]; rw [← hvec_a]
    exact Submodule.subset_span ⟨a, Finset.mem_coe.mpr (Finset.mem_union_left _ ha), rfl⟩
  have hwB : w ∈ spanVec vec (B ∪ C) := by
    have htel : (∑ r : Fin m, (-1 : ℚ) ^ r.val • vec (c_end r)) +
        (-1 : ℚ) ^ m • vec b = w := by
      simp_rw [hvec_cend, hvec_b, smul_add]
      rw [Finset.sum_add_distrib]
      have hshift : ∑ x : Fin m, (-1 : ℚ) ^ x.val • basisVec (s x.succ) =
          ∑ x : Fin m, (-((-1 : ℚ) ^ x.succ.val • basisVec (s x.succ))) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul, neg_neg]
      rw [hshift, Finset.sum_neg_distrib]
      have hcast : ∑ x : Fin m, (-1 : ℚ) ^ x.val • basisVec (s x.castSucc) =
          ∑ x : Fin m, (-1 : ℚ) ^ x.castSucc.val • basisVec (s x.castSucc) := rfl
      rw [hcast]
      have h1 := Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (-1 : ℚ) ^ i.val • basisVec (s i))
      have h2 := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (-1 : ℚ) ^ i.val • basisVec (s i))
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_last] at h1 h2
      ext u; have h1u := congrFun h1 u; have h2u := congrFun h2 u
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1u h2u
      simp only [Finset.sum_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      dsimp only [w, Fin.zero_eta, Fin.last] at h1u h2u ⊢
      linarith
    rw [← htel]
    exact add_mem
      (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span
          ⟨c_end r, Finset.mem_coe.mpr (Finset.mem_union_right _ (hc_end r)), rfl⟩))
      (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨b, Finset.mem_coe.mpr (Finset.mem_union_left _ hb), rfl⟩))
  have hs_notC : ∀ r : Fin (m + 1), s r ∉ C := by
    intro r hsC; dsimp only [s] at hsC
    rcases Nat.eq_zero_or_pos (srcIdx r) with h0 | hpos
    · rw [h0, P.getVert_zero] at hsC; exact Finset.disjoint_left.mp hAC ha hsC
    · rcases lt_or_eq_of_le (le_trans (hsrc_bounds r).2 (hseg_lt r).2) with hlt | heq
      · have hact := (hP.1.2.2 (srcIdx r - 1) (by omega)).2
        rw [show srcIdx r - 1 + 1 = srcIdx r by omega,
          show srcIdx r - 1 + 2 = srcIdx r + 1 by omega] at hact
        refine hact (fun hcol ↦ ?_) hsC
        obtain ⟨r', hr'⟩ := hcol_surj (srcIdx r)
          (Digraph.mem_colliderIndices_iff.mpr ⟨hpos, hlt, hcol⟩)
        exact hsrc_ne_col r r' hr'.symm
      · rw [heq, P.getVert_length] at hsC; exact Finset.disjoint_left.mp hBC hb hsC
  have hwC : w ∉ spanVec vec C := by
    intro hmem
    let ψ : (V → ℚ) →ₗ[ℚ] ℚ :=
      ∑ r : Fin (m + 1), ((-1 : ℚ) ^ r.val) • LinearMap.proj (R := ℚ) (s r)
    have hker : spanVec vec C ≤ LinearMap.ker ψ := by
      refine Submodule.span_le.mpr ?_; rintro _ ⟨v, hvC, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      by_cases hvQ : ∃ (r : Fin m) (t : ℕ), t ≤ (Q r).length ∧ (Q r).getVert t = v
      · obtain ⟨r, t, ht, rfl⟩ := hvQ
        rw [hvec_Q r t ht]
        simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          smul_eq_mul, Pi.add_apply]
        have heval : ∀ i : Fin (m + 1),
            (basisVec (s r.castSucc) (s i) + basisVec (s r.succ) (s i)) =
              (if i = r.castSucc then 1 else 0) + (if i = r.succ then 1 else 0) := by
          intro i; dsimp only [basisVec]; simp only [hs_inj.eq_iff]
        simp_rw [heval, mul_add, Finset.sum_add_distrib]
        simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg_one, add_neg_cancel]
      · push Not at hvQ
        have hvP : v ∉ P.support := by
          intro hvP_mem
          obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvP_mem
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · rw [P.getVert_zero] at hk_eq; exact Finset.disjoint_left.mp hAC ha (hk_eq ▸ hvC)
          · rcases lt_or_eq_of_le hk_le with hk_lt | rfl
            · have hact := (hP.1.2.2 (k - 1) (by omega)).2
              rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hact
              refine hact (fun hcol ↦ ?_) (hk_eq ▸ hvC)
              obtain ⟨r, hr⟩ := hcol_surj k
                (Digraph.mem_colliderIndices_iff.mpr ⟨hk_pos, hk_lt, hcol⟩)
              exact hvQ r 0 (Nat.zero_le _) (by rw [SimpleGraph.Walk.getVert_zero, hr, hk_eq])
            · rw [P.getVert_length] at hk_eq; exact Finset.disjoint_left.mp hBC hb (hk_eq ▸ hvC)
        have hvQ' : ∀ r : Fin m, v ∉ (Q r).support := by
          intro r hvQ_mem
          obtain ⟨t, ht_eq, ht_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hvQ_mem
          exact hvQ r t ht_le ht_eq
        rw [hvec_eq]; split_ifs with h0
        · simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
            smul_eq_mul]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          have hne : s r ≠ v := fun heq ↦ hs_notC r (heq ▸ hvC)
          dsimp only [basisVec]; split_ifs with heq
          · exact (hne heq).elim
          · exact mul_zero _
        · exact (h0 (hpa_out v hvP hvQ')).elim
    have hψw := LinearMap.mem_ker.mp (hker hmem)
    simp only [ψ, w, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul] at hψw
    have heval : ∀ r : Fin (m + 1),
        basisVec (s ⟨0, Nat.zero_lt_succ m⟩) (s r) =
          if r = ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0 := by
      intro r; dsimp only [basisVec]; simp only [hs_inj.eq_iff]
    simp_rw [heval, mul_ite, mul_one, mul_zero] at hψw
    have hsum : (∑ r : Fin (m + 1), if r = ⟨0, Nat.zero_lt_succ m⟩ then (-1 : ℚ) ^ r.val else 0) =
        (-1 : ℚ) ^ (0 : ℕ) := by
      rw [Finset.sum_ite_eq' Finset.univ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1))
        (fun r ↦ (-1 : ℚ) ^ r.val)]
      simp
    rw [hsum] at hψw; norm_num at hψw
  exact ⟨H, vec, fun _ _ h ↦ h.1, hvec_eq, hvec_supp, w, hwA, hwB, hwC⟩

/-- **Linear-algebraic completeness of d-separation**: on any finite acyclic digraph `D` with
topological ordering `σ`, if pairwise disjoint `Finset`s `A, B, C` are not d-separated in `D`,
then there exists a real polymatroid rank function `h : Finset V → ℝ` (realized by a linear
representation over `ℚ`) whose conditional mutual information vanishes on every triple in
`D.recursiveBasis σ` while `InformationTheory.condMutualInfo h A B C ≠ 0`. -/
theorem not_dSeparated_imp_exists_polymatroidRank_condMutualInfo_ne_zero
    [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ)
    {A B C : Finset V} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hnot : ¬ D.DSeparated (A : Set V) (B : Set V) (C : Set V)) :
    ∃ h : Finset V → ℝ, InformationTheory.IsPolymatroidRank h ∧
      (∀ t ∈ D.recursiveBasis σ, InformationTheory.condMutualInfo h t.1 t.2.1 t.2.2 = 0) ∧
      InformationTheory.condMutualInfo h A B C ≠ 0 := by
  obtain ⟨H, vec, hHD, hvec, hsupp, w, hwA, hwB, hwC⟩ :=
    exists_vec_of_minTrail hD hσ hAB hAC hBC hnot
  refine ⟨finrankSpanVec vec, isPolymatroidRank_finrankSpanVec vec, ?_,
    condMutualInfo_finrankSpanVec_ne_zero vec A B C hwA hwB hwC⟩
  intro t ht
  obtain ⟨k, rfl⟩ := Digraph.mem_recursiveBasis_iff.mp ht
  simp only [Digraph.recursiveTriple_apply]
  have hHP : H.parentFinset (σ k) ⊆ D.parentFinset (σ k) := fun p hp ↦
    Digraph.mem_parentFinset_iff.mpr (hHD p (σ k) (Digraph.mem_parentFinset_iff.mp hp))
  have hRP_lt : ∀ u ∈ (Digraph.prefixFinset σ k \ D.parentFinset (σ k)) ∪ D.parentFinset (σ k),
      (σ.symm u).val < (σ.symm (σ k)).val := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu1 | hu2
    · rw [Equiv.symm_apply_apply]
      exact Fin.lt_def.mp (Digraph.mem_prefixFinset_iff.mp (Finset.mem_sdiff.mp hu1).1)
    · exact Fin.lt_def.mp ((hD.isTopologicalOrdering_iff_adj_imp_lt.mp hσ)
        (Digraph.mem_parentFinset_iff.mp hu2))
  exact condMutualInfo_finrankSpanVec_eq_zero_of_parent vec hvec hsupp hHP hRP_lt

/-- **Three-way soundness and completeness of d-separation (Geiger–Verma–Pearl 1990)**: on a
finite acyclic digraph `D` with topological ordering `σ`, for any pairwise disjoint `Finset`s
`A, B, C`, the following are equivalent:
1. `A` and `B` are d-separated given `C` in `D`;
2. `(A, B, C)` lies in the semi-graphoid closure of `D.recursiveBasis σ`;
3. `InformationTheory.condMutualInfo h A B C = 0` for every polymatroid rank function
   `h : Finset V → ℝ` vanishing on `D.recursiveBasis σ`. -/
theorem tfae_recursiveBasis_dSeparated [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    List.TFAE
      [D.DSeparated (A : Set V) (B : Set V) (C : Set V),
       SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C),
       ∀ h : Finset V → ℝ, InformationTheory.IsPolymatroidRank h →
         (∀ t ∈ D.recursiveBasis σ, InformationTheory.condMutualInfo h t.1 t.2.1 t.2.2 = 0) →
         InformationTheory.condMutualInfo h A B C = 0] := by
  tfae_have 1 → 2 := dSeparated_imp_semiGraphoidClosure_recursiveBasis hD hσ hAB hAC hBC
  tfae_have 2 → 3 := fun hcl h hh hbasis ↦
    hh.condMutualInfo_eq_zero_of_semiGraphoidClosure hbasis hcl
  tfae_have 3 → 1 := fun hall ↦ by
    by_contra hnot
    obtain ⟨h, hh, hbasis, hne⟩ :=
      not_dSeparated_imp_exists_polymatroidRank_condMutualInfo_ne_zero hD hσ hAB hAC hBC hnot
    exact hne (hall h hh hbasis)
  tfae_finish

/-- Equivalence between d-separation and semi-graphoid derivability from `D.recursiveBasis σ`. -/
theorem dSeparated_iff_semiGraphoidClosure_recursiveBasis [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    D.DSeparated (A : Set V) (B : Set V) (C : Set V) ↔
      SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C) :=
  (tfae_recursiveBasis_dSeparated hD hσ hAB hAC hBC).out 1 2

/-- Equivalence between d-separation and polymatroid conditional mutual information vanishing over
all polymatroid rank functions vanishing on `D.recursiveBasis σ`. -/
theorem dSeparated_iff_forall_isPolymatroidRank_condMutualInfo_eq_zero [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    D.DSeparated (A : Set V) (B : Set V) (C : Set V) ↔
      ∀ h : Finset V → ℝ, InformationTheory.IsPolymatroidRank h →
        (∀ t ∈ D.recursiveBasis σ, InformationTheory.condMutualInfo h t.1 t.2.1 t.2.2 = 0) →
        InformationTheory.condMutualInfo h A B C = 0 :=
  (tfae_recursiveBasis_dSeparated hD hσ hAB hAC hBC).out 1 3

/-- Equivalence between semi-graphoid derivability from `D.recursiveBasis σ` and polymatroid
conditional mutual information vanishing. -/
theorem semiGraphoidClosure_recursiveBasis_iff_forall_isPolymatroidRank [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (hσ : D.IsTopologicalOrdering σ) {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    SemiGraphoidClosure (D.recursiveBasis σ) (A, B, C) ↔
      ∀ h : Finset V → ℝ, InformationTheory.IsPolymatroidRank h →
        (∀ t ∈ D.recursiveBasis σ, InformationTheory.condMutualInfo h t.1 t.2.1 t.2.2 = 0) →
        InformationTheory.condMutualInfo h A B C = 0 :=
  (tfae_recursiveBasis_dSeparated hD hσ hAB hAC hBC).out 2 3

end LinearCompleteness

section Witnesses

/-- **Nontrivial collider-descendant witness on `Fin 4`**: on the 4-vertex DAG
`0 → 1 ← 2, 1 → 3` with canonical topological ordering, `{0}` and `{2}` are d-separated given `∅`
(and hence `({0}, {2}, ∅)` lies in `SemiGraphoidClosure (D.recursiveBasis σ)`), whereas
conditioning on the collider descendant `{3}` activates the trail `0 → 1 ← 2` and yields a
polymatroid rank function `h : Finset (Fin 4) → ℝ` vanishing on `D.recursiveBasis σ` with
`InformationTheory.condMutualInfo h {0} {2} {3} ≠ 0`. -/
theorem exists_nontrivial_recursiveBasis_witnesses :
    ∃ (D : Digraph (Fin 4)) (σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4),
      D.IsAcyclic ∧ D.IsTopologicalOrdering σ ∧
      D.DSeparated (({0} : Finset (Fin 4)) : Set (Fin 4))
        (({2} : Finset (Fin 4)) : Set (Fin 4)) ((∅ : Finset (Fin 4)) : Set (Fin 4)) ∧
      SemiGraphoidClosure (D.recursiveBasis σ) ({0}, {2}, ∅) ∧
      ¬ D.DSeparated (({0} : Finset (Fin 4)) : Set (Fin 4))
        (({2} : Finset (Fin 4)) : Set (Fin 4)) (({3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      ¬ SemiGraphoidClosure (D.recursiveBasis σ) ({0}, {2}, {3}) ∧
      ∃ h : Finset (Fin 4) → ℝ, InformationTheory.IsPolymatroidRank h ∧
        (∀ t ∈ D.recursiveBasis σ, InformationTheory.condMutualInfo h t.1 t.2.1 t.2.2 = 0) ∧
        InformationTheory.condMutualInfo h {0} {2} {3} ≠ 0 := by
  let D : Digraph (Fin 4) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 3) }
  let σ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 :=
    (finCongr (Fintype.card_fin 4)).trans (Equiv.swap 1 2)
  have hloop : D.IsLoopless := fun v ↦ by fin_cases v <;> simp [D]
  have hσ : D.IsTopologicalOrdering σ := by
    rw [Digraph.isTopologicalOrdering_iff]
    intro i j hij hadj
    have hij' : i.val < j.val := hij
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hj0 : j.val = 0 := congrArg Fin.val
        ((Equiv.swap_apply_eq_iff.mp h1).trans (by decide : Equiv.swap (1 : Fin 4) 2 0 = 0))
      omega
    · have hj1 : j.val = 1 := congrArg Fin.val
        ((Equiv.swap_apply_eq_iff.mp h1).trans (by decide : Equiv.swap (1 : Fin 4) 2 2 = 1))
      have hi2 : i.val = 2 := congrArg Fin.val
        ((Equiv.swap_apply_eq_iff.mp h2).trans (by decide : Equiv.swap (1 : Fin 4) 2 1 = 2))
      omega
    · have hj2 : j.val = 2 := congrArg Fin.val
        ((Equiv.swap_apply_eq_iff.mp h1).trans (by decide : Equiv.swap (1 : Fin 4) 2 1 = 2))
      have hi3 : i.val = 3 := congrArg Fin.val
        ((Equiv.swap_apply_eq_iff.mp h2).trans (by decide : Equiv.swap (1 : Fin 4) 2 3 = 3))
      omega
  have hD : D.IsAcyclic :=
    Digraph.isAcyclic_iff_isLoopless_and_exists_isTopologicalOrdering.mpr ⟨hloop, σ, hσ⟩
  have hsep0 : D.DSeparated (({0} : Finset (Fin 4)) : Set (Fin 4))
      (({2} : Finset (Fin 4)) : Set (Fin 4)) ((∅ : Finset (Fin 4)) : Set (Fin 4)) := by
    intro a ha b hb γ hγ
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb; subst ha hb
    have hlen : 2 ≤ γ.length := by
      rcases lt_trichotomy γ.length 1 with h0 | h1 | h2
      · have h := γ.getVert_length
        rw [show γ.length = 0 by omega, γ.getVert_zero] at h; exact absurd h (by decide)
      · have hadj := γ.adj_getVert_succ (i := 0) (by omega)
        have hlen1 : γ.getVert 1 = 2 := by
          have h := γ.getVert_length; rw [h1] at h; exact h
        rw [γ.getVert_zero, hlen1] at hadj
        simp [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hadj
      · omega
    have hv1 : γ.getVert 1 = 1 := by
      have hadj : D.toSimpleGraphInclusive.Adj 0 (γ.getVert 1) := by
        have h := γ.adj_getVert_succ (i := 0) (by omega); rwa [γ.getVert_zero] at h
      exact (by
        simpa [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj :
        ¬ (0 : Fin 4) = γ.getVert 1 ∧ γ.getVert 1 = 1).2
    have hv2 : γ.getVert 2 = 2 := by
      have hadj : D.toSimpleGraphInclusive.Adj 1 (γ.getVert 2) := by
        simpa [hv1] using γ.adj_getVert_succ (i := 1) (by omega)
      have hor : γ.getVert 2 = 3 ∨ γ.getVert 2 = 0 ∨ γ.getVert 2 = 2 :=
        (by
          simpa [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj :
          ¬ (1 : Fin 4) = γ.getVert 2 ∧
            (γ.getVert 2 = 3 ∨ γ.getVert 2 = 0 ∨ γ.getVert 2 = 2)).2
      rcases hor with h | h | h
      · exfalso
        have h3 : γ.getVert 2 = 3 := h
        have hlen3 : 3 ≤ γ.length := by
          by_contra hlt
          have h2 : γ.length = 2 := by omega
          have heq := γ.getVert_length; rw [h2] at heq; simp [h3] at heq
        have hadj3 : D.toSimpleGraphInclusive.Adj 3 (γ.getVert 3) := by
          simpa [h3] using γ.adj_getVert_succ (i := 2) (by omega)
        have hv3 : γ.getVert 3 = 1 :=
          (by
            simpa [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] using hadj3 :
            ¬ (3 : Fin 4) = γ.getVert 3 ∧ γ.getVert 3 = 1).2
        have := hγ.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; omega) (hv3.trans hv1.symm)
        omega
      · have := hγ.2.getVert_injOn (by rw [Set.mem_Iic]; omega)
          (by rw [Set.mem_Iic]; exact Nat.zero_le _) (h.trans γ.getVert_zero.symm)
        omega
      · exact h
    have hcol := (hγ.1.2.2 0 (by omega)).1
    rw [γ.getVert_zero, hv1, hv2] at hcol
    obtain ⟨c, hc, _⟩ := hcol ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    simp at hc
  have hnsep3 : ¬ D.DSeparated (({0} : Finset (Fin 4)) : Set (Fin 4))
      (({2} : Finset (Fin 4)) : Set (Fin 4)) (({3} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro hsep
    have h01 : D.toSimpleGraphInclusive.Adj 0 1 := by
      simp [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    have h12 : D.toSimpleGraphInclusive.Adj 1 2 := by
      simp [D, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    let γ : D.toSimpleGraphInclusive.Walk 0 2 := .cons h01 (.cons h12 .nil)
    refine hD.dSeparated_iff_forall_not_isActiveWalk.mp hsep
      (by simp) (by simp) γ ?_
    rw [Digraph.isActiveWalk_iff]
    refine ⟨by simp, by simp, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by dsimp [γ] at hk; omega
    subst hk0
    exact ⟨fun _ ↦ ⟨3, by simp, Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩,
      fun hnc _ ↦ hnc ⟨Or.inl ⟨rfl, rfl⟩, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
  have hdisj0 : Disjoint ({0} : Finset (Fin 4)) {2} := by decide
  have hdisj0' : Disjoint ({0} : Finset (Fin 4)) ∅ := Finset.disjoint_empty_right _
  have hdisj2' : Disjoint ({2} : Finset (Fin 4)) ∅ := Finset.disjoint_empty_right _
  have hdisj03 : Disjoint ({0} : Finset (Fin 4)) {3} := by decide
  have hdisj23 : Disjoint ({2} : Finset (Fin 4)) {3} := by decide
  obtain ⟨h, hh, hbasis, hne⟩ :=
    not_dSeparated_imp_exists_polymatroidRank_condMutualInfo_ne_zero
      hD hσ hdisj0 hdisj03 hdisj23 hnsep3
  exact ⟨D, σ, hD, hσ, hsep0,
    (dSeparated_iff_semiGraphoidClosure_recursiveBasis hD hσ hdisj0 hdisj0' hdisj2').mp hsep0,
    hnsep3,
    fun hcl ↦ hnsep3
      ((dSeparated_iff_semiGraphoidClosure_recursiveBasis hD hσ hdisj0 hdisj03 hdisj23).mpr hcl),
    h, hh, hbasis, hne⟩

end Witnesses

end ProbabilityTheory
