module

public import PaperLib.Combinatorics.MatroidRelaxation.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.WheelMatroid

/-!
# Whirl Matroids and Small Rank-Three Simple Recognition

This module constructs the whirl matroids $\mathcal{W}^r$ (`Matroid.whirl r`) on `Fin (2 * r)` by
relaxing the rim circuit–hyperplane `Matroid.wheelRim r` of the wheel cycle matroid $M(W_r)$ for
$r \ge 3$ (with $\mathcal{W}^2 = U_{2,4}$ and uniform base cases for $r < 3$), establishes their
rank, simplicity, non-binarity for $r \ge 2$, and the explicit ternary representation, triangle
structure, and self-duality of $\mathcal{W}^3$, and proves isomorphism recognition criteria for
rank-$3$ simple matroids on $4$, $5$, and $6$ elements from their $3$-element dependent sets. All
results are proved under standard Lean axioms.

## Main declarations
- **Wheel rim & circuit–hyperplane**: `Matroid.wheelRim`, `Matroid.wheelRim_def`,
  `Matroid.mem_wheelRim_iff`, `Matroid.wheelRim_ncard`, `Matroid.wheelRim_isCircuitHyperplane`.
- **Whirl family $\mathcal{W}^r$**: `Matroid.whirl`, `Matroid.whirl_def`,
  `Matroid.whirl_of_three_le`, `Matroid.whirl_of_lt_three`, `Matroid.whirl_ground`,
  `Matroid.instFiniteWhirl`, `Matroid.whirl_rank`, `Matroid.whirl_two_eq_unif`,
  `Matroid.whirl_simple_iff`, `Matroid.whirl_simple_of_two_le`,
  `Matroid.whirl_not_isBinary_of_two_le`.
- **Rank-$3$ whirl $\mathcal{W}^3$**: `Matroid.whirl_three_three_dep_iff`,
  `Matroid.whirl_three_isTernary`, `Matroid.not_isBinary_whirl_three`,
  `Matroid.whirl_three_dual_isIso`.
- **Small rank-$3$ simple recognition**:
  `Matroid.isIso_unif_two_three_sum_unif_one_one_of_unique_three_dep`,
  `Matroid.isIso_twoSumSum_unif_two_three_unif_two_four_of_unique_three_dep`,
  `Matroid.isIso_parallelConnSum_unif_two_three_of_two_three_dep`,
  `Matroid.isIso_whirl_three_of_three_dep`.

## References

* Matthew Mizell, James Oxley, *Matroids Arising From Nested Sequences of Flats In Projective
  And Affine Geometries*, arXiv:2307.02423 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped Graph

namespace Matroid

/-! ### 1. The Wheel Rim Circuit–Hyperplane and Whirl Family -/

/-- The rim edge set of the $r$-spoked wheel on `Fin (2 * r)`, consisting of all odd-indexed
elements `2 * i + 1`. -/
def wheelRim (r : ℕ) : Set (Fin (2 * r)) := {k | k.val % 2 = 1}

/-- Unfolded definition of `Matroid.wheelRim`. -/
theorem wheelRim_def (r : ℕ) : wheelRim r = {k : Fin (2 * r) | k.val % 2 = 1} := by rfl

/-- Membership characterization for `Matroid.wheelRim`. -/
@[simp, grind =]
theorem mem_wheelRim_iff {r : ℕ} {k : Fin (2 * r)} : k ∈ wheelRim r ↔ k.val % 2 = 1 := by rfl

/-- The rim `wheelRim r` of the $r$-spoked wheel has cardinality `r`. -/
theorem wheelRim_ncard (r : ℕ) : (wheelRim r).ncard = r := by
  let f : Fin r ↪ Fin (2 * r) := ⟨fun i ↦ ⟨2 * i.val + 1, by omega⟩,
    fun i j h ↦ Fin.ext (by simp only [Fin.ext_iff] at h; omega)⟩
  have hrange : Set.range f = wheelRim r := by
    ext k; simp only [Set.mem_range, mem_wheelRim_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ by have hv : 2 * i.val + 1 = k.val := congrArg Fin.val hi; omega,
      fun _ ↦ ?_⟩
    have := k.isLt
    exact ⟨⟨k.val / 2, by omega⟩, Fin.ext (by change 2 * (k.val / 2) + 1 = k.val; omega)⟩
  rw [← hrange, Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card,
    Fintype.card_fin]

private lemma wheelGraph_isLink_rim_refl {r : ℕ} (hr : 3 ≤ r) (i : Fin r) :
    (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink
      ⟨2 * i.val + 1, by omega⟩ (some i) (some ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩) := by
  refine ⟨⟨2 * i.val + 1, by omega⟩, rfl, Or.inl ⟨?_, ?_⟩⟩ <;>
    simp [show (2 * i.val + 1) % 2 = 1 by omega, show (2 * i.val + 1) / 2 = i.val by omega]

private def wheelRimWalkAux {r : ℕ} (hr : 3 ≤ r) : (d : ℕ) → (hd : d < r) →
    (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).Walk
      (some ⟨r - 1 - d, by omega⟩) (some ⟨r - 1, by omega⟩)
  | 0, _ => Graph.Walk.nil
  | d + 1, hd =>
    let i : Fin r := ⟨r - 1 - (d + 1), by omega⟩
    have hEq : (⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨r - 1 - d, by omega⟩ :=
      Fin.ext (by dsimp [i]; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    Graph.Walk.cons ⟨2 * i.val + 1, by omega⟩ (hEq ▸ wheelGraph_isLink_rim_refl hr i)
      (wheelRimWalkAux hr d (by omega))

private lemma wheelRimWalkAux_spec {r : ℕ} (hr : 3 ≤ r) (d : ℕ) (hd : d < r) :
    let p := wheelRimWalkAux hr d hd
    p.IsPath ∧ (∀ v, v ∈ p.support ↔ ∃ j : Fin r, r - 1 - d ≤ j.val ∧ v = some j) ∧
      (∀ e : Fin (2 * r), e ∈ p.edges ↔
        e.val % 2 = 1 ∧ r - 1 - d ≤ e.val / 2 ∧ e.val / 2 < r - 1) := by
  induction d with
  | zero =>
    refine ⟨by simp [wheelRimWalkAux], fun v ↦ ?_, fun e ↦ ?_⟩
    · simp only [wheelRimWalkAux, Graph.Walk.support_nil, List.mem_singleton]
      exact ⟨fun h ↦ ⟨⟨r - 1, by omega⟩, by dsimp only; omega, h⟩, fun ⟨j, _, hv⟩ ↦ by
        have := j.isLt; exact hv.trans (congrArg some (Fin.ext (by dsimp only; omega)))⟩
    · simp only [wheelRimWalkAux, Graph.Walk.edges_nil, List.not_mem_nil, false_iff]; omega
  | succ d ih =>
    obtain ⟨hpath, hsupp, hedges⟩ := ih (by omega)
    refine ⟨?_, fun v ↦ ?_, fun e ↦ ?_⟩
    · dsimp only [wheelRimWalkAux]; rw [Graph.Walk.isPath_cons]; refine ⟨hpath, fun hmem ↦ ?_⟩
      obtain ⟨j, hj, hv⟩ := (hsupp _).mp hmem
      have hjEq : j.val = r - 1 - (d + 1) := congrArg Fin.val (Option.some.inj hv.symm); omega
    · dsimp only [wheelRimWalkAux]; rw [Graph.Walk.support_cons, List.mem_cons, hsupp]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        exacts [⟨⟨r - 1 - (d + 1), by omega⟩, le_rfl, rfl⟩, ⟨j, by omega, rfl⟩]
      · rintro ⟨j, hj, rfl⟩
        exact if hEq : j.val = r - 1 - (d + 1) then Or.inl (congrArg some (Fin.ext hEq))
          else Or.inr ⟨j, by omega, rfl⟩
    · dsimp only [wheelRimWalkAux]; rw [Graph.Walk.edges_cons, List.mem_cons, hedges]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨hmod, hlo, hhi⟩); exacts [by dsimp only; omega, ⟨hmod, by omega, hhi⟩]
      · rintro ⟨hmod, hlo, hhi⟩
        exact if hEq : e.val / 2 = r - 1 - (d + 1) then Or.inl (Fin.ext (by dsimp only; omega))
          else Or.inr ⟨hmod, by omega, hhi⟩

private lemma wheelRim_isCircuit {r : ℕ} (hr : 3 ≤ r) :
    (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid.IsCircuit
      (wheelRim r) := by
  let G := wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))
  obtain ⟨hpath, -, hedges⟩ := wheelRimWalkAux_spec hr (r - 1) (by omega)
  let q₀ := wheelRimWalkAux hr (r - 1) (by omega)
  let elast : Fin (2 * r) := ⟨2 * (r - 1) + 1, by omega⟩
  have hlink_last : G.IsLink elast (some ⟨r - 1, by omega⟩) (some ⟨r - 1 - (r - 1), by omega⟩) := by
    have hEq : (⟨((r - 1) + 1) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) =
        ⟨r - 1 - (r - 1), by omega⟩ :=
      Fin.ext (by dsimp only; rw [show r - 1 + 1 = r by omega, Nat.mod_self]; omega)
    exact hEq ▸ wheelGraph_isLink_rim_refl hr ⟨r - 1, by omega⟩
  let cyc : G.Walk (some ⟨r - 1 - (r - 1), by omega⟩) (some ⟨r - 1 - (r - 1), by omega⟩) :=
    Graph.Walk.cons elast hlink_last.symm q₀.reverse
  have hcyc : cyc.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff]
    refine ⟨(Graph.Walk.isPath_reverse q₀).mpr hpath, fun hmem ↦ ?_⟩
    rw [Graph.Walk.edges_reverse, List.mem_reverse] at hmem
    have := (hedges elast).mp hmem; dsimp [elast] at this; omega
  refine Graph.cycleMatroid_isCircuit_iff.mpr ⟨_, by simp, cyc, hcyc, ?_⟩
  ext e; have := e.isLt
  simp only [cyc, Graph.Walk.edges_cons, Graph.Walk.edges_reverse, List.mem_cons,
    List.mem_reverse, Set.mem_ofPred_eq, mem_wheelRim_iff]; rw [hedges]
  refine ⟨?_, fun hmod ↦ if hlt : e.val / 2 < r - 1 then Or.inr ⟨hmod, by omega, hlt⟩
    else Or.inl (Fin.ext (by dsimp [elast]; omega))⟩
  rintro (rfl | ⟨hmod, -, -⟩); exacts [by dsimp [elast]; omega, hmod]

private lemma wheelGraph_not_isLink_none_of_rim {r : ℕ} (hr : 3 ≤ r) {e : Fin (2 * r)}
    (he : e ∈ wheelRim r) {w : Option (Fin r)} :
    ¬ (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink e none w := by
  rintro ⟨k, hk, h⟩; have hkEq : k = e := hk; subst hkEq
  simp [show k.val % 2 ≠ 0 by rw [mem_wheelRim_iff.mp he]; decide] at h

private lemma wheelGraph_isLink_spoke_endpoints {r : ℕ} (hr : 3 ≤ r) {e : Fin (2 * r)}
    (he : e ∉ wheelRim r) {x y : Option (Fin r)}
    (hlink : (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink e x y) :
    (x = none ∧ ∃ i : Fin r, y = some i) ∨ (y = none ∧ ∃ i : Fin r, x = some i) := by
  rcases hlink with ⟨k, rfl, h⟩; have := k.isLt
  have hmod : k.val % 2 = 0 := by
    simp only [mem_wheelRim_iff, Function.Embedding.coe_refl, id_eq] at he; omega
  simp only [hmod, ↓reduceIte] at h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl ⟨rfl, ⟨k.val / 2, by omega⟩, rfl⟩, Or.inr ⟨rfl, ⟨k.val / 2, by omega⟩, rfl⟩]

/-- For every $r \ge 3$, the rim `wheelRim r` is a circuit–hyperplane of the wheel cycle matroid
`(wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid`. -/
theorem wheelRim_isCircuitHyperplane {r : ℕ} (hr : 3 ≤ r) :
    (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid.IsCircuitHyperplane
      (wheelRim r) := by
  let G := wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))
  have _ : Finite V(G) := (Set.finite_univ : V(G).Finite).to_subtype
  have _ : Finite E(G) := (Set.finite_range _ : E(G).Finite).to_subtype
  have hC := wheelRim_isCircuit hr; refine ⟨hC, isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨?_, ?_⟩⟩
  · rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun e hecl ↦ by_contra fun he_not ↦ ?_)
      (G.cycleMatroid.subset_closure _ hC.subset_ground)
    have heE : e ∈ G.cycleMatroid.E := G.cycleMatroid.mem_ground_of_mem_closure hecl
    let f0 : Fin (2 * r) := ⟨1, by omega⟩; have hf0 : f0 ∈ wheelRim r := by simp [f0]
    let I := wheelRim r \ {f0}; have hI : G.cycleMatroid.Indep I := hC.sdiff_singleton_indep hf0
    have hnotI : ¬ G.cycleMatroid.Indep (insert e I) := fun hins ↦ by
      have heI : e ∉ I := fun h ↦ he_not h.1
      have hcardI : I.ncard + 1 = r := by
        simpa [I, wheelRim_ncard] using ncard_sdiff_singleton_add_one hf0 (Set.toFinite _)
      have hrk1 : G.cycleMatroid.rk (insert e I) = r := by
        rw [hins.rk_eq_ncard, ncard_insert_of_notMem heI (Set.toFinite _)]; omega
      have hrk2 : G.cycleMatroid.rk (insert e (wheelRim r)) = G.cycleMatroid.rk (wheelRim r) :=
        (G.cycleMatroid.mem_closure_iff_rk_insert_eq (RankFinite.isRkFinite _) heE).mp hecl
      have hrk3 : G.cycleMatroid.rk (wheelRim r) + 1 = _ := isCircuit_rk_add_one hC
      have hle : G.cycleMatroid.rk (insert e I) ≤ G.cycleMatroid.rk (insert e (wheelRim r)) :=
        G.cycleMatroid.rk_mono (insert_subset_insert sdiff_subset)
      rw [wheelRim_ncard] at hrk3; omega
    obtain ⟨C, hCI, hC'⟩ := (not_indep_iff
      (insert_subset heE (sdiff_subset.trans hC.subset_ground)) |>.mp hnotI).exists_isCircuit_subset
    have heC : e ∈ C := by_contra fun heC ↦
      hC'.not_indep (hI.subset fun z hz ↦ (mem_insert_iff.mp (hCI hz)).resolve_left
        fun hze ↦ heC (hze ▸ hz))
    obtain ⟨u, -, p, hp, hpEq⟩ := Graph.cycleMatroid_isCircuit_iff.mp hC'
    have hep : e ∈ p.edges := by have : e ∈ {d | d ∈ p.edges} := hpEq.symm ▸ heC; exact this
    obtain ⟨x, y, hlink, q₁, q₂, rfl⟩ := Graph.Walk.mem_edges_iff_exists_append.mp hep
    have hnodup : (q₁.edges ++ e :: q₂.edges).Nodup := by
      simpa only [Graph.Walk.isTrail_def, Graph.Walk.edges_append, Graph.Walk.edges_cons] using
        hp.isTrail
    have he_not_q₁ : e ∉ q₁.edges := fun h ↦
      List.disjoint_of_nodup_append hnodup h List.mem_cons_self
    have he_not_q₂ : e ∉ q₂.edges := (List.nodup_cons.mp (List.nodup_append.mp hnodup).2.1).1
    let s : G.Walk y x := q₂.append q₁
    have hs_rim : ∀ d ∈ s.edges, d ∈ wheelRim r := fun d hd ↦ by
      rw [Graph.Walk.edges_append, List.mem_append] at hd
      have hd_ne : d ≠ e := by rintro rfl; exact hd.elim he_not_q₂ he_not_q₁
      have hdC : d ∈ C := by
        rw [← hpEq]; simp only [Set.mem_ofPred_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons,
          List.mem_append, List.mem_cons]
        exact hd.elim (Or.inr ∘ Or.inr) Or.inl
      exact ((mem_insert_iff.mp (hCI hdC)).resolve_left hd_ne).1
    have hno_walk : ∀ (j : Fin r) (w : G.Walk none (some j)),
        (∀ d ∈ w.edges, d ∈ wheelRim r) → False := by
      intro j w hw; cases w with
      | @cons _ _ _ d hd _ => exact wheelGraph_not_isLink_none_of_rim hr (hw d (by simp)) hd
    rcases wheelGraph_isLink_spoke_endpoints hr he_not hlink with ⟨rfl, j, rfl⟩ | ⟨rfl, j, rfl⟩
    exacts [hno_walk j s.reverse fun d hd ↦ hs_rim d (by simpa using hd), hno_walk j s hs_rim]
  · have hrk := isCircuit_rk_add_one hC; rw [wheelRim_ncard] at hrk
    rwa [wheelGraph_cycleMatroid_rank]

/-- The rank-`r` whirl matroid $\mathcal{W}^r$ on `Fin (2 * r)`: for `r ≥ 3`, obtained by relaxing
the rim circuit–hyperplane `wheelRim r` of the wheel cycle matroid, and for `r < 3`, equal to the
uniform matroid `unif r (2 * r)` (so $\mathcal{W}^2 = U_{2,4}$). -/
noncomputable def whirl (r : ℕ) : Matroid (Fin (2 * r)) :=
  if hr : 3 ≤ r then
    ((wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid).relax (wheelRim r)
  else unif r (2 * r)

/-- Unfolded definition of `Matroid.whirl`. -/
theorem whirl_def (r : ℕ) : whirl r = if hr : 3 ≤ r then
    ((wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid).relax (wheelRim r)
    else unif r (2 * r) := by rfl

/-- For `r ≥ 3`, `whirl r` is the relaxation of the wheel cycle matroid along `wheelRim r`. -/
theorem whirl_of_three_le {r : ℕ} (hr : 3 ≤ r) : whirl r =
    ((wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid).relax
      (wheelRim r) := by
  rw [whirl_def]; split_ifs; rfl

/-- For `r < 3`, `whirl r` coincides with `unif r (2 * r)`. -/
theorem whirl_of_lt_three {r : ℕ} (hr : r < 3) : whirl r = unif r (2 * r) := by
  rw [whirl_def]; split_ifs with h; exacts [(by omega : False).elim, rfl]

/-- The ground set of `whirl r` is `Set.univ : Set (Fin (2 * r))`. -/
@[simp] theorem whirl_ground (r : ℕ) : (whirl r).E = Set.univ := by
  by_cases hr : 3 ≤ r
  · rw [whirl_of_three_le hr, relax_ground, Graph.cycleMatroid_ground, wheelGraph_edgeSet,
      Function.Embedding.coe_refl, Set.range_id]
  · rw [whirl_of_lt_three (by omega), unif_ground]

/-- Every whirl matroid `whirl r` is finite. -/
instance instFiniteWhirl (r : ℕ) : (whirl r).Finite := ⟨by rw [whirl_ground]; exact Set.finite_univ⟩

/-- The whirl matroid `whirl r` has rank `r`. -/
@[simp] theorem whirl_rank (r : ℕ) : (whirl r).rank = r := by
  by_cases hr : 3 ≤ r
  · rw [whirl_of_three_le hr, (wheelRim_isCircuitHyperplane hr).relax_rank,
      wheelGraph_cycleMatroid_rank]
  · rw [whirl_of_lt_three (by omega), unif_rank_eq]; omega

/-- The rank-$2$ whirl $\mathcal{W}^2$ equals the four-point line $U_{2,4}$ (`unif 2 4`). -/
theorem whirl_two_eq_unif : whirl 2 = unif 2 4 := whirl_of_lt_three (by decide)

private lemma wheelGraph_ne_of_isLink {r : ℕ} (hr : 3 ≤ r) {e : Fin (2 * r)} {u v : Option (Fin r)}
    (h : (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink e u v) : u ≠ v := by
  rcases h with ⟨k, rfl, h⟩; have := k.isLt
  by_cases hmod : k.val % 2 = 0 <;> simp only [hmod, ↓reduceIte] at h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · have hij : (⟨k.val / 2, by omega⟩ : Fin r) ≠ ⟨(k.val / 2 + 1) % r, Nat.mod_lt _ (by omega)⟩ :=
      fun heq ↦ by
        have hv := congrArg Fin.val heq; dsimp only at hv
        by_cases hlt : k.val / 2 + 1 < r
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show k.val / 2 + 1 = r by omega, Nat.mod_self] at hv; omega
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [by simpa using hij, by simpa using hij.symm]

private lemma wheelGraph_edge_eq_of_isLink {r : ℕ} (hr : 3 ≤ r) {e₁ e₂ : Fin (2 * r)}
    {u v : Option (Fin r)}
    (h₁ : (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink e₁ u v)
    (h₂ : (wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))).IsLink e₂ u v) :
    e₁ = e₂ := by
  rcases h₁ with ⟨k₁, rfl, h₁⟩; rcases h₂ with ⟨k₂, rfl, h₂⟩
  simp only [Function.Embedding.coe_refl, id_eq]; have := k₁.isLt; have := k₂.isLt
  by_cases hm₁ : k₁.val % 2 = 0 <;> by_cases hm₂ : k₂.val % 2 = 0 <;>
    simp only [hm₁, hm₂, ↓reduceIte] at h₁ h₂
  · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [Fin.ext (by have := congrArg Fin.val (Option.some.inj h2); dsimp at this; omega),
      (by cases h1), (by cases h2),
      Fin.ext (by have := congrArg Fin.val (Option.some.inj h1); dsimp at this; omega)]
  · rcases h₁ with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · rcases h₂ with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> rcases h₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
  · have hcross (a b : ℕ) (ha : a < r) (hb : b < r) (hab : a = (b + 1) % r)
        (hba : b = (a + 1) % r) : False := by
      by_cases ha1 : a + 1 < r <;> by_cases hb1 : b + 1 < r
      · rw [Nat.mod_eq_of_lt hb1] at hab; rw [Nat.mod_eq_of_lt ha1] at hba; omega
      · rw [show b + 1 = r by omega, Nat.mod_self] at hab; rw [Nat.mod_eq_of_lt ha1] at hba; omega
      · rw [Nat.mod_eq_of_lt hb1] at hab; rw [show a + 1 = r by omega, Nat.mod_self] at hba; omega
      · rw [show b + 1 = r by omega, Nat.mod_self] at hab; omega
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hv := congrArg Fin.val (Option.some.inj h1); dsimp at hv; exact Fin.ext (by omega)
    · have hv1 := congrArg Fin.val (Option.some.inj h1)
      have hv2 := congrArg Fin.val (Option.some.inj h2.symm); dsimp at hv1 hv2
      exact (hcross _ _ (by omega) (by omega) hv1 hv2).elim
    · have hv1 := congrArg Fin.val (Option.some.inj h2)
      have hv2 := congrArg Fin.val (Option.some.inj h1.symm); dsimp at hv1 hv2
      exact (hcross _ _ (by omega) (by omega) hv1 hv2).elim
    · have hv := congrArg Fin.val (Option.some.inj h2); dsimp at hv; exact Fin.ext (by omega)

/-- The whirl matroid `whirl r` is simple if and only if `r ≠ 1` (`whirl 0` is empty hence simple,
`whirl 1 = unif 1 2` is a parallel pair, `whirl 2 = unif 2 4`, and `whirl r` for `r ≥ 3` is a
relaxation of the simple wheel cycle matroid). -/
theorem whirl_simple_iff {r : ℕ} : (whirl r).Simple ↔ r ≠ 1 := by
  refine ⟨?_, fun hr1 ↦ ?_⟩
  · rintro hS rfl; have hind := @pair_indep _ (whirl 1) hS 0 1 (by simp) (by simp)
    rw [whirl_of_lt_three (by decide), unif_indep_iff,
      encard_pair (by decide : (0 : Fin 2) ≠ 1)] at hind
    exact absurd hind (by decide)
  · by_cases hr : 3 ≤ r
    · rw [whirl_of_three_le hr, simple_iff_loopless_and_forall_pair_indep]
      have hH := wheelRim_isCircuitHyperplane hr
      refine ⟨hH.relax_loopless, fun e f _ _ ↦ hH.relax_indep_iff.mpr (Or.inl ?_)⟩
      let G := wheelGraph r hr (Function.Embedding.refl (Fin (2 * r)))
      have _ : Finite E(G) := (Set.finite_range _ : E(G).Finite).to_subtype
      by_contra hnot
      obtain ⟨C, hCsub, hC⟩ :=
        ((not_indep_iff (by simp [Function.Embedding.coe_refl])).mp hnot).exists_isCircuit_subset
      obtain ⟨u, -, p, hp, hpEq⟩ := Graph.cycleMatroid_isCircuit_iff.mp hC
      have hmem : ∀ d ∈ p.edges, d = e ∨ d = f := fun d hd ↦ by
        simpa using hCsub (show d ∈ C by rw [← hpEq]; exact hd)
      have hnodup : p.edges.Nodup := by simpa only [Graph.Walk.isTrail_def] using hp.isTrail
      cases p with
      | nil => exact hp.ne_nil rfl
      | @cons _ _ _ d₁ hd₁ q => cases q with
        | nil => exact wheelGraph_ne_of_isLink hr hd₁ rfl
        | @cons _ _ _ d₂ hd₂ q' => cases q' with
          | nil => simp [wheelGraph_edge_eq_of_isLink hr hd₁ hd₂.symm] at hnodup
          | @cons _ _ _ d₃ _ _ =>
            simp only [Graph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
            have h12 : d₁ ≠ d₂ := fun h ↦ hnodup.1 (Or.inl h)
            have h13 : d₁ ≠ d₃ := fun h ↦ hnodup.1 (Or.inr (Or.inl h))
            have h23 : d₂ ≠ d₃ := fun h ↦ hnodup.2.1 (Or.inl h)
            rcases hmem d₁ (by simp) with rfl | rfl <;> rcases hmem d₂ (by simp) with h2 | h2 <;>
              rcases hmem d₃ (by simp) with h3 | h3 <;> omega
    · refine ⟨fun I _ hI ↦ ?_⟩
      rw [whirl_of_lt_three (by omega), unif_indep_iff]; rcases r with _ | _ | _ | r
      exacts [by simp [Set.eq_empty_of_forall_notMem fun x (_ : x ∈ I) ↦ Fin.elim0 x],
        (hr1 rfl).elim, hI, by omega]

/-- For every `r ≥ 2`, the whirl matroid `whirl r` is simple. -/
theorem whirl_simple_of_two_le {r : ℕ} (hr : 2 ≤ r) : (whirl r).Simple :=
  whirl_simple_iff.mpr (by omega)

/-- For every `r ≥ 2`, the whirl matroid `whirl r` is not binary. -/
theorem whirl_not_isBinary_of_two_le {r : ℕ} (hr : 2 ≤ r) : ¬ (whirl r).IsBinary := by
  by_cases hr3 : 3 ≤ r
  · intro hbin; have hS := whirl_simple_of_two_le hr; have hH := wheelRim_isCircuitHyperplane hr3
    let e₀ : Fin (2 * r) := ⟨0, by omega⟩; let e₂ : Fin (2 * r) := ⟨2, by omega⟩
    have he₀₂ : e₀ ≠ e₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [e₀, e₂] at hv; omega
    have he₀ : e₀ ∈ (wheelGraph r hr3 (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid.E \
        wheelRim r := ⟨by simp, by simp [e₀]⟩
    have he₂ : e₂ ∈ (wheelGraph r hr3 (Function.Embedding.refl (Fin (2 * r)))).cycleMatroid.E \
        wheelRim r := ⟨by simp, by simp [e₂]⟩
    have hC₀ : (whirl r).IsCircuit (insert e₀ (wheelRim r)) := by
      rw [whirl_of_three_le hr3]; exact hH.relax_isCircuit_insert he₀
    have hC₂ : (whirl r).IsCircuit (insert e₂ (wheelRim r)) := by
      rw [whirl_of_three_le hr3]; exact hH.relax_isCircuit_insert he₂
    have hne : insert e₀ (wheelRim r) ≠ insert e₂ (wheelRim r) := fun hEq ↦
      (mem_insert_iff.mp (hEq ▸ mem_insert e₀ _)).elim he₀₂ he₀.2
    have hsymm : symmDiff (insert e₀ (wheelRim r)) (insert e₂ (wheelRim r)) = {e₀, e₂} := by
      ext z; simp only [Set.mem_symmDiff, mem_insert_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun ⟨hz, hn⟩ ↦ hz.elim Or.inl fun hr' ↦ (hn (Or.inr hr')).elim)
          (fun ⟨hz, hn⟩ ↦ hz.elim Or.inr fun hr' ↦ (hn (Or.inr hr')).elim),
        by rintro (rfl | rfl)
           exacts [Or.inl ⟨Or.inl rfl, fun h' ↦ h'.elim he₀₂ he₀.2⟩,
             Or.inr ⟨Or.inl rfl, fun h' ↦ h'.elim he₀₂.symm he₂.2⟩]⟩
    exact hbin.not_indep_symmDiff_of_isCircuit hC₀ hC₂ hne
      (hsymm ▸ @pair_indep _ (whirl r) hS e₀ e₂ (by simp) (by simp))
  · rw [show r = 2 by omega, whirl_two_eq_unif]; exact not_isBinary_unif_two_four

/-! ### 2. Rank-Three Simple Helpers and the Rank-Three Whirl $\mathcal{W}^3$ -/

private lemma indep_iff_of_simple_rank_three {α : Type*} {M : Matroid α} [M.Simple] [M.Finite]
    (hrank : M.rank = 3) {I : Set α} (hIE : I ⊆ M.E) :
    M.Indep I ↔ I.ncard ≤ 3 ∧ (I.ncard = 3 → ¬ M.Dep I) := by
  refine ⟨fun hI ↦ ⟨by have := hI.rk_eq_ncard ▸ M.rk_le_rank I; omega, fun _ ↦ hI.not_dep⟩,
    fun ⟨hle, h3⟩ ↦ ?_⟩
  by_cases h2 : I.ncard ≤ 2
  · exact M.indep_of_encard_le_two hIE
      (by rw [← (M.ground_finite.subset hIE).cast_ncard_eq]; exact Nat.cast_le.mpr h2)
  · by_contra hni; exact h3 (by omega) ((not_indep_iff hIE).mp hni)

private lemma eq_of_simple_rank_three {α : Type*} {M N : Matroid α} [M.Simple] [M.Finite]
    [N.Simple] [N.Finite] (hE : M.E = N.E) (hMr : M.rank = 3) (hNr : N.rank = 3)
    (h3 : ∀ T ⊆ M.E, T.ncard = 3 → (M.Dep T ↔ N.Dep T)) : M = N := by
  refine ext_indep hE fun I hIE ↦ ?_
  rw [indep_iff_of_simple_rank_three hMr hIE, indep_iff_of_simple_rank_three hNr (hE ▸ hIE)]
  exact and_congr_right fun _ ↦
    ⟨fun h hc ↦ h hc ∘ (h3 I hIE hc).mpr, fun h hc ↦ h hc ∘ (h3 I hIE hc).mp⟩

private lemma ncard_triple_of_ne {α : Type*} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Set α).ncard = 3 := by
  rw [ncard_insert_of_notMem (by simp [hab, hac]) ((finite_singleton c).insert b), ncard_pair hbc]

private lemma fin6_ncard_triple {a b c : Fin 6} (h : [a, b, c].Nodup := by decide) :
    ({a, b, c} : Set (Fin 6)).ncard = 3 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ncard_triple_of_ne h.1.1 h.1.2 h.2.1

private lemma finset_coe_eq_triple {n : ℕ} {F : Finset (Fin n)} {a b c : Fin n} :
    (F : Set (Fin n)) = {a, b, c} ↔ F = {a, b, c} := by
  rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_insert, Finset.coe_inj]

private noncomputable def equivSetOfEmb {α : Type*} {S : Set α} (hfin : S.Finite) {n : ℕ}
    (f : Fin n ↪ α) (hfS : Set.range f ⊆ S) (hcard : S.ncard = n) : Fin n ≃ S :=
  have hrEq : Set.range f = S := eq_of_subset_of_ncard_le hfS
    (by rw [hcard, Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card,
          Fintype.card_fin]) hfin
  have hmem : ∀ y : S, ∃ i : Fin n, f i = y.val := fun y ↦ hrEq.symm.subset y.property
  { toFun := fun i ↦ ⟨f i, hfS ⟨i, rfl⟩⟩, invFun := fun y ↦ (hmem y).choose
    left_inv := fun i ↦ f.injective (hmem ⟨f i, hfS ⟨i, rfl⟩⟩).choose_spec
    right_inv := fun y ↦ Subtype.ext (hmem y).choose_spec }

private def whirlThreeVec (R : Type*) [Ring R] : Fin 6 → (Fin 3 → R) :=
  ![![1, 0, 0], ![1, 1, 0], ![0, 1, 0], ![0, 1, 1], ![0, 0, 1], ![1, 0, 1]]

private lemma vectorMatroid_indep_triple_iff {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (v : Fin 6 → V) {a b c : Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (vectorMatroid K v Set.univ).Indep {a, b, c} ↔
      ∀ x y z : K, x • v a + y • v b + z • v c = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  let f : Fin 3 ↪ Fin 6 :=
    ⟨[a, b, c].get, List.nodup_iff_injective_get.mp (by simp [hab, hac, hbc])⟩
  have hfS : Set.range f ⊆ ({a, b, c} : Set (Fin 6)) := by
    rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [f]
  let e : Fin 3 ≃ ({a, b, c} : Set (Fin 6)) :=
    equivSetOfEmb (Set.toFinite _) f hfS (ncard_triple_of_ne hab hac hbc)
  rw [vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _),
    ← linearIndependent_equiv e, Fintype.linearIndependent_iff]
  exact ⟨fun h x y z hxyz ↦ by
      have hg := h ![x, y, z] (by rw [Fin.sum_univ_three]; exact hxyz); exact ⟨hg 0, hg 1, hg 2⟩,
    fun h g hg ↦ by
      rw [Fin.sum_univ_three] at hg; obtain ⟨h0, h1, h2⟩ := h (g 0) (g 1) (g 2) hg
      intro i; fin_cases i <;> assumption⟩

private lemma vectorMatroid_fin6_simple {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] (v : Fin 6 → V) (h1 : ∀ a : Fin 6, v a ≠ 0)
    (h2 : ∀ a b : Fin 6, a ≠ b → ∀ x y : K, x • v a + y • v b = 0 → x = 0 ∧ y = 0) :
    (vectorMatroid K v Set.univ).Simple := by
  have hsing : ∀ a : Fin 6, (vectorMatroid K v Set.univ).Indep {a} := fun a ↦ by
    rw [vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _), Fintype.linearIndependent_iff]
    intro g hg i; obtain rfl : i = ⟨a, mem_singleton a⟩ :=
        Subtype.ext (mem_singleton_iff.mp i.property)
    exact (smul_eq_zero.mp (by simpa [Finset.univ_unique] using hg)).resolve_right (h1 a)
  rw [simple_iff_loopless_and_forall_pair_indep, loopless_iff_forall_isNonloop]
  refine ⟨fun a _ ↦ indep_singleton.mp (hsing a), fun a b _ _ ↦ ?_⟩
  by_cases hab : a = b
  · subst hab; rw [pair_eq_singleton]; exact hsing a
  · let f : Fin 2 ↪ Fin 6 := ⟨[a, b].get, List.nodup_iff_injective_get.mp (by simp [hab])⟩
    have hfS : Set.range f ⊆ ({a, b} : Set (Fin 6)) := by
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [f]
    let e : Fin 2 ≃ ({a, b} : Set (Fin 6)) := equivSetOfEmb (Set.toFinite _) f hfS (ncard_pair hab)
    rw [vectorMatroid_indep_iff, and_iff_right (Set.subset_univ _),
      ← linearIndependent_equiv e, Fintype.linearIndependent_iff]
    intro g hg; rw [Fin.sum_univ_two] at hg
    obtain ⟨h0, h1'⟩ := h2 a b hab (g 0) (g 1) hg; intro i; fin_cases i <;> assumption

private lemma whirlThreeVec_zmod2_dep_triple_iff {T : Set (Fin 6)} (hT : T.ncard = 3) :
    (vectorMatroid (ZMod 2) (whirlThreeVec (ZMod 2)) Set.univ).Dep T ↔
      T = {0, 1, 2} ∨ T = {2, 3, 4} ∨ T = {4, 5, 0} ∨ T = {1, 3, 5} := by
  have hdec : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      (¬ (∀ x y z : ZMod 2, x • whirlThreeVec (ZMod 2) a + y • whirlThreeVec (ZMod 2) b +
            z • whirlThreeVec (ZMod 2) c = 0 → x = 0 ∧ y = 0 ∧ z = 0) ↔
        ({a, b, c} : Finset (Fin 6)) = {0, 1, 2} ∨ ({a, b, c} : Finset (Fin 6)) = {2, 3, 4} ∨
          ({a, b, c} : Finset (Fin 6)) = {4, 5, 0} ∨
          ({a, b, c} : Finset (Fin 6)) = {1, 3, 5}) := by decide
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp hT
  rw [dep_iff, vectorMatroid_ground, and_iff_left (Set.subset_univ _),
    vectorMatroid_indep_triple_iff (whirlThreeVec (ZMod 2)) hab hac hbc, hdec a b c hab hac hbc]
  simp only [← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton]

private lemma whirlThreeVec_zmod3_dep_triple_iff {T : Set (Fin 6)} (hT : T.ncard = 3) :
    (vectorMatroid (ZMod 3) (whirlThreeVec (ZMod 3)) Set.univ).Dep T ↔
      T = {0, 1, 2} ∨ T = {2, 3, 4} ∨ T = {4, 5, 0} := by
  have hdec : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c →
      (¬ (∀ x y z : ZMod 3, x • whirlThreeVec (ZMod 3) a + y • whirlThreeVec (ZMod 3) b +
            z • whirlThreeVec (ZMod 3) c = 0 → x = 0 ∧ y = 0 ∧ z = 0) ↔
        ({a, b, c} : Finset (Fin 6)) = {0, 1, 2} ∨ ({a, b, c} : Finset (Fin 6)) = {2, 3, 4} ∨
          ({a, b, c} : Finset (Fin 6)) = {4, 5, 0}) := by decide
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp hT
  rw [dep_iff, vectorMatroid_ground, and_iff_left (Set.subset_univ _),
    vectorMatroid_indep_triple_iff (whirlThreeVec (ZMod 3)) hab hac hbc, hdec a b c hab hac hbc]
  simp only [← Finset.coe_inj, Finset.coe_insert, Finset.coe_singleton]

private lemma fin6_triple_ne {x a b c : Fin 6} {S : Set (Fin 6)}
    (hxS : x ∈ S) (hx : x ∉ ({a, b, c} : Set (Fin 6))) (hEq : S = {a, b, c}) : False :=
  hx (hEq ▸ hxS)

private lemma wheelThree_eq_vectorMatroid :
    (wheelGraph 3 (by decide) (Function.Embedding.refl (Fin 6))).cycleMatroid =
      vectorMatroid (ZMod 2) (whirlThreeVec (ZMod 2)) Set.univ := by
  let N := vectorMatroid (ZMod 2) (whirlThreeVec (ZMod 2)) Set.univ
  have _ : N.Finite := ⟨by rw [vectorMatroid_ground]; exact Set.finite_univ⟩
  have hNS : N.Simple := vectorMatroid_fin6_simple (whirlThreeVec (ZMod 2)) (by decide) (by decide)
  have hbin : N.IsBinary := vectorMatroid_isRepresentableOver (ZMod 2) _ Set.univ
  have hc024 : ({0, 2, 4} : Set (Fin 6)).ncard = 3 := fin6_ncard_triple
  have hind024 : N.Indep ({0, 2, 4} : Set (Fin 6)) := (vectorMatroid_indep_triple_iff
    (whirlThreeVec (ZMod 2)) (by decide) (by decide) (by decide)).mpr (by decide)
  have hrank : 3 ≤ N.rank := by
    have := hind024.rk_eq_ncard ▸ N.rk_le_rank ({0, 2, 4} : Set (Fin 6)); omega
  refine (wheelGraph_cycleMatroid_eq hbin 3 (by decide) (Function.Embedding.refl (Fin 6))
    (by simp [N, Function.Embedding.coe_refl]) hrank fun i ↦ ?_).symm
  have hdep_isCirc {S : Set (Fin 6)} (hSc : S.ncard = 3) (hSd : N.Dep S) : N.IsCircuit S :=
    isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨hSd, fun e heS ↦ by
      have hc2 : (S \ {e}).ncard ≤ 2 := by
        have := ncard_sdiff_singleton_add_one heS (Set.toFinite S); omega
      exact @indep_of_encard_le_two _ N hNS _ (by simp [N])
        (by rw [← (Set.toFinite (S \ {e})).cast_ncard_eq]; exact Nat.cast_le.mpr hc2)⟩
  fin_cases i
  · change N.IsCircuit {0, 1, 2}; exact hdep_isCirc fin6_ncard_triple
      ((whirlThreeVec_zmod2_dep_triple_iff fin6_ncard_triple).mpr (Or.inl rfl))
  · change N.IsCircuit {2, 3, 4}; exact hdep_isCirc fin6_ncard_triple
      ((whirlThreeVec_zmod2_dep_triple_iff fin6_ncard_triple).mpr (Or.inr (Or.inl rfl)))
  · change N.IsCircuit {4, 5, 0}; exact hdep_isCirc fin6_ncard_triple
      ((whirlThreeVec_zmod2_dep_triple_iff fin6_ncard_triple).mpr (Or.inr (Or.inr (Or.inl rfl))))

/-- The $3$-element dependent subsets of the rank-$3$ whirl $\mathcal{W}^3$ (`whirl 3`) are
precisely the three spoke–rim–spoke sector triangles `{0, 1, 2}`, `{2, 3, 4}`, and `{4, 5, 0}`. -/
theorem whirl_three_three_dep_iff {T : Set (Fin 6)} (hT : T.ncard = 3) :
    (whirl 3).Dep T ↔ T = {0, 1, 2} ∨ T = {2, 3, 4} ∨ T = {4, 5, 0} := by
  have hrim : wheelRim 3 = ({1, 3, 5} : Set (Fin 6)) := by
    ext k; simp only [mem_wheelRim_iff, mem_insert_iff, mem_singleton_iff]; fin_cases k <;> decide
  have hH := wheelRim_isCircuitHyperplane (by decide : 3 ≤ 3)
  rw [dep_iff, whirl_ground, and_iff_left (Set.subset_univ _),
    whirl_of_three_le (by decide), hH.relax_indep_iff, wheelThree_eq_vectorMatroid, not_or]
  have hdep := whirlThreeVec_zmod2_dep_triple_iff hT
  rw [dep_iff, vectorMatroid_ground, and_iff_left (Set.subset_univ _)] at hdep
  rw [hdep, hrim]; refine ⟨?_, ?_⟩
  · rintro ⟨h | h | h | rfl, hn⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h), (hn rfl).elim]
  · rintro (rfl | rfl | rfl)
    exacts [⟨Or.inl rfl, fun h ↦ fin6_triple_ne (x := 0) (by simp) (by decide) h⟩,
      ⟨Or.inr (Or.inl rfl), fun h ↦ fin6_triple_ne (x := 2) (by simp) (by decide) h⟩,
      ⟨Or.inr (Or.inr (Or.inl rfl)), fun h ↦ fin6_triple_ne (x := 4) (by simp) (by decide) h⟩]

/-- The rank-$3$ whirl $\mathcal{W}^3$ (`whirl 3`) is ternary (`IsTernary`), realized over
`ZMod 3` by columns `(1,0,0), (1,1,0), (0,1,0), (0,1,1), (0,0,1), (1,0,1)`. -/
theorem whirl_three_isTernary : (whirl 3).IsTernary := by
  let N := vectorMatroid (ZMod 3) (whirlThreeVec (ZMod 3)) Set.univ
  have _ : N.Finite := ⟨by rw [vectorMatroid_ground]; exact Set.finite_univ⟩
  have _ : N.Simple := vectorMatroid_fin6_simple (whirlThreeVec (ZMod 3)) (by decide) (by decide)
  have _ : (whirl 3).Simple := whirl_simple_of_two_le (by decide)
  have hc024 : ({0, 2, 4} : Set (Fin 6)).ncard = 3 := fin6_ncard_triple
  have hind024 : N.Indep ({0, 2, 4} : Set (Fin 6)) := (vectorMatroid_indep_triple_iff
    (whirlThreeVec (ZMod 3)) (by decide) (by decide) (by decide)).mpr (by decide)
  have hNrank : N.rank = 3 := le_antisymm
    (by rw [vectorMatroid_rank_eq_finrank]; exact (Submodule.finrank_le _).trans (by simp))
    (by have := hind024.rk_eq_ncard ▸ N.rk_le_rank ({0, 2, 4} : Set (Fin 6)); omega)
  have hEq : whirl 3 = vectorMatroid (ZMod 3) (whirlThreeVec (ZMod 3)) (whirl 3).E := by
    rw [whirl_ground]; exact eq_of_simple_rank_three (by simp) (whirl_rank 3) hNrank fun T _ hT ↦ by
      rw [whirl_three_three_dep_iff hT, whirlThreeVec_zmod3_dep_triple_iff hT]
  exact isTernary_iff.mpr (IsRepresentableOver.of_vectorMatroid hEq)

/-- The rank-$3$ whirl $\mathcal{W}^3$ (`whirl 3`) is not binary. -/
theorem not_isBinary_whirl_three : ¬ (whirl 3).IsBinary := whirl_not_isBinary_of_two_le (by decide)

/-- The rank-$3$ whirl $\mathcal{W}^3$ (`whirl 3`) is self-dual (`(whirl 3)✶.IsIso (whirl 3)`). -/
theorem whirl_three_dual_isIso : (whirl 3)✶.IsIso (whirl 3) := by
  let W : Matroid (Fin 6) := whirl 3
  have _ : W.Simple := whirl_simple_of_two_le (by decide); have _ : W.Finite := instFiniteWhirl 3
  have hWE : W.E = Set.univ := whirl_ground 3; have hWrank : W.rank = 3 := whirl_rank 3
  have hWbase (A : Finset (Fin 6)) : W.IsBase (A : Set (Fin 6)) ↔
      A.card = 3 ∧ A ≠ {0, 1, 2} ∧ A ≠ {2, 3, 4} ∧ A ≠ {4, 5, 0} := by
    have h1 : W.IsBase (A : Set (Fin 6)) ↔
        (A : Set (Fin 6)).ncard = 3 ∧ ¬ W.Dep (A : Set (Fin 6)) := by
      refine ⟨fun hB ↦ ⟨hB.ncard_eq_rank.trans hWrank, hB.indep.not_dep⟩, fun ⟨hSc, hnd⟩ ↦ ?_⟩
      have hSi : W.Indep (A : Set (Fin 6)) := by
        by_contra hni; exact hnd ((not_indep_iff (hWE ▸ Set.subset_univ _)).mp hni)
      obtain ⟨B', hB', hSB'⟩ := hSi.exists_isBase_superset
      have hB'c : B'.ncard = 3 := hB'.ncard_eq_rank.trans hWrank
      exact (eq_of_subset_of_ncard_le hSB' (by omega) (Set.toFinite B')) ▸ hB'
    rw [h1, Set.ncard_coe_finset]; refine and_congr_right fun hAc ↦ ?_
    have hnc : (A : Set (Fin 6)).ncard = 3 := by rwa [Set.ncard_coe_finset]
    rw [show W = whirl 3 from rfl, whirl_three_three_dep_iff hnc,
      finset_coe_eq_triple, finset_coe_eq_triple, finset_coe_eq_triple, not_or, not_or]
  let f : Fin 6 ≃ Fin 6 := Equiv.addRight 1
  have hdec : ∀ F : Finset (Fin 6),
      ((F.map f.symm.toEmbedding).card = 3 ∧ F.map f.symm.toEmbedding ≠ {0, 1, 2} ∧
        F.map f.symm.toEmbedding ≠ {2, 3, 4} ∧ F.map f.symm.toEmbedding ≠ {4, 5, 0}) ↔
      ((Finset.univ \ F).card = 3 ∧ Finset.univ \ F ≠ {0, 1, 2} ∧
        Finset.univ \ F ≠ {2, 3, 4} ∧ Finset.univ \ F ≠ {4, 5, 0}) := by decide
  have hEq : W.mapEquiv f = W✶ := by
    refine ext_isBase
      (by rw [mapEquiv_ground_eq, dual_ground, hWE, image_univ_of_surjective f.surjective])
      fun B _ ↦ ?_
    obtain ⟨F, rfl⟩ := (Set.toFinite B).exists_finset_coe
    rw [mapEquiv_isBase_iff, dual_isBase_iff', hWE, and_iff_left (Set.subset_univ _),
      show f.symm '' (F : Set (Fin 6)) = ↑(F.map f.symm.toEmbedding) by simp,
      show Set.univ \ (F : Set (Fin 6)) = ↑(Finset.univ \ F) by simp, hWbase, hWbase]
    exact hdec F
  exact ⟨(Iso.ofEquiv hEq).symm⟩

/-! ### 3. Small Rank-Three Simple Matroid Recognition -/

private lemma isIso_of_simple_rank_three_indep {α β : Type*} {M : Matroid α} {P : Matroid β}
    [M.Simple] [M.Finite] [P.Finite] (hMr : M.rank = 3) {n : ℕ} (f : Fin n ↪ α) (g : Fin n ↪ β)
    (hfE : Set.range f ⊆ M.E) (hgE : Set.range g ⊆ P.E)
    (hMc : M.E.ncard = n) (hPc : P.E.ncard = n)
    (hind : ∀ S : Set (Fin n),
      P.Indep (g '' S) ↔ S.ncard ≤ 3 ∧ (S.ncard = 3 → ¬ M.Dep (f '' S))) :
    M.IsIso P := by
  let ef : Fin n ≃ M.E := equivSetOfEmb M.ground_finite f hfE hMc
  let eg : Fin n ≃ P.E := equivSetOfEmb P.ground_finite g hgE hPc
  refine ⟨Iso.ofForallIndep (ef.symm.trans eg) fun I ↦ ?_⟩
  let S : Set (Fin n) := ef ⁻¹' I
  have hI_eq : ((↑) '' I : Set α) = f '' S := by
    ext x; exact ⟨by rintro ⟨y, hyI, rfl⟩; exact ⟨ef.symm y, by simpa [S] using hyI,
      congrArg Subtype.val (ef.apply_symm_apply y)⟩,
      by rintro ⟨i, hiS, rfl⟩; exact ⟨ef i, hiS, rfl⟩⟩
  have hJ_eq : ((↑) '' ((ef.symm.trans eg) '' I) : Set β) = g '' S := by
    ext y; exact ⟨by rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩; exact ⟨ef.symm x, by simpa [S] using hxI, rfl⟩,
      by rintro ⟨i, hiS, rfl⟩; exact ⟨eg i, ⟨ef i, hiS, by simp⟩, rfl⟩⟩
  rw [hI_eq, hJ_eq, indep_iff_of_simple_rank_three hMr ((Set.image_subset_range f S).trans hfE),
    Set.ncard_image_of_injective S f.injective, hind S]

private lemma ncard_preimage_image_emb {α₁ α₂ β : Type*} (e : α₁ ↪ β) (g : α₂ ↪ β) (S : Set α₂) :
    (e ⁻¹' (g '' S)).ncard = (S ∩ g ⁻¹' Set.range e).ncard := by
  rw [← Set.ncard_image_of_injective _ e.injective, ← Set.ncard_image_of_injective _ g.injective]
  congr 1; ext y; simp only [mem_image, mem_preimage, mem_inter_iff, mem_range]
  exact ⟨fun ⟨a, ⟨i, hiS, hgi⟩, ha⟩ ↦ ⟨i, ⟨hiS, a, hgi.symm⟩, hgi.trans ha⟩,
    fun ⟨i, ⟨hiS, a, hai⟩, hgi⟩ ↦ ⟨a, ⟨i, hiS, hai.symm⟩, hai.trans hgi⟩⟩

private lemma unif_mapEmbedding_indep_inter {k m : ℕ} {β : Type*} (emb : Fin m ↪ β) (X : Set β) :
    ((unif k m).mapEmbedding emb).Indep (X ∩ ((unif k m).mapEmbedding emb).E) ↔
      (emb ⁻¹' X).ncard ≤ k := by
  have hE : ((unif k m).mapEmbedding emb).E = Set.range emb := by
    change emb '' (unif k m).E = Set.range emb; simp
  rw [hE, mapEmbedding_indep_iff, show emb ⁻¹' (X ∩ Set.range emb) = emb ⁻¹' X by ext i; simp,
    and_iff_left inter_subset_right, unif_indep_iff,
    ← (Set.toFinite (emb ⁻¹' X)).cast_ncard_eq, Nat.cast_le]

private lemma mem_range_parallelConnRightEmb_zero_iff {m₁ m₂ : ℕ}
    {x : Fin (m₁ + 1) ⊕ Fin (m₂ + 1)} :
    x ∈ Set.range (parallelConnRightEmb (0 : Fin (m₁ + 1)) (0 : Fin (m₂ + 1))) ↔
      x = Sum.inl 0 ∨ ∃ j : Fin (m₂ + 1), j ≠ 0 ∧ x = Sum.inr j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨j, rfl⟩; by_cases hj : j = 0
    · subst hj; exact Or.inl (parallelConnRightEmb_self 0 0)
    · exact Or.inr ⟨j, hj, parallelConnRightEmb_of_ne 0 hj⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    exacts [⟨0, parallelConnRightEmb_self 0 0⟩, ⟨j, parallelConnRightEmb_of_ne 0 hj⟩]

private lemma parallelConnSum_unif_ground {m₁ m₂ : ℕ} :
    (parallelConnSum (unif 2 (m₁ + 1)) (unif 2 (m₂ + 1)) 0 0).E = Set.univ \ {Sum.inr 0} := by
  ext x; rw [parallelConnSum_def, parallelConn_ground, mem_union, mem_sdiff,
    and_iff_right (mem_univ x), mem_singleton_iff]
  change (x ∈ Function.Embedding.inl '' (unif 2 (m₁ + 1)).E ∨
      x ∈ parallelConnRightEmb 0 0 '' (unif 2 (m₂ + 1)).E) ↔ x ≠ Sum.inr 0
  rw [unif_ground, unif_ground, image_univ, image_univ, mem_range_parallelConnRightEmb_zero_iff]
  cases x with
  | inl i => simp
  | inr j =>
    simp only [mem_range, Function.Embedding.inl_apply, reduceCtorEq, exists_false,
      Sum.inr.injEq, false_or, ne_eq]
    exact ⟨fun ⟨k, hk, hjk⟩ ↦ hjk ▸ hk, fun hj ↦ ⟨j, hj, rfl⟩⟩

private lemma parallelConnSum_unif_two_indep_iff {m₁ m₂ : ℕ} {X : Set (Fin (m₁ + 1) ⊕ Fin (m₂ + 1))}
    (hXE : X ⊆ (parallelConnSum (unif 2 (m₁ + 1)) (unif 2 (m₂ + 1)) 0 0).E) :
    (parallelConnSum (unif 2 (m₁ + 1)) (unif 2 (m₂ + 1)) 0 0).Indep X ↔
      (Function.Embedding.inl ⁻¹' X).ncard ≤ 2 ∧ (parallelConnRightEmb 0 0 ⁻¹' X).ncard ≤ 2 ∧
        ((insert 0 (Function.Embedding.inl ⁻¹' X)).ncard ≤ 2 ∨
          (insert 0 (parallelConnRightEmb 0 0 ⁻¹' X)).ncard ≤ 2) := by
  let e₁ := Function.Embedding.inl (α := Fin (m₁ + 1)) (β := Fin (m₂ + 1))
  let e₂ := parallelConnRightEmb (0 : Fin (m₁ + 1)) (0 : Fin (m₂ + 1))
  let M₁' := (unif 2 (m₁ + 1)).mapEmbedding e₁; let M₂' := (unif 2 (m₂ + 1)).mapEmbedding e₂
  have hinter : M₁'.E ∩ M₂'.E = {Sum.inl 0} :=
    parallelConnSum_inter_ground (mem_univ 0) (mem_univ 0)
  have hp₁' : M₁'.IsNonloop (Sum.inl 0) := by
    rw [← indep_singleton, mapEmbedding_indep_iff,
      show e₁ ⁻¹' ({Sum.inl 0} : Set (Fin (m₁ + 1) ⊕ Fin (m₂ + 1))) = {0} by ext x; simp [e₁],
      unif_indep_iff, encard_singleton]
    exact ⟨by decide, singleton_subset_iff.mpr ⟨0, rfl⟩⟩
  have hXE' : X ⊆ M₁'.E ∪ M₂'.E := by rwa [parallelConnSum_def, parallelConn_ground] at hXE
  have hins₁ : insert (Sum.inl 0) (X ∩ M₁'.E) = insert (e₁ 0) X ∩ M₁'.E :=
    (insert_inter_of_mem (show Sum.inl 0 ∈ M₁'.E from ⟨0, mem_univ 0, rfl⟩)).symm
  have hins₂ : insert (Sum.inl 0) (X ∩ M₂'.E) = insert (e₂ 0) X ∩ M₂'.E := by
    rw [parallelConnRightEmb_self]; exact (insert_inter_of_mem
      (show Sum.inl 0 ∈ M₂'.E from ⟨0, mem_univ 0, parallelConnRightEmb_self 0 0⟩)).symm
  rw [parallelConnSum_def, parallelConn_indep_iff hinter (Or.inl hp₁'), parallelConnIndep_def,
    and_iff_right hXE', hins₁, hins₂, unif_mapEmbedding_indep_inter, unif_mapEmbedding_indep_inter,
    unif_mapEmbedding_indep_inter, unif_mapEmbedding_indep_inter,
    show e₁ ⁻¹' insert (e₁ 0) X = insert 0 (e₁ ⁻¹' X) by ext i; simp [e₁],
    show e₂ ⁻¹' insert (e₂ 0) X = insert 0 (e₂ ⁻¹' X) by
      ext j; simp only [mem_preimage, mem_insert_iff, e₂.injective.eq_iff]]

/-- Any simple finite matroid `M` of rank `3` on `4` elements having a unique `3`-element dependent
subset is isomorphic to $U_{2,3} \oplus U_{1,1}$ (`(unif 2 3).sum (unif 1 1)`). -/
theorem isIso_unif_two_three_sum_unif_one_one_of_unique_three_dep {α : Type*}
    {M : Matroid α} [M.Simple] [M.Finite] (hrank : M.rank = 3) (hcard : M.E.ncard = 4)
    (hdep : ∃ L, L ⊆ M.E ∧ L.ncard = 3 ∧ ∀ T ⊆ M.E, T.ncard = 3 → (M.Dep T ↔ T = L)) :
    M.IsIso ((unif 2 3).sum (unif 1 1)) := by
  obtain ⟨L, hLE, hLc, hL⟩ := hdep; let P := (unif 2 3).sum (unif 1 1)
  have hPE : P.E = Set.univ := by ext x; cases x <;> simp [P, sum_ground]
  have _ : P.Finite := ⟨by rw [hPE]; exact Set.finite_univ⟩
  obtain ⟨a₀, a₁, a₂, h01, h02, h12, rfl⟩ := ncard_eq_three.mp hLc
  obtain ⟨d, hdE, hdL⟩ : (M.E \ {a₀, a₁, a₂}).Nonempty :=
    nonempty_of_ncard_ne_zero (by have := ncard_add_ncard_compl hLE; omega)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hdL
  let f : Fin 4 ↪ α := ⟨[a₀, a₁, a₂, d].get, List.nodup_iff_injective_get.mp
    (by simp [h01, h02, h12, Ne.symm hdL.1, Ne.symm hdL.2.1, Ne.symm hdL.2.2])⟩
  let g : Fin 4 ↪ Fin 3 ⊕ Fin 1 :=
    ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0].get, List.nodup_iff_injective_get.mp (by decide)⟩
  have hfE : Set.range f ⊆ M.E := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    exacts [hLE (mem_insert a₀ _), hLE (mem_insert_of_mem a₀ (mem_insert a₁ _)),
      hLE (mem_insert_of_mem a₀ (mem_insert_of_mem a₁ (mem_singleton a₂))), hdE]
  have hf012 : f '' ({0, 1, 2} : Set (Fin 4)) = {a₀, a₁, a₂} := by simp [f, Set.image_insert_eq]
  have hdec : ∀ F : Finset (Fin 4),
      (F ∩ {0, 1, 2}).card ≤ 2 ↔ F.card ≤ 3 ∧ (F.card = 3 → F ≠ {0, 1, 2}) := by decide
  refine isIso_of_simple_rank_three_indep hrank f g hfE (by rw [hPE]; exact Set.subset_univ _)
    hcard (by rw [hPE, ncard_univ, Nat.card_eq_fintype_card]; decide) fun S ↦ ?_
  obtain ⟨F, rfl⟩ := (Set.toFinite S).exists_finset_coe
  rw [sum_indep_iff, unif_indep_iff, unif_indep_iff,
    and_iff_left ((encard_mono (Set.subset_univ _)).trans (by simp)),
    ← (Set.toFinite _).cast_ncard_eq, Nat.cast_le,
    show Sum.inl ⁻¹' (g '' (F : Set (Fin 4))) =
        (Function.Embedding.inl (β := Fin 1)) ⁻¹' (g '' (F : Set (Fin 4))) from rfl,
    ncard_preimage_image_emb,
    show g ⁻¹' Set.range (Function.Embedding.inl (β := Fin 1)) = {0, 1, 2} by
      ext i; fin_cases i <;> simp [g]]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_inter, Set.ncard_coe_finset]
  refine (hdec F).trans (and_congr_right fun _ ↦ imp_congr_right fun hFc ↦ not_congr ?_)
  rw [hL _ ((Set.image_subset_range f _).trans hfE)
    (by simpa [Set.ncard_image_of_injective _ f.injective] using hFc), ← hf012,
    Set.image_eq_image f.injective, finset_coe_eq_triple]

/-- Any simple finite matroid `M` of rank `3` on `5` elements having a unique `3`-element dependent
subset is isomorphic to $U_{2,3} \oplus_2 U_{2,4}$ (`twoSumSum (unif 2 3) (unif 2 4) 0 0`). -/
theorem isIso_twoSumSum_unif_two_three_unif_two_four_of_unique_three_dep {α : Type*}
    {M : Matroid α} [M.Simple] [M.Finite] (hrank : M.rank = 3) (hcard : M.E.ncard = 5)
    (hdep : ∃ L, L ⊆ M.E ∧ L.ncard = 3 ∧ ∀ T ⊆ M.E, T.ncard = 3 → (M.Dep T ↔ T = L)) :
    M.IsIso (twoSumSum (unif 2 3) (unif 2 4) 0 0) := by
  obtain ⟨L, hLE, hLc, hL⟩ := hdep
  have hPc : (twoSumSum (unif 2 3) (unif 2 4) 0 0).E.ncard = 5 := by
    have h := twoSumSum_ncard_ground (N₁ := unif 2 3) (N₂ := unif 2 4) (mem_univ 0) (mem_univ 0)
    rw [unif_ground, unif_ground, ncard_univ, ncard_univ, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin] at h; omega
  obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, rfl⟩ := ncard_eq_three.mp hLc
  obtain ⟨a₁, a₂, ha12, hEqA⟩ := ncard_eq_two.mp
    (show (M.E \ {b₁, b₂, b₃}).ncard = 2 by have := ncard_add_ncard_compl hLE; omega)
  have ha₁ : a₁ ∈ M.E \ {b₁, b₂, b₃} := hEqA ▸ mem_insert a₁ _
  have ha₂ : a₂ ∈ M.E \ {b₁, b₂, b₃} := hEqA ▸ mem_insert_of_mem a₁ (mem_singleton a₂)
  have hnodup₁ : [a₁, a₂, b₁, b₂, b₃].Nodup := by
    have h1 := ha₁.2; have h2 := ha₂.2
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h1 h2
    simp [ha12, hb12, hb13, hb23, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  let f : Fin 5 ↪ α := ⟨[a₁, a₂, b₁, b₂, b₃].get, List.nodup_iff_injective_get.mp hnodup₁⟩
  let g : Fin 5 ↪ Fin 3 ⊕ Fin 4 := ⟨[Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 3].get,
    List.nodup_iff_injective_get.mp (by decide)⟩
  have hfE : Set.range f ⊆ M.E := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    exacts [ha₁.1, ha₂.1, hLE (mem_insert b₁ _), hLE (mem_insert_of_mem b₁ (mem_insert b₂ _)),
      hLE (mem_insert_of_mem b₁ (mem_insert_of_mem b₂ (mem_singleton b₃)))]
  have hgP : Set.range g ⊆ (parallelConnSum (unif 2 3) (unif 2 4) 0 0).E := by
    rw [parallelConnSum_unif_ground]; rintro _ ⟨i, rfl⟩
    exact ⟨mem_univ _, by fin_cases i <;> decide⟩
  have hg0 : Sum.inl 0 ∉ Set.range g := by rintro ⟨i, hi⟩; fin_cases i <;> simp [g] at hi
  have hgE : Set.range g ⊆ (twoSumSum (unif 2 3) (unif 2 4) 0 0).E := fun x hx ↦ by
    rw [twoSumSum_def, delete_ground]; exact ⟨hgP hx, fun h ↦ hg0 (mem_singleton_iff.mp h ▸ hx)⟩
  have hf234 : f '' ({2, 3, 4} : Set (Fin 5)) = {b₁, b₂, b₃} := by simp [f, Set.image_insert_eq]
  have hgr₁ : g ⁻¹' Set.range (Function.Embedding.inl (α := Fin 3) (β := Fin 4)) = {0, 1} := by
    ext i; fin_cases i <;> simp [g]
  have hgr₂ : g ⁻¹' Set.range (parallelConnRightEmb (0 : Fin 3) (0 : Fin 4)) = {2, 3, 4} := by
    ext i; rw [mem_preimage, mem_range_parallelConnRightEmb_zero_iff]; fin_cases i <;> simp [g]
  have hdec : ∀ F : Finset (Fin 5),
      ((F ∩ {0, 1}).card ≤ 2 ∧ (F ∩ {2, 3, 4}).card ≤ 2 ∧
        ((F ∩ {0, 1}).card + 1 ≤ 2 ∨ (F ∩ {2, 3, 4}).card + 1 ≤ 2)) ↔
      (F.card ≤ 3 ∧ (F.card = 3 → F ≠ {2, 3, 4})) := by decide
  refine isIso_of_simple_rank_three_indep hrank f g hfE hgE hcard hPc fun S ↦ ?_
  obtain ⟨F, rfl⟩ := (Set.toFinite S).exists_finset_coe
  have hdj0 : Disjoint (g '' (F : Set (Fin 5))) {Sum.inl 0} :=
    disjoint_singleton_right.mpr fun h ↦ hg0 (image_subset_range g _ h)
  have h0₁ : (0 : Fin 3) ∉ Function.Embedding.inl ⁻¹' (g '' (F : Set (Fin 5))) := fun h ↦
    disjoint_singleton_right.mp hdj0 h
  have h0₂ : (0 : Fin 4) ∉ parallelConnRightEmb 0 0 ⁻¹' (g '' (F : Set (Fin 5))) := fun h ↦ by
    change parallelConnRightEmb 0 0 0 ∈ g '' (F : Set (Fin 5)) at h
    rw [parallelConnRightEmb_self] at h; exact disjoint_singleton_right.mp hdj0 h
  rw [twoSumSum_def, delete_indep_iff, and_iff_left hdj0,
    parallelConnSum_unif_two_indep_iff ((image_subset_range g _).trans hgP),
    ncard_insert_of_notMem h0₁ (Set.toFinite _), ncard_insert_of_notMem h0₂ (Set.toFinite _),
    ncard_preimage_image_emb, ncard_preimage_image_emb, hgr₁, hgr₂]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_inter, Set.ncard_coe_finset]
  refine (hdec F).trans (and_congr_right fun _ ↦ imp_congr_right fun hFc ↦ not_congr ?_)
  rw [hL _ ((Set.image_subset_range f _).trans hfE)
    (by simpa [Set.ncard_image_of_injective _ f.injective] using hFc), ← hf234,
    Set.image_eq_image f.injective, finset_coe_eq_triple]

/-- Any simple finite matroid `M` of rank `3` on `5` elements whose `3`-element dependent subsets
are precisely two lines `L₁, L₂` meeting in a single point is isomorphic to the parallel connection
$P(U_{2,3}, U_{2,3})$ (`parallelConnSum (unif 2 3) (unif 2 3) 0 0`). -/
theorem isIso_parallelConnSum_unif_two_three_of_two_three_dep {α : Type*}
    {M : Matroid α} [M.Simple] [M.Finite] (hrank : M.rank = 3) (hcard : M.E.ncard = 5)
    (hdep : ∃ L₁ L₂, L₁ ⊆ M.E ∧ L₂ ⊆ M.E ∧ L₁.ncard = 3 ∧ L₂.ncard = 3 ∧ (L₁ ∩ L₂).ncard = 1 ∧
      ∀ T ⊆ M.E, T.ncard = 3 → (M.Dep T ↔ T = L₁ ∨ T = L₂)) :
    M.IsIso (parallelConnSum (unif 2 3) (unif 2 3) 0 0) := by
  obtain ⟨L₁, L₂, hL₁E, hL₂E, hL₁c, hL₂c, hInter, hL⟩ := hdep
  have _ : (parallelConnSum (unif 2 3) (unif 2 3) 0 0).Finite :=
    ⟨by rw [parallelConnSum_unif_ground]; exact Set.toFinite _⟩
  have hQc : (parallelConnSum (unif 2 3) (unif 2 3) 0 0).E.ncard = 5 := by
    have h1 := ncard_sdiff_singleton_add_one (mem_univ (Sum.inr 0 : Fin 3 ⊕ Fin 3)) Set.finite_univ
    have h2 : (Set.univ : Set (Fin 3 ⊕ Fin 3)).ncard = 6 := by
      rw [ncard_univ, Nat.card_eq_fintype_card]; decide
    rw [parallelConnSum_unif_ground]; omega
  obtain ⟨p, hpEq⟩ := ncard_eq_one.mp hInter
  have hpL₁ : p ∈ L₁ := (hpEq.symm.subset rfl).1; have hpL₂ : p ∈ L₂ := (hpEq.symm.subset rfl).2
  obtain ⟨a₁, a₂, ha12, hEqA⟩ := ncard_eq_two.mp (show (L₁ \ {p}).ncard = 2 by
    have := ncard_sdiff_singleton_add_one hpL₁ (M.ground_finite.subset hL₁E); omega)
  obtain ⟨b₁, b₂, hb12, hEqB⟩ := ncard_eq_two.mp (show (L₂ \ {p}).ncard = 2 by
    have := ncard_sdiff_singleton_add_one hpL₂ (M.ground_finite.subset hL₂E); omega)
  have ha₁ : a₁ ∈ L₁ \ {p} := hEqA ▸ mem_insert a₁ _
  have ha₂ : a₂ ∈ L₁ \ {p} := hEqA ▸ mem_insert_of_mem a₁ (mem_singleton a₂)
  have hb₁ : b₁ ∈ L₂ \ {p} := hEqB ▸ mem_insert b₁ _
  have hb₂ : b₂ ∈ L₂ \ {p} := hEqB ▸ mem_insert_of_mem b₁ (mem_singleton b₂)
  have hab_ne : ∀ x ∈ L₁ \ {p}, ∀ y ∈ L₂ \ {p}, x ≠ y := by
    rintro x ⟨hx₁, hxp⟩ y ⟨hy₂, _⟩ rfl; exact hxp (hpEq.subset ⟨hx₁, hy₂⟩)
  have hnodup₁ : [p, a₁, a₂, b₁, b₂].Nodup := by
    simp [Ne.symm (mem_singleton_iff.not.mp ha₁.2), Ne.symm (mem_singleton_iff.not.mp ha₂.2),
      Ne.symm (mem_singleton_iff.not.mp hb₁.2), Ne.symm (mem_singleton_iff.not.mp hb₂.2),
      ha12, hb12, hab_ne a₁ ha₁ b₁ hb₁, hab_ne a₁ ha₁ b₂ hb₂,
      hab_ne a₂ ha₂ b₁ hb₁, hab_ne a₂ ha₂ b₂ hb₂]
  let f : Fin 5 ↪ α := ⟨[p, a₁, a₂, b₁, b₂].get, List.nodup_iff_injective_get.mp hnodup₁⟩
  let g : Fin 5 ↪ Fin 3 ⊕ Fin 3 := ⟨[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2].get,
    List.nodup_iff_injective_get.mp (by decide)⟩
  have hfE : Set.range f ⊆ M.E := by
    rintro _ ⟨i, rfl⟩; fin_cases i
    exacts [hL₁E hpL₁, hL₁E ha₁.1, hL₁E ha₂.1, hL₂E hb₁.1, hL₂E hb₂.1]
  have hgE : Set.range g ⊆ (parallelConnSum (unif 2 3) (unif 2 3) 0 0).E := by
    rw [parallelConnSum_unif_ground]; rintro _ ⟨i, rfl⟩
    exact ⟨mem_univ _, by fin_cases i <;> decide⟩
  have hf012 : f '' ({0, 1, 2} : Set (Fin 5)) = L₁ := by
    rw [show f '' ({0, 1, 2} : Set (Fin 5)) = insert p {a₁, a₂} by simp [f, Set.image_insert_eq],
      ← hEqA, insert_sdiff_singleton, insert_eq_of_mem hpL₁]
  have hf034 : f '' ({0, 3, 4} : Set (Fin 5)) = L₂ := by
    rw [show f '' ({0, 3, 4} : Set (Fin 5)) = insert p {b₁, b₂} by simp [f, Set.image_insert_eq],
      ← hEqB, insert_sdiff_singleton, insert_eq_of_mem hpL₂]
  have hgr₁ : g ⁻¹' Set.range (Function.Embedding.inl (α := Fin 3) (β := Fin 3)) = {0, 1, 2} := by
    ext i; fin_cases i <;> simp [g]
  have hgr₂ : g ⁻¹' Set.range (parallelConnRightEmb (0 : Fin 3) (0 : Fin 3)) = {0, 3, 4} := by
    ext i; rw [mem_preimage, mem_range_parallelConnRightEmb_zero_iff]; fin_cases i <;> simp [g]
  have hdec : ∀ F : Finset (Fin 5),
      ((F ∩ {0, 1, 2}).card ≤ 2 ∧ (F ∩ {0, 3, 4}).card ≤ 2 ∧
        ((insert 0 F ∩ {0, 1, 2}).card ≤ 2 ∨ (insert 0 F ∩ {0, 3, 4}).card ≤ 2)) ↔
      (F.card ≤ 3 ∧ (F.card = 3 → ¬ (F = {0, 1, 2} ∨ F = {0, 3, 4}))) := by decide
  refine isIso_of_simple_rank_three_indep hrank f g hfE hgE hcard hQc fun S ↦ ?_
  obtain ⟨F, rfl⟩ := (Set.toFinite S).exists_finset_coe
  rw [parallelConnSum_unif_two_indep_iff ((image_subset_range g _).trans hgE)]
  have hins_e₁ : insert 0 (Function.Embedding.inl ⁻¹' (g '' (F : Set (Fin 5)))) =
      Function.Embedding.inl ⁻¹' (g '' insert 0 (F : Set (Fin 5))) := by
    ext x; simp only [mem_insert_iff, mem_preimage, image_insert_eq, show g 0 = Sum.inl 0 from rfl,
      Function.Embedding.inl_apply, Sum.inl.injEq]
  have hins_e₂ : insert 0 (parallelConnRightEmb 0 0 ⁻¹' (g '' (F : Set (Fin 5)))) =
      parallelConnRightEmb 0 0 ⁻¹' (g '' insert 0 (F : Set (Fin 5))) := by
    have hg0 : g 0 = parallelConnRightEmb 0 0 0 := (parallelConnRightEmb_self 0 0).symm
    ext y; simp only [mem_insert_iff, mem_preimage, image_insert_eq, hg0]
    rw [(parallelConnRightEmb (0 : Fin 3) (0 : Fin 3)).injective.eq_iff]
  rw [hins_e₁, hins_e₂, ncard_preimage_image_emb, ncard_preimage_image_emb,
    ncard_preimage_image_emb, ncard_preimage_image_emb, hgr₁, hgr₂]
  simp only [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_inter, Set.ncard_coe_finset]
  refine (hdec F).trans (and_congr_right fun _ ↦ imp_congr_right fun hFc ↦ not_congr ?_)
  rw [hL _ ((Set.image_subset_range f _).trans hfE)
    (by simpa [Set.ncard_image_of_injective _ f.injective] using hFc), ← hf012, ← hf034,
    Set.image_eq_image f.injective, Set.image_eq_image f.injective,
    finset_coe_eq_triple, finset_coe_eq_triple]

/-- Any simple finite matroid `M` of rank `3` on `6` elements `{a₀, a₁, a₂, a₃, a₄, a₅}` whose
`3`-element dependent subsets are precisely `{a₀, a₁, a₂}`, `{a₂, a₃, a₄}`, and `{a₄, a₅, a₀}` is
isomorphic to the rank-$3$ whirl $\mathcal{W}^3$ (`whirl 3`). -/
theorem isIso_whirl_three_of_three_dep {α : Type*} {M : Matroid α} [M.Simple] [M.Finite]
    (hrank : M.rank = 3) (hcard : M.E.ncard = 6)
    (hdep : ∃ a₀ a₁ a₂ a₃ a₄ a₅,
      a₀ ∈ M.E ∧ a₁ ∈ M.E ∧ a₂ ∈ M.E ∧ a₃ ∈ M.E ∧ a₄ ∈ M.E ∧ a₅ ∈ M.E ∧
      [a₀, a₁, a₂, a₃, a₄, a₅].Nodup ∧
      ∀ T ⊆ M.E, T.ncard = 3 →
        (M.Dep T ↔ T = {a₀, a₁, a₂} ∨ T = {a₂, a₃, a₄} ∨ T = {a₄, a₅, a₀})) :
    M.IsIso (whirl 3) := by
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, ha₀, ha₁, ha₂, ha₃, ha₄, ha₅, hnodup, hT⟩ := hdep
  have _ : (whirl 3).Simple := whirl_simple_of_two_le (by decide)
  let f : Fin 6 ↪ α := ⟨[a₀, a₁, a₂, a₃, a₄, a₅].get, List.nodup_iff_injective_get.mp hnodup⟩
  have hfE : Set.range f ⊆ M.E := by
    rintro _ ⟨i, rfl⟩; fin_cases i; exacts [ha₀, ha₁, ha₂, ha₃, ha₄, ha₅]
  refine isIso_of_simple_rank_three_indep hrank f (Function.Embedding.refl (Fin 6)) hfE
    (by rw [whirl_ground]; exact Set.subset_univ _) hcard
    (by rw [whirl_ground, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]) fun S ↦ ?_
  have htri (i j k : Fin 6) : f '' S = {f i, f j, f k} ↔ S = {i, j, k} := by
    rw [← Set.image_singleton, ← Set.image_insert_eq, ← Set.image_insert_eq,
      Set.image_eq_image f.injective]
  rw [show Function.Embedding.refl (Fin 6) '' S = S by simp,
    indep_iff_of_simple_rank_three (whirl_rank 3) (by rw [whirl_ground]; exact Set.subset_univ S)]
  refine and_congr_right fun _ ↦ imp_congr_right fun hc ↦ not_congr ?_
  rw [whirl_three_three_dep_iff hc, hT _ ((Set.image_subset_range f S).trans hfE)
    (by rwa [Set.ncard_image_of_injective S f.injective])]
  exact or_congr (htri 0 1 2).symm (or_congr (htri 2 3 4).symm (htri 4 5 0).symm)

end Matroid
