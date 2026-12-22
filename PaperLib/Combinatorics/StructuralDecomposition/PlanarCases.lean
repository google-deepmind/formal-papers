module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarWeights
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarModContract

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Induction Predicates and Case Handlers for the Chen--Yu Planar Circumference Proof

This module defines the simultaneous strong-induction statements `StmtA` and `StmtB` for the
Chen--Yu (2002) planar circumference theorem and proves the modular case handlers:

* `IsCircuitGraph.of_iso`: transport of `IsCircuitGraph` along a graph isomorphism.
* `contract_out_path`: extracts a path from `u` to `s.pBot.support \ {v}` outside `s.B` with
  weight at least `(betaWeight w (s.Bᶜ \ {u})) ^ logb 3 2`.
* `modContract_caseTwo_paths`: constructs the Case-2 outer-leg parameters `p0, q0`, path `P_p0`,
  leg inequality `W1 ≤ q0 ^ β - (max 0 (q0 - p0)) ^ β`, and Candidate 1 path `P_c1`.
* `stmtB_of_stmtA_and_ih`: proves Statement (B) at order `n` from Statement (A) at order `n` and
  the strong induction hypothesis for orders `< n`.
-/

@[expose] public section

namespace ChenYuPlanar

open SimpleGraph Set Real
open PaperLib.Combinatorics.StructuralDecomposition (OuterBlockDecomp)
open PaperLib.SimpleGraph (adj_mem_block_of_not_isCutVertex)

/-! ### 1. Induction predicates and isomorphism transport -/

section Predicates

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

/-- **Statement (A)** of the Chen--Yu (2002) simultaneous induction for circuit graphs of order `n`:
for any outer edge `s(u, v)` and nonnegative vertex weights `w`, there exists a simple `u`-`v` path
avoiding `s(u, v)` of internal weight at least `W ^ logb 3 2`, where
`W = betaWeight w (univ \ {u, v})`. -/
def StmtA (n : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V},
    Nat.card V = n → IsCircuitGraph G ν γ C →
    ∀ {u v : V}, s(u, v) ∈ cycleEdgeSet C →
    ∀ (w : V → ℝ), (∀ x, 0 ≤ w x) →
      ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧
        (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 ≤ pathWeight w p

/-- **Statement (B)** of the Chen--Yu (2002) simultaneous induction for circuit graphs of order `n`:
for any two distinct outer vertices `u, v ∈ C` and nonnegative vertex weights `w`, there exists a
simple `u`-`v` path avoiding `s(u, v)` of internal weight at least
`2 ^ (-logb 3 2) * W ^ logb 3 2`, where `W = betaWeight w (univ \ {u, v})`. -/
def StmtB (n : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V},
    Nat.card V = n → IsCircuitGraph G ν γ C →
    ∀ {u v : V}, u ∈ C → v ∈ C → u ≠ v →
    ∀ (w : V → ℝ), (∀ x, 0 ≤ w x) →
      ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧
        (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 ≤
          pathWeight w p

/-- Transport `IsCircuitGraph` across a graph isomorphism `e : G ≃g H`. -/
theorem IsCircuitGraph.of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {ν : V → ℂ} {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)}
    {C : List V} (h : IsCircuitGraph G ν γ C) :
    IsCircuitGraph H (ν ∘ e.symm) (fun _ _ huv ↦ γ (e.symm.map_rel_iff.mpr huv)) (C.map e) := by
  let ν' : W → ℂ := ν ∘ e.symm
  let γ' : ∀ ⦃x y : W⦄, H.Adj x y → _root_.Path (ν' x) (ν' y) :=
    fun _ _ huv ↦ γ (e.symm.map_rel_iff.mpr huv)
  have hdraw : H.IsPlanarDrawing ν' γ' :=
    h.outer.drawing.comap_copy ⟨e.symm.toHom, e.symm.injective⟩
  have hcyc : IsSimpleCycle H (C.map e) := by
    refine ⟨h.outer.cycle.1.map e.injective, by simpa using h.outer.cycle.2.1, fun i hi ↦ ?_⟩
    have hi' : i < C.length := by simpa using hi
    simp only [List.getElem_map, List.length_map]
    exact e.map_rel_iff.mpr (h.outer.cycle.2.2 i hi')
  have hedge_iff : ∀ a b : W, s(a, b) ∈ cycleEdgeSet (C.map e) ↔
      s(e.symm a, e.symm b) ∈ cycleEdgeSet C := by
    intro a b
    constructor
    · rintro ⟨i, hi, hEq⟩
      rw [List.length_map] at hi
      refine ⟨i, hi, ?_⟩
      simp only [List.length_map, List.getElem_map] at hEq
      have hmap : Sym2.map e.symm s(a, b) =
          Sym2.map e.symm s(e (C[i]'hi), e (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :=
        congrArg (Sym2.map e.symm) hEq
      simpa using hmap
    · rintro ⟨i, hi, hEq⟩
      refine ⟨i, by simpa using hi, ?_⟩
      simp only [List.length_map, List.getElem_map]
      have hmap : Sym2.map e s(e.symm a, e.symm b) =
          Sym2.map e s(C[i]'hi, C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
        congrArg (Sym2.map e) hEq
      simpa using hmap
  have hcurve : cycleCurve ν' γ' (C.map e) = cycleCurve ν γ C := by
    ext z
    simp only [mem_cycleCurve_iff]
    constructor
    · rintro ⟨a, b, hab, he, hz⟩
      exact ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab, (hedge_iff a b).mp he, hz⟩
    · rintro ⟨x, y, hxy, he, hz⟩
      refine ⟨e x, e y, e.map_rel_iff.mpr hxy,
        (hedge_iff (e x) (e y)).mpr (by simpa using he), ?_⟩
      have hrange : range (γ' (e.map_rel_iff.mpr hxy)) = range (γ hxy) := by
        change range (γ (e.symm.map_rel_iff.mpr (e.map_rel_iff.mpr hxy))) = range (γ hxy)
        have hx := e.symm_apply_apply x
        have hy := e.symm_apply_apply y
        generalize_proofs h'
        generalize e.symm (e x) = x' at hx h'
        generalize e.symm (e y) = y' at hy h'
        subst hx; subst hy; rfl
      exact hrange.symm ▸ hz
  have houter : IsOuterCycleDrawing H ν' γ' (C.map e) :=
    ⟨hdraw, hcyc, fun x ↦ hcurve ▸ h.outer.vertex_mem_filledHull (e.symm x),
      fun _ _ huv ↦ hcurve ▸ h.outer.edge_subset_filledHull (e.symm.map_rel_iff.mpr huv)⟩
  refine ⟨houter, e.isVertexConnected_iff.mpr h.conn2, fun x y z hzx hzy ↦ ?_⟩
  obtain ⟨w, hwC, hwx, hwy, p, hpx, hpy⟩ := h.noInnerTwoCut (e.symm x) (e.symm y) (e.symm z)
    (fun hEq ↦ hzx (e.symm.injective hEq)) (fun hEq ↦ hzy (e.symm.injective hEq))
  let q : H.Walk z (e w) := (p.map e.toHom).copy (e.apply_symm_apply z) rfl
  refine ⟨e w, List.mem_map_of_mem hwC,
    fun hEq ↦ hwx (by rw [← hEq, e.symm_apply_apply]),
    fun hEq ↦ hwy (by rw [← hEq, e.symm_apply_apply]), q, fun hm ↦ ?_, fun hm ↦ ?_⟩
  · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hm
    obtain ⟨t, htp, htx⟩ := hm
    have htx' : e t = x := htx
    exact hpx (by rw [← htx', e.symm_apply_apply]; exact htp)
  · rw [Walk.support_copy, Walk.support_map, List.mem_map] at hm
    obtain ⟨t, htp, hty⟩ := hm
    have hty' : e t = y := hty
    exact hpy (by rw [← hty', e.symm_apply_apply]; exact htp)

/-- Transport `IsCutVertex` across a graph isomorphism `e : G ≃g H`. -/
lemma isCutVertex_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {v : V} (hv : G.IsCutVertex v) : H.IsCutVertex (e v) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv ⊢
  obtain ⟨x, y, hxv, hyv, ⟨p⟩, hall⟩ := hv
  refine ⟨e x, e y, fun h ↦ hxv (e.injective h), fun h ↦ hyv (e.injective h),
    ⟨p.map e.toHom⟩, fun q ↦ ?_⟩
  have hmem := hall ((q.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y))
  rw [Walk.support_copy, Walk.support_map, List.mem_map] at hmem
  obtain ⟨t, htq, htv⟩ := hmem
  have htv' : e.symm t = v := htv
  exact (by rw [← htv', e.apply_symm_apply] : e v = t) ▸ htq

/-- Appending two non-nil walks produces a walk of length at least `2`. -/
lemma two_le_length_append_of_not_nil {V : Type*} {G : SimpleGraph V} {u r v : V}
    {p : G.Walk u r} {q : G.Walk r v} (hp : ¬ p.Nil) (hq : ¬ q.Nil) :
    2 ≤ (p.append q).length := by
  rw [Walk.length_append]
  have h1 : 1 ≤ p.length := by
    cases h : p with
    | nil => exact (hp (h ▸ Walk.Nil.nil)).elim
    | cons _ _ => simp
  have h2 : 1 ≤ q.length := by
    cases h : q with
    | nil => exact (hq (h ▸ Walk.Nil.nil)).elim
    | cons _ _ => simp
  omega

/-- Helper: given a cut-split `(L, R)` of `V \ {a, v}` with no cross-edges, any simple path `p`
from `a` to `v` of support length at least `3` has all its internal vertices in `L` or all in `R`.
-/
lemma walk_interior_mem_side {V : Type*} {G : SimpleGraph V} {a v : V} {L R : Set V}
    (hpart : ∀ z : V, z ≠ a → z ≠ v → z ∈ L ∨ z ∈ R)
    (hno : ∀ x ∈ L, ∀ y ∈ R, ¬ G.Adj x y)
    {p : G.Walk a v} (hp : p.IsPath) (h3 : 3 ≤ p.support.length) :
    (∀ z ∈ p.support, z ≠ a → z ≠ v → z ∈ L) ∨ (∀ z ∈ p.support, z ≠ a → z ≠ v → z ∈ R) := by
  have hav : a ≠ v := fun hEq ↦ by
    subst hEq
    have hnd := hp.support_nodup
    cases p with
    | nil => simp at h3
    | cons _ q =>
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 q.end_mem_support
  cases p with
  | nil => exact (hav rfl).elim
  | @cons _ t1 _ h1 q =>
    obtain ⟨hq, ha_notq⟩ := (Walk.cons_isPath_iff h1 q).mp hp
    have ht1_a : t1 ≠ a := h1.ne.symm
    have ht1_v : t1 ≠ v := by
      intro hEq; subst hEq
      cases q with
      | nil => simp at h3
      | cons _ q' =>
        have hnd := hq.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 q'.end_mem_support
    have hstay : ∀ {S T : Set V} {x w : V} (r : G.Walk x w),
        (∀ z, z ≠ a → z ≠ w → z ∈ S ∨ z ∈ T) →
        (∀ u1 ∈ S, ∀ u2 ∈ T, ¬ G.Adj u1 u2) →
        x ∈ S → a ∉ r.support → r.IsPath →
        ∀ z ∈ r.support, z ≠ w → z ∈ S := by
      intro S T x w r
      induction r with
      | nil => intro _ _ _ _ _ z hz hzw; exact (hzw (List.mem_singleton.mp hz)).elim
      | @cons x0 y0 w0 hstep r' ih =>
        intro hpt hne hxS hra hrp z hz hzw
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hxS
        · obtain ⟨hr'p, _⟩ := (Walk.cons_isPath_iff hstep r').mp hrp
          have hra' : a ∉ r'.support := fun hm ↦
            hra (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
          by_cases hy0w : y0 = w0
          · subst hy0w
            cases r' with
            | nil => exact (hzw (List.mem_singleton.mp hz')).elim
            | cons _ r'' =>
              have hnd := hr'p.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              exact (hnd.1 r''.end_mem_support).elim
          · have hy0a : y0 ≠ a := fun hEq ↦ hra' (hEq ▸ r'.start_mem_support)
            have hy0S : y0 ∈ S :=
              (hpt y0 hy0a hy0w).resolve_right (fun hy0T ↦ hne x0 hxS y0 hy0T hstep)
            exact ih hpt hne hy0S hra' hr'p z hz' hzw
    rcases hpart t1 ht1_a ht1_v with ht1L | ht1R
    · left
      intro z hz hza hzv
      rw [Walk.support_cons, List.mem_cons] at hz
      exact hstay q hpart hno ht1L ha_notq hq z (hz.resolve_left hza) hzv
    · right
      intro z hz hza hzv
      rw [Walk.support_cons, List.mem_cons] at hz
      exact hstay q (fun w hwa hwv ↦ (hpart w hwa hwv).symm)
        (fun x hx y hy hxy ↦ hno y hy x hx hxy.symm)
        ht1R ha_notq hq z (hz.resolve_left hza) hzv

end Predicates

/-! ### 2. Shared chopping helpers (`contract_out_path` and `modContract_caseTwo_paths`) -/

section ChoppingHelpers

/-- Extracts a simple path `P1 : G.Walk u r` staying in `s.Bᶜ ∪ {r}` to some vertex
`r ∈ s.pBot.support \ {v}` with `pathWeight w P1 ≥ (betaWeight w (s.Bᶜ \ {u})) ^ logb 3 2`. -/
theorem contract_out_path {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (ih : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ (r : V) (P1 : G.Walk u r),
      r ∈ s.pBot.support ∧ r ∈ s.B ∧ r ≠ v ∧
      P1.IsPath ∧
      (∀ z ∈ P1.support, z ≠ r → z ∉ s.B) ∧
      (betaWeight w (s.Bᶜ \ {u})) ^ logb 3 2 ≤ pathWeight w P1 := by
  classical
  by_cases hlen1 : s.cOut.length = 1
  · have hcompl_emp : s.Bᶜ \ ({u} : Set V) = ∅ := by
      ext x
      simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and, not_not]
      exact fun hxB ↦ s.hCout_one hlen1 x hxB
    have hlast_eq : s.cOut.getLast s.hCout_ne = u := by
      have h0 : s.cOut[s.cOut.length - 1]'(by omega) = s.cOut[0]'(by omega) :=
        list_getElem_eq _ _ (by omega)
      rw [List.getLast_eq_getElem, h0, ← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head]
    have hu_at : G.Adj u s.aT :=
      Eq.mp (congrArg (fun x ↦ G.Adj x s.aT) hlast_eq) (s.adj_last_out_aT hG)
    refine ⟨s.aT, Walk.cons hu_at Walk.nil, s.pBot.start_mem_support, s.aT_mem_B, s.hav,
      by rw [Walk.isPath_def]; simp [hu_at.ne], fun z hz hzat ↦ ?_, ?_⟩
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      rcases hz with rfl | hEq
      · exact s.u_notMem_B
      · exact (hzat hEq).elim
    · rw [hcompl_emp, betaWeight_empty, zero_rpow alpha_pos.ne', pathWeight_cons_nil]
  · have hCout_pos : 0 < s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
    have hCout_ge2 : 2 ≤ s.cOut.length := by omega
    obtain ⟨ν', γ', C', hC'_circ, -, hedge⟩ := contractGraph_circuit hG s hCout_ge2
    have hcard_lt : Nat.card (Option {x : V // x ∉ s.B}) < Nat.card V := card_contractGraph_lt s
    have hcard_ge3 : 3 ≤ Nat.card (Option {x : V // x ∉ s.B}) := hC'_circ.three_le_natCard
    let u' : {x : V // x ∉ s.B} := ⟨u, s.u_notMem_B⟩
    let wC : Option {x : V // x ∉ s.B} → ℝ
      | none => 0
      | some x => w x.val
    have hwC : ∀ x, 0 ≤ wC x := fun x ↦ by
      cases x with
      | none => exact le_rfl
      | some y => exact hw y.val
    obtain ⟨Q, hQ_path, hQ_noE, hQ_wt⟩ :=
      (ih _ hcard_lt hcard_ge3).1 rfl hC'_circ hedge wC hwC
    obtain ⟨r, P1, hr_pBot, hr_B, hr_v, hP1_path, hP1_out, hP1_iff⟩ :=
      contractGraph_lift_path hG s Q hQ_path hQ_noE
    have hu_ne_r : u ≠ r := fun hEq ↦ s.u_notMem_B (hEq ▸ hr_B)
    have hwt_eq : pathWeight w P1 = pathWeight wC Q := by
      refine pathWeight_eq_of_inj hP1_path hQ_path hu_ne_r (Option.some_ne_none u')
        (fun z ↦ if hz : z ∉ s.B then some ⟨z, hz⟩ else none)
        (fun x hx _ hxr y hy _ hyr hEq ↦ by
          have hxB : x ∉ s.B := hP1_out x hx hxr
          have hyB : y ∉ s.B := hP1_out y hy hyr
          simp only [hxB, hyB] at hEq
          exact congrArg Subtype.val (Option.some.inj hEq))
        (fun x hx hxu hxr ↦ by
          have hxB : x ∉ s.B := hP1_out x hx hxr
          simp only [hxB]
          exact ⟨(hP1_iff ⟨x, hxB⟩).mp hx,
            fun hEq ↦ hxu (congrArg Subtype.val (Option.some.inj hEq)), Option.some_ne_none _⟩)
        (fun z hz hzu hznone hnot ↦ by
          cases z with
          | none => exact (hznone rfl).elim
          | some x =>
            have hxu : x.val ≠ u := fun hEq ↦ hzu (congrArg some (Subtype.ext hEq))
            have hxr : x.val ≠ r := fun hEq ↦ x.property (hEq ▸ hr_B)
            have hxP : x.val ∈ P1.support := (hP1_iff x).mpr hz
            exact (hnot x.val hxP hxu hxr (by simp [x.property])).elim)
        (fun x hx _ hxr ↦ by
          have hxB : x ∉ s.B := hP1_out x hx hxr
          simp [hxB, wC])
    have hbeta_eq : betaWeight wC (univ \ ({some u', none} : Set (Option {x : V // x ∉ s.B}))) =
        betaWeight w (s.Bᶜ \ {u}) := by
      let f : ({x : V | x ∈ s.Bᶜ \ ({u} : Set V)} : Set V) → Option {x : V // x ∉ s.B} :=
        fun x ↦ some ⟨x.val, x.property.1⟩
      have hf_inj : Function.Injective f := fun a b hEq ↦ by
        dsimp only [f] at hEq
        exact Subtype.ext (congrArg (Subtype.val : {z : V // z ∉ s.B} → V) (Option.some.inj hEq))
      have himg : f '' univ = univ \ ({some u', none} : Set (Option {x : V // x ∉ s.B})) := by
        ext z
        simp only [mem_image, mem_univ, true_and, mem_sdiff, mem_insert_iff, mem_singleton_iff,
          not_or]
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨fun hEq ↦ x.property.2 (congrArg Subtype.val (Option.some.inj hEq)),
            Option.some_ne_none _⟩
        · rintro ⟨hzu, hzn⟩
          cases z with
          | none => exact (hzn rfl).elim
          | some x =>
            exact ⟨⟨x.val, x.property, fun hEq ↦ hzu (congrArg some (Subtype.ext hEq))⟩, rfl⟩
      have hsub_eq : Subtype.val '' (univ : Set ({x : V | x ∈ s.Bᶜ \ ({u} : Set V)} : Set V)) =
          s.Bᶜ \ ({u} : Set V) := by ext x; simp
      calc betaWeight wC (univ \ ({some u', none} : Set (Option {x : V // x ∉ s.B})))
          = betaWeight wC (f '' univ) := by rw [himg]
        _ = betaWeight (wC ∘ f) univ := betaWeight_image wC hf_inj univ
        _ = betaWeight (w ∘ Subtype.val) univ := betaWeight_congr fun _ _ ↦ rfl
        _ = betaWeight w (Subtype.val ''
              (univ : Set ({x : V | x ∈ s.Bᶜ \ ({u} : Set V)} : Set V))) :=
            (betaWeight_image w Subtype.val_injective univ).symm
        _ = betaWeight w (s.Bᶜ \ {u}) := by rw [hsub_eq]
    rw [hbeta_eq, ← hwt_eq] at hQ_wt
    exact ⟨r, P1, hr_pBot, hr_B, hr_v, hP1_path, hP1_out, hQ_wt⟩

/-- **Shared Case-2 helper**: for any `OuterBlockDecomp s` with `4 ≤ Nat.card s.B`, constructs
nonnegative parameters `p0, q0`, a simple path `P_p0 : G.Walk u s.aT` staying in `s.Bᶜ ∪ {s.aT}`
of weight `p0`, and Candidate 1 path `P_c1 : G.Walk u v` avoiding `s(u, v)`, satisfying:
* `W1 ≤ q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3`, where `W1 = betaWeight w (s.Bᶜ \ {u})`;
* `q0 + 2 ^ (-logb 3 2) * ((w s.aT) ^ logb 2 3 + WB_int) ^ logb 3 2 ≤ pathWeight w P_c1`,
  where `WB_int = betaWeight w (s.B \ {s.aT, v})`. -/
theorem modContract_caseTwo_paths {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (h4B : 4 ≤ Nat.card s.B)
    (ih : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ (p0 q0 : ℝ) (P_p0 : G.Walk u s.aT) (P_c1 : G.Walk u v),
      0 ≤ p0 ∧ 0 ≤ q0 ∧
      P_p0.IsPath ∧ (∀ z ∈ P_p0.support, z ≠ s.aT → z ∉ s.B) ∧ pathWeight w P_p0 = p0 ∧
      betaWeight w (s.Bᶜ \ {u}) ≤ q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3 ∧
      P_c1.IsPath ∧ s(u, v) ∉ P_c1.edges ∧
      q0 + (2 : ℝ) ^ (-logb 3 2) *
          ((w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤
        pathWeight w P_c1 := by
  classical
  have hB_lt : Nat.card s.B < Nat.card V := s.card_B_lt
  have hB_ge3 : 3 ≤ Nat.card s.B := s.three_le_card_B
  have hu_ne_at : u ≠ s.aT := fun hEq ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) hEq) s.aT_mem_B)
  have hu_ne_v : u ≠ v := (s.adj_u_v hG).ne
  -- Concatenate `P1 : u → r` (staying in `s.Bᶜ ∪ {r}`) with IH (B) on `s.B` from `r` to `v`.
  have hglue_B : ∀ (r : V) (hrB : r ∈ s.B) (hr_cB : (⟨r, hrB⟩ : s.B) ∈ s.cB) (hrv : r ≠ v)
      (P1 : G.Walk u r), P1.IsPath → (∀ z ∈ P1.support, z ≠ r → z ∉ s.B) →
      ∃ P : G.Walk u v, P.IsPath ∧ s(u, v) ∉ P.edges ∧
        pathWeight w P1 + (2 : ℝ) ^ (-logb 3 2) *
          ((w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤
          pathWeight w P := by
    intro r hrB hr_cB hrv P1 hP1 hP1_out
    have hv_cB : (⟨v, s.v_mem_B⟩ : s.B) ∈ s.cB := by
      have hm : v ∈ s.cB.map Subtype.val := (s.hCB_verts v).mpr (Or.inl s.pTop.end_mem_support)
      obtain ⟨y, hy, hyv⟩ := List.mem_map.mp hm
      have hy_eq : y = ⟨v, s.v_mem_B⟩ := Subtype.ext hyv
      exact hy_eq ▸ hy
    have hrv' : (⟨r, hrB⟩ : s.B) ≠ ⟨v, s.v_mem_B⟩ := fun hEq ↦ hrv (congrArg Subtype.val hEq)
    obtain ⟨PB, hPB_path, -, hPB_wt⟩ :=
      (ih _ hB_lt hB_ge3).2 rfl s.hB_circ hr_cB hv_cB hrv' (w ∘ Subtype.val) (fun x ↦ hw x.val)
    let P2 : G.Walk r v := PB.map (Embedding.induce s.B).toHom
    have hP2_supp : P2.support = PB.support.map Subtype.val :=
      Walk.support_map (Embedding.induce s.B).toHom PB
    have hP2_wt : pathWeight w P2 = pathWeight (w ∘ Subtype.val) PB :=
      pathWeight_map (Embedding.induce s.B).toHom w PB
    have hP2_path : P2.IsPath := by
      rw [Walk.isPath_def, hP2_supp]
      exact hPB_path.support_nodup.map Subtype.val_injective
    have hP2_inB : ∀ z ∈ P2.support, z ∈ s.B := fun z hz ↦ by
      rw [hP2_supp, List.mem_map] at hz
      obtain ⟨t, -, rfl⟩ := hz
      exact t.property
    have hP_path : (P1.append P2).IsPath :=
      isPath_append_of_inter_eq_singleton hP1 hP2_path fun x hx1 hx2 ↦ by
        by_contra hxr
        exact hP1_out x hx1 hxr (hP2_inB x hx2)
    have hP1_nn : ¬ P1.Nil := not_nil_of_ne P1 (fun hEq ↦ s.u_notMem_B (hEq ▸ hrB))
    have hP2_nn : ¬ P2.Nil := not_nil_of_ne P2 hrv
    have hP_len : 2 ≤ (P1.append P2).length := two_le_length_append_of_not_nil hP1_nn hP2_nn
    have hbeta_B : betaWeight (w ∘ Subtype.val) (univ \ ({⟨r, hrB⟩, ⟨v, s.v_mem_B⟩} : Set s.B)) =
        ((w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v})) - (w r) ^ logb 2 3 := by
      have himg : Subtype.val '' (univ \ ({⟨r, hrB⟩, ⟨v, s.v_mem_B⟩} : Set s.B)) =
          s.B \ {r, v} := by
        ext z
        simp only [mem_image, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
        constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x.property, ?_⟩
          rintro (hEq | hEq)
          · exact hx (Or.inl (Subtype.ext hEq))
          · exact hx (Or.inr (Subtype.ext hEq))
        · rintro ⟨hzB, hzn⟩
          refine ⟨⟨z, hzB⟩, ?_, rfl⟩
          rintro (hEq | hEq)
          · exact hzn (Or.inl (congrArg Subtype.val hEq))
          · exact hzn (Or.inr (congrArg Subtype.val hEq))
      rw [← betaWeight_image w Subtype.val_injective, himg]
      have h1 : s.B \ ({r, v} : Set V) = (s.B \ {v}) \ {r} := by
        ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
      have h2 : s.B \ ({s.aT, v} : Set V) = (s.B \ {v}) \ {s.aT} := by
        ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
      rw [h1, betaWeight_diff_singleton w (show r ∈ s.B \ {v} from ⟨hrB, hrv⟩),
        h2, betaWeight_diff_singleton w (show s.aT ∈ s.B \ {v} from ⟨s.aT_mem_B, s.hav⟩)]
      ring
    have hwr_le : (w r) ^ logb 2 3 ≤ (w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v}) := by
      have h2 : s.B \ ({s.aT, v} : Set V) = (s.B \ {v}) \ {s.aT} := by
        ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
      rw [h2, betaWeight_diff_singleton w (show s.aT ∈ s.B \ {v} from ⟨s.aT_mem_B, s.hav⟩),
        add_sub_cancel]
      exact betaWeight_le_of_mem (fun y _ ↦ hw y) ⟨hrB, hrv⟩
    have hstep := add_two_rpow_neg_alpha_sub_ge (hw r) hwr_le
    refine ⟨P1.append P2, hP_path, notMem_edges_of_isPath_two_le hP_path hP_len, ?_⟩
    rw [pathWeight_append w P1 P2 hP1_nn hP2_nn, hP2_wt]
    rw [hbeta_B] at hPB_wt
    linarith
  have hat_cB : (⟨s.aT, s.aT_mem_B⟩ : s.B) ∈ s.cB := by
    have hm : s.aT ∈ s.cB.map Subtype.val :=
      (s.hCB_verts s.aT).mpr (Or.inl s.pTop.start_mem_support)
    obtain ⟨y, hy, hya⟩ := List.mem_map.mp hm
    have hy_eq : y = ⟨s.aT, s.aT_mem_B⟩ := Subtype.ext hya
    exact hy_eq ▸ hy
  by_cases hlen1 : s.cOut.length = 1
  · have hcompl_emp : s.Bᶜ \ ({u} : Set V) = ∅ := by
      ext x
      simp only [mem_sdiff, mem_compl_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
        not_and, not_not]
      exact fun hxB ↦ s.hCout_one hlen1 x hxB
    have hlast_eq : s.cOut.getLast s.hCout_ne = u := by
      have h0 : s.cOut[s.cOut.length - 1]'(by omega) = s.cOut[0]'(by omega) :=
        list_getElem_eq _ _ (by omega)
      rw [List.getLast_eq_getElem, h0, ← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head]
    have hu_at : G.Adj u s.aT :=
      Eq.mp (congrArg (fun x ↦ G.Adj x s.aT) hlast_eq) (s.adj_last_out_aT hG)
    let P_p0 : G.Walk u s.aT := Walk.cons hu_at Walk.nil
    have hPp0_path : P_p0.IsPath := by rw [Walk.isPath_def]; simp [P_p0, hu_at.ne]
    have hPp0_out : ∀ z ∈ P_p0.support, z ≠ s.aT → z ∉ s.B := fun z hz hzat ↦ by
      simp only [P_p0, Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
        or_false] at hz
      rcases hz with rfl | hEq
      · exact s.u_notMem_B
      · exact (hzat hEq).elim
    obtain ⟨P_c1, hPc1_path, hPc1_noE, hPc1_wt⟩ :=
      hglue_B s.aT s.aT_mem_B hat_cB s.hav P_p0 hPp0_path hPp0_out
    rw [pathWeight_cons_nil] at hPc1_wt
    refine ⟨0, 0, P_p0, P_c1, le_rfl, le_rfl, hPp0_path, hPp0_out, pathWeight_cons_nil w hu_at,
      ?_, hPc1_path, hPc1_noE, hPc1_wt⟩
    rw [hcompl_emp, betaWeight_empty, sub_self, max_self, sub_self]
  · -- Main Case 2 (`2 ≤ s.cOut.length`, `4 ≤ Nat.card s.B`) via `modContractGraph`
    let M : SimpleGraph (ModVertex V s.B) := modContractGraph G s.B s.aT (s.B \ {s.aT})
    let u' : {x : V // x ∉ s.B} := ⟨u, s.u_notMem_B⟩
    let ΦP : G.Walk u s.aT → Prop := fun P ↦ P.IsPath ∧ ∀ z ∈ P.support, z ≠ s.aT → z ∉ s.B
    have hΦP_ne : ∃ P : G.Walk u s.aT, ΦP P := by
      let ul := s.cOut.getLast s.hCout_ne
      have hul_B : ul ∉ s.B := s.hCout_out ul (List.getLast_mem s.hCout_ne)
      obtain ⟨q0, hq0⟩ := s.hB_out_reach ul hul_B
      let q : G.Walk u ul := q0.toPath.val
      have hq_B : ∀ z ∈ q.support, z ∉ s.B := fun z hz ↦
        hq0 z (Walk.support_toPath_subset_support q0 hz)
      have hadj : G.Adj ul s.aT := s.adj_last_out_aT hG
      refine ⟨q.concat hadj,
        isPath_concat_of_notMem q0.toPath.property hadj (fun hm ↦ hq_B s.aT hm s.aT_mem_B),
        fun z hz hzat ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hq_B z (hz.resolve_right hzat)
    obtain ⟨P_p0, ⟨hPp0_path, hPp0_out⟩, hPp0_max⟩ :=
      exists_max_pathWeight w ΦP hΦP_ne (fun _ h ↦ h.1)
    let p0 : ℝ := pathWeight w P_p0
    have hp0_0 : 0 ≤ p0 := pathWeight_nonneg hw P_p0
    let wM0 : ModVertex V s.B → ℝ
      | .out x => w x.val
      | .atPt => 0
      | .zL => 0
      | .star => 0
    have hwM0 : ∀ x, 0 ≤ wM0 x := fun x ↦ by
      cases x with
      | out y => exact hw y.val
      | _ => exact le_rfl
    have hmod_wt : ∀ {r : V} (hrB : r ∈ s.B) (P : G.Walk u r) (Q : M.Walk (.out u') .star),
        P.IsPath → Q.IsPath → (∀ z ∈ P.support, z ≠ r → z ∉ s.B) →
        (∀ x : {z : V // z ∉ s.B}, x.val ∈ P.support ↔ ModVertex.out x ∈ Q.support) →
        pathWeight w P = pathWeight wM0 Q := by
      intro r hrB P Q hPp hQp hPout hiff
      have hur : u ≠ r := fun hEq ↦ s.u_notMem_B (hEq ▸ hrB)
      refine pathWeight_eq_of_inj hPp hQp hur (by simp)
        (fun z ↦ if hz : z ∉ s.B then .out ⟨z, hz⟩ else .atPt)
        (fun x hx _ hxr y hy _ hyr hEq ↦ by
          have hxB := hPout x hx hxr
          have hyB := hPout y hy hyr
          simp only [hxB, hyB] at hEq
          exact congrArg Subtype.val (ModVertex.out.inj hEq))
        (fun x hx hxu hxr ↦ by
          have hxB := hPout x hx hxr
          simp only [hxB]
          exact ⟨(hiff ⟨x, hxB⟩).mp hx,
            fun hEq ↦ hxu (congrArg Subtype.val (ModVertex.out.inj hEq)), by simp⟩)
        (fun z hz hzu hzst hnot ↦ by
          cases z with
          | out x =>
            have hxu : x.val ≠ u := fun hEq ↦ hzu (congrArg ModVertex.out (Subtype.ext hEq))
            have hxr : x.val ≠ r := fun hEq ↦ x.property (hEq ▸ hrB)
            exact (hnot x.val ((hiff x).mpr hz) hxu hxr (by simp [x.property])).elim
          | atPt => rfl
          | zL => rfl
          | star => exact (hzst rfl).elim)
        (fun x hx _ hxr ↦ by simp [hPout x hx hxr, wM0])
    let ΦQ : M.Walk (.out u') .star → Prop := fun Q ↦
      Q.IsPath ∧ .zL ∉ Q.support ∧ s(ModVertex.out u', (ModVertex.star : ModVertex V s.B)) ∉ Q.edges
    obtain ⟨Q_emb, hQemb_p, hQemb_zL, hQemb_noE, hQemb_iff⟩ :=
      modContractGraph_embed_to_atPt s P_p0 hPp0_path hPp0_out
    obtain ⟨Q_max, ⟨hQmax_p, hQmax_zL, hQmax_noE⟩, hQmax_max⟩ :=
      exists_max_pathWeight wM0 ΦQ ⟨Q_emb, hQemb_p, hQemb_zL, hQemb_noE⟩ (fun _ h ↦ h.1)
    let q0 : ℝ := pathWeight wM0 Q_max
    have hq0_0 : 0 ≤ q0 := pathWeight_nonneg hwM0 Q_max
    have hp0_le_q0 : p0 ≤ q0 := by
      have hemb_wt : pathWeight w P_p0 = pathWeight wM0 Q_emb :=
        hmod_wt s.aT_mem_B P_p0 Q_emb hPp0_path hQemb_p hPp0_out (fun x ↦ (hQemb_iff x).symm)
      change pathWeight w P_p0 ≤ pathWeight wM0 Q_max
      rw [hemb_wt]
      exact hQmax_max Q_emb ⟨hQemb_p, hQemb_zL, hQemb_noE⟩
    -- Leg bound via `modContractGraph_circuit` + IH (A) with weight `q0 - p0` on `.zL`
    have hleg : betaWeight w (s.Bᶜ \ {u}) ≤ q0 ^ logb 2 3 - (max 0 (q0 - p0)) ^ logb 2 3 := by
      obtain ⟨ν', γ', C', hM_circ, -, hM_edge⟩ := modContractGraph_circuit hG s
      have hcard_lt : Nat.card (ModVertex V s.B) < Nat.card V := card_modVertex_lt s h4B
      have hcard_ge3 : 3 ≤ Nat.card (ModVertex V s.B) := hM_circ.three_le_natCard
      let wM : ModVertex V s.B → ℝ
        | .out x => w x.val
        | .atPt => 0
        | .zL => q0 - p0
        | .star => 0
      have hwM : ∀ x, 0 ≤ wM x := fun x ↦ by
        cases x with
        | out y => exact hw y.val
        | zL => linarith
        | _ => exact le_rfl
      obtain ⟨Q_leg, hQleg_p, hQleg_noE, hQleg_wt⟩ :=
        (ih _ hcard_lt hcard_ge3).1 rfl hM_circ hM_edge wM hwM
      have hQleg_le : pathWeight wM Q_leg ≤ q0 := by
        by_cases hzL : ModVertex.zL ∈ Q_leg.support
        · obtain ⟨-, P_z, hPz_p, hPz_out, hPz_iff⟩ :=
            modContractGraph_lift_via_zL s Q_leg hQleg_p hzL
          have hwt_add : pathWeight wM Q_leg = pathWeight w P_z + (q0 - p0) := by
            have h := pathWeight_eq_add_of_inj (wG := w) (wH := wM) hPz_p hQleg_p hu_ne_at (by simp)
              (fun z ↦ if hz : z ∉ s.B then .out ⟨z, hz⟩ else .atPt) .zL hzL (by simp) (by simp)
              (fun x hx _ hxa ↦ by simp [hPz_out x hx hxa])
              (fun x hx _ hxa y hy _ hya hEq ↦ by
                have hxB := hPz_out x hx hxa
                have hyB := hPz_out y hy hya
                simp only [hxB, hyB] at hEq
                exact congrArg Subtype.val (ModVertex.out.inj hEq))
              (fun x hx hxu hxa ↦ by
                have hxB := hPz_out x hx hxa
                simp only [hxB]
                exact ⟨(hPz_iff ⟨x, hxB⟩).mp hx,
                  fun hEq ↦ hxu (congrArg Subtype.val (ModVertex.out.inj hEq)), by simp⟩)
              (fun z hz hzu hzst hzzL hnot ↦ by
                cases z with
                | out x =>
                  have hxu : x.val ≠ u := fun hEq ↦ hzu (congrArg ModVertex.out (Subtype.ext hEq))
                  have hxa : x.val ≠ s.aT := fun hEq ↦ x.property (hEq ▸ s.aT_mem_B)
                  exact (hnot x.val ((hPz_iff x).mpr hz) hxu hxa (by simp [x.property])).elim
                | atPt => rfl
                | zL => exact (hzzL rfl).elim
                | star => exact (hzst rfl).elim)
              (fun x hx _ hxa ↦ by simp [hPz_out x hx hxa, wM])
            simpa [wM] using h
          have hle_p0 : pathWeight w P_z ≤ p0 := hPp0_max P_z ⟨hPz_p, hPz_out⟩
          linarith
        · have hcongr : pathWeight wM Q_leg = pathWeight wM0 Q_leg :=
            pathWeight_congr hQleg_p (by simp) fun x hx _ _ ↦ by
              cases x with
              | out _ => rfl
              | atPt => rfl
              | star => rfl
              | zL => exact (hzL hx).elim
          rw [hcongr]
          exact hQmax_max Q_leg ⟨hQleg_p, hzL, hQleg_noE⟩
      have hbeta_M : betaWeight wM (univ \ ({.out u', .star} : Set (ModVertex V s.B))) =
          betaWeight w (s.Bᶜ \ {u}) + (q0 - p0) ^ logb 2 3 := by
        let fM : ({z : V | z ∈ s.Bᶜ \ ({u} : Set V)} : Set V) → ModVertex V s.B :=
          fun x ↦ ModVertex.out ⟨x.val, x.property.1⟩
        let S_out : Set (ModVertex V s.B) := fM '' univ
        have hpart : univ \ ({.out u', .star} : Set (ModVertex V s.B)) =
            S_out ∪ ({.atPt, .zL} : Set (ModVertex V s.B)) := by
          ext z
          simp only [S_out, fM, mem_sdiff, mem_univ, true_and, mem_union, mem_image,
            mem_insert_iff, mem_singleton_iff, not_or]
          cases z with
          | out x =>
            constructor
            · rintro ⟨hzu, -⟩
              exact Or.inl
                ⟨⟨x.val, x.property, fun hEq ↦ hzu (congrArg ModVertex.out (Subtype.ext hEq))⟩, rfl⟩
            · rintro (⟨y, hEq⟩ | hEq | hEq)
              · have hxy : y.val = x.val := congrArg Subtype.val (ModVertex.out.inj hEq)
                exact ⟨fun h ↦ y.property.2 (hxy.trans (congrArg Subtype.val
                    (ModVertex.out.inj h))),
                  by simp⟩
              · cases hEq
              · cases hEq
          | atPt => simp
          | zL => simp
          | star => simp
        have hdisj : Disjoint S_out ({.atPt, .zL} : Set (ModVertex V s.B)) := by
          rw [Set.disjoint_left]
          rintro z ⟨x, -, rfl⟩ (h | h) <;> cases h
        rw [hpart, betaWeight_union wM hdisj]
        have hS_out : betaWeight wM S_out = betaWeight w (s.Bᶜ \ {u}) := by
          have hf_inj : Function.Injective fM := fun a b hEq ↦ by
            dsimp only [fM] at hEq
            exact Subtype.ext
              (congrArg (Subtype.val : {z : V // z ∉ s.B} → V) (ModVertex.out.inj hEq))
          have hsub_eq :
              Subtype.val '' (univ : Set ({z : V | z ∈ s.Bᶜ \ ({u} : Set V)} : Set V)) =
              s.Bᶜ \ ({u} : Set V) := by ext x; simp
          calc betaWeight wM S_out
              = betaWeight (wM ∘ fM) univ := betaWeight_image wM hf_inj univ
            _ = betaWeight (w ∘ Subtype.val) univ := betaWeight_congr fun _ _ ↦ rfl
            _ = betaWeight w (Subtype.val ''
                  (univ : Set ({z : V | z ∈ s.Bᶜ \ ({u} : Set V)} : Set V))) :=
                (betaWeight_image w Subtype.val_injective univ).symm
            _ = betaWeight w (s.Bᶜ \ {u}) := by rw [hsub_eq]
        have hpair :
            betaWeight wM ({.atPt, .zL} : Set (ModVertex V s.B)) = (q0 - p0) ^ logb 2 3 := by
          rw [betaWeight_insert wM (by simp), betaWeight_singleton]
          simp [wM, zero_rpow beta_pos.ne']
        rw [hS_out, hpair]
      rw [hbeta_M] at hQleg_wt
      have htot_le : (betaWeight w (s.Bᶜ \ {u}) + (q0 - p0) ^ logb 2 3) ^ logb 3 2 ≤ q0 :=
        hQleg_wt.trans hQleg_le
      have htot_nonneg : 0 ≤ betaWeight w (s.Bᶜ \ {u}) + (q0 - p0) ^ logb 2 3 :=
        add_nonneg (betaWeight_nonneg fun x _ ↦ hw x) (rpow_nonneg (by linarith) _)
      have hpow := rpow_le_rpow (rpow_nonneg htot_nonneg _) htot_le beta_pos.le
      rw [← rpow_mul htot_nonneg, ← inv_logb 2 3, inv_mul_cancel₀ (ne_of_gt beta_pos),
        rpow_one] at hpow
      rw [max_eq_right (by linarith : 0 ≤ q0 - p0)]
      linarith
    -- Candidate 1 path `P_c1` via `Q_max` (either hits `.atPt` or avoids both `.atPt` and `.zL`)
    have hPc1 : ∃ P_c1 : G.Walk u v, P_c1.IsPath ∧ s(u, v) ∉ P_c1.edges ∧
        q0 + (2 : ℝ) ^ (-logb 3 2) *
          ((w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤
          pathWeight w P_c1 := by
      by_cases hat : ModVertex.atPt ∈ Q_max.support
      · obtain ⟨P1, hP1_p, hP1_out, hP1_iff⟩ :=
          modContractGraph_lift_via_atPt hG s Q_max hQmax_p hQmax_zL hat
        have hP1_wt : pathWeight w P1 = q0 :=
          hmod_wt s.aT_mem_B P1 Q_max hP1_p hQmax_p hP1_out hP1_iff
        obtain ⟨P_c1, h1, h2, h3⟩ := hglue_B s.aT s.aT_mem_B hat_cB s.hav P1 hP1_p hP1_out
        exact ⟨P_c1, h1, h2, hP1_wt ▸ h3⟩
      · obtain ⟨r, P1, hr_pBot, hr_B, hr_at, hr_v, hP1_p, hP1_out, hP1_iff⟩ :=
          modContractGraph_lift_avoiding_atPt_zL hG s Q_max hQmax_p hQmax_zL hat hQmax_noE
        have hP1_wt : pathWeight w P1 = q0 :=
          hmod_wt hr_B P1 Q_max hP1_p hQmax_p hP1_out hP1_iff
        have hr_cB : (⟨r, hr_B⟩ : s.B) ∈ s.cB := by
          have hm : r ∈ s.cB.map Subtype.val := (s.hCB_verts r).mpr (Or.inr hr_pBot)
          obtain ⟨y, hy, hyr⟩ := List.mem_map.mp hm
          have hy_eq : y = ⟨r, hr_B⟩ := Subtype.ext hyr
          exact hy_eq ▸ hy
        obtain ⟨P_c1, h1, h2, h3⟩ := hglue_B r hr_B hr_cB hr_v P1 hP1_p hP1_out
        exact ⟨P_c1, h1, h2, hP1_wt ▸ h3⟩
    obtain ⟨P_c1, hPc1_p, hPc1_noE, hPc1_wt⟩ := hPc1
    exact ⟨p0, q0, P_p0, P_c1, hp0_0, hq0_0, hPp0_path, hPp0_out, rfl, hleg,
      hPc1_p, hPc1_noE, hPc1_wt⟩

end ChoppingHelpers

/-! ### 3. Statement (B) induction step -/

section StatementB

/-- Helper for Statement (B): given a circuit graph `C = u :: P` and a strict split `L` of `G - u`
at `c = P[idx]` (`0 < idx < P.length`) with `P[0..idx-1] ⊆ L`, `P[idx+1..last] ∩ L = ∅`, and every
edge from `L` outside `L` hitting `u` or `c`, produces a simple path `u → c` staying in `L ∪ {u, c}`
avoiding `s(u, c)` of weight at least `(betaWeight w L) ^ logb 3 2`. -/
private lemma side_path_of_split {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {u : V} {P : List V}
    (hG : IsCircuitGraph G ν γ (u :: P))
    {idx : ℕ} (hidx0 : 0 < idx) (hidx1 : idx + 1 < P.length)
    {L : Set V} (hL_ne : ∀ z ∈ L, z ≠ u ∧ z ≠ P[idx]'(by omega))
    (hL_P : ∀ i (hi : i < P.length), i < idx → P[i]'hi ∈ L)
    (hL_notP : ∀ i (hi : i < P.length), idx < i → P[i]'hi ∉ L)
    (hL_cut : ∀ x ∈ L, ∀ y : V, y ≠ u → y ∉ L → G.Adj x y → y = P[idx]'(by omega))
    (ih : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ p : G.Walk u (P[idx]'(by omega)),
      p.IsPath ∧ s(u, P[idx]'(by omega)) ∉ p.edges ∧
      (∀ z ∈ p.support, z ∈ L ∪ {u, P[idx]'(by omega)}) ∧
      (betaWeight w L) ^ logb 3 2 ≤ pathWeight w p := by
  let c : V := P[idx]'(by omega)
  have hnodup : (u :: P).Nodup := hG.outer.cycle.1
  rw [List.nodup_cons] at hnodup
  obtain ⟨hu_notP, hP_nodup⟩ := hnodup
  have huc : u ≠ c := fun hEq ↦ hu_notP (hEq ▸ List.getElem_mem (by omega))
  let VL : Set V := L ∪ {u, c}
  have huVL : u ∈ VL := Or.inr (Or.inl rfl)
  have hcVL : c ∈ VL := Or.inr (Or.inr rfl)
  obtain ⟨pL, pR, hpL, hpR, hpL_supp, hpR_supp, hinter, -, hC_edges, -⟩ :=
    hG.outer.cycle.split_at_zero_k (k := idx + 1) (by omega) (by simp; omega)
  have hpL_sub : ∀ x ∈ pL.support, x ∈ VL := fun x hx ↦ by
    rw [hpL_supp, List.take_succ_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact huVL
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
      rw [List.length_take] at hj
      rw [List.getElem_take]
      by_cases hji : j < idx
      · exact Or.inl (hL_P j (by omega) hji)
      · have hjeq : j = idx := by omega
        subst hjeq; exact hcVL
  have hpR_inter : ∀ x ∈ pR.support, x ∈ VL → x = u ∨ x = c := fun x hx hxVL ↦ by
    rw [hpR_supp, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact Or.inl rfl
    · rw [List.mem_reverse, List.drop_succ_cons] at hx'
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx'
      rw [List.length_drop] at hj
      rw [List.getElem_drop] at hxVL ⊢
      by_cases hj0 : j = 0
      · subst hj0; exact Or.inr (by simp [c])
      · rcases hxVL with hL | (h1 | h2)
        · exact (hL_notP (idx + j) (by omega) (by omega) hL).elim
        · exact Or.inl h1
        · exact Or.inr h2
  have hpL_len : 3 ≤ pL.support.length := by
    rw [hpL_supp, List.length_take]; simp; omega
  have hcutVL : ∀ x ∈ VL, x ≠ u → x ≠ c → ∀ y : V, G.Adj x y → y ∈ VL := fun x hx hxu hxc y hxy ↦ by
    have hxL : x ∈ L := by
      rcases hx with h | (h | h)
      · exact h
      · exact (hxu h).elim
      · exact (hxc h).elim
    by_cases hyu : y = u
    · exact hyu ▸ huVL
    · by_cases hyL : y ∈ L
      · exact Or.inl hyL
      · exact (hL_cut x hxL y hyu hyL hxy) ▸ hcVL
  obtain ⟨CL, γL, hCL_circ, -, hCL_edge⟩ := twoCutSplit_circuit hG huc huVL hcVL
    hpL hpR hinter hC_edges hpL_sub hpR_inter hpL_len hcutVL
  have hVL_lt : Nat.card VL < Nat.card V := by
    have hnot : P[idx + 1]'hidx1 ∉ VL := by
      rintro (hL | h1 | h2)
      · exact hL_notP (idx + 1) hidx1 (by omega) hL
      · exact hu_notP (h1 ▸ List.getElem_mem hidx1)
      · have h2' : P[idx + 1]'hidx1 = P[idx]'(by omega) := h2
        have hinj := List.nodup_iff_injective_getElem.mp hP_nodup
        have hfin : (⟨idx + 1, hidx1⟩ : Fin P.length) = ⟨idx, by omega⟩ := hinj h2'
        have hval : idx + 1 = idx := congrArg Fin.val hfin
        omega
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard
      (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ hnot (hEq.symm ▸ mem_univ _)⟩)
      (Set.toFinite univ)
  obtain ⟨q, hq_p, hq_noE, hq_wt⟩ := (ih _ hVL_lt hCL_circ.three_le_natCard).1
    rfl hCL_circ hCL_edge (w ∘ Subtype.val) (fun x ↦ hw x.val)
  obtain ⟨p, hp_p, -, -, hp_sub, hp_noE, hp_w⟩ := lift_addEdge_avoiding q hq_noE
  have hbeta : betaWeight (w ∘ Subtype.val) (univ \ ({⟨u, huVL⟩, ⟨c, hcVL⟩} : Set VL)) =
      betaWeight w L := by
    have himg : Subtype.val '' (univ \ ({⟨u, huVL⟩, ⟨c, hcVL⟩} : Set VL)) = L := by
      ext z
      simp only [mem_image, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases x.property with h | (h | h)
        · exact h
        · exact (hx (Or.inl (Subtype.ext h))).elim
        · exact (hx (Or.inr (Subtype.ext h))).elim
      · intro hzL
        exact ⟨⟨z, Or.inl hzL⟩, by
          rintro (h | h)
          · exact (hL_ne z hzL).1 (congrArg Subtype.val h)
          · exact (hL_ne z hzL).2 (congrArg Subtype.val h), rfl⟩
    rw [← betaWeight_image w Subtype.val_injective, himg]
  rw [hbeta, ← hp_w w] at hq_wt
  exact ⟨p, hp_p hq_p, hp_noE, hp_sub, hq_wt⟩

/-- **Statement (B) induction step**: given `StmtA n` and `StmtA m ∧ StmtB m` for all `3 ≤ m < n`,
proves `StmtB n`. -/
theorem stmtB_of_stmtA_and_ih {n : ℕ}
    (hA : StmtA n) (ih : ∀ m < n, 3 ≤ m → StmtA m ∧ StmtB m) : StmtB n := by
  intro V _ G ν γ C hcard hG u v huC hvC huv w hw
  by_cases huv_edge : s(u, v) ∈ cycleEdgeSet C
  · obtain ⟨p, hp, hnoE, hwt⟩ := hA hcard hG huv_edge w hw
    have hle1 : (2 : ℝ) ^ (-logb 3 2) ≤ 1 := by
      rw [rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) alpha_pos.le)
    have hW0 : 0 ≤ (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 :=
      rpow_nonneg (betaWeight_nonneg fun x _ ↦ hw x) _
    exact ⟨p, hp, hnoE, by nlinarith⟩
  · -- Non-adjacent outer vertices: rotate `C` so `u` is head (`C₁ = u :: P`), `v = P[iv]`
    classical
    obtain ⟨P, krot, hrot_eq, hP_len⟩ := exists_rotate_head hG.outer.cycle huC
    have hrot : IsCircuitGraph G ν γ (u :: P) := hrot_eq ▸ hG.rotate krot
    have hnodup : (u :: P).Nodup := hrot.outer.cycle.1
    rw [List.nodup_cons] at hnodup
    obtain ⟨hu_notP, hP_nodup⟩ := hnodup
    have hv_in : v ∈ P := by
      have hv1 : v ∈ u :: P := by rw [← hrot_eq, List.mem_rotate]; exact hvC
      exact (List.mem_cons.mp hv1).resolve_left huv.symm
    obtain ⟨iv, hiv, hPiv⟩ := List.getElem_of_mem hv_in
    have hC_edges_rot : cycleEdgeSet (u :: P) = cycleEdgeSet C := by
      rw [← hrot_eq, cycleEdgeSet_rotate]
    have hiv0 : 0 < iv := by
      by_contra h0
      have hieq : iv = 0 := by omega
      subst hieq
      have he : s(u, v) ∈ cycleEdgeSet (u :: P) := by
        refine ⟨0, by simp, ?_⟩
        have h1 : (u :: P)[(0 + 1) % (u :: P).length]'(Nat.mod_lt _ (by simp)) =
            (u :: P)[1]'(by simp; omega) :=
          list_getElem_eq _ _ (Nat.mod_eq_of_lt (by simp; omega))
        rw [h1]
        simp [hPiv]
      exact huv_edge (hC_edges_rot ▸ he)
    have hiv1 : iv + 1 < P.length := by
      by_contra h1
      have hieq : iv = P.length - 1 := by omega
      have he : s(u, v) ∈ cycleEdgeSet (u :: P) := by
        refine ⟨P.length, by simp, ?_⟩
        have hmod : (P.length + 1) % (u :: P).length = 0 := by simp
        simp only [hmod, List.getElem_cons_zero]
        have hlast : (u :: P)[P.length]'(by simp) = v := by
          have h1 : (u :: P)[P.length]'(by simp) =
              (u :: P)[(P.length - 1) + 1]'(by simp; omega) :=
            list_getElem_eq _ _ (by omega)
          rw [h1, List.getElem_cons_succ, ← hPiv]
          exact list_getElem_eq _ _ (by omega)
        rw [hlast, Sym2.eq_swap]
      exact huv_edge (hC_edges_rot ▸ he)
    let Vu : Set V := {x : V | x ≠ u}
    let H : SimpleGraph Vu := G.induce Vu
    let v' : Vu := ⟨v, huv.symm⟩
    have ih' : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m := hcard ▸ ih
    by_cases hcut : H.IsCutVertex v'
    · -- Subcase (B2a): `v` is a cut vertex of `G - u`
      obtain ⟨k, hk0, hk1, L, R, hPk, hdisjLR, hpartLR, hL_ne, hR_ne, hnoLR, hPL, hPR, -, -⟩ :=
        deleteOuter_cutSplit hrot rfl hcut
      have hPk_v : P[k]'(by omega) = v := hPk
      have hW_eq : betaWeight w (univ \ ({u, v} : Set V)) = betaWeight w L + betaWeight w R := by
        have hunion : univ \ ({u, v} : Set V) = L ∪ R := by
          ext z
          simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, mem_union]
          constructor
          · intro hz; push Not at hz; exact hpartLR z hz.1 hz.2
          · rintro (h | h)
            · rintro (rfl | rfl)
              · exact (hL_ne _ h).1 rfl
              · exact (hL_ne _ h).2 rfl
            · rintro (rfl | rfl)
              · exact (hR_ne _ h).1 rfl
              · exact (hR_ne _ h).2 rfl
        rw [hunion, betaWeight_union w hdisjLR]
      obtain ⟨pL, hpL, hnoEL, -, hpL_wt⟩ := side_path_of_split hrot hk0 hk1
        (fun z hz ↦ by rw [hPk]; exact hL_ne z hz) hPL
        (fun i hi hik hL ↦ Set.disjoint_left.mp hdisjLR hL (hPR i hi hik))
        (fun x hxL y hyu hyL hxy ↦ by
          by_contra hyv
          have hyv' : y ≠ v := hPk_v ▸ hyv
          exact hnoLR x hxL y ((hpartLR y hyu hyv').resolve_left hyL) hxy)
        ih' w hw
      -- For `R`, apply `side_path_of_split` to the reversed cycle `u :: P.reverse`!
      have hrot_rev : IsCircuitGraph G ν γ (u :: P.reverse) := by
        have hrev_rot : (u :: P).reverse.rotate P.length = u :: P.reverse := by
          rw [List.reverse_cons, ← List.length_reverse (as := P), List.rotate_append_length_eq]; rfl
        exact hrev_rot ▸ (hrot.reverse).rotate P.length
      let k' : ℕ := P.length - 1 - k
      have hk'0 : 0 < k' := by omega
      have hk'1 : k' + 1 < P.reverse.length := by simp [k']; omega
      have hPk' : P.reverse[k']'(by simp [k']; omega) = v := by
        rw [List.getElem_reverse]
        rw [← hPk_v]; exact list_getElem_eq _ _ (by omega)
      obtain ⟨pR, hpR, hnoER, -, hpR_wt⟩ := side_path_of_split hrot_rev hk'0 hk'1
        (fun z hz ↦ by rw [hPk']; exact hR_ne z hz)
        (fun i hi hik ↦ by
          rw [List.getElem_reverse]
          exact hPR _ (by simp at hi; omega) (by omega))
        (fun i hi hik hR ↦ by
          rw [List.getElem_reverse] at hR
          exact Set.disjoint_left.mp hdisjLR (hPL _ (by simp at hi; omega) (by omega)) hR)
        (fun x hxR y hyu hyR hxy ↦ by
          by_contra hyv
          have hyv' : y ≠ v := hPk' ▸ hyv
          exact hnoLR y ((hpartLR y hyu hyv').resolve_right hyR) x hxR hxy.symm)
        ih' w hw
      have hbound := max_rpow_alpha_ge_two_neg_alpha
        (betaWeight_nonneg fun x _ ↦ hw x : 0 ≤ betaWeight w L)
        (betaWeight_nonneg fun x _ ↦ hw x : 0 ≤ betaWeight w R)
      rw [hW_eq]
      rcases le_total ((betaWeight w L) ^ logb 3 2) ((betaWeight w R) ^ logb 3 2) with h1 | h2
      · rw [max_eq_right h1] at hbound
        exact ⟨pR.copy rfl hPk', (Walk.isPath_copy _ _ _).mpr hpR,
          by simpa [Walk.edges_copy, hPk'] using hnoER,
          hbound.trans (by rwa [pathWeight_copy])⟩
      · rw [max_eq_left h2] at hbound
        exact ⟨pL.copy rfl hPk_v, (Walk.isPath_copy _ _ _).mpr hpL,
          by simpa [Walk.edges_copy, hPk_v] using hnoEL,
          hbound.trans (by rwa [pathWeight_copy])⟩
    · -- Subcase (B2b): `v` is NOT a cut vertex of `G - u` (`deleteOuter_uniqueBlock`)
      have hncut' : ¬ H.IsCutVertex
          ⟨P[iv]'hiv, fun hEq ↦ hu_notP (hEq ▸ List.getElem_mem hiv)⟩ := by
        have hEq' : (⟨P[iv]'hiv, fun hEq ↦ hu_notP (hEq ▸ List.getElem_mem hiv)⟩ : Vu) = v' :=
          Subtype.ext hPiv
        exact hEq'.symm ▸ hcut
      obtain ⟨D, L, R, i1, i2, hi1, hi2, hi2_lt, hD_neu, hL_neu, hR_neu, hLD, hDR, hLR, hpart,
        hvD, hc1D, hc2D, hD_block, hP_L, hP_D, hP_R, hL_emp, hR_emp, hL_adj, hR_adj,
        hL_reach, hR_reach, -⟩ := deleteOuter_uniqueBlock hrot rfl hiv hncut'
      -- Neighbors `P[iv - 1]` and `P[iv + 1]` on `P` lie in `D`, forcing `i1 < iv < i2`
      have hP_adj : ∀ i (hi : i + 1 < P.length), G.Adj (P[i]'(by omega)) (P[i + 1]'hi) :=
        fun i hi ↦ by
          have h := hrot.outer.cycle.2.2 (i + 1) (by simp; omega)
          have h1 : (u :: P)[(i + 1 + 1) % (u :: P).length]'(Nat.mod_lt _ (by simp)) =
              (u :: P)[i + 2]'(by simp; omega) :=
            list_getElem_eq _ _ (Nat.mod_eq_of_lt (by simp; omega))
          rw [h1] at h
          simpa using h
      have hprev_D : P[iv - 1]'(by omega) ∈ D := by
        have hadj : H.Adj ⟨P[iv]'hiv, fun h ↦ hu_notP (h ▸ List.getElem_mem hiv)⟩
            ⟨P[iv - 1]'(by omega), fun h ↦ hu_notP (h ▸ List.getElem_mem (by omega))⟩ := by
          change G.Adj (P[iv]'hiv) (P[iv - 1]'(by omega))
          have := hP_adj (iv - 1) (by omega)
          have heq : iv - 1 + 1 = iv := by omega
          exact (list_getElem_eq (by omega) hiv heq ▸ this).symm
        exact adj_mem_block_of_not_isCutVertex hD_block hvD hncut' hadj
      have hnext_D : P[iv + 1]'hiv1 ∈ D := by
        have hadj : H.Adj ⟨P[iv]'hiv, fun h ↦ hu_notP (h ▸ List.getElem_mem hiv)⟩
            ⟨P[iv + 1]'hiv1, fun h ↦ hu_notP (h ▸ List.getElem_mem hiv1)⟩ := hP_adj iv hiv1
        exact adj_mem_block_of_not_isCutVertex hD_block hvD hncut' hadj
      have hi1_lt : i1 < iv := by
        by_contra hge
        exact Set.disjoint_left.mp hLD (hP_L (iv - 1) (by omega) (by omega)) hprev_D
      have hi2_gt : iv < i2 := by
        by_contra hle
        exact Set.disjoint_left.mp hDR hnext_D (hP_R (iv + 1) hiv1 (by omega))
      let c1 : V := P[i1]'(by omega)
      let c2 : V := P[i2]'hi2_lt
      have hinjP := List.nodup_iff_injective_getElem.mp hP_nodup
      have hc1_v : c1 ≠ v := fun hEq ↦ by
        have hfin : (⟨i1, by omega⟩ : Fin P.length) = ⟨iv, hiv⟩ := hinjP (hEq.trans hPiv.symm)
        have hval : i1 = iv := congrArg Fin.val hfin
        omega
      have hc2_v : c2 ≠ v := fun hEq ↦ by
        have hfin : (⟨i2, hi2_lt⟩ : Fin P.length) = ⟨iv, hiv⟩ := hinjP (hEq.trans hPiv.symm)
        have hval : i2 = iv := congrArg Fin.val hfin
        omega
      have hc1_c2 : c1 ≠ c2 := fun hEq ↦ by
        have hfin : (⟨i1, by omega⟩ : Fin P.length) = ⟨i2, hi2_lt⟩ := hinjP hEq
        have hval : i1 = i2 := congrArg Fin.val hfin
        omega
      have hv_inD : v ∈ D := hPiv ▸ hvD
      have hD_card3 : 3 ≤ Nat.card D := by
        have hc1' : (⟨c1, hc1D⟩ : D) ≠ ⟨v, hv_inD⟩ := fun h ↦ hc1_v (congrArg Subtype.val h)
        have hc2' : (⟨c2, hc2D⟩ : D) ≠ ⟨v, hv_inD⟩ := fun h ↦ hc2_v (congrArg Subtype.val h)
        have h12' : (⟨c1, hc1D⟩ : D) ≠ ⟨c2, hc2D⟩ := fun h ↦ hc1_c2 (congrArg Subtype.val h)
        have h3 : ({(⟨c1, hc1D⟩ : D), ⟨v, hv_inD⟩, ⟨c2, hc2D⟩} : Set D).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hc1', h12']), Set.ncard_pair hc2'.symm]
        rw [← Set.ncard_univ, ← h3]
        exact Set.ncard_le_ncard (subset_univ _) (Set.toFinite univ)
      -- Circuit graph on `D` via `of_outerDeleted_block`
      have hD_conn2 : (G.induce D).IsVertexConnected 2 := by
        let DB : Set Vu := {x : Vu | x.val ∈ D}
        have hDB_card : Nat.card DB = Nat.card D :=
          Nat.card_congr ⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, hD_neu y.val
              y.property⟩, y.property⟩,
            fun x ↦ by cases x; rfl, fun y ↦ by cases y; rfl⟩
        have hDB2 : (H.induce DB).IsVertexConnected 2 :=
          IsBlock.isVertexConnected_two_of_natCard hD_block (by omega)
        let iso : H.induce DB ≃g G.induce D := {
          toFun := fun x ↦ ⟨x.val.val, x.property⟩
          invFun := fun y ↦ ⟨⟨y.val, hD_neu y.val y.property⟩, y.property⟩
          left_inv := fun x ↦ by cases x; rfl
          right_inv := fun y ↦ by cases y; rfl
          map_rel_iff' := Iff.rfl }
        exact iso.isVertexConnected_iff.mpr hDB2
      have hu_notD : u ∉ D := fun huD ↦ hD_neu u huD rfl
      have hu_P0 : G.Adj u (P[0]'(by omega)) := by
        have h := hrot.outer.cycle.2.2 0 (by simp)
        have h1 : (u :: P)[(0 + 1) % (u :: P).length]'(Nat.mod_lt _ (by simp)) =
            (u :: P)[1]'(by simp; omega) :=
          list_getElem_eq _ _ (Nat.mod_eq_of_lt (by simp; omega))
        rw [h1] at h
        simpa using h
      have hu_Plast : G.Adj u (P[P.length - 1]'(by omega)) := by
        have h := hrot.outer.cycle.2.2 P.length (by simp)
        have hmod : (P.length + 1) % (u :: P).length = 0 := by simp
        simp only [hmod, List.getElem_cons_zero] at h
        have hlast : (u :: P)[P.length]'(by simp) = P[P.length - 1]'(by omega) := by
          have h1 : (u :: P)[P.length]'(by simp) =
              (u :: P)[(P.length - 1) + 1]'(by simp; omega) :=
            list_getElem_eq _ _ (by omega)
          rw [h1, List.getElem_cons_succ]
        exact (hlast ▸ h).symm
      have hreach_out : ∀ x : V, x ∉ D → ∃ q : G.Walk u x, ∀ z ∈ q.support, z ∉ D := by
        intro x hxD
        by_cases hxu : x = u
        · subst hxu; exact ⟨Walk.nil, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hu_notD⟩
        · rcases hpart x hxu with hxL | hxD' | hxR
          · obtain ⟨q, hqL⟩ := hL_reach x hxL
            refine ⟨Walk.cons hu_P0 q.reverse, fun z hz ↦ ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hu_notD
            · rw [Walk.support_reverse, List.mem_reverse] at hz'
              exact Set.disjoint_left.mp hLD (hqL z hz')
          · exact (hxD hxD').elim
          · obtain ⟨q, hqR⟩ := hR_reach x hxR
            refine ⟨Walk.cons hu_Plast q.reverse, fun z hz ↦ ?_⟩
            rw [Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hu_notD
            · rw [Walk.support_reverse, List.mem_reverse] at hz'
              exact Set.disjoint_right.mp hDR (hqR z hz')
      obtain ⟨C_D, hD_circ, hD_vert, -, -, -⟩ :=
        hrot.of_outerDeleted_block (a := u) (by simp) hu_notD hD_conn2 hreach_out
      have hD_lt : Nat.card D < Nat.card V := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_lt_ncard
          (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ hu_notD (hEq.symm ▸ mem_univ u)⟩)
          (Set.toFinite univ)
      -- Apply IH (B) on `D` from `c1` to `v` and from `c2` to `v`
      have hD_path : ∀ (c : V) (hcD : c ∈ D) (hcC : c ∈ u :: P) (hcv : c ≠ v),
          ∃ q : G.Walk c v, q.IsPath ∧ (∀ z ∈ q.support, z ∈ D) ∧
            (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (D \ {v}) - (w c) ^ logb 2 3) ^ logb 3 2 ≤
              pathWeight w q := by
        intro c hcD hcC hcv
        have hcCD : (⟨c, hcD⟩ : D) ∈ C_D := hD_vert ⟨c, hcD⟩ hcC
        have hvCD : (⟨v, hv_inD⟩ : D) ∈ C_D := hD_vert ⟨v, hv_inD⟩ (List.mem_cons_of_mem _ hv_in)
        have hcv' : (⟨c, hcD⟩ : D) ≠ ⟨v, hv_inD⟩ := fun h ↦ hcv (congrArg Subtype.val h)
        obtain ⟨qD, hqD_p, -, hqD_wt⟩ := (ih' _ hD_lt hD_card3).2 rfl hD_circ hcCD hvCD hcv'
          (w ∘ Subtype.val) (fun x ↦ hw x.val)
        let q : G.Walk c v := qD.map (Embedding.induce D).toHom
        have hq_supp : q.support = qD.support.map Subtype.val :=
          Walk.support_map (Embedding.induce D).toHom qD
        have hq_wt : pathWeight w q = pathWeight (w ∘ Subtype.val) qD :=
          pathWeight_map (Embedding.induce D).toHom w qD
        have hq_p : q.IsPath := by
          rw [Walk.isPath_def, hq_supp]
          exact hqD_p.support_nodup.map Subtype.val_injective
        have hq_sub : ∀ z ∈ q.support, z ∈ D := fun z hz ↦ by
          rw [hq_supp, List.mem_map] at hz
          obtain ⟨t, -, rfl⟩ := hz
          exact t.property
        have hbeta : betaWeight (w ∘ Subtype.val) (univ \ ({⟨c, hcD⟩, ⟨v, hv_inD⟩} : Set D)) =
            betaWeight w (D \ {v}) - (w c) ^ logb 2 3 := by
          have himg : Subtype.val '' (univ \ ({⟨c, hcD⟩, ⟨v, hv_inD⟩} : Set D)) =
              (D \ {v}) \ {c} := by
            ext z
            simp only [mem_image, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩
              exact ⟨⟨x.property, fun h ↦ hx (Or.inr (Subtype.ext h))⟩,
                fun h ↦ hx (Or.inl (Subtype.ext h))⟩
            · rintro ⟨⟨hzD, hzv⟩, hzc⟩
              refine ⟨⟨z, hzD⟩, ?_, rfl⟩
              rintro (h | h)
              · exact hzc (congrArg Subtype.val h)
              · exact hzv (congrArg Subtype.val h)
          rw [← betaWeight_image w Subtype.val_injective, himg,
            betaWeight_diff_singleton w (show c ∈ D \ {v} from ⟨hcD, hcv⟩)]
        rw [hbeta] at hqD_wt
        exact ⟨q, hq_p, hq_sub, by rw [hq_wt]; exact hqD_wt⟩
      obtain ⟨Q1, hQ1_p, hQ1_sub, hQ1_wt⟩ :=
        hD_path c1 hc1D (List.mem_cons_of_mem _ (List.getElem_mem (by omega))) hc1_v
      obtain ⟨Q2, hQ2_p, hQ2_sub, hQ2_wt⟩ :=
        hD_path c2 hc2D (List.mem_cons_of_mem _ (List.getElem_mem hi2_lt)) hc2_v
      -- Left path `P_L : u → c1` staying in `L ∪ {u, c1}`
      have hPL_ex : ∃ PL : G.Walk u c1, PL.IsPath ∧ (∀ z ∈ PL.support, z ∈ L ∪ {u, c1}) ∧
          (betaWeight w L) ^ logb 3 2 ≤ pathWeight w PL := by
        by_cases hi10 : i1 = 0
        · have hc1_0 : c1 = P[0]'(by omega) := list_getElem_eq (by omega) (by omega) hi10
          have hadj : G.Adj u c1 := hc1_0 ▸ hu_P0
          refine ⟨Walk.cons hadj Walk.nil,
            by rw [Walk.isPath_def]; simp [hadj.ne], fun z hz ↦ ?_, ?_⟩
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
              or_false] at hz
            rcases hz with rfl | rfl <;> simp
          · rw [hL_emp hi10, betaWeight_empty, zero_rpow alpha_pos.ne', pathWeight_cons_nil]
        · obtain ⟨PL, hPL_p, -, hPL_sub, hPL_wt⟩ := side_path_of_split hrot (by omega) (by omega)
            (fun z hz ↦ ⟨hL_neu z hz, fun hEq ↦ Set.disjoint_left.mp hLD hz (hEq ▸ hc1D)⟩)
            hP_L
            (fun j hj hji1 hL ↦ by
              by_cases hji2 : j ≤ i2
              · exact Set.disjoint_left.mp hLD hL (hP_D j hj (by omega) hji2)
              · exact Set.disjoint_left.mp hLR hL (hP_R j hj (by omega)))
            hL_adj ih' w hw
          exact ⟨PL, hPL_p, hPL_sub, hPL_wt⟩
      -- Right path `P_R : u → c2` staying in `R ∪ {u, c2}`
      have hPR_ex : ∃ PR : G.Walk u c2, PR.IsPath ∧ (∀ z ∈ PR.support, z ∈ R ∪ {u, c2}) ∧
          (betaWeight w R) ^ logb 3 2 ≤ pathWeight w PR := by
        by_cases hi2l : i2 = P.length - 1
        · have hc2_l : c2 = P[P.length - 1]'(by omega) := list_getElem_eq hi2_lt (by omega) hi2l
          have hadj : G.Adj u c2 := hc2_l ▸ hu_Plast
          refine ⟨Walk.cons hadj Walk.nil,
            by rw [Walk.isPath_def]; simp [hadj.ne], fun z hz ↦ ?_, ?_⟩
          · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
              or_false] at hz
            rcases hz with rfl | rfl <;> simp
          · rw [hR_emp hi2l, betaWeight_empty, zero_rpow alpha_pos.ne', pathWeight_cons_nil]
        · have hrot_rev : IsCircuitGraph G ν γ (u :: P.reverse) := by
            have hrev_rot : (u :: P).reverse.rotate P.length = u :: P.reverse := by
              rw [List.reverse_cons, ← List.length_reverse (as := P),
                List.rotate_append_length_eq]
              rfl
            exact hrev_rot ▸ (hrot.reverse).rotate P.length
          let idxR : ℕ := P.length - 1 - i2
          have hPk' : P.reverse[idxR]'(by simp [idxR]; omega) = c2 := by
            rw [List.getElem_reverse]; exact list_getElem_eq _ hi2_lt (by omega)
          obtain ⟨PR, hPR_p, -, hPR_sub, hPR_wt⟩ :=
            side_path_of_split hrot_rev (idx := idxR) (by omega) (by simp [idxR]; omega)
              (fun z hz ↦ ⟨hR_neu z hz, fun hEq ↦
                Set.disjoint_right.mp hDR hz (by rw [hEq, hPk']; exact hc2D)⟩)
              (fun j hj hjr ↦ by
                rw [List.getElem_reverse]; exact hP_R _ (by simp at hj; omega) (by omega))
              (fun j hj hjr hR ↦ by
                rw [List.getElem_reverse] at hR
                by_cases hji1 : i1 ≤ P.length - 1 - j
                · exact Set.disjoint_right.mp hDR hR (hP_D _ (by simp at hj; omega) hji1 (by omega))
                · exact Set.disjoint_right.mp hLR hR (hP_L _ (by simp at hj; omega) (by omega)))
              (fun x hxR y hyu hyR hxy ↦ (hR_adj x hxR y hyu hyR hxy).trans hPk'.symm)
              ih' w hw
          exact ⟨PR.copy rfl hPk', (Walk.isPath_copy _ _ _).mpr hPR_p,
            fun z hz ↦ by rw [Walk.support_copy] at hz; simpa [hPk'] using hPR_sub z hz,
            by rwa [pathWeight_copy]⟩
      obtain ⟨PL, hPL_p, hPL_sub, hPL_wt⟩ := hPL_ex
      obtain ⟨PR, hPR_p, hPR_sub, hPR_wt⟩ := hPR_ex
      -- Glue `PL ++ Q1` and `PR ++ Q2` and apply `nonAdj_bound`
      have hP1_p : (PL.append Q1).IsPath :=
        isPath_append_of_inter_eq_singleton hPL_p hQ1_p fun z hz1 hz2 ↦ by
          have hzD := hQ1_sub z hz2
          rcases hPL_sub z hz1 with hL | (rfl | rfl)
          · exact (Set.disjoint_left.mp hLD hL hzD).elim
          · exact (hu_notD hzD).elim
          · rfl
      have hP2_p : (PR.append Q2).IsPath :=
        isPath_append_of_inter_eq_singleton hPR_p hQ2_p fun z hz1 hz2 ↦ by
          have hzD := hQ2_sub z hz2
          rcases hPR_sub z hz1 with hR | (rfl | rfl)
          · exact (Set.disjoint_right.mp hDR hR hzD).elim
          · exact (hu_notD hzD).elim
          · rfl
      have hPL_nn : ¬ PL.Nil := not_nil_of_ne PL (fun hEq ↦ hu_notD (hEq ▸ hc1D))
      have hPR_nn : ¬ PR.Nil := not_nil_of_ne PR (fun hEq ↦ hu_notD (hEq ▸ hc2D))
      have hQ1_nn : ¬ Q1.Nil := not_nil_of_ne Q1 hc1_v
      have hQ2_nn : ¬ Q2.Nil := not_nil_of_ne Q2 hc2_v
      have hP1_len : 2 ≤ (PL.append Q1).length := two_le_length_append_of_not_nil hPL_nn hQ1_nn
      have hP2_len : 2 ≤ (PR.append Q2).length := two_le_length_append_of_not_nil hPR_nn hQ2_nn
      have hW_eq : betaWeight w (univ \ ({u, v} : Set V)) =
          betaWeight w L + betaWeight w (D \ {v}) + betaWeight w R := by
        have hunion : univ \ ({u, v} : Set V) = (L ∪ (D \ {v})) ∪ R := by
          ext z
          simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, mem_union]
          constructor
          · intro hz; push Not at hz
            rcases hpart z hz.1 with h1 | h2 | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr ⟨h2, hz.2⟩)
            · exact Or.inr h3
          · rintro ((hL | ⟨hD, hzv⟩) | hR)
            · rintro (rfl | rfl)
              · exact hL_neu _ hL rfl
              · exact Set.disjoint_left.mp hLD hL hv_inD
            · rintro (rfl | rfl)
              · exact hu_notD hD
              · exact hzv rfl
            · rintro (rfl | rfl)
              · exact hR_neu _ hR rfl
              · exact Set.disjoint_right.mp hDR hR hv_inD
        have hdisj1 : Disjoint L (D \ {v}) := hLD.mono_right sdiff_subset
        have hdisj2 : Disjoint (L ∪ (D \ {v})) R :=
          Set.disjoint_union_left.mpr ⟨hLR, hDR.mono_left sdiff_subset⟩
        rw [hunion, betaWeight_union w hdisj2, betaWeight_union w hdisj1]
      have hbound := nonAdj_bound
        (betaWeight_nonneg fun x _ ↦ hw x : 0 ≤ betaWeight w L)
        (betaWeight_nonneg fun x _ ↦ hw x : 0 ≤ betaWeight w (D \ {v}))
        (betaWeight_nonneg fun x _ ↦ hw x : 0 ≤ betaWeight w R)
        (hw c1) (hw c2)
        (betaWeight_le_of_mem (fun y _ ↦ hw y) ⟨hc1D, hc1_v⟩)
        (betaWeight_le_of_mem (fun y _ ↦ hw y) ⟨hc2D, hc2_v⟩)
      rw [hW_eq]
      have h1_wt : (betaWeight w L) ^ logb 3 2 + w c1 +
          (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (D \ {v}) - (w c1) ^ logb 2 3) ^ logb 3 2 ≤
          pathWeight w (PL.append Q1) := by
        rw [pathWeight_append w PL Q1 hPL_nn hQ1_nn]; linarith
      have h2_wt : (betaWeight w R) ^ logb 3 2 + w c2 +
          (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (D \ {v}) - (w c2) ^ logb 2 3) ^ logb 3 2 ≤
          pathWeight w (PR.append Q2) := by
        rw [pathWeight_append w PR Q2 hPR_nn hQ2_nn]; linarith
      rcases le_total ((betaWeight w L) ^ logb 3 2 + w c1 +
            (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (D \ {v}) - (w c1) ^ logb 2 3) ^ logb 3 2)
          ((betaWeight w R) ^ logb 3 2 + w c2 +
            (2 : ℝ) ^ (-logb 3 2) * (betaWeight w (D \ {v}) - (w c2) ^ logb 2 3) ^ logb 3 2) with
        h | h
      · rw [max_eq_right h] at hbound
        exact ⟨PR.append Q2, hP2_p, notMem_edges_of_isPath_two_le hP2_p hP2_len, hbound.trans h2_wt⟩
      · rw [max_eq_left h] at hbound
        exact ⟨PL.append Q1, hP1_p, notMem_edges_of_isPath_two_le hP1_p hP1_len, hbound.trans h1_wt⟩

end StatementB

end ChenYuPlanar
