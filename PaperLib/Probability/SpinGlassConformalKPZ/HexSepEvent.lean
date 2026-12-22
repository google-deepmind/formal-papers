module

public import PaperLib.Probability.SpinGlassConformalKPZ.HexPotential

/-!
# Dual-Cut Separation Events and Oriented Crossing Potentials

This module builds the `ZMod 2` separation theory for Smirnov's color-switching bijection on a
three-arc hexagonal Jordan domain `(D, e₀, k₁, k₂)`:
1. The dual-cut cocycle `dualCutPred`, open dual steps `DualStep`, separation predicate `DualSep`,
   and the separation event `sepEvent D e₀ k₁ k₂ z`.
2. Face-sum vanishing (`faceSum_dualCutPred_eq_zero`), potential existence
   (`exists_dualCutPotential`), boundary evaluation (`dualCutPotential_bdry`), connectedness of the
   two potential level sets (`dualStep_connected_on_level`), and the exact characterization
   `dualSep_iff_potential_eq_one`.
3. The oriented crossing lemma (`oriented_crossing_potential`), path splitting at an interior dual
   edge (`walk_splits_at_edge`), and exact boundary values on `arcA` and `arcC`.
-/

@[expose] public section

namespace ProbabilityTheory

open Set Finset

/-! ### Section 1: Dual-Cut Cocycle and Separation Event -/

section SepEventDefs

/-- `ZMod 2` dual-edge cocycle supported on the boundary cut edges `ea, eb` (and their reverses)
together with the dual edges crossing a primal walk `w`. -/
def dualCutPred {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (ea eb e : HexDirEdge) : ZMod 2 := by
  classical
  exact if e = ea ∨ hexRev e = ea ∨ e = eb ∨ hexRev e = eb ∨
    s(hexLeft e, hexRight e) ∈ w.edges then 1 else 0

theorem dualCutPred_eq_one_iff {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (ea eb e : HexDirEdge) :
    dualCutPred w ea eb e = 1 ↔
      e = ea ∨ hexRev e = ea ∨ e = eb ∨ hexRev e = eb ∨
      s(hexLeft e, hexRight e) ∈ w.edges := by
  classical
  unfold dualCutPred
  split_ifs with h
  · simp [h]
  · simp [h]

theorem dualCutPred_eq_zero_iff {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (ea eb e : HexDirEdge) :
    dualCutPred w ea eb e = 0 ↔
      ¬ (e = ea ∨ hexRev e = ea ∨ e = eb ∨ hexRev e = eb ∨
      s(hexLeft e, hexRight e) ∈ w.edges) := by
  classical
  unfold dualCutPred
  split_ifs with h
  · simp [h]
  · simp [h]

@[simp] theorem dualCutPred_hexRev {u v : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk u v)
    (ea eb e : HexDirEdge) :
    dualCutPred w ea eb (hexRev e) = dualCutPred w ea eb e := by
  classical
  unfold dualCutPred
  have hiff :
      (hexRev e = ea ∨ hexRev (hexRev e) = ea ∨ hexRev e = eb ∨ hexRev (hexRev e) = eb ∨
        s(hexLeft (hexRev e), hexRight (hexRev e)) ∈ w.edges) ↔
      (e = ea ∨ hexRev e = ea ∨ e = eb ∨ hexRev e = eb ∨
        s(hexLeft e, hexRight e) ∈ w.edges) := by
    rw [hexRev_hexRev, hexLeft_hexRev, hexRight_hexRev, Sym2.eq_swap]
    tauto
  simp only [hiff]

/-- A dual edge `e` in `inDomEdges D` is open if it is not cut by `(w, ea, eb)`. -/
def dualEdgeOpen (D : Finset (ℤ × ℤ)) {u v : ℤ × ℤ}
    (w : SimpleGraph.triangularLatticeGraph.Walk u v) (ea eb e : HexDirEdge) : Prop :=
  e ∈ inDomEdges D ∧ dualCutPred w ea eb e = 0

@[simp] theorem dualEdgeOpen_hexRev {D : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    {w : SimpleGraph.triangularLatticeGraph.Walk u v} {ea eb e : HexDirEdge} :
    dualEdgeOpen D w ea eb (hexRev e) ↔ dualEdgeOpen D w ea eb e := by
  simp only [dualEdgeOpen, hexRev_mem_inDomEdges_iff, dualCutPred_hexRev]

/-- Single step along open dual edges in `inDomEdges D` avoiding the cut `(w, ea, eb)`. -/
def DualStep (D : Finset (ℤ × ℤ)) {u v : ℤ × ℤ}
    (w : SimpleGraph.triangularLatticeGraph.Walk u v) (ea eb : HexDirEdge)
    (z₁ z₂ : HexVertex) : Prop :=
  ∃ j : Fin 3, hexNeighbor z₁ j = z₂ ∧ dualEdgeOpen D w ea eb (z₁, j)

theorem dualStep_symm {D : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    {w : SimpleGraph.triangularLatticeGraph.Walk u v} {ea eb : HexDirEdge}
    {z₁ z₂ : HexVertex} (h : DualStep D w ea eb z₁ z₂) :
    DualStep D w ea eb z₂ z₁ := by
  obtain ⟨j, rfl, hopen⟩ := h
  exact ⟨hexRevIdx z₁ j, hexNeighbor_rev z₁ j, dualEdgeOpen_hexRev.mpr hopen⟩

theorem dualStep_reflTransGen_symm {D : Finset (ℤ × ℤ)} {u v : ℤ × ℤ}
    {w : SimpleGraph.triangularLatticeGraph.Walk u v} {ea eb : HexDirEdge}
    {z₁ z₂ : HexVertex} (h : Relation.ReflTransGen (DualStep D w ea eb) z₁ z₂) :
    Relation.ReflTransGen (DualStep D w ea eb) z₂ z₁ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (dualStep_symm hstep) ih

/-- Dual separation predicate: `z` cannot reach the base vertex `e₀.1` via open dual edges. -/
def DualSep (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) {u v : ℤ × ℤ}
    (w : SimpleGraph.triangularLatticeGraph.Walk u v) (ea eb : HexDirEdge)
    (z : HexVertex) : Prop :=
  ¬ Relation.ReflTransGen (DualStep D w ea eb) z e₀.1

/-- Smirnov separation event `E_A(z)`: there exists a simple `true` primal walk `w` in `D` from
`arcB = [k₁, k₂)` to `arcC = [k₂, N)` separating dual vertex `z` from `e₀.1` (hence `arcA`). -/
def sepEvent (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ ea ∈ bdryArc D e₀ k₁ k₂, ∃ eb ∈ bdryArc D e₀ k₂ (bdryOrbitLen D e₀),
    ∃ w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb),
      w.IsPath ∧ (∀ f ∈ w.support, f ∈ D ∧ σ f = true) ∧ DualSep D e₀ w ea eb z}

theorem dependsOnlyOn_sepEvent (D : Finset (ℤ × ℤ)) (e₀ : HexDirEdge) (k₁ k₂ : ℕ) (z : HexVertex) :
    DependsOnlyOn D (sepEvent D e₀ k₁ k₂ z) := by
  suffices h : ∀ σ₁ σ₂ : ℤ × ℤ → Bool, (∀ u ∈ D, σ₁ u = σ₂ u) →
      σ₁ ∈ sepEvent D e₀ k₁ k₂ z → σ₂ ∈ sepEvent D e₀ k₁ k₂ z by
    intro σ₁ σ₂ heq
    exact ⟨h σ₁ σ₂ heq, h σ₂ σ₁ (fun u hu ↦ (heq u hu).symm)⟩
  intro σ₁ σ₂ heq h1
  obtain ⟨ea, hea, eb, heb, w, hpath, hw, hsep⟩ := h1
  refine ⟨ea, hea, eb, heb, w, hpath, fun f hf ↦ ?_, hsep⟩
  exact ⟨(hw f hf).1, (heq f (hw f hf).1).symm.trans (hw f hf).2⟩

end SepEventDefs

/-! ### Section 2: Face-Sum Vanishing, Potential Existence, and Connectedness -/

section DualCutPotential

private theorem mem_support_of_mem_edges_left {a b x y : ℤ × ℤ}
    (w : SimpleGraph.triangularLatticeGraph.Walk a b) (h : s(x, y) ∈ w.edges) :
    x ∈ w.support := by
  induction w with
  | nil => simp at h
  | @cons u v c hadj w' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SimpleGraph.Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    · exact List.mem_cons_of_mem _ (ih hmem)

/-- For any simple primal walk `w` from `a` to `b`, the `ZMod 2` number of dual edges of face `f`
crossed by `w` equals `1_{f = a} + 1_{f = b}`. -/
theorem faceSum_walkEdges {a b : ℤ × ℤ} (w : SimpleGraph.triangularLatticeGraph.Walk a b)
    (hw : w.IsPath) (f : ℤ × ℤ) :
    ∑ i : Fin 6, (if s(f, hexRight (faceEdge f i)) ∈ w.edges then (1 : ZMod 2) else 0) =
      (if f = a then (1 : ZMod 2) else 0) + (if f = b then (1 : ZMod 2) else 0) := by
  classical
  induction w with
  | @nil u =>
    simp [CharTwo.add_self_eq_zero]
  | @cons u v c hadj w' ih =>
    have hw' : w'.IsPath := hw.of_cons
    have hu_not : u ∉ w'.support := (List.nodup_cons.mp hw.support_nodup).1
    have hedge_not : s(u, v) ∉ w'.edges := fun h ↦ hu_not (mem_support_of_mem_edges_left w' h)
    have hsplit : ∀ i : Fin 6,
        (if s(f, hexRight (faceEdge f i)) ∈ (SimpleGraph.Walk.cons hadj w').edges then
          (1 : ZMod 2) else 0) =
        (if s(f, hexRight (faceEdge f i)) = s(u, v) then (1 : ZMod 2) else 0) +
        (if s(f, hexRight (faceEdge f i)) ∈ w'.edges then (1 : ZMod 2) else 0) := by
      intro i
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      by_cases h1 : s(f, hexRight (faceEdge f i)) = s(u, v)
      · simp only [h1, true_or, ↓reduceIte, hedge_not, add_zero]
      · simp [h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ih hw']
    have hsingle : ∑ i : Fin 6,
        (if s(f, hexRight (faceEdge f i)) = s(u, v) then (1 : ZMod 2) else 0) =
        (if f = u then (1 : ZMod 2) else 0) + (if f = v then (1 : ZMod 2) else 0) := by
      have huv : u ≠ v := hadj.ne
      by_cases hfu : f = u
      · subst hfu
        obtain ⟨i₀, hi₀⟩ := exists_faceEdge_of_adj hadj
        have hsum1 : ∑ i : Fin 6,
            (if s(f, hexRight (faceEdge f i)) = s(f, v) then (1 : ZMod 2) else 0) = 1 := by
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hne
            have hneR : hexRight (faceEdge f i) ≠ v := fun h ↦
              hne (hexRight_faceEdge_injective f (h.trans hi₀.symm))
            have hneS : s(f, hexRight (faceEdge f i)) ≠ s(f, v) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hneR h2
              · exact huv h1
            simp [hneS]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [hsum1]
        simp [huv]
      · by_cases hfv : f = v
        · subst hfv
          obtain ⟨i₀, hi₀⟩ := exists_faceEdge_of_adj hadj.symm
          have hsum1 : ∑ i : Fin 6,
              (if s(f, hexRight (faceEdge f i)) = s(u, f) then (1 : ZMod 2) else 0) = 1 := by
            rw [Finset.sum_eq_single i₀]
            · rw [hi₀, Sym2.eq_swap]; simp
            · intro i _ hne
              have hneR : hexRight (faceEdge f i) ≠ u := fun h ↦
                hne (hexRight_faceEdge_injective f (h.trans hi₀.symm))
              have hneS : s(f, hexRight (faceEdge f i)) ≠ s(u, f) := by
                intro h; rw [Sym2.eq_iff] at h
                rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact hfu h1
                · exact hneR h2
              simp [hneS]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [hsum1]
          simp [hfu]
        · have hsum0 : ∑ i : Fin 6,
              (if s(f, hexRight (faceEdge f i)) = s(u, v) then (1 : ZMod 2) else 0) = 0 := by
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hneS : s(f, hexRight (faceEdge f i)) ≠ s(u, v) := by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hfu h1
              · exact hfv h1
            simp [hneS]
          rw [hsum0]
          simp [hfu, hfv]
    rw [hsingle, add_assoc, ← add_assoc (if f = v then (1 : ZMod 2) else 0),
      CharTwo.add_self_eq_zero, zero_add]

/-- Every face `f ∈ D` has vanishing `ZMod 2` boundary sum under `dualCutPred w ea eb`. -/
theorem faceSum_dualCutPred_eq_zero {D : Finset (ℤ × ℤ)} {ea eb : HexDirEdge}
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ p ∈ w.support, p ∈ D) (f : ℤ × ℤ) (hf : f ∈ D) :
    ∑ i : Fin 6, dualCutPred w ea eb (faceEdge f i) = 0 := by
  classical
  have heaR : hexRight ea ∉ D := (mem_bdryEdges_iff.mp hea).2
  have hebR : hexRight eb ∉ D := (mem_bdryEdges_iff.mp heb).2
  have hrev_ne : ∀ i : Fin 6, hexRev (faceEdge f i) ≠ ea ∧ hexRev (faceEdge f i) ≠ eb := by
    intro i
    constructor <;> intro h
    · have := congrArg hexRight h
      rw [hexRight_hexRev, hexLeft_faceEdge] at this
      exact heaR (this ▸ hf)
    · have := congrArg hexRight h
      rw [hexRight_hexRev, hexLeft_faceEdge] at this
      exact hebR (this ▸ hf)
  have hdisj_w : ∀ i : Fin 6,
      (faceEdge f i = ea → s(f, hexRight (faceEdge f i)) ∉ w.edges) ∧
      (faceEdge f i = eb → s(f, hexRight (faceEdge f i)) ∉ w.edges) := by
    intro i
    constructor <;> intro heq hmem
    · rw [Sym2.eq_swap] at hmem
      have hR := hwD _ (mem_support_of_mem_edges_left w hmem)
      rw [heq] at hR; exact heaR hR
    · rw [Sym2.eq_swap] at hmem
      have hR := hwD _ (mem_support_of_mem_edges_left w hmem)
      rw [heq] at hR; exact hebR hR
  have hterm : ∀ i : Fin 6, dualCutPred w ea eb (faceEdge f i) =
      (if faceEdge f i = ea then (1 : ZMod 2) else 0) +
      (if faceEdge f i = eb then (1 : ZMod 2) else 0) +
      (if s(f, hexRight (faceEdge f i)) ∈ w.edges then (1 : ZMod 2) else 0) := by
    intro i
    unfold dualCutPred
    rw [hexLeft_faceEdge]
    have hr := hrev_ne i
    have hd := hdisj_w i
    by_cases h1 : faceEdge f i = ea
    · have h3 : s(f, hexRight ea) ∉ w.edges := h1 ▸ hd.1 h1
      simp only [h1, hne, h3, ↓reduceIte, true_or, add_zero]
    · by_cases h2 : faceEdge f i = eb
      · have h3 : s(f, hexRight eb) ∉ w.edges := h2 ▸ hd.2 h2
        simp only [h2, hne.symm, h3, ↓reduceIte, true_or, or_true, zero_add, add_zero]
      · by_cases h3 : s(f, hexRight (faceEdge f i)) ∈ w.edges <;>
          simp [h1, h2, hr.1, hr.2, h3]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, faceSum_walkEdges w hw f]
  have hsum_e : ∀ e : HexDirEdge,
      ∑ i : Fin 6, (if faceEdge f i = e then (1 : ZMod 2) else 0) =
        if f = hexLeft e then (1 : ZMod 2) else 0 := by
    intro e
    by_cases hfe : f = hexLeft e
    · subst hfe
      obtain ⟨i₀, hi₀⟩ := exists_faceEdge_of_hexLeft (e := e) rfl
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀]
      · intro i _ hni
        have : faceEdge (hexLeft e) i ≠ e := fun h ↦
          hni (faceEdge_injective _ (h.trans hi₀.symm))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · have h0 : ∑ i : Fin 6, (if faceEdge f i = e then (1 : ZMod 2) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have : faceEdge f i ≠ e := fun h ↦ hfe (by rw [← h, hexLeft_faceEdge])
        simp [this]
      simp [h0, hfe]
  rw [hsum_e ea, hsum_e eb]
  have h1 : ∀ x y : ZMod 2, x + y + (x + y) = 0 := fun x y ↦ CharTwo.add_self_eq_zero (x + y)
  exact h1 _ _

/-- Existence of a `ZMod 2` potential `ψ` for the dual cut `(w, ea, eb)` normalized by `ψ e₀.1 = 0`.
-/
theorem exists_dualCutPotential {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ ea eb : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ p ∈ w.support, p ∈ D) :
    ∃ ψ : HexVertex → ZMod 2, ψ e₀.1 = 0 ∧
      ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = dualCutPred w ea eb e :=
  exists_dualPotential_of_even_face_deg hD he₀ (dualCutPred w ea eb)
    (dualCutPred_hexRev w ea eb) (faceSum_dualCutPred_eq_zero hea heb hne hw hwD)

/-- Exact evaluation of a dual-cut potential along the CCW boundary cycle of `D`. -/
theorem dualCutPotential_bdry {D : Finset (ℤ × ℤ)} {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {p q : ℕ} (hpq : p < q) (hqN : q < bdryOrbitLen D e₀)
    {w : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))}
    (hwD : ∀ f ∈ w.support, f ∈ D)
    {ψ : HexVertex → ZMod 2} (hψ0 : ψ e₀.1 = 0)
    (hψ : ∀ e ∈ inDomEdges D,
      ψ (hexTarget e) + ψ e.1 = dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e) :
    ∀ k ≤ bdryOrbitLen D e₀,
      ψ ((bdryNext D)^[k] e₀).1 = if p < k ∧ k ≤ q then 1 else 0 := by
  let ea := (bdryNext D)^[p] e₀
  let eb := (bdryNext D)^[q] e₀
  intro k hk
  induction k with
  | zero =>
    simp [hψ0]
  | succ k ih =>
    have hkN : k < bdryOrbitLen D e₀ := by omega
    let ek := (bdryNext D)^[k] e₀
    have hek_bdry : ek ∈ bdryEdges D := bdryNext_iterate_mem he₀ k
    have hek_in : ek ∈ inDomEdges D :=
      mem_inDomEdges_iff.mpr (Or.inl (mem_bdryEdges_iff.mp hek_bdry).1)
    have hstep := hψ ek hek_in
    rw [show hexTarget ek = ((bdryNext D)^[k + 1] e₀).1 from bdryNext_target_eq_source_succ e₀ k]
      at hstep
    have hcut : dualCutPred w ea eb ek = if k = p ∨ k = q then 1 else 0 := by
      have hrev_a : hexRev ek ≠ ea := fun h ↦ by
        have := congrArg hexLeft h; rw [hexLeft_hexRev] at this
        exact (mem_bdryEdges_iff.mp hek_bdry).2
          (this.symm ▸ (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ p)).1)
      have hrev_b : hexRev ek ≠ eb := fun h ↦ by
        have := congrArg hexLeft h; rw [hexLeft_hexRev] at this
        exact (mem_bdryEdges_iff.mp hek_bdry).2
          (this.symm ▸ (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ q)).1)
      have hnot_w : s(hexLeft ek, hexRight ek) ∉ w.edges := fun h ↦ by
        rw [Sym2.eq_swap] at h
        exact (mem_bdryEdges_iff.mp hek_bdry).2 (hwD _ (mem_support_of_mem_edges_left w h))
      have heq_a : ek = ea ↔ k = p :=
        ⟨fun h ↦ bdryOrbit_injOn he₀ hkN (lt_trans hpq hqN) h,
         fun h ↦ by dsimp only [ek, ea]; rw [h]⟩
      have heq_b : ek = eb ↔ k = q :=
        ⟨fun h ↦ bdryOrbit_injOn he₀ hkN hqN h, fun h ↦ by dsimp only [ek, eb]; rw [h]⟩
      by_cases hk_pq : k = p ∨ k = q
      · simp only [hk_pq, ↓reduceIte]
        rw [dualCutPred_eq_one_iff]
        rcases hk_pq with h | h
        · exact Or.inl (heq_a.mpr h)
        · exact Or.inr (Or.inr (Or.inl (heq_b.mpr h)))
      · simp only [hk_pq, ↓reduceIte]
        rw [dualCutPred_eq_zero_iff]
        push Not at hk_pq
        rintro (h | h | h | h | h)
        · exact hk_pq.1 (heq_a.mp h)
        · exact hrev_a h
        · exact hk_pq.2 (heq_b.mp h)
        · exact hrev_b h
        · exact hnot_w h
    have hprev := ih (by omega)
    have hsolve : ψ ((bdryNext D)^[k + 1] e₀).1 =
        ψ ((bdryNext D)^[k] e₀).1 + dualCutPred w ea eb ek := by
      have h1 := congrArg (· + ψ ek.1) hstep
      have h2 : ψ ((bdryNext D)^[k + 1] e₀).1 = dualCutPred w ea eb ek + ψ ek.1 := by
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using h1
      rw [h2, add_comm]
    rw [hsolve, hprev, hcut]
    by_cases h1 : k = p
    · subst h1
      have h2 : ¬ (k = q) := by omega
      have h4 : k < k + 1 ∧ k + 1 ≤ q := by omega
      simp [h2, h4]
    · by_cases h2 : k = q
      · subst h2
        have h3 : p < k ∧ k ≤ k := by omega
        simp [h1, h3, CharTwo.add_self_eq_zero]
      · have hiff : (p < k ∧ k ≤ q) ↔ (p < k + 1 ∧ k + 1 ≤ q) := by omega
        simp [h1, h2, hiff]

private theorem fin6_eq_of_sum_zero_two {g : Fin 6 → ZMod 2} (hsum : ∑ i : Fin 6, g i = 0)
    {i₁ i₂ : Fin 6} (hne : i₁ ≠ i₂) (hzero : ∀ i : Fin 6, i ≠ i₁ → i ≠ i₂ → g i = 0) :
    g i₁ = g i₂ := by
  have hpair : ∑ i : Fin 6, g i = g i₁ + g i₂ := by
    rw [← Finset.sum_subset (Finset.subset_univ {i₁, i₂})]
    · rw [Finset.sum_pair hne]
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      exact hzero i hi.1 hi.2
  rw [hpair] at hsum
  have := congrArg (· + g i₂) hsum
  simpa [add_assoc, CharTwo.add_self_eq_zero] using this

private theorem hexDirEdge_eq_of_left_right {e₁ e₂ : HexDirEdge}
    (hL : hexLeft e₁ = hexLeft e₂) (hR : hexRight e₁ = hexRight e₂) : e₁ = e₂ := by
  have hset : ({hexLeft e₁, hexRight e₁} : Set (ℤ × ℤ)) = {hexLeft e₂, hexRight e₂} := by
    rw [hL, hR]
  rcases hexDirEdge_eq_or_rev_of_faces_eq hset with h | h
  · exact h
  · exfalso
    have h1 := congrArg hexLeft h
    rw [hexLeft_hexRev] at h1
    exact hexLeft_ne_hexRight e₂ (hL.symm.trans h1)

/-- Any symmetric face-balanced cocycle `C'` supported inside the support of `dualCutPred w ea eb`
must be either identically `0` or identically equal to `dualCutPred w ea eb` on `inDomEdges D`. -/
theorem cocycle_le_dualCutPred_eq_zero_or_eq {D : Finset (ℤ × ℤ)} {ea eb : HexDirEdge}
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ p ∈ w.support, p ∈ D)
    {C' : HexDirEdge → ZMod 2} (hrev : ∀ e, C' (hexRev e) = C' e)
    (hface : ∀ f ∈ D, ∑ i : Fin 6, C' (faceEdge f i) = 0)
    (hle : ∀ e ∈ inDomEdges D, dualCutPred w ea eb e = 0 → C' e = 0) :
    (∀ e ∈ inDomEdges D, C' e = 0) ∨
    (∀ e ∈ inDomEdges D, C' e = dualCutPred w ea eb e) := by
  have hwalk_const : ∀ {a b : ℤ × ℤ} (w' : SimpleGraph.triangularLatticeGraph.Walk a b)
      (e_in e_out : HexDirEdge),
      w'.IsPath → (∀ p ∈ w'.support, p ∈ D) →
      hexLeft e_in = a → hexLeft e_out = b → e_in ≠ e_out →
      hexRight e_in ∉ w'.support → hexRight e_out ∉ w'.support →
      (∀ f ∈ w'.support, ∀ i : Fin 6,
        faceEdge f i ≠ e_in → faceEdge f i ≠ e_out →
        s(f, hexRight (faceEdge f i)) ∉ w'.edges → C' (faceEdge f i) = 0) →
      C' e_out = C' e_in ∧
        ∀ e : HexDirEdge, s(hexLeft e, hexRight e) ∈ w'.edges → C' e = C' e_in := by
    intro a b w'
    induction w' with
    | @nil u =>
      intro e_in e_out _ hw'D hLin hLout hneio _ _ hsupp
      obtain ⟨i₁, hi₁⟩ := exists_faceEdge_of_hexLeft hLin
      obtain ⟨i₂, hi₂⟩ := exists_faceEdge_of_hexLeft hLout
      have hi12 : i₁ ≠ i₂ := fun h ↦ hneio (by rw [← hi₁, ← hi₂, h])
      have heq := fin6_eq_of_sum_zero_two (hface u (hw'D u (by simp))) hi12 fun i h1 h2 ↦
        hsupp u (by simp) i (fun h ↦ h1 (faceEdge_injective u (h.trans hi₁.symm)))
          (fun h ↦ h2 (faceEdge_injective u (h.trans hi₂.symm))) (by simp)
      rw [hi₁, hi₂] at heq
      exact ⟨heq.symm, fun _ h ↦ by simp at h⟩
    | @cons u v c hadj w'' ih =>
      intro e_in e_out hw' hw'D hLin hLout hneio hRin hRout hsupp
      have huD : u ∈ D := hw'D u (by simp)
      have hu_not : u ∉ w''.support := (List.nodup_cons.mp hw'.support_nodup).1
      have huc : u ≠ c := fun h ↦ hu_not (h ▸ SimpleGraph.Walk.end_mem_support w'')
      obtain ⟨i₁, hi₁⟩ := exists_faceEdge_of_hexLeft hLin
      obtain ⟨i₂, hi₂⟩ := exists_faceEdge_of_adj hadj
      set e₁ := faceEdge u i₂
      have he₁_L : hexLeft e₁ = u := hexLeft_faceEdge u i₂
      have he₁_R : hexRight e₁ = v := hi₂
      have hi12 : i₁ ≠ i₂ := by
        intro h
        have hRv : hexRight e_in = v := by rw [← hi₁, h, hi₂]
        exact hRin (by
          rw [hRv]
          exact List.mem_cons_of_mem u (SimpleGraph.Walk.start_mem_support _))
      have hCe₁ : C' e₁ = C' e_in := by
        have hzero : ∀ i : Fin 6, i ≠ i₁ → i ≠ i₂ → C' (faceEdge u i) = 0 := by
          intro i h1 h2
          apply hsupp u (by simp) i
          · exact fun h ↦ h1 (faceEdge_injective u (h.trans hi₁.symm))
          · exact fun h ↦ huc (by rw [← hLout, ← h, hexLeft_faceEdge])
          · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨?_, fun hm ↦ hu_not (mem_support_of_mem_edges_left w'' hm)⟩
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨_, hR⟩ | ⟨hL, _⟩
            · exact h2 (hexRight_faceEdge_injective u (hR.trans hi₂.symm))
            · exact hadj.ne hL
        have heq := fin6_eq_of_sum_zero_two (hface u huD) hi12 hzero
        rw [hi₁] at heq
        exact heq.symm
      set e_next := hexRev e₁
      have henext_L : hexLeft e_next = v := by rw [hexLeft_hexRev, he₁_R]
      have henext_R : hexRight e_next = u := by rw [hexRight_hexRev, he₁_L]
      have hne_next : e_next ≠ e_out := fun h ↦ by
        have := congrArg hexRight h
        rw [henext_R] at this
        exact hRout (by rw [← this]; exact SimpleGraph.Walk.start_mem_support _)
      have hih := ih e_next e_out hw'.of_cons
        (fun p hp ↦ hw'D p (List.mem_cons_of_mem u hp))
        henext_L hLout hne_next
        (by rw [henext_R]; exact hu_not)
        (fun hm ↦ hRout (List.mem_cons_of_mem u hm))
        (fun f hf i hne1 hne2 hnotE ↦ by
          apply hsupp f (List.mem_cons_of_mem u hf) i
          · exact fun h ↦ hu_not (by rw [← hLin, ← h, hexLeft_faceEdge]; exact hf)
          · exact hne2
          · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
            refine ⟨?_, hnotE⟩
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hfu, _⟩ | ⟨hfv, hRu⟩
            · exact hu_not (hfu ▸ hf)
            · exact hne1 (hexDirEdge_eq_of_left_right
                (by rw [hexLeft_faceEdge, hfv, henext_L]) (by rw [hRu, henext_R])))
      have hCnext : C' e_next = C' e_in := by rw [hrev, hCe₁]
      refine ⟨hih.1.trans hCnext, fun e he ↦ ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | hmem
      · have hset : ({hexLeft e, hexRight e} : Set (ℤ × ℤ)) = {hexLeft e₁, hexRight e₁} := by
          rw [he₁_L, he₁_R]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, Set.pair_comm]
        rcases hexDirEdge_eq_or_rev_of_faces_eq hset with rfl | rfl
        · exact hCe₁
        · rw [hrev, hCe₁]
      · exact (hih.2 e hmem).trans hCnext
  have heaR : hexRight ea ∉ D := (mem_bdryEdges_iff.mp hea).2
  have hebR : hexRight eb ∉ D := (mem_bdryEdges_iff.mp heb).2
  have hres := hwalk_const w ea eb hw hwD rfl rfl hne
    (fun h ↦ heaR (hwD _ h)) (fun h ↦ hebR (hwD _ h))
    (fun f hf i h1 h2 h3 ↦ by
      apply hle (faceEdge f i)
        (mem_inDomEdges_iff.mpr (Or.inl (by rw [hexLeft_faceEdge]; exact hwD f hf)))
      rw [dualCutPred_eq_zero_iff]
      rintro (h | h | h | h | h)
      · exact h1 h
      · have := congrArg hexRight h
        rw [hexRight_hexRev, hexLeft_faceEdge] at this
        exact heaR (this ▸ hwD f hf)
      · exact h2 h
      · have := congrArg hexRight h
        rw [hexRight_hexRev, hexLeft_faceEdge] at this
        exact hebR (this ▸ hwD f hf)
      · rw [hexLeft_faceEdge] at h; exact h3 h)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (C' ea) with h0 | h1
  · left
    intro e he
    by_cases hcut : dualCutPred w ea eb e = 0
    · exact hle e he hcut
    · have hcut1 : dualCutPred w ea eb e = 1 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (dualCutPred w ea eb e) with h | h
        · exact absurd h hcut
        · exact h
      rw [dualCutPred_eq_one_iff] at hcut1
      rcases hcut1 with rfl | hrev_a | rfl | hrev_b | hw_e
      · exact h0
      · rw [← hrev, hrev_a, h0]
      · rw [hres.1, h0]
      · rw [← hrev, hrev_b, hres.1, h0]
      · rw [hres.2 e hw_e, h0]
  · right
    intro e he
    by_cases hcut : dualCutPred w ea eb e = 0
    · rw [hle e he hcut, hcut]
    · have hcut1 : dualCutPred w ea eb e = 1 := by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (dualCutPred w ea eb e) with h | h
        · exact absurd h hcut
        · exact h
      rw [hcut1]
      rw [dualCutPred_eq_one_iff] at hcut1
      rcases hcut1 with rfl | hrev_a | rfl | hrev_b | hw_e
      · exact h1
      · rw [← hrev, hrev_a, h1]
      · rw [hres.1, h1]
      · rw [← hrev, hrev_b, hres.1, h1]
      · rw [hres.2 e hw_e, h1]

/-- Two dual vertices in `domVerts D` lie in the same `DualStep`-connected component if and only if
they have the same value under the dual-cut potential `ψ`. -/
theorem dualStep_connected_on_level {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {ea eb : HexDirEdge}
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ p ∈ w.support, p ∈ D)
    {ψ : HexVertex → ZMod 2}
    (hψ : ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = dualCutPred w ea eb e)
    {z₁ z₂ : HexVertex} (hz₁ : z₁ ∈ domVerts D) (hz₂ : z₂ ∈ domVerts D) :
    ψ z₁ = ψ z₂ ↔ Relation.ReflTransGen (DualStep D w ea eb) z₁ z₂ := by
  classical
  constructor
  · intro heq
    let χ : HexVertex → ZMod 2 := fun v ↦
      if Relation.ReflTransGen (DualStep D w ea eb) z₁ v then 1 else 0
    let C' : HexDirEdge → ZMod 2 := fun e ↦ χ (hexTarget e) + χ e.1
    have hrev : ∀ e, C' (hexRev e) = C' e := fun e ↦ by
      dsimp only [C']
      rw [hexTarget_hexRev, show (hexRev e).1 = hexTarget e from rfl, add_comm]
    have hface : ∀ f ∈ D, ∑ i : Fin 6, C' (faceEdge f i) = 0 := by
      intro f _
      dsimp only [C']
      simp_rw [hexTarget_faceEdge]
      rw [Finset.sum_add_distrib]
      have hshift : ∑ i : Fin 6, χ (faceEdge f (i + 1)).1 = ∑ i : Fin 6, χ (faceEdge f i).1 :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin 6)) (fun i : Fin 6 ↦ χ (faceEdge f i).1)
      rw [hshift]
      exact CharTwo.add_self_eq_zero _
    have hle : ∀ e ∈ inDomEdges D, dualCutPred w ea eb e = 0 → C' e = 0 := by
      intro e he hcut
      have hstep : DualStep D w ea eb e.1 (hexTarget e) := ⟨e.2, rfl, he, hcut⟩
      have hiff : Relation.ReflTransGen (DualStep D w ea eb) z₁ (hexTarget e) ↔
          Relation.ReflTransGen (DualStep D w ea eb) z₁ e.1 :=
        ⟨fun h ↦ Relation.ReflTransGen.tail h (dualStep_symm hstep),
         fun h ↦ Relation.ReflTransGen.tail h hstep⟩
      dsimp only [C', χ]
      simp only [hiff]
      exact CharTwo.add_self_eq_zero _
    have hχ1 : χ z₁ = 1 := by simp [χ, Relation.ReflTransGen.refl]
    have hχ2 : χ z₂ = 1 := by
      have hreach : Relation.ReflTransGen (InDomStep D) z₁ z₂ :=
        inDomStep_connected hD hz₁ hz₂
      rcases cocycle_le_dualCutPred_eq_zero_or_eq hea heb hne hw hwD hrev hface hle with h0 | heqC
      · have hconst : ∀ v, Relation.ReflTransGen (InDomStep D) z₁ v → χ v = χ z₁ := by
          intro v hv
          induction hv with
          | refl => rfl
          | @tail y _ _ hstep ih =>
            obtain ⟨j, rfl, hin⟩ := hstep
            have hce := h0 (y, j) hin
            dsimp only [C'] at hce
            have h1 := congrArg (· + χ y) hce
            have h2 : χ (hexNeighbor y j) = χ y := by
              simpa [add_assoc, CharTwo.add_self_eq_zero, hexTarget_def] using h1
            exact h2.trans ih
        rw [hconst z₂ hreach, hχ1]
      · have hconst : ∀ v, Relation.ReflTransGen (InDomStep D) z₁ v →
            χ v + ψ v = χ z₁ + ψ z₁ := by
          intro v hv
          induction hv with
          | refl => rfl
          | @tail y _ _ hstep ih =>
            obtain ⟨j, rfl, hin⟩ := hstep
            have hce := heqC (y, j) hin
            have hψe := hψ (y, j) hin
            dsimp only [C'] at hce
            rw [← hψe] at hce
            have h1 : (χ (hexTarget (y, j)) + ψ (hexTarget (y, j))) +
                (χ y + ψ y) = 0 := by
              have hadd := congrArg (· + (ψ (hexTarget (y, j)) + ψ y)) hce
              have h0' : (χ (hexTarget (y, j)) + χ y) +
                  (ψ (hexTarget (y, j)) + ψ y) = 0 := by
                simpa [CharTwo.add_self_eq_zero] using hadd
              have hrearr : (χ (hexTarget (y, j)) + ψ (hexTarget (y, j))) + (χ y + ψ y) =
                  (χ (hexTarget (y, j)) + χ y) + (ψ (hexTarget (y, j)) + ψ y) := by ring
              rw [hrearr, h0']
            have h2 := congrArg (· + (χ y + ψ y)) h1
            have h3 : χ (hexNeighbor y j) + ψ (hexNeighbor y j) = χ y + ψ y := by
              simpa [add_assoc, CharTwo.add_self_eq_zero, hexTarget_def] using h2
            exact h3.trans ih
        have hz := hconst z₂ hreach
        rw [heq] at hz
        have := congrArg (· + ψ z₂) hz
        simpa [add_assoc, CharTwo.add_self_eq_zero, hχ1] using this
    dsimp only [χ] at hχ2
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hχ2
    exact zero_ne_one hχ2
  · intro hreach
    clear hz₁ hz₂
    induction hreach with
    | refl => rfl
    | @tail y _ _ hstep ih =>
      obtain ⟨j, rfl, hin, hcut⟩ := hstep
      have hψe := hψ (y, j) hin
      rw [hcut] at hψe
      have h1 := congrArg (· + ψ y) hψe
      have h2 : ψ (hexNeighbor y j) = ψ y := by
        simpa [add_assoc, CharTwo.add_self_eq_zero, hexTarget_def] using h1
      exact ih.trans h2.symm

/-- Exact potential characterization of `DualSep`: `z ∈ domVerts D` is separated from `e₀.1` by
`(w, ea, eb)` if and only if the normalized dual-cut potential satisfies `ψ z = 1`. -/
theorem dualSep_iff_potential_eq_one {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ ea eb : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    (hea : ea ∈ bdryEdges D) (heb : eb ∈ bdryEdges D) (hne : ea ≠ eb)
    {w : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ea) (hexLeft eb)}
    (hw : w.IsPath) (hwD : ∀ p ∈ w.support, p ∈ D)
    {ψ : HexVertex → ZMod 2} (hψ0 : ψ e₀.1 = 0)
    (hψ : ∀ e ∈ inDomEdges D, ψ (hexTarget e) + ψ e.1 = dualCutPred w ea eb e)
    {z : HexVertex} (hz : z ∈ domVerts D) :
    DualSep D e₀ w ea eb z ↔ ψ z = 1 := by
  have he₀_v : e₀.1 ∈ domVerts D :=
    mem_domVerts_iff.mpr ⟨e₀.2, (mem_bdryEdges_iff.mp he₀).1⟩
  rw [DualSep, ← dualStep_connected_on_level hD hea heb hne hw hwD hψ hz he₀_v, hψ0]
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (ψ z) with h | h <;> simp [h]

end DualCutPotential

/-! ### Section 3: Oriented Crossing Potential, Path Splitting, and Boundary Evaluations -/

section OrientedCrossingAndBoundary

private theorem fin6_const_between {g : Fin 6 → ZMod 2} {i₁ i₂ : Fin 6}
    (hstep : ∀ i : Fin 6, i ≠ i₁ → i ≠ i₂ → g (i + 1) = g i) :
    g i₂ = g (i₁ + 1) ∧ g i₁ = g (i₂ + 1) := by
  have hwalk : ∀ a b : Fin 6,
      (∀ i : Fin 6, i ≠ a - 1 → i ≠ b → g (i + 1) = g i) → g b = g a := by
    intro a b h
    have hiter : ∀ k : ℕ, (hk : k ≤ (b - a).val) →
        g (a + ⟨k, lt_of_le_of_lt hk (b - a).isLt⟩) = g a := by
      intro k hk
      induction k with
      | zero =>
        change g (a + 0) = g a
        simp
      | succ k ih =>
        have hlt : k < (b - a).val := by omega
        have hk6 : k < 6 := lt_trans hlt (b - a).isLt
        have hstep_fin : a + (⟨k + 1, lt_of_le_of_lt hk (b - a).isLt⟩ : Fin 6) =
            (a + ⟨k, hk6⟩) + 1 := by
          rw [add_assoc]
          congr 1
          apply Fin.ext
          simp only [Fin.val_add, Fin.val_one]
          exact (Nat.mod_eq_of_lt (lt_of_le_of_lt hk (b - a).isLt)).symm
        have hne1 : a + (⟨k, hk6⟩ : Fin 6) ≠ a - 1 := by
          intro heq
          have h1 : (⟨k, hk6⟩ : Fin 6) = -1 := by
            have := congrArg (· - a) heq
            simpa [sub_eq_add_neg, add_assoc] using this
          have h2 : k = ((-1 : Fin 6) : ℕ) := congrArg Fin.val h1
          have h4 : ((-1 : Fin 6) : ℕ) = 5 := by decide
          omega
        have hne2 : a + (⟨k, hk6⟩ : Fin 6) ≠ b := by
          intro heq
          have h1 : (⟨k, hk6⟩ : Fin 6) = b - a := by
            have := congrArg (· - a) heq
            simpa [sub_eq_add_neg, add_assoc] using this
          have h2 : k = (b - a).val := congrArg Fin.val h1
          omega
        rw [hstep_fin, h _ hne1 hne2, ih (by omega)]
    have hfin := hiter (b - a).val le_rfl
    have hba : (⟨(b - a).val, (b - a).isLt⟩ : Fin 6) = b - a := rfl
    rw [hba, add_sub_cancel] at hfin
    exact hfin
  refine ⟨hwalk (i₁ + 1) i₂ (fun i h1 h2 ↦ hstep i (by simpa using h1) h2),
    hwalk (i₂ + 1) i₁ (fun i h1 h2 ↦ hstep i h2 (by simpa using h1))⟩

private theorem walk_oriented_potential_aux {D : Finset (ℤ × ℤ)} {ψ : HexVertex → ZMod 2}
    {a b : ℤ × ℤ} (w' : SimpleGraph.triangularLatticeGraph.Walk a b)
    (e_in e_out : HexDirEdge)
    (hw' : w'.IsPath) (hw'D : ∀ p ∈ w'.support, p ∈ D)
    (hLin : hexLeft e_in = a) (hLout : hexLeft e_out = b) (hneio : e_in ≠ e_out)
    (hRin : hexRight e_in ∉ w'.support) (hRout : hexRight e_out ∉ w'.support)
    (hψ_in : ψ e_in.1 = 0 ∧ ψ (hexTarget e_in) = 1)
    (hψ_face : ∀ f ∈ w'.support, ∀ i : Fin 6,
      faceEdge f i ≠ e_in → faceEdge f i ≠ e_out →
      s(f, hexRight (faceEdge f i)) ∉ w'.edges →
      ψ (hexTarget (faceEdge f i)) = ψ (faceEdge f i).1) :
    (∀ {u v : ℤ × ℤ} (w₁ : SimpleGraph.triangularLatticeGraph.Walk a u)
        (hadj : SimpleGraph.triangularLatticeGraph.Adj u v)
        (w₂ : SimpleGraph.triangularLatticeGraph.Walk v b),
      w' = w₁.append (SimpleGraph.Walk.cons hadj w₂) →
      ∀ e : HexDirEdge, hexRight e = u → hexLeft e = v →
        ψ e.1 = 0 ∧ ψ (hexTarget e) = 1) ∧
    (∀ e : HexDirEdge, s(hexLeft e, hexRight e) ∈ w'.edges →
      ψ e.1 = 0 → ψ (hexTarget e) = 1 →
      ∃ (w₁ : SimpleGraph.triangularLatticeGraph.Walk a (hexRight e))
        (hadj : SimpleGraph.triangularLatticeGraph.Adj (hexRight e) (hexLeft e))
        (w₂ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft e) b),
        w' = w₁.append (SimpleGraph.Walk.cons hadj w₂)) := by
  induction w' generalizing e_in e_out with
  | @nil u =>
    refine ⟨?_, ?_⟩
    · intro x y w₁ hadj w₂ heq
      have hlen := congrArg SimpleGraph.Walk.length heq
      simp only [SimpleGraph.Walk.length_nil, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_cons] at hlen
      omega
    · intro e he; simp at he
  | @cons u₀ v₀ c hadj₀ w'' ih =>
    have hu_not : u₀ ∉ w''.support := (List.nodup_cons.mp hw'.support_nodup).1
    have huc : u₀ ≠ c := fun h ↦ hu_not (h ▸ SimpleGraph.Walk.end_mem_support w'')
    obtain ⟨i₁, hi₁⟩ := exists_faceEdge_of_hexLeft hLin
    obtain ⟨i₂, hi₂⟩ := exists_faceEdge_of_adj hadj₀
    set e₁ := faceEdge u₀ i₂
    have he₁_L : hexLeft e₁ = u₀ := hexLeft_faceEdge u₀ i₂
    have he₁_R : hexRight e₁ = v₀ := hi₂
    have hstep_u : ∀ i : Fin 6, i ≠ i₁ → i ≠ i₂ →
        ψ (faceEdge u₀ (i + 1)).1 = ψ (faceEdge u₀ i).1 := by
      intro i h1 h2
      rw [← hexTarget_faceEdge u₀ i]
      apply hψ_face u₀ (by simp) i
      · exact fun h ↦ h1 (faceEdge_injective u₀ (h.trans hi₁.symm))
      · exact fun h ↦ huc (by rw [← hLout, ← h, hexLeft_faceEdge])
      · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨?_, fun hm ↦ hu_not (mem_support_of_mem_edges_left w'' hm)⟩
        intro heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, hR⟩ | ⟨hL, _⟩
        · exact h2 (hexRight_faceEdge_injective u₀ (hR.trans hi₂.symm))
        · exact hadj₀.ne hL
    have hbet := fin6_const_between (g := fun i : Fin 6 ↦ ψ (faceEdge u₀ i).1) hstep_u
    have hψ_e₁_src : ψ e₁.1 = 1 := by
      calc ψ e₁.1 = ψ (faceEdge u₀ (i₁ + 1)).1 := hbet.1
        _ = ψ (hexTarget (faceEdge u₀ i₁)) := by rw [hexTarget_faceEdge]
        _ = ψ (hexTarget e_in) := by rw [hi₁]
        _ = 1 := hψ_in.2
    have hψ_e₁_tgt : ψ (hexTarget e₁) = 0 := by
      calc ψ (hexTarget e₁) = ψ (faceEdge u₀ (i₂ + 1)).1 := by rw [hexTarget_faceEdge]
        _ = ψ (faceEdge u₀ i₁).1 := hbet.2.symm
        _ = ψ e_in.1 := by rw [hi₁]
        _ = 0 := hψ_in.1
    set e_next := hexRev e₁
    have henext_L : hexLeft e_next = v₀ := by rw [hexLeft_hexRev, he₁_R]
    have henext_R : hexRight e_next = u₀ := by rw [hexRight_hexRev, he₁_L]
    have hψ_next : ψ e_next.1 = 0 ∧ ψ (hexTarget e_next) = 1 := by
      refine ⟨hψ_e₁_tgt, ?_⟩
      rw [hexTarget_hexRev]; exact hψ_e₁_src
    have hne_next : e_next ≠ e_out := fun h ↦ by
      have := congrArg hexRight h
      rw [henext_R] at this
      exact hRout (by rw [← this]; exact SimpleGraph.Walk.start_mem_support _)
    have hih := ih e_next e_out hw'.of_cons
      (fun p hp ↦ hw'D p (List.mem_cons_of_mem u₀ hp))
      henext_L hLout hne_next
      (by rw [henext_R]; exact hu_not)
      (fun hm ↦ hRout (List.mem_cons_of_mem u₀ hm))
      hψ_next
      (fun f hf i hne1 hne2 hnotE ↦ by
        apply hψ_face f (List.mem_cons_of_mem u₀ hf) i
        · exact fun h ↦ hu_not (by rw [← hLin, ← h, hexLeft_faceEdge]; exact hf)
        · exact hne2
        · simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
          refine ⟨?_, hnotE⟩
          intro heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hfu, _⟩ | ⟨hfv, hRu⟩
          · exact hu_not (hfu ▸ hf)
          · exact hne1 (hexDirEdge_eq_of_left_right
              (by rw [hexLeft_faceEdge, hfv, henext_L]) (by rw [hRu, henext_R])))
    refine ⟨?_, ?_⟩
    · intro x y w₁ hadj w₂ heq e hRe hLe
      cases w₁ with
      | nil =>
        cases heq
        have he_eq : e = e_next :=
          hexDirEdge_eq_of_left_right (hLe.trans henext_L.symm) (hRe.trans henext_R.symm)
        rw [he_eq]; exact hψ_next
      | cons hadj₁ w₁' =>
        cases heq
        exact hih.1 w₁' hadj w₂ rfl e hRe hLe
    · intro e he h0 h1
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
      rcases he with heq | hmem
      · have hset : ({hexLeft e, hexRight e} : Set (ℤ × ℤ)) =
            {hexLeft e_next, hexRight e_next} := by
          rw [henext_L, henext_R]
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hL, hR⟩ | ⟨hL, hR⟩
          · rw [hL, hR, Set.pair_comm]
          · rw [hL, hR]
        rcases hexDirEdge_eq_or_rev_of_faces_eq hset with he_eq | he_rev
        · have hR : hexRight e = u₀ := by rw [he_eq, henext_R]
          have hL : hexLeft e = v₀ := by rw [he_eq, henext_L]
          rw [hR, hL]
          exact ⟨SimpleGraph.Walk.nil, hadj₀, w'', rfl⟩
        · exfalso
          have he₁_eq : e = e₁ := by rw [he_rev, hexRev_hexRev]
          rw [he₁_eq, hψ_e₁_src] at h0
          exact one_ne_zero h0
      · obtain ⟨w₁', hadj, w₂, heq⟩ := hih.2 e hmem h0 h1
        exact ⟨SimpleGraph.Walk.cons hadj₀ w₁', hadj, w₂, by rw [SimpleGraph.Walk.cons_append, heq]⟩

private theorem oriented_potential_setup {D : Finset (ℤ × ℤ)}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {p q : ℕ} (hpq : p < q) (hqN : q < bdryOrbitLen D e₀)
    {w : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))}
    (hw : w.IsPath) (hwD : ∀ f ∈ w.support, f ∈ D)
    {ψ : HexVertex → ZMod 2} (hψ0 : ψ e₀.1 = 0)
    (hψ : ∀ e ∈ inDomEdges D,
      ψ (hexTarget e) + ψ e.1 = dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e) :
    (∀ {u v : ℤ × ℤ}
        (w₁ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀)) u)
        (hadj : SimpleGraph.triangularLatticeGraph.Adj u v)
        (w₂ : SimpleGraph.triangularLatticeGraph.Walk v (hexLeft ((bdryNext D)^[q] e₀))),
      w = w₁.append (SimpleGraph.Walk.cons hadj w₂) →
      ∀ e : HexDirEdge, hexRight e = u → hexLeft e = v →
        ψ e.1 = 0 ∧ ψ (hexTarget e) = 1) ∧
    (∀ e : HexDirEdge, s(hexLeft e, hexRight e) ∈ w.edges →
      ψ e.1 = 0 → ψ (hexTarget e) = 1 →
      ∃ (w₁ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀)) (hexRight e))
        (hadj : SimpleGraph.triangularLatticeGraph.Adj (hexRight e) (hexLeft e))
        (w₂ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft e) (hexLeft ((bdryNext D)^[q] e₀))),
        w = w₁.append (SimpleGraph.Walk.cons hadj w₂)) := by
  let ea := (bdryNext D)^[p] e₀
  let eb := (bdryNext D)^[q] e₀
  have hea : ea ∈ bdryEdges D := bdryNext_iterate_mem he₀ p
  have heb : eb ∈ bdryEdges D := bdryNext_iterate_mem he₀ q
  have hne : ea ≠ eb := fun h ↦ by
    have := bdryOrbit_injOn he₀ (lt_trans hpq hqN) hqN h; omega
  have hbdry := dualCutPotential_bdry he₀ hpq hqN hwD hψ0 hψ
  have hψ_ea0 : ψ ea.1 = 0 := by
    have h := hbdry p (by omega)
    simp only [lt_self_iff_false, false_and, ↓reduceIte] at h
    exact h
  have hψ_ea1 : ψ (hexTarget ea) = 1 := by
    rw [bdryNext_target_eq_source_succ]
    have := hbdry (p + 1) (by omega)
    have hcond : p < p + 1 ∧ p + 1 ≤ q := by omega
    simpa [hcond] using this
  have heaR : hexRight ea ∉ D := (mem_bdryEdges_iff.mp hea).2
  have hebR : hexRight eb ∉ D := (mem_bdryEdges_iff.mp heb).2
  exact walk_oriented_potential_aux w ea eb hw hwD rfl rfl hne
    (fun h ↦ heaR (hwD _ h)) (fun h ↦ hebR (hwD _ h)) ⟨hψ_ea0, hψ_ea1⟩
    (fun f hf i h1 h2 h3 ↦ by
      have hin : faceEdge f i ∈ inDomEdges D :=
        mem_inDomEdges_iff.mpr (Or.inl (by rw [hexLeft_faceEdge]; exact hwD f hf))
      have hcut : dualCutPred w ea eb (faceEdge f i) = 0 := by
        rw [dualCutPred_eq_zero_iff]
        rintro (h | h | h | h | h)
        · exact h1 h
        · have := congrArg hexRight h
          rw [hexRight_hexRev, hexLeft_faceEdge] at this
          exact heaR (this ▸ hwD f hf)
        · exact h2 h
        · have := congrArg hexRight h
          rw [hexRight_hexRev, hexLeft_faceEdge] at this
          exact hebR (this ▸ hwD f hf)
        · rw [hexLeft_faceEdge] at h; exact h3 h
      have hψe := hψ (faceEdge f i) hin
      rw [hcut] at hψe
      have hadd := congrArg (· + ψ (faceEdge f i).1) hψe
      simpa [add_assoc, CharTwo.add_self_eq_zero] using hadd)

/-- **Oriented Crossing Lemma**: for any directed step `u → v` of a simple primal walk `w` from
`ea = bdryNext^[p] e₀` to `eb = bdryNext^[q] e₀` (`p < q < N`), the crossing dual edge `e` with
`hexRight e = u` and `hexLeft e = v` satisfies `ψ e.1 = 0` and `ψ (hexTarget e) = 1`. -/
theorem oriented_crossing_of_append {D : Finset (ℤ × ℤ)}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {p q : ℕ} (hpq : p < q) (hqN : q < bdryOrbitLen D e₀)
    {w : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))}
    (hw : w.IsPath) (hwD : ∀ f ∈ w.support, f ∈ D)
    {ψ : HexVertex → ZMod 2} (hψ0 : ψ e₀.1 = 0)
    (hψ : ∀ e ∈ inDomEdges D,
      ψ (hexTarget e) + ψ e.1 = dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e)
    {u v : ℤ × ℤ}
    (w₁ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀)) u)
    (hadj : SimpleGraph.triangularLatticeGraph.Adj u v)
    (w₂ : SimpleGraph.triangularLatticeGraph.Walk v (hexLeft ((bdryNext D)^[q] e₀)))
    (heq : w = w₁.append (SimpleGraph.Walk.cons hadj w₂))
    {e : HexDirEdge} (hRe : hexRight e = u) (hLe : hexLeft e = v) :
    ψ e.1 = 0 ∧ ψ (hexTarget e) = 1 :=
  (oriented_potential_setup he₀ hpq hqN hw hwD hψ0 hψ).1 w₁ hadj w₂ heq e hRe hLe

/-- **Oriented Cut Splitting Lemma**: if an interior dual edge `e` (both `hexLeft e ∈ D` and
`hexRight e ∈ D`) has `ψ e.1 = 0` and `ψ (hexTarget e) = 1`, then `w` splits as
`w₁.append (cons hadj w₂)` across `hexRight e → hexLeft e`. -/
theorem walk_splits_at_oriented_cut {D : Finset (ℤ × ℤ)}
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D)
    {p q : ℕ} (hpq : p < q) (hqN : q < bdryOrbitLen D e₀)
    {w : SimpleGraph.triangularLatticeGraph.Walk
      (hexLeft ((bdryNext D)^[p] e₀)) (hexLeft ((bdryNext D)^[q] e₀))}
    (hw : w.IsPath) (hwD : ∀ f ∈ w.support, f ∈ D)
    {ψ : HexVertex → ZMod 2} (hψ0 : ψ e₀.1 = 0)
    (hψ : ∀ e ∈ inDomEdges D,
      ψ (hexTarget e) + ψ e.1 = dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e)
    {e : HexDirEdge} (hL : hexLeft e ∈ D) (hR : hexRight e ∈ D)
    (h0 : ψ e.1 = 0) (h1 : ψ (hexTarget e) = 1) :
    ∃ (w₁ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft ((bdryNext D)^[p] e₀)) (hexRight e))
      (hadj : SimpleGraph.triangularLatticeGraph.Adj (hexRight e) (hexLeft e))
      (w₂ : SimpleGraph.triangularLatticeGraph.Walk (hexLeft e) (hexLeft ((bdryNext D)^[q] e₀))),
      w = w₁.append (SimpleGraph.Walk.cons hadj w₂) := by
  have hin : e ∈ inDomEdges D := mem_inDomEdges_iff.mpr (Or.inl hL)
  have hcut : dualCutPred w ((bdryNext D)^[p] e₀) ((bdryNext D)^[q] e₀) e = 1 := by
    rw [← hψ e hin, h0, h1, add_zero]
  rw [dualCutPred_eq_one_iff] at hcut
  have heaR : hexRight ((bdryNext D)^[p] e₀) ∉ D :=
    (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ p)).2
  have hebR : hexRight ((bdryNext D)^[q] e₀) ∉ D :=
    (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ q)).2
  have hmem : s(hexLeft e, hexRight e) ∈ w.edges := by
    rcases hcut with h | h | h | h | h
    · exact absurd (h ▸ hR) heaR
    · exact absurd (by have := congrArg hexRight h; rw [hexRight_hexRev] at this; exact this ▸ hL)
        heaR
    · exact absurd (h ▸ hR) hebR
    · exact absurd (by have := congrArg hexRight h; rw [hexRight_hexRev] at this; exact this ▸ hL)
        hebR
    · exact h
  exact (oriented_potential_setup he₀ hpq hqN hw hwD hψ0 hψ).2 e hmem h0 h1

/-- `sepEvent D e₀ k₁ k₂ z` is empty at every boundary vertex `z` along `arcA = [0, k₁]`. -/
theorem sepEvent_arcA_empty {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {k : ℕ} (hk : k ≤ k₁) :
    sepEvent D e₀ k₁ k₂ ((bdryNext D)^[k] e₀).1 = ∅ := by
  ext σ
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩
  rw [mem_bdryArc_iff] at hea heb
  obtain ⟨p, hp1, hp2, rfl⟩ := hea
  obtain ⟨q, hq1, hq2, rfl⟩ := heb
  have hpq : p < q := lt_of_lt_of_le hp2 hq1
  have hea_m : (bdryNext D)^[p] e₀ ∈ bdryEdges D := bdryNext_iterate_mem he₀ p
  have heb_m : (bdryNext D)^[q] e₀ ∈ bdryEdges D := bdryNext_iterate_mem he₀ q
  have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
    have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
  have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
  obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw hwD
  have hz_dom : ((bdryNext D)^[k] e₀).1 ∈ domVerts D :=
    mem_domVerts_iff.mpr ⟨_, (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1⟩
  have hψ1 := (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ hz_dom).mp hsep
  have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwD hψ0 hψ k
    (by have := hc.k1_lt_k2; have := hc.k2_lt_N; omega)
  have hnot : ¬ (p < k ∧ k ≤ q) := by omega
  simp only [hnot, ↓reduceIte] at hbdry
  rw [hbdry] at hψ1
  exact zero_ne_one hψ1

/-- Exact crossing-event evaluation of `sepEvent` along `arcB = [k₁, k₂]`. -/
theorem sepEvent_on_arcB_eq_walkEvent {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {k : ℕ} (_hk1 : k₁ ≤ k) (hk2 : k ≤ k₂) :
    sepEvent D e₀ k₁ k₂ ((bdryNext D)^[k] e₀).1 =
      walkEvent D (edgeFaces (bdryArc D e₀ k₁ k))
        (edgeFaces (bdryArc D e₀ k₂ (bdryOrbitLen D e₀))) true := by
  have hkN : k ≤ bdryOrbitLen D e₀ := le_trans hk2 (le_of_lt hc.k2_lt_N)
  have hz_dom : ((bdryNext D)^[k] e₀).1 ∈ domVerts D :=
    mem_domVerts_iff.mpr ⟨_, (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1⟩
  ext σ
  constructor
  · rintro ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩
    rw [mem_bdryArc_iff] at hea heb
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw hwD
    have hψ1 := (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ hz_dom).mp hsep
    have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwD hψ0 hψ k hkN
    rw [hbdry] at hψ1
    have hpk : p < k := by
      by_contra h
      have : ¬ (p < k ∧ k ≤ q) := fun hc' ↦ h hc'.1
      simp only [this, ↓reduceIte] at hψ1
      exact zero_ne_one hψ1
    refine ⟨_, mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hpk, rfl⟩, rfl⟩,
      _, mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, rfl⟩, w, hwσ⟩
  · rintro ⟨u, hu, v, hv, w, hwσ⟩
    obtain ⟨ea, hea, rfl⟩ := mem_edgeFaces.mp hu
    obtain ⟨eb, heb, rfl⟩ := mem_edgeFaces.mp hv
    rw [mem_bdryArc_iff] at hea heb
    obtain ⟨p, hp1, hpk, rfl⟩ := hea
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    have hp2 : p < k₂ := lt_of_lt_of_le hpk hk2
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    set wp := w.toPath.val
    have hwp : wp.IsPath := w.toPath.property
    have hwpσ : ∀ f ∈ wp.support, f ∈ D ∧ σ f = true :=
      fun f hf ↦ hwσ f (SimpleGraph.Walk.support_toPath_subset_support w hf)
    have hwpD : ∀ f ∈ wp.support, f ∈ D := fun f hf ↦ (hwpσ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hwp hwpD
    have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwpD hψ0 hψ k hkN
    have hcond : p < k ∧ k ≤ q := ⟨hpk, le_trans hk2 hq1⟩
    simp only [hcond] at hbdry
    refine ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, wp, hwp, hwpσ, ?_⟩
    exact (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hwp hwpD hψ0 hψ hz_dom).mpr hbdry

/-- Exact crossing-event evaluation of `sepEvent` along `arcC = [k₂, N]`. -/
theorem sepEvent_on_arcC_eq_walkEvent {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (_hc : IsThreeArcCorners D e₀ k₁ k₂) {k : ℕ} (hk2 : k₂ ≤ k) (hkN : k ≤ bdryOrbitLen D e₀) :
    sepEvent D e₀ k₁ k₂ ((bdryNext D)^[k] e₀).1 =
      walkEvent D (edgeFaces (bdryArc D e₀ k₁ k₂))
        (edgeFaces (bdryArc D e₀ k (bdryOrbitLen D e₀))) true := by
  have hz_dom : ((bdryNext D)^[k] e₀).1 ∈ domVerts D :=
    mem_domVerts_iff.mpr ⟨_, (mem_bdryEdges_iff.mp (bdryNext_iterate_mem he₀ k)).1⟩
  ext σ
  constructor
  · rintro ⟨ea, hea, eb, heb, w, hw, hwσ, hsep⟩
    rw [mem_bdryArc_iff] at hea heb
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    obtain ⟨q, hq1, hq2, rfl⟩ := heb
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    have hwD : ∀ f ∈ w.support, f ∈ D := fun f hf ↦ (hwσ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hw hwD
    have hψ1 := (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hw hwD hψ0 hψ hz_dom).mp hsep
    have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwD hψ0 hψ k hkN
    rw [hbdry] at hψ1
    have hkq : k ≤ q := by
      by_contra h
      have : ¬ (p < k ∧ k ≤ q) := fun hc' ↦ h hc'.2
      simp only [this, ↓reduceIte] at hψ1
      exact zero_ne_one hψ1
    refine ⟨_, mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩, rfl⟩,
      _, mem_edgeFaces.mpr ⟨_, mem_bdryArc_iff.mpr ⟨q, hkq, hq2, rfl⟩, rfl⟩, w, hwσ⟩
  · rintro ⟨u, hu, v, hv, w, hwσ⟩
    obtain ⟨ea, hea, rfl⟩ := mem_edgeFaces.mp hu
    obtain ⟨eb, heb, rfl⟩ := mem_edgeFaces.mp hv
    rw [mem_bdryArc_iff] at hea heb
    obtain ⟨p, hp1, hp2, rfl⟩ := hea
    obtain ⟨q, hkq, hq2, rfl⟩ := heb
    have hq1 : k₂ ≤ q := le_trans hk2 hkq
    have hpq : p < q := lt_of_lt_of_le hp2 hq1
    have hea_m := bdryNext_iterate_mem he₀ p
    have heb_m := bdryNext_iterate_mem he₀ q
    have hne : (bdryNext D)^[p] e₀ ≠ (bdryNext D)^[q] e₀ := fun h ↦ by
      have := bdryOrbit_injOn he₀ (lt_trans hpq hq2) hq2 h; omega
    set wp := w.toPath.val
    have hwp : wp.IsPath := w.toPath.property
    have hwpσ : ∀ f ∈ wp.support, f ∈ D ∧ σ f = true :=
      fun f hf ↦ hwσ f (SimpleGraph.Walk.support_toPath_subset_support w hf)
    have hwpD : ∀ f ∈ wp.support, f ∈ D := fun f hf ↦ (hwpσ f hf).1
    obtain ⟨ψ, hψ0, hψ⟩ := exists_dualCutPotential hD he₀ hea_m heb_m hne hwp hwpD
    have hbdry := dualCutPotential_bdry he₀ hpq hq2 hwpD hψ0 hψ k hkN
    have hcond : p < k ∧ k ≤ q := ⟨lt_of_lt_of_le hp2 hk2, hkq⟩
    simp only [hcond] at hbdry
    refine ⟨_, mem_bdryArc_iff.mpr ⟨p, hp1, hp2, rfl⟩,
      _, mem_bdryArc_iff.mpr ⟨q, hq1, hq2, rfl⟩, wp, hwp, hwpσ, ?_⟩
    exact (dualSep_iff_potential_eq_one hD he₀ hea_m heb_m hne hwp hwpD hψ0 hψ hz_dom).mpr hbdry

/-- Under one cyclic rotation `(A, B, C) ↦ (B, C, A)`, the separation event `E_B(z_k)` at any
boundary vertex `z_k = ((bdryNext D)^[k] e₀).1` along `arcC` (`k₂ ≤ k ≤ N`) is the exact primal
crossing event between the sub-arc `[k₂, k)` of `arcC` and `arcA = [0, k₁)`. -/
theorem sepEvent_rot_on_arcC_eq_walkEvent {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e₀ : HexDirEdge} (he₀ : e₀ ∈ bdryEdges D) {k₁ k₂ : ℕ}
    (hc : IsThreeArcCorners D e₀ k₁ k₂) {k : ℕ} (hk2 : k₂ ≤ k) (hkN : k ≤ bdryOrbitLen D e₀) :
    sepEvent D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (bdryOrbitLen D e₀ - k₁)
        ((bdryNext D)^[k] e₀).1 =
      walkEvent D (edgeFaces (bdryArc D e₀ k₂ k)) (edgeFaces (bdryArc D e₀ 0 k₁)) true := by
  have he₁ : (bdryNext D)^[k₁] e₀ ∈ bdryEdges D := bdryNext_iterate_mem he₀ k₁
  have hc' := hc.rot he₀
  have h12 := hc.k1_lt_k2
  have h2N := hc.k2_lt_N
  have hzk : ((bdryNext D)^[k] e₀).1 =
      ((bdryNext D)^[k - k₁] ((bdryNext D)^[k₁] e₀)).1 := by
    rw [← Function.iterate_add_apply, show k - k₁ + k₁ = k by omega]
  rw [hzk, sepEvent_on_arcB_eq_walkEvent hD he₁ hc' (by omega) (by omega), bdryArc_rot_C he₀ hc]
  have harc : bdryArc D ((bdryNext D)^[k₁] e₀) (k₂ - k₁) (k - k₁) = bdryArc D e₀ k₂ k := by
    have := bdryArc_shift_add (D := D) (e₀ := e₀) (s := k₁) (a := k₂ - k₁) (b := k - k₁)
    rw [show k₂ - k₁ + k₁ = k₂ by omega, show k - k₁ + k₁ = k by omega] at this
    exact this
  rw [harc]

/-- Every boundary step of `bdryNext D` either keeps the same interior face `hexLeft` (a convex
turn) or keeps the same exterior face `hexRight` (a concave turn). -/
theorem bdryNext_left_or_right_eq (D : Finset (ℤ × ℤ)) (e : HexDirEdge) :
    hexLeft (bdryNext D e) = hexLeft e ∨ hexRight (bdryNext D e) = hexRight e := by
  have hlr := hexFace_rev_left_right e.1 e.2
  rw [bdryNext_def]
  split_ifs with h
  · right
    change hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 1 + 2) = hexRight e
    have h3 : hexRevIdx e.1 e.2 + 1 + 2 = hexRevIdx e.1 e.2 := by
      generalize hexRevIdx e.1 e.2 = r; fin_cases r <;> decide
    rw [h3, hexTarget_def, hlr.1]; rfl
  · left
    change hexFace (hexTarget e) (hexRevIdx e.1 e.2 + 2) = hexLeft e
    rw [hexTarget_def, hlr.2]; rfl

/-- **Convex Corner Density**: on any hexagonal Jordan domain `D`, within at most 6 steps of
`bdryNext D` from any boundary edge `e ∈ bdryEdges D`, there is a convex corner where two
consecutive boundary edges share the same interior face `hexLeft`. -/
theorem exists_convex_corner_within_six {D : Finset (ℤ × ℤ)} (hD : IsHexJordanDomain D)
    {e : HexDirEdge} (he : e ∈ bdryEdges D) :
    ∃ r < 6, hexLeft ((bdryNext D)^[r] e) = hexLeft ((bdryNext D)^[r + 1] e) := by
  by_contra hno
  push Not at hno
  have hright : ∀ r ≤ 6, hexRight ((bdryNext D)^[r] e) = hexRight e := by
    intro r hr
    induction r with
    | zero => rfl
    | succ r ih =>
      have hne := hno r (by omega)
      have hstep := bdryNext_left_or_right_eq D ((bdryNext D)^[r] e)
      rw [← Function.iterate_succ_apply' (bdryNext D) r e] at hstep
      rcases hstep with hL | hR
      · exact absurd hL.symm hne
      · exact hR.trans (ih (by omega))
  set fR := hexRight e
  let S : Finset HexDirEdge := (Finset.univ : Finset (Fin 6)).image fun i ↦ hexRev (faceEdge fR i)
  have hcard : S.card < (Finset.univ : Finset (Fin 7)).card := by
    have hle : S.card ≤ 6 := le_trans Finset.card_image_le (by simp)
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hmaps : ∀ r ∈ (Finset.univ : Finset (Fin 7)), (bdryNext D)^[r.val] e ∈ S := by
    intro r _
    have hRr : hexRight ((bdryNext D)^[r.val] e) = fR := hright r.val (by omega)
    have hLrev : hexLeft (hexRev ((bdryNext D)^[r.val] e)) = fR := by rw [hexLeft_hexRev, hRr]
    obtain ⟨i, hi⟩ := exists_faceEdge_of_hexLeft hLrev
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by rw [hi, hexRev_hexRev]⟩
  obtain ⟨r₁, _, r₂, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hret_le : ∃ d, 0 < d ∧ d ≤ 6 ∧ (bdryNext D)^[d] e = e := by
    have hdiff : ∀ a b : ℕ, a < b → b ≤ 6 →
        (bdryNext D)^[a] e = (bdryNext D)^[b] e → (bdryNext D)^[b - a] e = e := by
      intro a
      induction a with
      | zero => intro b _ _ h; simpa using h.symm
      | succ a ih =>
        intro b hab hb6 h
        have hb1 : (b - 1).succ = b := by omega
        have h' : bdryNext D ((bdryNext D)^[a] e) = bdryNext D ((bdryNext D)^[b - 1] e) := by
          rw [← Function.iterate_succ_apply' (bdryNext D) a e,
            ← Function.iterate_succ_apply' (bdryNext D) (b - 1) e, hb1]
          exact h
        have hprev := congrArg (bdryPrev D) h'
        rw [bdryPrev_bdryNext (bdryNext_iterate_mem he a),
          bdryPrev_bdryNext (bdryNext_iterate_mem he (b - 1))] at hprev
        have heq_sub : b - (a + 1) = (b - 1) - a := by omega
        rw [heq_sub]
        exact ih (b - 1) (by omega) (by omega) hprev
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · exact ⟨r₂.val - r₁.val, by omega, by omega, hdiff r₁.val r₂.val hlt (by omega) heq⟩
    · exact ⟨r₁.val - r₂.val, by omega, by omega, hdiff r₂.val r₁.val hgt (by omega) heq.symm⟩
  obtain ⟨d, hdpos, hd6, hdret⟩ := hret_le
  have hNle : bdryOrbitLen D e ≤ 6 := by
    by_contra hgt
    exact (bdryOrbitLen_spec he).2.2 d hdpos (by omega) hdret
  have hall_R : ∀ e' ∈ bdryEdges D, hexRight e' = fR := by
    intro e' he'
    obtain ⟨r, hr, rfl⟩ := (bdryEdges_single_cycle hD he).1 e' he'
    exact hright r (le_trans (le_of_lt hr) hNle)
  obtain ⟨v, hvD, hvmax⟩ := Finset.exists_max_image D Prod.fst hD.nonempty
  have h5_not : v + (1, 0) ∉ D := fun h ↦ by
    have hle := hvmax (v + (1, 0)) h
    have hfst : (v + (1, 0)).1 = v.1 + 1 := rfl
    omega
  have h0_not : v + (1, 1) ∉ D := fun h ↦ by
    have hle := hvmax (v + (1, 1)) h
    have hfst : (v + (1, 1)).1 = v.1 + 1 := rfl
    omega
  have he1 : ((v, true), (1 : Fin 3)) ∈ bdryEdges D := by
    rw [mem_bdryEdges_iff, hexLeft_def, hexRight_def]
    simpa [show (1 : Fin 3) + 2 = 0 by decide] using ⟨hvD, h0_not⟩
  have he2 : hexRev ((v, true), (2 : Fin 3)) ∈ bdryEdges D := by
    rw [mem_bdryEdges_iff, hexLeft_hexRev, hexRight_hexRev, hexLeft_def, hexRight_def]
    simpa [show (2 : Fin 3) + 2 = 1 by decide] using ⟨hvD, h5_not⟩
  have hsame : hexRight ((v, true), (1 : Fin 3)) = hexRight (hexRev ((v, true), (2 : Fin 3))) :=
    (hall_R _ he1).trans (hall_R _ he2).symm
  rw [hexRight_hexRev, hexLeft_def, hexRight_def,
    show (1 : Fin 3) + 2 = 0 by decide, hexFace_true_zero, hexFace_true_two] at hsame
  have h2 := congrArg Prod.snd hsame
  simp only [Prod.snd_add] at h2
  omega

end OrientedCrossingAndBoundary

end ProbabilityTheory
