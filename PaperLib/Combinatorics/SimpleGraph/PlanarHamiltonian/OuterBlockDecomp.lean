module

public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.TwoCutSubdivide

import PaperLib.Combinatorics.SimpleGraph.CycleBlockSplit

/-!
# Outer-Arc Block Decomposition for Part 2 of Thomassen's Tutte-Path Proof

This module establishes the structural outer-arc block decomposition used when a circuit graph
`(G, ν, γ, C)` admits no `(v, e)`-separating `2`-cut (Part 2 of Thomassen's proof):

* `exists_canonical_outer_split`: rotates/reverses the outer cycle `C` into `C' = L₁ ++ L₂` with
  `L₁` running from `v` to `v₀`, `L₂` running from `v₁` to `v₂`, `e = s(v₀, v₁)`, `u ∈ L₂ \ {v₁}`,
  and `2 ≤ L₂.length`.
* `IsBlock.exists_walk_inside_of_walk`: any walk in `H` between two vertices of a block `B` of `H`
  can be replaced by a walk inside `B` using only a subset of its vertices (excising excursions
  outside `B` via `IsBlock.no_external_path`).
* `exists_outerBlock_of_no_veSep` (Lemma A): absence of a `(v, e)`-separating set forces the entire
  arc `L₂` to lie in a single block `B` of `H = G - V(L₁)`, with every vertex outside `B` reaching
  `v` in `G - B`; when `3 ≤ Nat.card B`, `G.induce B` inherits a strictly smaller circuit graph.
* Component analysis relative to `S₀ = V(L₁) ∪ V(P')` for a Tutte `v₁`--`u` path `P'` in `B`
  covering `v₂`:
  - `tutte_of_attachL1_empty`: components not attaching to `L₁` lie in `B` and inherit the Tutte
    bounds of `P'`.
  - `disjoint_cycle_of_attachL1_nonempty`: components attaching to `L₁` are disjoint from `C`.
  - `ncard_attachP'_le_two_of_attachL1_nonempty`: components attaching to `L₁` have at most `2`
    attachments on `P'`.
-/

@[expose] public section

open ChenYuPlanar Complex Function Set _root_.SimpleGraph TauCeti

namespace PaperLib.PlanarHamiltonian

/-! ### 1. Canonical Outer Cycle Split `C' = L₁ ++ L₂` -/

section CanonicalSplit

variable {V : Type*}

/-- Canonical orientation of the outer cycle `C` relative to `v, u ∈ C` (`v ≠ u`) and
`e ∈ cycleEdgeSet C` (`u ∉ e`): rotating and possibly reversing `C` yields `C' = L₁ ++ L₂` with
`L₁` starting at `v` and ending at `v₀`, `L₂` starting at `v₁` and ending at `v₂`, `e = s(v₀, v₁)`,
`u ∈ L₂ \ {v₁}`, `u ∉ L₁`, `2 ≤ L₂.length`, and `G.Adj v₂ v`. -/
theorem exists_canonical_outer_split {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C : List V}
    (hCG : IsCircuitGraph G ν γ C)
    {v u : V} (hvC : v ∈ C) (huC : u ∈ C) (hvu : v ≠ u)
    {e : Sym2 V} (heC : e ∈ cycleEdgeSet C) (hu_not_e : u ∉ e) :
    ∃ (C' L₁ L₂ : List V) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []),
      IsCircuitGraph G ν γ C' ∧
      (∀ x, x ∈ C' ↔ x ∈ C) ∧
      cycleEdgeSet C' = cycleEdgeSet C ∧
      C' = L₁ ++ L₂ ∧
      L₁.head hL1 = v ∧
      e = s(L₁.getLast hL1, L₂.head hL2) ∧
      u ∈ L₂ ∧ u ≠ L₂.head hL2 ∧
      2 ≤ L₂.length ∧
      G.Adj (L₂.getLast hL2) v := by
  obtain ⟨P, k, hrot, hPlen⟩ := exists_rotate_head hCG.outer.cycle hvC
  let C0 : List V := C.rotate k
  have hCG0 : IsCircuitGraph G ν γ C0 := hCG.rotate k
  have hC0_eq : C0 = v :: P := hrot
  have hC0_mem : ∀ x, x ∈ C0 ↔ x ∈ C := fun x ↦ List.mem_rotate
  have hC0_edges : cycleEdgeSet C0 = cycleEdgeSet C := cycleEdgeSet_rotate C k
  have hlen3 : 3 ≤ C0.length := hCG0.outer.cycle.2.1
  have he0 : e ∈ cycleEdgeSet C0 := hC0_edges.symm ▸ heC
  obtain ⟨i, hi, he_eq⟩ := he0
  have hu0 : u ∈ C0 := (hC0_mem u).mpr huC
  obtain ⟨j, hj, hu_eq⟩ := List.mem_iff_getElem.mp hu0
  have hC0_0 : C0[0]'(by omega) = v := by simp [hC0_eq]
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    exact hvu (hC0_0.symm.trans hu_eq)
  -- Helper: from any circuit cycle `C'` starting at `v` with `e = s(C'[m], C'[m+1])`
  -- (`m + 1 < C'.length`) and `u = C'[r]` with `m + 1 < r < C'.length`, split at `m + 1`.
  have hbuild : ∀ (C' : List V), IsCircuitGraph G ν γ C' → (∀ x, x ∈ C' ↔ x ∈ C) →
      cycleEdgeSet C' = cycleEdgeSet C →
      ∀ (m r : ℕ) (hm1 : m + 1 < C'.length) (hr : r < C'.length),
      C'[0]'(by omega) = v →
      e = s(C'[m]'(by omega), C'[m + 1]'hm1) →
      C'[r]'hr = u → m + 1 < r →
      ∃ (C'' L₁ L₂ : List V) (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []),
        IsCircuitGraph G ν γ C'' ∧
        (∀ x, x ∈ C'' ↔ x ∈ C) ∧
        cycleEdgeSet C'' = cycleEdgeSet C ∧
        C'' = L₁ ++ L₂ ∧
        L₁.head hL1 = v ∧
        e = s(L₁.getLast hL1, L₂.head hL2) ∧
        u ∈ L₂ ∧ u ≠ L₂.head hL2 ∧
        2 ≤ L₂.length ∧
        G.Adj (L₂.getLast hL2) v := by
    intro C' hCG' hmem' hedges' m r hm1 hr h0 he' hr_eq hmr
    let L₁ : List V := C'.take (m + 1)
    let L₂ : List V := C'.drop (m + 1)
    have hL1_len : L₁.length = m + 1 := List.length_take_of_le (by omega)
    have hL2_len : L₂.length = C'.length - (m + 1) := List.length_drop
    have hL1 : L₁ ≠ [] := by intro h; rw [h] at hL1_len; simp at hL1_len
    have hL2 : L₂ ≠ [] := by intro h; rw [h] at hL2_len; simp at hL2_len; omega
    have hL1_head : L₁.head hL1 = v := by
      rw [List.head_eq_getElem_zero]
      simp only [L₁, List.getElem_take, h0]
    have hL1_last : L₁.getLast hL1 = C'[m]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [L₁, List.getElem_take, hL1_len, Nat.add_sub_cancel]
    have hL2_head : L₂.head hL2 = C'[m + 1]'hm1 := by
      rw [List.head_eq_getElem_zero]
      simp only [L₂, List.getElem_drop, add_zero]
    have hL2_last : L₂.getLast hL2 = C'[C'.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [L₂, List.getElem_drop, hL2_len]
      congr 1; omega
    have hu_L2 : u ∈ L₂ := by
      rw [List.mem_iff_getElem]
      refine ⟨r - (m + 1), by omega, ?_⟩
      simp only [L₂, List.getElem_drop]
      have hidx : m + 1 + (r - (m + 1)) = r := by omega
      simpa only [hidx] using hr_eq
    have hu_ne_head : u ≠ L₂.head hL2 := fun hEq ↦ by
      rw [hL2_head] at hEq
      have hinj := List.nodup_iff_injective_getElem.mp hCG'.outer.cycle.1
      have h1 := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨m + 1, hm1⟩) (hr_eq.trans hEq))
      simp at h1; omega
    have hadj_last : G.Adj (L₂.getLast hL2) v := by
      rw [hL2_last, ← h0]
      have hlast := hCG'.outer.cycle.2.2 (C'.length - 1) (by omega)
      have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simpa only [hmod] using hlast
    exact ⟨C', L₁, L₂, hL1, hL2, hCG', hmem', hedges', (List.take_append_drop _ _).symm,
      hL1_head, by rw [hL1_last, hL2_head]; exact he', hu_L2, hu_ne_head, by omega, hadj_last⟩
  -- Helper: reversing `C0` and rotating by `C0.length - 1` keeps `v` at index `0` and flips
  -- indices.
  let C1 : List V := C0.reverse.rotate (C0.length - 1)
  have hCG1 : IsCircuitGraph G ν γ C1 := hCG0.reverse.rotate (C0.length - 1)
  have hC1_mem : ∀ x, x ∈ C1 ↔ x ∈ C := fun x ↦ by
    simp only [C1, List.mem_rotate, List.mem_reverse, hC0_mem]
  have hC1_edges : cycleEdgeSet C1 = cycleEdgeSet C := by
    simp only [C1, cycleEdgeSet_rotate, cycleEdgeSet_reverse, hC0_edges]
  have hC1_len : C1.length = C0.length := by simp [C1]
  have hC1_get : ∀ (t : ℕ) (ht : t < C0.length),
      C1[t]'(hC1_len.symm ▸ ht) =
        if ht0 : t = 0 then C0[0]'(by omega) else C0[C0.length - t]'(by omega) := fun t ht ↦ by
    simp only [C1, List.getElem_rotate, List.length_reverse, List.getElem_reverse]
    split_ifs with ht0
    · subst ht0
      have hmod : (0 + (C0.length - 1)) % C0.length = C0.length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      congr 1; omega
    · have hmod : (t + (C0.length - 1)) % C0.length = t - 1 := by
        have h1 : t + (C0.length - 1) = C0.length + (t - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod]
      congr 1; omega
  have hC1_0 : C1[0]'(by omega) = v := by
    rw [hC1_get 0 (by omega)]; simp [hC0_0]
  by_cases hi_last : i = C0.length - 1
  · -- `e = s(C0[n-1], C0[0]) = s(C1[0], C1[1])`, and `u` sits at index `n - j` in `C1`.
    have hmod : (i + 1) % C0.length = 0 := by
      rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
    simp only [hmod] at he_eq
    have he1 : e = s(C1[0]'(by omega), C1[1]'(by omega)) := by
      rw [he_eq, hC1_get 0 (by omega), hC1_get 1 (by omega)]
      simp only [↓reduceDIte, one_ne_zero]
      have hci : C0[i]'hi = C0[C0.length - 1]'(by omega) := by congr 1
      rw [hci, Sym2.eq_swap]
    have hj_ne_last : j ≠ C0.length - 1 := fun hEq ↦ hu_not_e (by
      have hcji : C0[j]'hj = C0[i]'hi := by congr 1; omega
      rw [he_eq, ← hu_eq, hcji]; exact Sym2.mem_mk_left _ _)
    have hr_eq : C1[C0.length - j]'(by omega) = u := by
      rw [hC1_get (C0.length - j) (by omega)]
      have hne0 : C0.length - j ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      have hidx : C0.length - (C0.length - j) = j := by omega
      simpa only [hidx] using hu_eq
    exact hbuild C1 hCG1 hC1_mem hC1_edges 0 (C0.length - j) (by omega) (by omega) hC1_0 he1
      hr_eq (by omega)
  · have hi1 : i + 1 < C0.length := by omega
    have hmod : (i + 1) % C0.length = i + 1 := Nat.mod_eq_of_lt hi1
    simp only [hmod] at he_eq
    have hj_ne_i : j ≠ i := fun hEq ↦ hu_not_e (by
      have hcji : C0[j]'hj = C0[i]'hi := by congr 1
      rw [he_eq, ← hu_eq, hcji]; exact Sym2.mem_mk_left _ _)
    have hj_ne_i1 : j ≠ i + 1 := fun hEq ↦ hu_not_e (by
      have hcji1 : C0[j]'hj = C0[i + 1]'hi1 := by congr 1
      rw [he_eq, ← hu_eq, hcji1]; exact Sym2.mem_mk_right _ _)
    by_cases hlt : i + 1 < j
    · exact hbuild C0 hCG0 hC0_mem hC0_edges i j hi1 hj hC0_0 he_eq hu_eq hlt
    · -- `0 < j < i`: in `C1`, `e` sits at `(n - (i + 1), n - i)` and `u` sits at `n - j > n - i`.
      have hji : j < i := by omega
      have he1 : e = s(C1[C0.length - (i + 1)]'(by omega),
          C1[C0.length - (i + 1) + 1]'(by omega)) := by
        rw [he_eq, hC1_get (C0.length - (i + 1)) (by omega),
          hC1_get (C0.length - (i + 1) + 1) (by omega)]
        have h1 : C0.length - (i + 1) ≠ 0 := by omega
        have h2 : C0.length - (i + 1) + 1 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceDIte]
        have ha : C0[C0.length - (C0.length - (i + 1))]'(by omega) = C0[i + 1]'hi1 := by
          congr 1; omega
        have hb : C0[C0.length - (C0.length - (i + 1) + 1)]'(by omega) = C0[i]'hi := by
          congr 1; omega
        rw [ha, hb, Sym2.eq_swap]
      have hr_eq : C1[C0.length - j]'(by omega) = u := by
        rw [hC1_get (C0.length - j) (by omega)]
        have hne0 : C0.length - j ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        have hidx : C0.length - (C0.length - j) = j := by omega
        simpa only [hidx] using hu_eq
      exact hbuild C1 hCG1 hC1_mem hC1_edges (C0.length - (i + 1)) (C0.length - j)
        (by omega) (by omega) hC1_0 he1 hr_eq (by omega)

end CanonicalSplit

/-! ### 2. Block Excursion Excision and Outer-Arc Block Lemma (Lemma A) -/

section OuterBlockLemma

variable {V : Type*}

/-- Any walk starting inside `S` and ending outside `S` has a suffix starting at its last vertex
in `S` whose remaining vertices all lie outside `S`. -/
lemma exists_last_mem_suffix {G : SimpleGraph V} (S : Set V) {a b : V}
    (q : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ (d : V) (q' : G.Walk d b),
      d ∈ S ∧ (∀ z ∈ q'.support, z ∈ q.support) ∧
      (∀ z ∈ q'.support, z ≠ d → z ∉ S) ∧
      ∃ (w : V) (hdw : G.Adj d w) (q'' : G.Walk w b), q' = Walk.cons hdw q'' ∧ w ∉ S := by
  classical
  suffices haux : ∀ (n : ℕ) {a0 : V} (g : G.Walk a0 b), g.length ≤ n → a0 ∈ S →
      ∃ (d : V) (r : G.Walk d b),
        d ∈ S ∧ (∀ z ∈ r.support, z ∈ g.support) ∧
        (∀ z ∈ r.support, z ≠ d → z ∉ S) ∧
        ∃ (w : V) (hdw : G.Adj d w) (r'' : G.Walk w b), r = Walk.cons hdw r'' ∧ w ∉ S from
    haux q.length q le_rfl ha
  intro n
  induction n with
  | zero =>
    intro a0 g hlen ha0
    cases g with
    | nil => exact (hb ha0).elim
    | cons _ _ => simp at hlen
  | succ m ihm =>
    intro a0 g hlen ha0
    cases g with
    | nil => exact (hb ha0).elim
    | cons hxy0 g' =>
      rename_i y0
      by_cases hhit' : ∃ z ∈ g'.support, z ∈ S
      · obtain ⟨z0, hz0, hz0S⟩ := hhit'
        have hdrop_len : (g'.dropUntil z0 hz0).length ≤ m := by
          have h1 := g'.length_dropUntil_le_length hz0
          simp only [Walk.length_cons] at hlen
          omega
        obtain ⟨d, r, hdS, hr_sub, hr_out, w, hdw, r'', hr_eq, hwS⟩ :=
          ihm (g'.dropUntil z0 hz0) hdrop_len hz0S
        exact ⟨d, r, hdS, fun z hz ↦ List.mem_cons_of_mem a0
          (g'.support_dropUntil_subset_support hz0 (hr_sub z hz)),
          hr_out, w, hdw, r'', hr_eq, hwS⟩
      · push Not at hhit'
        exact ⟨a0, Walk.cons hxy0 g', ha0, fun _ hz ↦ hz, fun z hz hzx ↦
          hhit' z ((List.mem_cons.mp hz).resolve_left hzx),
          y0, hxy0, g', rfl, hhit' y0 g'.start_mem_support⟩

/-- **Block excursion excision**: if `B` is a block of `H` and `q : H.Walk x y` starts and ends in
`B`, then there exists a walk `r : H.Walk x y` staying entirely inside `B` whose vertex support
is a subset of `q.support`. -/
theorem IsBlock.exists_walk_inside_of_walk {H : SimpleGraph V} {B : Set V} (hB : H.IsBlock B)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (q : H.Walk x y) :
    ∃ r : H.Walk x y, ∀ z ∈ r.support, z ∈ B ∧ z ∈ q.support := by
  classical
  suffices h : ∀ (n : ℕ) {a : V} (g : H.Walk a y), g.length ≤ n → a ∈ B →
      ∃ r : H.Walk a y, ∀ z ∈ r.support, z ∈ B ∧ z ∈ g.support from h q.length q le_rfl hx
  intro n
  induction n with
  | zero =>
    intro a g hlen ha
    cases g with
    | nil =>
      exact ⟨Walk.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact ⟨hz ▸ ha, by simp [hz]⟩⟩
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro a g hlen ha
    cases g with
    | nil =>
      exact ⟨Walk.nil, fun z hz ↦ by
        simp only [Walk.support_nil, List.mem_singleton] at hz; exact ⟨hz ▸ ha, by simp [hz]⟩⟩
    | cons h12 g' =>
      rename_i a2
      simp only [Walk.length_cons] at hlen
      by_cases ha2 : a2 ∈ B
      · obtain ⟨r', hr'⟩ := ih g' (by omega) ha2
        refine ⟨Walk.cons h12 r', fun z hz ↦ ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨ha, List.mem_cons_self⟩
        · exact ⟨(hr' z hz').1, List.mem_cons_of_mem a (hr' z hz').2⟩
      · -- Find the first vertex `b ∈ B` on `g'` (exists since `y ∈ B`).
        have hex_first : ∀ {u y0 : V} (w : H.Walk u y0), u ∉ B → y0 ∈ B →
            ∃ (b : V) (w1 : H.Walk u b) (w2 : H.Walk b y0),
              b ∈ B ∧ w = w1.append w2 ∧
              (∀ z ∈ w1.support, z ≠ b → z ∉ B) := by
          intro u y0 w
          induction w with
          | nil => intro hu hy0; exact (hu hy0).elim
          | @cons u1 u2 y1 hu12 w' ihw =>
            intro hu1 hy1
            by_cases hu2 : u2 ∈ B
            · exact ⟨u2, Walk.cons hu12 Walk.nil, w', hu2, rfl, fun z hz hzu2 ↦ by
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at hz
                exact (hz.resolve_right hzu2) ▸ hu1⟩
            · obtain ⟨b, w1, w2, hbB, hw_eq, hw1_out⟩ := ihw hu2 hy1
              refine ⟨b, Walk.cons hu12 w1, w2, hbB, by rw [hw_eq]; rfl, fun z hz hzb ↦ ?_⟩
              rcases List.mem_cons.mp hz with rfl | hz'
              · exact hu1
              · exact hw1_out z hz' hzb
        obtain ⟨b, w1, w2, hbB, hg'_eq, hw1_out⟩ := hex_first g' ha2 hy
        -- The path `(Walk.cons h12 w1).bypass` from `a ∈ B` to `b ∈ B` has all internal vertices
        -- outside `B`, so `no_external_path_of_isBlock` forces `b = a`!
        let exc : H.Walk a b := Walk.cons h12 w1
        let excP : H.Walk a b := exc.bypass
        have hb_eq : b = a := by
          by_contra hba
          have hexcP_path : excP.IsPath := exc.bypass_isPath
          have hexcP_int : ∀ z ∈ excP.support, z ≠ a → z ≠ b → z ∉ B := fun z hz hza hzb ↦ by
            have hz_exc := exc.support_bypass_subset_support hz
            rcases List.mem_cons.mp hz_exc with h1 | h2
            · exact (hza h1).elim
            · exact hw1_out z h2 hzb
          have hexcP_len2 : 2 ≤ excP.length := by
            cases hP0 : excP with
            | nil => exact (hba rfl).elim
            | @cons _ w0 _ h_aw0 q0 =>
              cases q0 with
              | nil =>
                -- Single edge `s(a, b) ∈ excP.edges ⊆ exc.edges`: impossible since `exc` starts
                -- `a - a2` (`a2 ∉ B`) and every edge of `w1` has an endpoint outside `B`!
                have he_mem : s(a, b) ∈ exc.edges :=
                  exc.edges_bypass_subset_edges (by change s(a, b) ∈ excP.edges; rw [hP0]; simp)
                rw [Walk.edges_cons, List.mem_cons] at he_mem
                rcases he_mem with hEq | he_w1
                · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
                  · exact (ha2 (h2 ▸ hbB)).elim
                  · exact (ha2 (h1 ▸ ha)).elim
                · have ha_w1 : a ∈ w1.support := w1.fst_mem_support_of_mem_edges he_w1
                  exact (hw1_out a ha_w1 (Ne.symm hba) ha).elim
              | cons _ _ => simp
          exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB ha hbB excP hexcP_path
            hexcP_len2 hexcP_int
        subst b
        have hw2_len : w2.length ≤ m := by
          have hw1_pos : 1 ≤ w1.length := by
            cases w1 with
            | nil => exact (ha2 ha).elim
            | cons _ _ => simp
          have hg'_len : g'.length = w1.length + w2.length := by rw [hg'_eq, Walk.length_append]
          omega
        obtain ⟨r, hr⟩ := ih w2 hw2_len ha
        refine ⟨r, fun z hz ↦ ⟨(hr z hz).1, List.mem_cons_of_mem a ?_⟩⟩
        rw [hg'_eq]
        exact (Walk.mem_support_append_iff w1 w2).mpr (Or.inr (hr z hz).2)

/-- A component `compOf G S w` disjoint from `L₁` outside a block `B` of `H = G - L₁` has at most
one attachment in `B` (by `no_external_path_of_isBlock`). -/
lemma ncard_attach_block_le_one_of_notMem {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {S : Set V} (hL1_sub : ∀ z ∈ L₁, z ∈ S) {w : V}
    (hdisjB : ∀ y ∈ compOf G S w, ∀ h : y ∉ L₁, (⟨y, h⟩ : ({t : V | t ∉ L₁} : Set V)) ∉ B) :
    (attachOf G S w ∩ (Subtype.val '' B)).ncard ≤ 1 := by
  classical
  let V_H : Set V := {t : V | t ∉ L₁}
  let H : SimpleGraph V_H := G.induce V_H
  have hss : (attachOf G S w ∩ (Subtype.val '' B)).Subsingleton := by
    intro a ha b hb
    by_contra hab
    obtain ⟨⟨haS, y₁, hy₁, hay₁⟩, ⟨a', ha'B, rfl⟩⟩ := ha
    obtain ⟨⟨hbS, y₂, hy₂, hby₂⟩, ⟨b', hb'B, rfl⟩⟩ := hb
    have hy₁_in : y₂ ∈ compOf G S y₁ := mem_compOf_trans (mem_compOf_symm hy₁) hy₂
    obtain ⟨q, hq⟩ := hy₁_in
    have hq_VH : ∀ z ∈ q.support, z ∈ V_H := fun z hz hzL ↦ hq z hz (hL1_sub z hzL)
    let qH : H.Walk ⟨y₁, hq_VH y₁ q.start_mem_support⟩ ⟨y₂, hq_VH y₂ q.end_mem_support⟩ :=
      q.induce V_H hq_VH
    let fullH : H.Walk a' b' :=
      Walk.cons (show H.Adj a' ⟨y₁, hq_VH y₁ q.start_mem_support⟩ from hay₁)
        (qH.concat (show H.Adj ⟨y₂, hq_VH y₂ q.end_mem_support⟩ b' from hby₂.symm))
    let pH : H.Walk a' b' := fullH.bypass
    have hpH_path : pH.IsPath := fullH.bypass_isPath
    have hpH_int : ∀ z ∈ pH.support, z ≠ a' → z ≠ b' → z ∉ B := fun z hz hza hzb ↦ by
      have hz_full := fullH.support_bypass_subset_support hz
      simp only [fullH, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at hz_full
      rcases hz_full with rfl | hz_q | rfl
      · exact (hza rfl).elim
      · have hz_q' : z.1 ∈ q.support := val_mem_support_of_induce hz_q
        have hz_comp : z.1 ∈ compOf G S w :=
          mem_compOf_trans hy₁ ⟨q.takeUntil z.1 hz_q', fun t ht ↦
            hq t (q.support_takeUntil_subset_support hz_q' ht)⟩
        exact hdisjB z.1 hz_comp z.2
      · exact (hzb rfl).elim
    have hpH_len2 : 2 ≤ pH.length := by
      cases hP0 : pH with
      | nil => exact (hab rfl).elim
      | @cons _ c _ hac r =>
        cases r with
        | nil =>
          have he_mem : s(a', b') ∈ fullH.edges :=
            fullH.edges_bypass_subset_edges (by change s(a', b') ∈ pH.edges; rw [hP0]; simp)
          simp only [fullH, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
            List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at he_mem
          rcases he_mem with hEq | hmem_q | hEq
          · rcases Sym2.eq_iff.mp hEq with ⟨-, h2⟩ | ⟨h1, -⟩
            · exact (hdisjB y₁ hy₁ (hq_VH y₁ q.start_mem_support) (h2 ▸ hb'B)).elim
            · exact (hdisjB y₁ hy₁ (hq_VH y₁ q.start_mem_support) (h1 ▸ ha'B)).elim
          · have ha_q : a'.1 ∈ q.support :=
              val_mem_support_of_induce (qH.fst_mem_support_of_mem_edges hmem_q)
            exact (hq a'.1 ha_q haS).elim
          · rcases Sym2.eq_iff.mp hEq with ⟨h1, -⟩ | ⟨-, h2⟩
            · exact (hdisjB y₂ hy₂ (hq_VH y₂ q.end_mem_support) (h1 ▸ ha'B)).elim
            · exact (hdisjB y₂ hy₂ (hq_VH y₂ q.end_mem_support) (h2 ▸ hb'B)).elim
        | cons _ _ => simp
    exact PaperLib.SimpleGraph.no_external_path_of_isBlock hB ha'B hb'B pH hpH_path hpH_len2 hpH_int
  exact (Set.ncard_le_one_iff hss.finite).mpr fun ha hb ↦ hss ha hb

/-- **Lemma A (Outer-arc single-block theorem)**: in a circuit graph `(G, ν, γ, C)` with canonical
outer split `C = L₁ ++ L₂` (`e = s(L₁.getLast, L₂.head)`, `2 ≤ L₂.length`), if `G` admits NO
`(v, e)`-separating set, then the entire arc `L₂` lies inside a single block `B` of
`H = G.induce {w | w ∉ L₁}`, and every vertex outside `B_V = Subtype.val '' B` reaches `v` in
`G` avoiding `B_V`. -/
theorem exists_outerBlock_of_no_veSep [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C)
    (hL1 : L₁ ≠ []) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {v : V} (hv : L₁.head hL1 = v)
    {e : Sym2 V} (he : e = s(L₁.getLast hL1, L₂.head hL2))
    (hL2_len : 2 ≤ L₂.length)
    (hno_sep : ∀ (x y : V) (pL pR : G.Walk x y) (V₂ : Set V),
      ¬ IsVESeparatingSet G C v e x y pL pR V₂) :
    let V_H : Set V := {w : V | w ∉ L₁}
    ∃ B : Set V_H,
      (G.induce V_H).IsBlock B ∧
      (∀ z ∈ L₂, z ∈ Subtype.val '' B) ∧
      (∀ x : V, x ∉ Subtype.val '' B →
        ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ Subtype.val '' B) := by
  classical
  let V_H : Set V := {w : V | w ∉ L₁}
  let H : SimpleGraph V_H := G.induce V_H
  have hC_nd : C.Nodup := hCG.outer.cycle.1
  have hL12_nd := List.nodup_append.mp (hC_eq ▸ hC_nd)
  have hL2_VH : ∀ z ∈ L₂, z ∈ V_H := fun z hz hz1 ↦ hL12_nd.2.2 z hz1 z hz rfl
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hL1_pos : 0 < L₁.length := List.length_pos_iff.mpr hL1
  have hC_L1 : ∀ (i : ℕ) (hi : i < L₁.length), C[i]'(by omega) = L₁[i]'hi := fun i hi ↦ by
    simp [hC_eq, List.getElem_append_left hi]
  have hC_L2 : ∀ (k : ℕ) (hk : k < L₂.length), C[L₁.length + k]'(by omega) = L₂[k]'hk :=
    fun k hk ↦ by simp [hC_eq, List.getElem_append_right (Nat.le_add_right _ _)]
  have hL2_chain : IsAdjChain G L₂ := fun k hk ↦ by
    have hadj := hCG.outer.cycle.2.2 (L₁.length + k) (by omega)
    have hmod : (L₁.length + k + 1) % C.length = L₁.length + (k + 1) := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hmod, hC_L2 k (by omega), hC_L2 (k + 1) hk] at hadj
    exact hadj
  have hL1_chain : IsAdjChain G L₁ := fun i hi ↦ by
    have hadj := hCG.outer.cycle.2.2 i (by omega)
    have hmod : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod, hC_L1 i (by omega), hC_L1 (i + 1) hi] at hadj
    exact hadj
  -- Key step: no interior vertex `L₂[k]` (`0 < k < L₂.length - 1`) separates `L₂[0]` from `L₂[k+1]`
  -- in `H`, otherwise we construct a `(v, e)`-separating set `{w, L₂[k]}`!
  have hno_cut : ∀ (k : ℕ) (hk0 : 0 < k) (hk1 : k + 1 < L₂.length),
      ∃ q : H.Walk ⟨L₂[0]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
        ⟨L₂[k + 1]'hk1, hL2_VH _ (List.getElem_mem _)⟩,
        (⟨L₂[k]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ : V_H) ∉ q.support := by
    intro k hk0 hk1
    by_contra hsep_H
    push Not at hsep_H
    let v₁ : V := L₂[0]'(by omega)
    let v₀ : V := L₁.getLast hL1
    let z : V := L₂[k]'(by omega)
    let v₂ : V := L₂.getLast hL2
    let S_cut : Set V := {t : V | t ∈ L₁} ∪ {z}
    let H₁ : Set V := compOf G S_cut v₁
    have hv₁_notS : v₁ ∉ S_cut := by
      rintro (h1 | h2)
      · exact hL2_VH v₁ (List.getElem_mem _) h1
      · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
        have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k, by omega⟩) h2)
        simp at this; omega
    have hv₀_v₁ : G.Adj v₀ v₁ := by
      have hadj := hCG.outer.cycle.2.2 (L₁.length - 1) (by omega)
      have hmod : (L₁.length - 1 + 1) % C.length = L₁.length := by
        rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
      have h1 : C[L₁.length - 1]'(by omega) = v₀ := by
        rw [hC_L1 (L₁.length - 1) (by omega), ← List.getLast_eq_getElem hL1]
      have h2 : C[L₁.length]'(by omega) = v₁ := by
        simpa only [add_zero] using hC_L2 0 (by omega)
      simpa only [hmod, h1, h2] using hadj
    -- Minimum index `m < L₁.length` such that `L₁[m]` is adjacent to `H₁`.
    have hex_m : ∃ m : ℕ, ∃ hm : m < L₁.length, L₁[m]'hm ∈ attachOf G S_cut v₁ := by
      refine ⟨L₁.length - 1, by omega, Or.inl (List.getElem_mem _), v₁,
        self_mem_compOf hv₁_notS, ?_⟩
      rwa [← List.getLast_eq_getElem hL1]
    let m : ℕ := Nat.find hex_m
    have hm_spec : ∃ hm : m < L₁.length, L₁[m]'hm ∈ attachOf G S_cut v₁ := Nat.find_spec hex_m
    obtain ⟨hm_lt, hm_att⟩ := hm_spec
    have hm_min : ∀ j (hj : j < L₁.length), L₁[j]'hj ∈ attachOf G S_cut v₁ → m ≤ j :=
      fun j hj hja ↦ Nat.find_min' hex_m ⟨hj, hja⟩
    let w : V := L₁[m]'hm_lt
    -- Build walk `W_wz : G.Walk w z` with all internal vertices in `H₁`.
    have hL2_pre_in_H1 : ∀ (t : ℕ) (ht : t < k), L₂[t]'(by omega) ∈ H₁ := by
      intro t ht
      induction t with
      | zero => exact self_mem_compOf hv₁_notS
      | succ s ihs =>
        have hs : L₂[s]'(by omega) ∈ H₁ := ihs (by omega)
        have hs_notS : L₂[s + 1]'(by omega) ∉ S_cut := by
          rintro (h1 | h2)
          · exact hL2_VH _ (List.getElem_mem _) h1
          · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
            have := congrArg Fin.val (hinj (a₁ := ⟨s + 1, by omega⟩) (a₂ := ⟨k, by omega⟩) h2)
            simp at this; omega
        exact mem_compOf_of_adj hs (hL2_chain s (by omega)) hs_notS
    obtain ⟨-, h_w, hh_w_H1, h_adj_w⟩ := hm_att
    have h_k1_H1 : L₂[k - 1]'(by omega) ∈ H₁ := hL2_pre_in_H1 (k - 1) (by omega)
    have h_k1_z : G.Adj (L₂[k - 1]'(by omega)) z := by
      have h := hL2_chain (k - 1) (by omega)
      have hidx : k - 1 + 1 = k := by omega
      simpa only [hidx] using h
    obtain ⟨q_H1, hq_H1⟩ := mem_compOf_trans (mem_compOf_symm hh_w_H1) h_k1_H1
    let W_wz : G.Walk w z := Walk.cons h_adj_w (q_H1.concat h_k1_z)
    have hW_sub : ∀ t ∈ W_wz.support, t = w ∨ t = z ∨ t ∈ H₁ := fun t ht ↦ by
      simp only [W_wz, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.not_mem_nil, or_false] at ht
      rcases ht with htw | ht1 | htz
      · exact Or.inl htw
      · right; right
        exact mem_compOf_trans hh_w_H1 ⟨q_H1.takeUntil t ht1, fun s hs ↦
          hq_H1 s (q_H1.support_takeUntil_subset_support ht1 hs)⟩
      · exact Or.inr (Or.inl htz)
    -- Every `L₂[t]` with `k < t < L₂.length` is NOT in `H₁`
    -- (since `z` separates `v₁` from `L₂[k+1]`).
    have hL2_post_not_H1 : ∀ (t : ℕ) (htk : k < t) (ht : t < L₂.length), L₂[t]'ht ∉ H₁ := by
      intro t htk ht ⟨q, hq⟩
      -- Walk along `L₂` from `L₂[t]` back to `L₂[k+1]` avoiding `L₁ ∪ {z}`.
      have hback : ∀ (s : ℕ) (hs : k + 1 ≤ s) (hsl : s < L₂.length),
          ∃ g : G.Walk (L₂[s]'hsl) (L₂[k + 1]'hk1), ∀ x ∈ g.support, x ∉ S_cut := by
        intro s
        induction s with
        | zero => intro hs; omega
        | succ r ihr =>
          intro hs hsl
          by_cases hr : r = k
          · subst hr
            refine ⟨Walk.nil, fun x hx ↦ ?_⟩
            simp only [Walk.support_nil, List.mem_singleton] at hx
            subst hx
            rintro (h1 | h2)
            · exact hL2_VH _ (List.getElem_mem _) h1
            · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
              have := congrArg Fin.val (hinj (a₁ := ⟨r + 1, hsl⟩) (a₂ := ⟨r, by omega⟩) h2)
              simp at this
          · obtain ⟨g', hg'⟩ := ihr (by omega) (by omega)
            have hnotS : L₂[r + 1]'hsl ∉ S_cut := by
              rintro (h1 | h2)
              · exact hL2_VH _ (List.getElem_mem _) h1
              · have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
                have := congrArg Fin.val (hinj (a₁ := ⟨r + 1, hsl⟩) (a₂ := ⟨k, by omega⟩) h2)
                simp at this; omega
            refine ⟨Walk.cons (hL2_chain r (by omega)).symm g', fun x hx ↦ ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hnotS
            · exact hg' x hx'
      obtain ⟨g, hg⟩ := hback t (by omega) ht
      let qtot : G.Walk v₁ (L₂[k + 1]'hk1) := q.append g
      have hqtot_notS : ∀ x ∈ qtot.support, x ∉ S_cut := fun x hx ↦
        ((Walk.mem_support_append_iff q g).mp hx).elim (hq x) (hg x)
      let qH : H.Walk ⟨v₁, hL2_VH _ (List.getElem_mem _)⟩
          ⟨L₂[k + 1]'hk1, hL2_VH _ (List.getElem_mem _)⟩ :=
        qtot.induce V_H fun x hx hx1 ↦ hqtot_notS x hx (Or.inl hx1)
      have hz_mem := hsep_H qH
      exact hqtot_notS z (val_mem_support_of_induce hz_mem) (Or.inr rfl)
    -- Split `C` at `w = C[m]` and `z = C[L₁.length + k]`.
    have hwC : w ∈ C := by
      dsimp only [w]; rw [← hC_L1 m hm_lt]; exact List.getElem_mem (by omega)
    have hzC : z ∈ C := by
      dsimp only [z]; rw [← hC_L2 k (by omega)]; exact List.getElem_mem (by omega)
    have hwz : w ≠ z := fun hEq ↦ hL2_VH z (List.getElem_mem _) (hEq ▸ List.getElem_mem hm_lt)
    -- Construct the two arcs `pL` (`C[m..L₁.length+k]`) and `pR` (complementary arc `w -> z`).
    let listL : List V := (C.drop m).take (L₁.length + k - m + 1)
    let listR : List V := (C.drop (L₁.length + k) ++ C.take (m + 1)).reverse
    -- Simpler: use `IsSimpleCycle.split_at` on `C` rotated by `m`!
    let C_m := C.rotate m
    have hC_m : IsSimpleCycle G C_m := hCG.outer.cycle.rotate m
    have hCm_len : C_m.length = C.length := List.length_rotate C m
    have hk_rot_pos : 0 < L₁.length + k - m := by omega
    have hk_rot_lt : L₁.length + k - m < C_m.length := by omega
    obtain ⟨pL0, pR0, hpL0, hpR0, hpL0_supp, hpR0_supp, hinter0, hcovV0, hcovE0, hdisjE0⟩ :=
      hC_m.split_at_zero_k hk_rot_pos hk_rot_lt
    have hCm0 : C_m[0]'(by omega) = w := by
      simp only [C_m, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt (by omega : m < C.length),
        hC_L1 m hm_lt, w]
    have hCmk : C_m[L₁.length + k - m]'hk_rot_lt = z := by
      simp only [C_m, List.getElem_rotate]
      have hmod : (L₁.length + k - m + m) % C.length = L₁.length + k := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt (by omega)]
      simp only [hmod, hC_L2 k (by omega), z]
    let pL : G.Walk w z := pL0.copy hCm0 hCmk
    let pR : G.Walk w z := pR0.copy hCm0 hCmk
    have hpL_idx : ∀ t : V, t ∈ pL.support ↔
        ∃ r : ℕ, m ≤ r ∧ r ≤ L₁.length + k ∧ ∃ hr : r < C.length, C[r]'hr = t := fun t ↦ by
      simp only [pL, Walk.support_copy, hpL0_supp, List.mem_iff_getElem, List.length_take,
        List.getElem_take, C_m, List.getElem_rotate, hCm_len]
      constructor
      · rintro ⟨s, hs, hst⟩
        have hs' : s ≤ L₁.length + k - m := by omega
        refine ⟨s + m, by omega, by omega, by omega, ?_⟩
        simpa only [Nat.mod_eq_of_lt (by omega : s + m < C.length)] using hst
      · rintro ⟨r, hmr, hrk, hr, hrt⟩
        refine ⟨r - m, by omega, ?_⟩
        have hidx : (r - m + m) % C.length = r := by
          rw [Nat.sub_add_cancel hmr, Nat.mod_eq_of_lt hr]
        simpa only [hidx] using hrt
    have hpR_idx : ∀ t : V, t ∈ pR.support ↔
        (∃ r : ℕ, r ≤ m ∧ ∃ hr : r < C.length, C[r]'hr = t) ∨
        (∃ r : ℕ, L₁.length + k ≤ r ∧ ∃ hr : r < C.length, C[r]'hr = t) := fun t ↦ by
      have hcov : ∀ x, x ∈ C ↔ x ∈ pL.support ∨ x ∈ pR.support := fun x ↦ by
        simp only [pL, pR, Walk.support_copy, ← hcovV0 x, C_m, List.mem_rotate]
      have hinter : ∀ x, x ∈ pL.support → x ∈ pR.support → x = w ∨ x = z := fun x h1 h2 ↦ by
        rw [Walk.support_copy] at h1 h2
        simpa only [hCm0, hCmk] using hinter0 x h1 h2
      constructor
      · intro htR
        have htC : t ∈ C := (hcov t).mpr (Or.inr htR)
        obtain ⟨r, hr, hrt⟩ := List.mem_iff_getElem.mp htC
        by_cases h1 : r ≤ m
        · exact Or.inl ⟨r, h1, hr, hrt⟩
        · by_cases h2 : L₁.length + k ≤ r
          · exact Or.inr ⟨r, h2, hr, hrt⟩
          · exfalso
            have htL : t ∈ pL.support := (hpL_idx t).mpr ⟨r, by omega, by omega, hr, hrt⟩
            have hinj := List.nodup_iff_injective_getElem.mp hC_nd
            rcases hinter t htL htR with rfl | rfl
            · have hEq := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨m, by omega⟩)
                (hrt.trans (hC_L1 m hm_lt).symm))
              simp at hEq; omega
            · have hEq := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨L₁.length + k, by omega⟩)
                (hrt.trans (hC_L2 k (by omega)).symm))
              simp at hEq; omega
      · rintro (⟨r, hrm, hr, rfl⟩ | ⟨r, hkr, hr, rfl⟩)
        · by_cases hrm' : r = m
          · subst hrm'; rw [hC_L1 m hm_lt]; exact pR.start_mem_support
          · refine ((hcov _).mp (List.getElem_mem hr)).resolve_left fun hL ↦ ?_
            obtain ⟨r', hr'm, -, hr', hEq⟩ := (hpL_idx _).mp hL
            have hinj := List.nodup_iff_injective_getElem.mp hC_nd
            have := congrArg Fin.val (hinj (a₁ := ⟨r', hr'⟩) (a₂ := ⟨r, hr⟩) hEq)
            simp at this; omega
        · by_cases hkr' : r = L₁.length + k
          · subst hkr'; rw [hC_L2 k (by omega)]; exact pR.end_mem_support
          · refine ((hcov _).mp (List.getElem_mem hr)).resolve_left fun hL ↦ ?_
            obtain ⟨r', -, hr'k, hr', hEq⟩ := (hpL_idx _).mp hL
            have hinj := List.nodup_iff_injective_getElem.mp hC_nd
            have := congrArg Fin.val (hinj (a₁ := ⟨r', hr'⟩) (a₂ := ⟨r, hr⟩) hEq)
            simp at this; omega
    -- Define `V₂` as the complement of vertices reaching `R_int = pR \ {w, z}` in `G - {w, z}`!
    let R_int : Set V := {c : V | c ∈ pR.support ∧ c ≠ w ∧ c ≠ z}
    let U₁ : Set V := {t : V | ∃ c ∈ R_int, t ∈ compOf G ({w, z} : Set V) c}
    let V₂ : Set V := U₁ᶜ
    -- Crucial alternating-crossing verification: `pL.support ⊆ V₂`!
    have hpL_sub : ∀ a ∈ pL.support, a ∈ V₂ := by
      intro a haL ⟨c, ⟨hcR, hcw, hcz⟩, ha_comp⟩
      by_cases haw : a = w
      · exact (notMem_of_mem_compOf ha_comp).2 (haw ▸ Or.inl rfl)
      by_cases haz : a = z
      · exact (notMem_of_mem_compOf ha_comp).2 (haz ▸ Or.inr rfl)
      let M_side : Set V := H₁ ∪ {t : V | ∃ j : ℕ, m < j ∧ ∃ hj : j < L₁.length, L₁[j]'hj = t}
      have ha_M : a ∈ M_side := by
        obtain ⟨r, hmr, hrk, hr, hrt⟩ := (hpL_idx a).mp haL
        have hrm : m < r := by
          by_contra h; have hEq : r = m := by omega
          subst hEq; exact haw (hrt.symm.trans (hC_L1 m hm_lt))
        have hrk' : r < L₁.length + k := by
          by_contra h; have hEq : r = L₁.length + k := by omega
          subst hEq; exact haz (hrt.symm.trans (hC_L2 k (by omega)))
        by_cases hr1 : r < L₁.length
        · exact Or.inr ⟨r, hrm, hr1, (hC_L1 r hr1).symm.trans hrt⟩
        · left
          have ht_eq : L₂[r - L₁.length]'(by omega) = a := by
            rw [← hC_L2 (r - L₁.length) (by omega)]
            have hidx : L₁.length + (r - L₁.length) = r := by omega
            simpa only [hidx] using hrt
          exact ht_eq ▸ hL2_pre_in_H1 (r - L₁.length) (by omega)
      have hc_not_M : c ∉ M_side := by
        rcases (hpR_idx c).mp hcR with ⟨r, hrm, hr, hrt⟩ | ⟨r, hkr, hr, hrt⟩
        · have hrm' : r < m := by
            by_contra h; have hEq : r = m := by omega
            subst hEq; exact hcw (hrt.symm.trans (hC_L1 m hm_lt))
          rintro (hcH | ⟨j, hmj, hj, hjc⟩)
          · have hc_L1 : c ∈ L₁ := by
              rw [← hrt, hC_L1 r (by omega)]; exact List.getElem_mem _
            exact (notMem_of_mem_compOf hcH).2 (Or.inl hc_L1)
          · have hinj := List.nodup_iff_injective_getElem.mp hC_nd
            have hEq := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨j, by omega⟩)
              (hrt.trans (hjc.symm.trans (hC_L1 j hj).symm)))
            simp at hEq; omega
        · have hkr' : L₁.length + k < r := by
            by_contra h; have hEq : r = L₁.length + k := by omega
            subst hEq; exact hcz (hrt.symm.trans (hC_L2 k (by omega)))
          rintro (hcH | ⟨j, -, hj, hjc⟩)
          · have hc_L2 : L₂[r - L₁.length]'(by omega) = c := by
              rw [← hC_L2 (r - L₁.length) (by omega)]
              have hidx : L₁.length + (r - L₁.length) = r := by omega
              simpa only [hidx] using hrt
            exact hL2_post_not_H1 (r - L₁.length) (by omega) (by omega) (hc_L2 ▸ hcH)
          · have hinj := List.nodup_iff_injective_getElem.mp hC_nd
            have hEq := congrArg Fin.val (hinj (a₁ := ⟨r, hr⟩) (a₂ := ⟨j, by omega⟩)
              (hrt.trans (hjc.symm.trans (hC_L1 j hj).symm)))
            simp at hEq; omega
      obtain ⟨q, hq⟩ := mem_compOf_symm ha_comp
      obtain ⟨d, q', hdM, hq'_sub, hq'_out, b0, hdb0, q'', hq'_eq, hb0_notM⟩ :=
        exists_last_mem_suffix M_side q ha_M hc_not_M
      have hq'_not_wz : ∀ t ∈ q'.support, t ≠ w ∧ t ≠ z := fun t ht ↦ by
        have hnot := hq t (hq'_sub t ht)
        exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
      -- `d` cannot lie in `H₁`, otherwise `b0` is a neighbor of `H₁` in `L₁[j]` with `j > m`!
      have hd_notH1 : d ∉ H₁ := fun hdH1 ↦ by
        have hb0_wz := hq'_not_wz b0 (by rw [hq'_eq]; simp)
        have hb0_S : b0 ∈ S_cut := by
          by_contra hb0_notS
          exact hb0_notM (Or.inl (mem_compOf_of_adj hdH1 hdb0 hb0_notS))
        have hb0_L1 : b0 ∈ L₁ := hb0_S.resolve_right hb0_wz.2
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb0_L1
        have hmj : m ≤ j := hm_min j hj ⟨Or.inl (List.getElem_mem hj), d, hdH1, hdb0.symm⟩
        have hjm : j ≠ m := fun hEq ↦ hb0_wz.1 (by subst hEq; rfl)
        exact hb0_notM (Or.inr ⟨j, by omega, hj, rfl⟩)
      obtain ⟨j, hmj, hj, hjd⟩ := hdM.resolve_left hd_notH1
      -- Now `q'` is completely disjoint from `H₁ ∪ {w, z}` (which contains `W_wz.support`)!
      have hdisj_q'_W : ∀ t ∈ q'.support, t ∉ W_wz.support := fun t ht htW ↦ by
        rcases hW_sub t htW with rfl | rfl | htH1
        · exact (hq'_not_wz w ht).1 rfl
        · exact (hq'_not_wz z ht).2 rfl
        · by_cases htd : t = d
          · exact hd_notH1 (htd ▸ htH1)
          · exact hq'_out t ht htd (Or.inl htH1)
      -- Apply `exists_mem_support_of_alternating` to `q'` (`C[j] -> c`) and
      -- `W_wz` (`C[m] -> C[L₁.length+k]`).
      rcases (hpR_idx c).mp hcR with ⟨r, hrm, hr, hrt⟩ | ⟨r, hkr, hr, hrt⟩
      · have hrm' : r < m := by
          by_contra h; have hEq : r = m := by omega
          subst hEq; exact hcw (hrt.symm.trans (hC_L1 m hm_lt))
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := r) (j := m) (k := j) (l := L₁.length + k) hrm' hmj (by omega) (by omega)
          (q'.reverse.copy hrt.symm (hjd.symm.trans (hC_L1 j hj).symm))
          (W_wz.copy (hC_L1 m hm_lt).symm (hC_L2 k (by omega)).symm)
        obtain ⟨t, ht1, ht2⟩ := hcross
        simp only [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at ht1 ht2
        exact hdisj_q'_W t ht1 ht2
      · have hkr' : L₁.length + k < r := by
          by_contra h; have hEq : r = L₁.length + k := by omega
          subst hEq; exact hcz (hrt.symm.trans (hC_L2 k (by omega)))
        have hcross := hCG.outer.exists_mem_support_of_alternating
          (i := m) (j := j) (k := L₁.length + k) (l := r) hmj (by omega) hkr' hr
          (W_wz.copy (hC_L1 m hm_lt).symm (hC_L2 k (by omega)).symm)
          (q'.copy (hjd.symm.trans (hC_L1 j hj).symm) hrt.symm)
        obtain ⟨t, ht1, ht2⟩ := hcross
        simp only [Walk.support_copy] at ht1 ht2
        exact hdisj_q'_W t ht2 ht1
    -- Assemble `IsVESeparatingSet G C v e w z pL pR V₂` and contradict `hno_sep`!
    have hsep_contra : IsVESeparatingSet G C v e w z pL pR V₂ :=
      { hxy := hwz
        hxC := hwC
        hyC := hzC
        hpL := by rw [Walk.isPath_def, Walk.support_copy]; exact hpL0.support_nodup
        hpR := by rw [Walk.isPath_def, Walk.support_copy]; exact hpR0.support_nodup
        hinter_path := fun t h1 h2 ↦ by
          rw [Walk.support_copy] at h1 h2
          simpa only [hCm0, hCmk] using hinter0 t h1 h2
        hC_edges := fun e' ↦ by
          simp only [pL, pR, Walk.edges_copy, ← hcovE0 e', C_m, cycleEdgeSet_rotate]
        hdisj_edges := fun e' h1 h2 ↦ by
          rw [Walk.edges_copy] at h1 h2; exact hdisjE0 e' h1 h2
        he_pL := by
          have he_in_C : e ∈ cycleEdgeSet C := by
            refine ⟨L₁.length - 1, by omega, ?_⟩
            have hmod : (L₁.length - 1 + 1) % C.length = L₁.length := by
              rw [Nat.sub_add_cancel hL1_pos, Nat.mod_eq_of_lt (by omega)]
            have h1 : C[L₁.length - 1]'(by omega) = L₁.getLast hL1 := by
              rw [hC_L1 (L₁.length - 1) (by omega), ← List.getLast_eq_getElem hL1]
            have h2 : C[L₁.length]'(by omega) = L₂.head hL2 := by
              rw [List.head_eq_getElem_zero hL2]
              simpa only [add_zero] using hC_L2 0 (by omega)
            simp only [hmod, h1, h2, he]
          have hcovE : e ∈ pL.edges ∨ e ∈ pR.edges := by
            simp only [pL, pR, Walk.edges_copy, ← hcovE0 e, C_m, cycleEdgeSet_rotate]; exact he_in_C
          refine hcovE.resolve_right fun heR ↦ ?_
          have hv1_R : v₁ ∈ pR.support := by
            have he' : s(L₁.getLast hL1, v₁) ∈ pR.edges := by
              have hhead : L₂.head hL2 = v₁ := List.head_eq_getElem_zero hL2
              rwa [he, hhead] at heR
            exact pR.snd_mem_support_of_mem_edges he'
          have hv1_L : v₁ ∈ pL.support := (hpL_idx v₁).mpr ⟨L₁.length, by omega, by omega, by omega,
            by simpa only [add_zero] using hC_L2 0 (by omega)⟩
          have hinter : ∀ t, t ∈ pL.support → t ∈ pR.support → t = w ∨ t = z := fun t h1 h2 ↦ by
            rw [Walk.support_copy] at h1 h2
            simpa only [hCm0, hCmk] using hinter0 t h1 h2
          rcases hinter v₁ hv1_L hv1_R with h1 | h2
          · exact hL2_VH v₁ (List.getElem_mem _) (h1 ▸ List.getElem_mem hm_lt)
          · exact hv₁_notS (Or.inr h2)
        hv_pR := (hpR_idx v).mpr (Or.inl ⟨0, Nat.zero_le m, by omega, by
          rw [hC_L1 0 hL1_pos, ← List.head_eq_getElem_zero hL1, hv]⟩)
        hpL_len := by
          have hv1_L : v₁ ∈ pL.support := (hpL_idx v₁).mpr ⟨L₁.length, by omega, by omega, by omega,
            by simpa only [add_zero] using hC_L2 0 (by omega)⟩
          have hv1w : v₁ ≠ w := fun h ↦ hL2_VH v₁ (List.getElem_mem _) (h ▸ List.getElem_mem hm_lt)
          have hv1z : v₁ ≠ z := fun h ↦ hv₁_notS (Or.inr h)
          have hsub : ({w, v₁, z} : Finset V) ⊆ pL.support.toFinset := fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [List.mem_toFinset]
            rcases ht with rfl | rfl | rfl
            · exact pL.start_mem_support
            · exact hv1_L
            · exact pL.end_mem_support
          have hcard3 : ({w, v₁, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv1w.symm, hwz]),
              Finset.card_insert_of_notMem (by simp [hv1z]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          have hndL : pL.support.Nodup := by rw [Walk.support_copy]; exact hpL0.support_nodup
          rw [hcard3, List.toFinset_card_of_nodup hndL] at hle
          exact hle
        hpR_len := by
          have hv2_R : L₂[k + 1]'hk1 ∈ pR.support :=
            (hpR_idx _).mpr (Or.inr ⟨L₁.length + (k + 1), by omega, by omega, hC_L2 (k + 1) hk1⟩)
          have hv2w : L₂[k + 1]'hk1 ≠ w := fun h ↦
            hL2_VH _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem hm_lt)
          have hv2z : L₂[k + 1]'hk1 ≠ z := fun h ↦ by
            have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
            have := congrArg Fin.val (hinj (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨k, by omega⟩) h)
            simp at this
          have hsub : ({w, L₂[k + 1]'hk1, z} : Finset V) ⊆ pR.support.toFinset := fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rw [List.mem_toFinset]
            rcases ht with rfl | rfl | rfl
            · exact pR.start_mem_support
            · exact hv2_R
            · exact pR.end_mem_support
          have hcard3 : ({w, L₂[k + 1]'hk1, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hv2w.symm, hwz]),
              Finset.card_insert_of_notMem (by simp [hv2z]), Finset.card_singleton]
          have hle := Finset.card_le_card hsub
          have hndR : pR.support.Nodup := by rw [Walk.support_copy]; exact hpR0.support_nodup
          rw [hcard3, List.toFinset_card_of_nodup hndR] at hle
          exact hle
        hpL_sub := hpL_sub
        hpR_inter := fun t htR ht2 ↦ by
          by_contra hnot; push Not at hnot
          exact ht2 ⟨t, ⟨htR, hnot.1, hnot.2⟩,
            self_mem_compOf (by simp [hnot.1, hnot.2])⟩
        hcut2 := fun a ha2 haw haz b hab ↦ by
          intro ⟨c, hcR, hb_comp⟩
          have ha_not_wz : a ∉ ({w, z} : Set V) := by simp [haw, haz]
          exact ha2 ⟨c, hcR, mem_compOf_of_adj hb_comp hab.symm ha_not_wz⟩
        hV1_extra := by
          have hv2_R : L₂[k + 1]'hk1 ∈ pR.support :=
            (hpR_idx _).mpr (Or.inr ⟨L₁.length + (k + 1), by omega, by omega, hC_L2 (k + 1) hk1⟩)
          have hv2w : L₂[k + 1]'hk1 ≠ w := fun h ↦
            hL2_VH _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem hm_lt)
          have hv2z : L₂[k + 1]'hk1 ≠ z := fun h ↦ by
            have hinj := List.nodup_iff_injective_getElem.mp hL12_nd.2.1
            have := congrArg Fin.val (hinj (a₁ := ⟨k + 1, hk1⟩) (a₂ := ⟨k, by omega⟩) h)
            simp at this
          refine ⟨L₂[k + 1]'hk1, fun h2 ↦ h2 ⟨L₂[k + 1]'hk1, ⟨hv2_R, hv2w, hv2z⟩,
            self_mem_compOf (by simp [hv2w, hv2z])⟩,
            fun hEq ↦ hL2_VH _ (List.getElem_mem _) (hEq ▸ hv ▸ List.head_mem hL1)⟩ }
    exact hno_sep w z pL pR V₂ hsep_contra
  -- Now let `B` be the unique block of `H` containing the first edge `(L₂[0], L₂[1])`.
  have h01 : H.Adj ⟨L₂[0]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
      ⟨L₂[1]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ := hL2_chain 0 (by omega)
  obtain ⟨B, ⟨hB, h01B⟩, -⟩ := h01.existsUnique_isBlock_superset_pair
  have hL2_in_B : ∀ (t : ℕ) (ht : t < L₂.length),
      (⟨L₂[t]'ht, hL2_VH _ (List.getElem_mem ht)⟩ : V_H) ∈ B := by
    intro t ht
    induction t with
    | zero => exact h01B (Or.inl rfl)
    | succ s ihs =>
      by_cases hs0 : s = 0
      · subst hs0; exact h01B (Or.inr rfl)
      · have hsB : (⟨L₂[s]'(by omega), hL2_VH _ (List.getElem_mem _)⟩ : V_H) ∈ B := ihs (by omega)
        have hstep : H.Adj ⟨L₂[s]'(by omega), hL2_VH _ (List.getElem_mem _)⟩
            ⟨L₂[s + 1]'ht, hL2_VH _ (List.getElem_mem ht)⟩ := hL2_chain s ht
        obtain ⟨B', ⟨hB', hstepB'⟩, -⟩ := hstep.existsUnique_isBlock_superset_pair
        by_cases hBB' : B = B'
        · exact hBB' ▸ hstepB' (Or.inr rfl)
        · exfalso
          obtain ⟨q, hq⟩ := hno_cut s (by omega) ht
          exact hq (hB.mem_support_of_ne hB' hBB' hsB (hstepB' (Or.inl rfl))
            (h01B (Or.inl rfl)) (hstepB' (Or.inr rfl)) q)
  have hL2_sub : ∀ z ∈ L₂, z ∈ Subtype.val '' B := fun z hz ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hz
    exact ⟨⟨L₂[t]'ht, hL2_VH _ (List.getElem_mem ht)⟩, hL2_in_B t ht, rfl⟩
  -- Prove exterior reachability from `v`: every `x ∉ B_V` reaches `v` avoiding `B_V`!
  let B_V : Set V := Subtype.val '' B
  have hL1_disj : ∀ z ∈ L₁, z ∉ B_V := fun z hz1 ⟨t, _, htz⟩ ↦ t.2 (htz ▸ hz1)
  have hL1_reach : ∀ z ∈ L₁, ∃ q : G.Walk v z, ∀ t ∈ q.support, t ∉ B_V := fun z hz1 ↦ by
    let pL1 := (walkOfAdjChain L₁ hL1 hL1_chain).copy hv rfl
    have hz_supp : z ∈ pL1.support := by simp [pL1, walkOfAdjChain_support, hz1]
    refine ⟨pL1.takeUntil z hz_supp, fun t ht ↦ hL1_disj t ?_⟩
    have hm := pL1.support_takeUntil_subset_support hz_supp ht
    simpa [pL1, walkOfAdjChain_support] using hm
  have hreach : ∀ x : V, x ∉ B_V → ∃ q : G.Walk v x, ∀ z ∈ q.support, z ∉ B_V := by
    intro x hxB
    by_cases hx1 : x ∈ L₁
    · exact hL1_reach x hx1
    · let S_union : Set V := {t : V | t ∈ L₁} ∪ B_V
      have hx_notS : x ∉ S_union := fun hm ↦ hm.elim hx1 hxB
      have hdisjB : ∀ y ∈ compOf G S_union x, ∀ h : y ∉ L₁, (⟨y, h⟩ : V_H) ∉ B :=
        fun y hy h hyB ↦ (notMem_of_mem_compOf hy).2 (Or.inr ⟨⟨y, h⟩, hyB, rfl⟩)
      have hex_L1 : ∃ a ∈ attachOf G S_union x, a ∈ L₁ := by
        by_contra hnoL1
        push Not at hnoL1
        have hsub : attachOf G S_union x ⊆ attachOf G S_union x ∩ B_V := fun a ha ↦
          ⟨ha, ha.1.resolve_left (hnoL1 a ha)⟩
        have hle1 : (attachOf G S_union x).ncard ≤ 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
            (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
        -- Pick a vertex `b0` covering `attachOf G S_union x` (exists since `ncard ≤ 1`),
        -- and use `hCG.conn2` to connect `x` to `v` avoiding `b0`!
        have hex_b0 : ∃ b0 : V, b0 ≠ v ∧ b0 ≠ x ∧ ∀ a ∈ attachOf G S_union x, a = b0 := by
          by_cases hne : (attachOf G S_union x).Nonempty
          · obtain ⟨b0, hb0⟩ := hne
            have hb0_eq : ∀ a ∈ attachOf G S_union x, a = b0 := fun a ha ↦
              (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hb0
            have hb0_v : b0 ≠ v := fun h ↦ hnoL1 b0 hb0 (h ▸ hv ▸ List.head_mem hL1)
            have hb0_x : b0 ≠ x := fun h ↦ hx_notS (h ▸ hb0.1)
            exact ⟨b0, hb0_v, hb0_x, hb0_eq⟩
          · -- Even simpler: if `attachOf = ∅`, pick `b0 = L₂[0]` (distinct from `v` and `x`)!
            have hne_v : L₂[0]'(by omega) ≠ v := fun h ↦
              hL2_VH _ (List.getElem_mem _) (h ▸ hv ▸ List.head_mem hL1)
            have hne_x : L₂[0]'(by omega) ≠ x := fun h ↦
              hxB (h ▸ hL2_sub _ (List.getElem_mem _))
            exact ⟨L₂[0]'(by omega), hne_v, hne_x, fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
        obtain ⟨b0, hb0v, hb0x, hb0_all⟩ := hex_b0
        obtain ⟨q, hqb0⟩ := hCG.exists_walk_notMem hb0x.symm hb0v.symm
        obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hx_notS
          (Or.inl (hv ▸ List.head_mem hL1)) q
        exact hqb0 (hb0_all a haA ▸ haq)
      obtain ⟨a, ⟨-, y, ⟨q_xy, hq_xy⟩, hay⟩, haL1⟩ := hex_L1
      obtain ⟨q_va, hq_va⟩ := hL1_reach a haL1
      refine ⟨q_va.append (Walk.cons hay q_xy.reverse), fun z hz ↦ ?_⟩
      rcases (Walk.mem_support_append_iff q_va _).mp hz with h1 | h2
      · exact hq_va z h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hL1_disj z haL1
        · rw [Walk.support_reverse, List.mem_reverse] at h3
          exact fun hzB ↦ hq_xy z h3 (Or.inr hzB)
  exact ⟨B, hB, hL2_sub, hreach⟩

end OuterBlockLemma

/-! ### 3. Component Analysis Outside `S₀ = V(L₁) ∪ V(P')` -/

section ComponentAnalysis

variable {V : Type*}

/-- Components of `G - (L₁ ∪ P')` that do not attach to `L₁` lie completely inside `B_V`, and
inherit the `(T1)` and `(T2)` Tutte bounds from `P'`. -/
theorem tutte_of_attachL1_empty [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL1 : L₁ ≠ [])
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    {C_B : List (Subtype.val '' B : Set V)}
    (hC_B_outer : ∀ x : (Subtype.val '' B : Set V), x.1 ∈ C → x ∈ C_B)
    {qB : (G.induce (Subtype.val '' B : Set V)).Walk ⟨v₁, hp'_sub v₁ p'.start_mem_support⟩
      ⟨u, hp'_sub u p'.end_mem_support⟩}
    (hqB_supp : qB.support.map Subtype.val = p'.support)
    (hqB_tutte : IsTuttePath (G.induce (Subtype.val '' B : Set V)) C_B qB)
    {w : V} (hw : w ∉ ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support} : Set V))
    (hnoL1 : ∀ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∉ L₁) :
    (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 3 ∧
    ((∃ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∈ C) →
      (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w).ncard ≤ 2) := by
  classical
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  have hB_sub : ∀ y ∈ compOf G S₀ w, y ∈ B_V := by
    intro y hy
    by_contra hyB
    have hy_notL1 : y ∉ L₁ := fun h ↦ (notMem_of_mem_compOf hy).2 (Or.inl h)
    let S_u : Set V := {z : V | z ∈ L₁} ∪ B_V
    have hy_notSu : y ∉ S_u := fun hm ↦ hm.elim hy_notL1 hyB
    have hcomp_sub : compOf G S_u y ⊆ compOf G S₀ w := by
      rw [← compOf_eq_of_mem hy]
      rintro t ⟨q, hq⟩
      exact ⟨q, fun z hz hz0 ↦ hq z hz (hz0.elim Or.inl (fun h ↦ Or.inr (hp'_sub z h)))⟩
    have hnoL1_u : ∀ a ∈ attachOf G S_u y, a ∉ L₁ := fun a ⟨_, t, ht, hat⟩ haL1 ↦
      hnoL1 a ⟨Or.inl haL1, t, hcomp_sub ht, hat⟩ haL1
    have hdisjB : ∀ t ∈ compOf G S_u y, ∀ h : t ∉ L₁, (⟨t, h⟩ : ({r : V | r ∉ L₁} : Set V)) ∉ B :=
      fun t ht h htB ↦ (notMem_of_mem_compOf ht).2 (Or.inr ⟨⟨t, h⟩, htB, rfl⟩)
    have hle1 : (attachOf G S_u y).ncard ≤ 1 := by
      have hsub : attachOf G S_u y ⊆ attachOf G S_u y ∩ B_V := fun a ha ↦
        ⟨ha, ha.1.resolve_left (hnoL1_u a ha)⟩
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)
    let v : V := L₁.head hL1
    have hvL1 : v ∈ L₁ := List.head_mem hL1
    have hex_b0 : ∃ b0 : V, b0 ≠ v ∧ b0 ≠ y ∧ ∀ a ∈ attachOf G S_u y, a = b0 := by
      by_cases hne : (attachOf G S_u y).Nonempty
      · obtain ⟨b0, hb0⟩ := hne
        exact ⟨b0, fun h ↦ hnoL1_u b0 hb0 (h ▸ hvL1), fun h ↦ hy_notSu (h ▸ hb0.1), fun a ha ↦
          (Set.ncard_le_one_iff (Set.toFinite _)).mp hle1 ha hb0⟩
      · exact ⟨v₁, fun h ↦ by
          obtain ⟨t, -, ht⟩ := hp'_sub v₁ p'.start_mem_support
          exact t.2 (ht ▸ h ▸ hvL1),
          fun h ↦ hyB (h ▸ hp'_sub v₁ p'.start_mem_support), fun a ha ↦ (hne ⟨a, ha⟩).elim⟩
    obtain ⟨b0, hb0v, hb0y, hb0_all⟩ := hex_b0
    obtain ⟨q, hqb0⟩ := hCG.exists_walk_notMem hb0y.symm hb0v.symm
    obtain ⟨a, haA, haq⟩ := exists_mem_attachOf_of_walk hy_notSu (Or.inl hvL1) q
    exact hqb0 (hb0_all a haA ▸ haq)
  have hwB : w ∈ B_V := hB_sub w (self_mem_compOf hw)
  have hpre : Subtype.val ⁻¹' S₀ = {t : B_V | t ∈ qB.support} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀, Set.mem_union]
    constructor
    · rintro (hL | hp)
      · obtain ⟨b, -, hb⟩ := t.2; exact (b.2 (hb ▸ hL)).elim
      · rw [← hqB_supp, List.mem_map] at hp
        obtain ⟨a, ha, hat⟩ := hp
        exact (show t = a from Subtype.ext hat.symm) ▸ ha
    · intro ht; exact Or.inr (hqB_supp ▸ List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hcomp_eq : Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ =
      compOf G S₀ w := by
    ext y
    constructor
    · rw [← hpre]; exact fun hy ↦ compOf_induce_image_subset hy
    · intro hy
      have hyB : y ∈ B_V := hB_sub y hy
      obtain ⟨q, hq⟩ := hy
      have hqB' : ∀ z ∈ q.support, z ∈ B_V := fun z hz ↦
        hB_sub z ⟨q.takeUntil z hz, fun t ht ↦ hq t (q.support_takeUntil_subset_support hz ht)⟩
      refine ⟨⟨y, hyB⟩, ⟨q.induce B_V hqB', fun t ht htp ↦ ?_⟩, rfl⟩
      have ht_S0 : t.1 ∈ S₀ := by
        have : t ∈ Subtype.val ⁻¹' S₀ := hpre.symm ▸ htp
        exact this
      exact hq t.1 (val_mem_support_of_induce ht) ht_S0
  have hatt_eq : Subtype.val '' attachOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ =
      attachOf G S₀ w := by
    ext a
    constructor
    · rintro ⟨a', ⟨ha'q, y', hy', ha'y'⟩, rfl⟩
      have ha'S : a'.1 ∈ S₀ := by have : a' ∈ Subtype.val ⁻¹' S₀ := hpre.symm ▸ ha'q; exact this
      exact ⟨ha'S, y'.1, hcomp_eq ▸ ⟨y', hy', rfl⟩, ha'y'⟩
    · rintro ⟨haS, y, hy, hay⟩
      have haB : a ∈ B_V := hp'_sub a (haS.resolve_left (hnoL1 a ⟨haS, y, hy, hay⟩))
      have ha_q : (⟨a, haB⟩ : B_V) ∈ qB.support := by
        have : (⟨a, haB⟩ : B_V) ∈ Subtype.val ⁻¹' S₀ := haS
        rwa [hpre] at this
      have hy_mem : y ∈ Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ :=
        hcomp_eq.symm ▸ hy
      obtain ⟨y', hy', rfl⟩ := hy_mem
      exact ⟨⟨a, haB⟩, ⟨ha_q, y', hy', hay⟩, rfl⟩
  have hncard : (attachOf G S₀ w).ncard =
      (attachOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩).ncard := by
    rw [← hatt_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hw'_not : (⟨w, hwB⟩ : B_V) ∉ qB.support := fun hm ↦
    hw (Or.inr (hqB_supp ▸ List.mem_map.mpr ⟨⟨w, hwB⟩, hm, rfl⟩))
  refine ⟨by rw [hncard]; exact hqB_tutte.attach_le_three ⟨w, hwB⟩ hw'_not, fun ⟨c, hcM, hcC⟩ ↦ ?_⟩
  rw [hncard]
  have hc_mem : c ∈ Subtype.val '' compOf (G.induce B_V) {t | t ∈ qB.support} ⟨w, hwB⟩ :=
    hcomp_eq.symm ▸ hcM
  obtain ⟨c', hc', rfl⟩ := hc_mem
  exact hqB_tutte.attach_le_two_of_hit_cycle hc' (hC_B_outer c' hcC)

/-- **Property (P-B.1)**: any component `compOf G S₀ w` attaching to `L₁` is disjoint from the
outer cycle `C` (when `P'` connects `L₂.head` to `u` and covers `L₂.getLast`). -/
theorem disjoint_cycle_of_attachL1_nonempty {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃a b : V⦄, G.Adj a b → _root_.Path (ν a) (ν b)} {C L₁ L₂ : List V}
    (hCG : IsCircuitGraph G ν γ C) (hL2 : L₂ ≠ []) (hC_eq : C = L₁ ++ L₂)
    {u : V} {p' : G.Walk (L₂.head hL2) u}
    (hp'_disj_L1 : ∀ z ∈ p'.support, z ∉ L₁) (hv2_mem : L₂.getLast hL2 ∈ p'.support)
    {w : V} (hA1 : ∃ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∈ L₁) :
    ∀ c ∈ compOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, c ∉ C := by
  classical
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  intro c hcM hcC
  have hc_notS0 : c ∉ S₀ := (notMem_of_mem_compOf hcM).2
  have hc_notL1 : c ∉ L₁ := fun h ↦ hc_notS0 (Or.inl h)
  have hc_L2 : c ∈ L₂ := (List.mem_append.mp (hC_eq ▸ hcC)).resolve_left hc_notL1
  obtain ⟨k, hk, hc_eq⟩ := List.mem_iff_getElem.mp hc_L2
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    subst hk0
    exact hc_notS0 (Or.inr (hc_eq ▸ List.head_eq_getElem_zero hL2 ▸ p'.start_mem_support))
  have hk_lt : k < L₂.length - 1 := by
    by_contra h1; have hkl : k = L₂.length - 1 := by omega
    subst hkl
    exact hc_notS0 (Or.inr (hc_eq ▸ List.getLast_eq_getElem hL2 ▸ hv2_mem))
  obtain ⟨a, ⟨-, y, hyM, hay⟩, haL1⟩ := hA1
  obtain ⟨j, hj, ha_eq⟩ := List.mem_iff_getElem.mp haL1
  obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hyM) hcM
  let q_ac : G.Walk a c := Walk.cons hay q
  let p'_v1v2 : G.Walk (L₂.head hL2) (L₂.getLast hL2) := p'.takeUntil (L₂.getLast hL2) hv2_mem
  have hClen : C.length = L₁.length + L₂.length := by rw [hC_eq, List.length_append]
  have hCj : C[j]'(by omega) = a := by simp [hC_eq, List.getElem_append_left hj, ha_eq]
  have hCv1 : C[L₁.length]'(by omega) = L₂.head hL2 := by
    simp [hC_eq, List.getElem_append_right le_rfl, List.head_eq_getElem_zero hL2]
  have hCc : C[L₁.length + k]'(by omega) = c := by
    simp [hC_eq, List.getElem_append_right (Nat.le_add_right _ _), hc_eq]
  have hCv2 : C[C.length - 1]'(by omega) = L₂.getLast hL2 := by
    rw [← List.getLast_eq_getElem (by intro h; rw [h] at hClen; simp at hClen; omega)]
    simp [hC_eq, List.getLast_append_of_ne_nil _ hL2]
  have hcross := hCG.outer.exists_mem_support_of_alternating
    (i := j) (j := L₁.length) (k := L₁.length + k) (l := C.length - 1)
    hj (by omega) (by omega) (by omega)
    (q_ac.copy hCj.symm hCc.symm) (p'_v1v2.copy hCv1.symm hCv2.symm)
  obtain ⟨t, ht1, ht2⟩ := hcross
  simp only [Walk.support_copy] at ht1 ht2
  have ht_p' : t ∈ p'.support := p'.support_takeUntil_subset_support hv2_mem ht2
  rcases List.mem_cons.mp ht1 with rfl | htq
  · exact hp'_disj_L1 t ht_p' haL1
  · exact hq t htq (Or.inr ht_p')

/-- **Property (P-B.2)**: any component `compOf G S₀ w` attaching to `L₁` has at most `2`
attachments on `P'`. -/
theorem ncard_attachP'_le_two_of_attachL1_nonempty [Finite V] {G : SimpleGraph V} {L₁ : List V}
    {B : Set ({w : V | w ∉ L₁} : Set V)} (hB : (G.induce {w : V | w ∉ L₁}).IsBlock B)
    {v₁ u : V} {p' : G.Walk v₁ u} (hp'_sub : ∀ z ∈ p'.support, z ∈ Subtype.val '' B)
    (hB_tutte : ∀ d : (Subtype.val '' B : Set V), d.1 ∉ p'.support →
      (∃ x : (Subtype.val '' B : Set V),
        x ∈ compOf (G.induce (Subtype.val '' B : Set V)) {t | t.1 ∈ p'.support} d ∧
        ∃ y : V, y ∉ Subtype.val '' B ∧ G.Adj x.1 y) →
      (attachOf (G.induce (Subtype.val '' B : Set V)) {t | t.1 ∈ p'.support} d).ncard ≤ 2)
    {w : V} (hA1 : ∃ a ∈ attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w, a ∈ L₁) :
    (attachOf G ({z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}) w ∩
      {z : V | z ∈ p'.support}).ncard ≤ 2 := by
  classical
  let V_H : Set V := {t : V | t ∉ L₁}
  let H : SimpleGraph V_H := G.induce V_H
  let B_V : Set V := Subtype.val '' B
  let S₀ : Set V := {z : V | z ∈ L₁} ∪ {z : V | z ∈ p'.support}
  by_cases hhitB : ∃ d ∈ compOf G S₀ w, d ∈ B_V
  · obtain ⟨d, hdM, hdB⟩ := hhitB
    let d' : B_V := ⟨d, hdB⟩
    have hd_notp' : d ∉ p'.support := fun h ↦ (notMem_of_mem_compOf hdM).2 (Or.inr h)
    -- Every attachment `z ∈ attachOf G S₀ w ∩ p'.support` lies in `attachOf (G.induce B_V) ... d'`!
    have hsub : attachOf G S₀ w ∩ {z : V | z ∈ p'.support} ⊆
        Subtype.val '' attachOf (G.induce B_V) {t | t.1 ∈ p'.support} d' := by
      rintro z ⟨⟨-, y, hyM, hzy⟩, hzp'⟩
      obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hdM) hyM
      let q_dz : G.Walk d z := q.concat hzy.symm
      have hq_VH : ∀ t ∈ q_dz.support, t ∈ V_H := fun t ht htL1 ↦ by
        simp only [q_dz, Walk.support_concat, List.mem_append, List.mem_singleton] at ht
        rcases ht with htq | rfl
        · exact hq t htq (Or.inl htL1)
        · obtain ⟨b, -, hb⟩ := hp'_sub t hzp'; exact b.2 (hb ▸ htL1)
      have hd_B : (⟨d, hq_VH d q_dz.start_mem_support⟩ : V_H) ∈ B := by
        obtain ⟨b, hbB, hbd⟩ := hdB; exact (show (⟨d, _⟩ : V_H) = b from Subtype.ext hbd.symm) ▸ hbB
      have hz_B : (⟨z, hq_VH z q_dz.end_mem_support⟩ : V_H) ∈ B := by
        obtain ⟨b, hbB, hbz⟩ := hp'_sub z hzp'
        exact (show (⟨z, _⟩ : V_H) = b from Subtype.ext hbz.symm) ▸ hbB
      obtain ⟨r, hr⟩ := IsBlock.exists_walk_inside_of_walk hB hd_B hz_B (q_dz.induce V_H hq_VH)
      have hr_in_BV : ∀ t ∈ r.support, t.1 ∈ B_V := fun t ht ↦ ⟨t, (hr t ht).1, rfl⟩
      -- Every vertex of `r` except possibly `z` lies outside `p'.support`!
      have hr_not_p' : ∀ t ∈ r.support, t.1 ≠ z → t.1 ∉ p'.support := fun t ht htz htp' ↦ by
        have ht_qdz : t.1 ∈ q_dz.support := val_mem_support_of_induce (hr t ht).2
        simp only [q_dz, Walk.support_concat, List.mem_append, List.mem_singleton] at ht_qdz
        exact hq t.1 (ht_qdz.resolve_right htz) (Or.inr htp')
      -- Lift `r` to `(G.induce B_V).Walk d' ⟨z, hp'_sub z hzp'⟩` and extract an attachment!
      have hlift : ∀ {a0 b0 : V_H} (g : H.Walk a0 b0) (hg : ∀ t ∈ g.support, t.1 ∈ B_V),
          ∃ g' : (G.induce B_V).Walk ⟨a0.1, hg a0 g.start_mem_support⟩
            ⟨b0.1, hg b0 g.end_mem_support⟩,
            g'.support.map Subtype.val = g.support.map Subtype.val := by
        intro a0 b0 g hg
        induction g with
        | nil => exact ⟨Walk.nil, rfl⟩
        | @cons a1 a2 _ h12 g' ihg =>
          obtain ⟨r0, hr0⟩ := ihg (fun t ht ↦ hg t (List.mem_cons_of_mem a1 ht))
          exact ⟨Walk.cons (G := G.induce B_V)
            (u := ⟨a1.1, hg a1 (Walk.cons h12 g').start_mem_support⟩)
            (v := ⟨a2.1, hg a2 (List.mem_cons_of_mem a1 g'.start_mem_support)⟩) h12 r0,
            congrArg (a1.1 :: ·) hr0⟩
      obtain ⟨rB, hrBs⟩ := hlift r hr_in_BV
      obtain ⟨att, hatt, hatt_r⟩ := exists_mem_attachOf_of_walk (S := {t : B_V | t.1 ∈ p'.support})
        (w := d') (z := ⟨z, hp'_sub z hzp'⟩) hd_notp' hzp'
        (rB.copy (Subtype.ext rfl) (Subtype.ext rfl))
      rw [Walk.support_copy] at hatt_r
      have hatt_in_r : ∃ t ∈ r.support, t.1 = att.1 := by
        have hm : att.1 ∈ rB.support.map Subtype.val := List.mem_map.mpr ⟨att, hatt_r, rfl⟩
        rw [hrBs, List.mem_map] at hm
        exact hm
      obtain ⟨t, ht_r, hta⟩ := hatt_in_r
      have hatt_eq : att.1 = z := by
        by_contra hne
        exact hr_not_p' t ht_r (hta.symm ▸ hne) (hta.symm ▸ hatt.1)
      exact ⟨att, hatt, hatt_eq⟩
    -- Show `compOf (G.induce B_V) {t | t.1 ∈ p'.support} d'` has a vertex adjacent to `V \ B_V`!
    have hhit_out : ∃ x : B_V,
        x ∈ compOf (G.induce B_V) {t | t.1 ∈ p'.support} d' ∧
        ∃ y : V, y ∉ B_V ∧ G.Adj x.1 y := by
      obtain ⟨a, ⟨-, y, hyM, hay⟩, haL1⟩ := hA1
      obtain ⟨q, hq⟩ := mem_compOf_trans (mem_compOf_symm hdM) hyM
      let q_da : G.Walk d a := q.concat hay.symm
      have ha_notB : a ∉ B_V := fun ⟨t, _, hta⟩ ↦ t.2 (hta ▸ haL1)
      -- Take the FIRST vertex on `q_da` outside `B_V` (its predecessor `x` is in `B_V` and
      -- adjacent to `y ∉ B_V`)!
      have hex_exit : ∀ {u0 b0 : V} (g : G.Walk u0 b0), u0 ∈ B_V → b0 ∉ B_V →
          ∃ (x0 y0 : V) (g1 : G.Walk u0 x0),
            x0 ∈ B_V ∧ y0 ∉ B_V ∧ G.Adj x0 y0 ∧
            (∀ t ∈ g1.support, t ∈ B_V ∧ t ∈ g.support ∧ t ≠ b0) := by
        intro u0 b0 g
        induction g with
        | nil => intro h hb; exact (hb h).elim
        | @cons u1 u2 b1 hu12 g' ihg =>
          intro hu1B hb1
          by_cases hu2B : u2 ∈ B_V
          · obtain ⟨x0, y0, g1, hx0B, hy0B, hxy0, hg1⟩ := ihg hu2B hb1
            refine ⟨x0, y0, Walk.cons hu12 g1, hx0B, hy0B, hxy0, fun t ht ↦ ?_⟩
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact ⟨hu1B, List.mem_cons_self, fun hEq ↦ hb1 (hEq ▸ hu1B)⟩
            · exact ⟨(hg1 t ht').1, List.mem_cons_of_mem u1 (hg1 t ht').2.1, (hg1 t ht').2.2⟩
          · exact ⟨u1, u2, Walk.nil, hu1B, hu2B, hu12, fun t ht ↦ by
              simp only [Walk.support_nil, List.mem_singleton] at ht
              exact ⟨ht ▸ hu1B, ht ▸ List.mem_cons_self, fun hEq ↦ hb1 (hEq ▸ ht ▸ hu1B)⟩⟩
      obtain ⟨x0, y0, g1, hx0B, hy0B, hxy0, hg1⟩ := hex_exit q_da hdB ha_notB
      refine ⟨⟨x0, hx0B⟩, ?_, y0, hy0B, hxy0⟩
      refine ⟨g1.induce B_V (fun t ht ↦ (hg1 t ht).1), fun t ht htp' ↦ ?_⟩
      have ht_g1 := val_mem_support_of_induce ht
      have ht_qda := (hg1 t.1 ht_g1).2.1
      have ht_nea := (hg1 t.1 ht_g1).2.2
      simp only [q_da, Walk.support_concat, List.mem_append, List.mem_singleton] at ht_qda
      exact hq t.1 (ht_qda.resolve_right ht_nea) (Or.inr htp')
    calc (attachOf G S₀ w ∩ {z : V | z ∈ p'.support}).ncard
        ≤ (Subtype.val '' attachOf (G.induce B_V) {t | t.1 ∈ p'.support} d').ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = (attachOf (G.induce B_V) {t | t.1 ∈ p'.support} d').ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ 2 := hB_tutte d' hd_notp' hhit_out
  · -- `compOf G S₀ w` is disjoint from `B_V`: at most `1` attachment in `B_V ⊇ p'.support`!
    push Not at hhitB
    have hdisjB : ∀ y ∈ compOf G S₀ w, ∀ h : y ∉ L₁, (⟨y, h⟩ : V_H) ∉ B :=
      fun y hy h hyB ↦ hhitB y hy ⟨⟨y, h⟩, hyB, rfl⟩
    have hsub : attachOf G S₀ w ∩ {z : V | z ∈ p'.support} ⊆ attachOf G S₀ w ∩ B_V :=
      fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, hp'_sub z hz2⟩
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (ncard_attach_block_le_one_of_notMem hB (fun _ hz ↦ Or.inl hz) hdisjB)).trans (by omega)

end ComponentAnalysis

end PaperLib.PlanarHamiltonian
