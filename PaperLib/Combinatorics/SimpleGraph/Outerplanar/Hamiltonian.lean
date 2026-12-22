module

public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Noncrossing
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.PrescribedCycle
import Mathlib.Data.Finset.Sort

/-!
# Hamiltonian Non-Crossing Structure of $2$-Connected Outerplanar Graphs

Proves that every finite $2$-vertex-connected outerplanar simple graph on at least $3$ vertices
admits a Hamiltonian cycle (starting at any prescribed vertex) whose remaining edges are pairwise
non-crossing chords.

## Main declarations

- `SimpleGraph.IsOuterplanar.exists_noncrossingInterval_equiv_of_isVertexConnected`: every finite
  $2$-vertex-connected outerplanar graph on $m = \lvert V \rvert \ge 3$ vertices admits a bijection
  `e : Fin m ≃ V` with `e 0 = v₀` such that `G.comap e.toEmbedding` is a non-crossing interval
  graph containing the closing edge $0 \sim m - 1$.
- `SimpleGraph.IsOuterplanar.exists_noncrossingInterval_equiv_of_not_isCutVertex`: cut-vertex-free
  formulation for finite connected outerplanar graphs on at least $3$ vertices.
-/

@[expose] public section

namespace SimpleGraph

section BiconnectedHamiltonian

variable {V : Type*}

private lemma fin_val_one {k : ℕ} (hk : 1 < k) [NeZero k] : (1 : Fin k).val = 1 := by
  change 1 % k = 1; exact Nat.mod_eq_of_lt hk

private lemma fin_add_one_val_eq {k : ℕ} (hk : 1 < k) [NeZero k] (i : Fin k) :
  (i + 1).val = if i.val + 1 < k then i.val + 1 else 0 := by
  have hi := i.isLt
  rw [Fin.val_add, fin_val_one hk]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.val + 1 = k by omega, Nat.mod_self]

private lemma fin_eq_add_diff {k : ℕ} (hk : 0 < k) {a b : Fin k} (h : a ≤ b) :
    b = a + ⟨(b.val - a.val) % k, Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  have hsub : b.val - a.val < k := by omega
  change b.val = (a.val + (b.val - a.val) % k) % k
  rw [Nat.mod_eq_of_lt hsub, show a.val + (b.val - a.val) = b.val by omega,
    Nat.mod_eq_of_lt b.isLt]

private lemma fin_eq_add_wrap {k : ℕ} (hk : 0 < k) {a b : Fin k} (h : a < b) :
    a = b + ⟨(k - (b.val - a.val)) % k, Nat.mod_lt _ hk⟩ := by
  apply Fin.ext
  have hba : a.val < b.val := h
  have hsub : k - (b.val - a.val) < k := by omega
  change a.val = (b.val + (k - (b.val - a.val)) % k) % k
  rw [Nat.mod_eq_of_lt hsub, show b.val + (k - (b.val - a.val)) = a.val + k by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma nat_add_mod_eq_cancel {k a x y : ℕ} (ha : a < k) (hx : x < k) (hy : y < k)
    (h : (a + x) % k = (a + y) % k) : x = y := by
  by_cases hax : a + x < k <;> by_cases hay : a + y < k
  · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hay] at h; omega
  · rw [Nat.mod_eq_of_lt hax, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega : a + y - k < k)] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : a + x - k < k),
      Nat.mod_eq_of_lt hay] at h; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : a + x - k < k),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega : a + y - k < k)] at h; omega

private lemma closedWalk_exists_fin_getVert_eq {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hk_pos : 0 < c.length) {z : V} (hz : z ∈ c.support) :
    ∃ i : Fin c.length, c.getVert i.val = z := by
  obtain ⟨n, hgn, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hz
  by_cases hne : n = c.length
  · refine ⟨⟨0, hk_pos⟩, ?_⟩
    rw [Walk.getVert_zero, ← Walk.getVert_length c, ← hne, hgn]
  · exact ⟨⟨n, lt_of_le_of_ne hn hne⟩, hgn⟩

private lemma cycle_arc_path {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) [NeZero c.length] (r : Fin c.length) :
    ∃ P : G.Walk (c.getVert (r + 1).val) (c.getVert r.val),
      P.IsPath ∧ P.length = c.length - 1 ∧
      ∀ z : V, z ∈ P.support ↔ z ∈ c.support := by
  have hk3 : 3 ≤ c.length := hc.three_le_length
  by_cases hlast : r.val + 1 < c.length
  · have hr1_val : (r + 1).val = r.val + 1 := by
      rw [fin_add_one_val_eq (by omega)]; split_ifs; rfl
    rw [hr1_val]
    let W₁ : G.Walk u (c.getVert r.val) := c.take r.val
    let A : G.Walk (c.getVert r.val) ((c.drop r.val).getVert 1) := (c.drop r.val).take 1
    let W₂ : G.Walk ((c.drop r.val).getVert 1) u := (c.drop r.val).drop 1
    have hsplit : c = W₁.append (A.append W₂) := by
      dsimp only [W₁, A, W₂]
      rw [Walk.append_take_drop_eq, Walk.append_take_drop_eq]
    have hA_len : A.length = 1 := by
      simp [A, Walk.take_length, Walk.drop_length]
      omega
    have hA_nn : ¬ A.Nil := fun hnil ↦ by
      have := Walk.length_eq_zero_iff.mpr hnil
      omega
    have hc' : (W₁.append (A.append W₂)).IsCycle := hsplit ▸ hc
    have hP₀ : (W₂.append W₁).IsPath := hc'.isPath_append_of_append_append hA_nn
    let P : G.Walk (c.getVert (r.val + 1)) (c.getVert r.val) :=
      (W₂.append W₁).copy (Walk.drop_getVert c r.val 1) rfl
    have hP : P.IsPath := by simpa [P] using hP₀
    refine ⟨P, hP, ?_, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
    · simp [P, W₁, W₂, Walk.length_append, Walk.drop_length, Walk.take_length]
      omega
    · rw [Walk.support_copy, Walk.mem_support_append_iff] at hz
      rw [hsplit, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      rcases hz with hz2 | hz1
      · exact Or.inr (Or.inr hz2)
      · exact Or.inl hz1
    · rw [Walk.support_copy]
      rw [hsplit] at hz
      refine Walk.mem_support_append_of_mem_support_append_append hz fun hzA ↦ ?_
      obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.mp hzA
      rw [hA_len] at hn
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact Or.inl (Walk.getVert_zero A)
      · exact Or.inr (by simp [A, Walk.take_getVert])
  · have hr_last : r.val = c.length - 1 := by omega
    have hr1_zero : (r + 1).val = 0 := by
      rw [fin_add_one_val_eq (by omega)]; split_ifs; rfl
    rw [hr1_zero, Walk.getVert_zero]
    have hpen_eq : c.penultimate = c.getVert r.val := by
      rw [← Walk.getVert_length c.dropLast, Walk.length_dropLast,
        Walk.getVert_dropLast (by omega : c.length - 1 < c.length), hr_last]
    let P : G.Walk u (c.getVert r.val) := c.dropLast.copy rfl hpen_eq
    have hP : P.IsPath := by simpa [P] using hc.isPath_dropLast
    have hsup : c.dropLast.support ++ [u] = c.support := Walk.support_dropLast_concat hc.not_nil
    refine ⟨P, hP, ?_, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩⟩
    · simp [P, Walk.length_dropLast]
    · rw [Walk.support_copy] at hz
      rw [← hsup, List.mem_append]
      exact Or.inl hz
    · rw [Walk.support_copy]
      rw [← hsup, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hz
      · exact Walk.start_mem_support _

private lemma cycle_getVert_inj {G : SimpleGraph V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) : Function.Injective (fun i : Fin c.length ↦ c.getVert i.val) := by
  intro i j hij
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel]
  have helem : ∀ t : Fin c.length,
      c.getVert t.val =
        c.support.dropLast[t.val]'(Nat.lt_of_lt_of_eq t.isLt hlen.symm) := fun t ↦ by
    rw [Walk.getVert_eq_support_getElem c t.isLt.le,
      List.getElem_dropLast (Nat.lt_of_lt_of_eq t.isLt hlen.symm)]
  change c.getVert i.val = c.getVert j.val at hij
  rw [helem i, helem j] at hij
  exact Fin.ext (hc.nodup_dropLast_support.getElem_inj_iff.mp hij)

private lemma cycle_getVert_adj_add_one {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) [NeZero c.length] (i : Fin c.length) :
    G.Adj (c.getVert i.val) (c.getVert (i + 1).val) := by
  have hk3 : 3 ≤ c.length := hc.three_le_length
  by_cases hi : i.val + 1 < c.length
  · have hi1 : (i + 1).val = i.val + 1 := by
      rw [fin_add_one_val_eq (by omega)]; split_ifs; rfl
    rw [hi1]
    exact c.adj_getVert_succ i.isLt
  · have hlast : i.val + 1 = c.length := by omega
    have h0 : (i + 1).val = 0 := by
      rw [fin_add_one_val_eq (by omega)]; split_ifs; rfl
    rw [h0, Walk.getVert_zero]
    have hadj := c.adj_getVert_succ i.isLt
    rwa [hlast, Walk.getVert_length] at hadj

private def cyclicArc {k : ℕ} (hk : 0 < k) (w : Fin k → V) (start : Fin k) (len : ℕ) : Set V :=
  {z | ∃ d < len, z = w (start + ⟨d % k, Nat.mod_lt d hk⟩)}

private lemma mem_cyclicArc_zero {k : ℕ} (hk : 0 < k) (w : Fin k → V) (start : Fin k)
    {len : ℕ} (hlen : 1 ≤ len) : w start ∈ cyclicArc hk w start len := by
  refine ⟨0, hlen, ?_⟩
  have hadd : start + ⟨0 % k, Nat.mod_lt 0 hk⟩ = start := Fin.ext (by
    change (start.val + 0 % k) % k = start.val
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt start.isLt])
  rw [hadd]

private lemma mem_cyclicArc_last {k : ℕ} (hk : 0 < k) (w : Fin k → V) (start : Fin k)
    {len : ℕ} (hlen : 1 ≤ len) (hle : len ≤ k) :
    w (start + ⟨len - 1, by omega⟩) ∈ cyclicArc hk w start len :=
  ⟨len - 1, by omega, by simp [Nat.mod_eq_of_lt (by omega : len - 1 < k)]⟩

private lemma cyclicArc_connected {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) [NeZero k]
    (w : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (w i) (w (i + 1)))
    (start : Fin k) {len : ℕ} (hlen : 1 ≤ len) :
    (G.induce (cyclicArc hk w start len)).Connected := by
  have hmem0 : w start ∈ cyclicArc hk w start len := mem_cyclicArc_zero hk w start hlen
  let _ : Nonempty ↥(cyclicArc hk w start len) := ⟨⟨w start, hmem0⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  have to_zero : ∀ z : ↥(cyclicArc hk w start len),
      (G.induce (cyclicArc hk w start len)).Reachable ⟨w start, hmem0⟩ z := by
    rintro ⟨z, d, hd, rfl⟩
    induction d with
    | zero =>
      have heq : (⟨w (start + ⟨0 % k, Nat.mod_lt 0 hk⟩), ⟨0, hd, rfl⟩⟩ :
          ↥(cyclicArc hk w start len)) = ⟨w start, hmem0⟩ := by
        apply Subtype.ext
        apply congrArg w
        apply Fin.ext
        change (start.val + 0 % k) % k = start.val
        rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt start.isLt]
      rw [heq]
    | succ d ih =>
      have hstep := ih (by omega)
      have hp_mem : w (start + ⟨d % k, Nat.mod_lt d hk⟩) ∈ cyclicArc hk w start len :=
        ⟨d, by omega, rfl⟩
      have hsucc_eq : start + ⟨(d + 1) % k, Nat.mod_lt (d + 1) hk⟩ =
          (start + ⟨d % k, Nat.mod_lt d hk⟩) + 1 := by
        apply Fin.ext
        change (start.val + (d + 1) % k) % k =
          ((start.val + d % k) % k + (1 : Fin k).val) % k
        have h1 : (1 : Fin k).val = 1 % k := rfl
        rw [h1, Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      have hadj_step : (G.induce (cyclicArc hk w start len)).Adj
          ⟨w (start + ⟨d % k, Nat.mod_lt d hk⟩), hp_mem⟩
          ⟨w (start + ⟨(d + 1) % k, Nat.mod_lt (d + 1) hk⟩), ⟨d + 1, hd, rfl⟩⟩ := by
        change G.Adj (w (start + ⟨d % k, Nat.mod_lt d hk⟩))
          (w (start + ⟨(d + 1) % k, Nat.mod_lt (d + 1) hk⟩))
        rw [hsucc_eq]
        exact hadj _
      exact hstep.trans hadj_step.reachable
  exact (to_zero a).symm.trans (to_zero b)

private lemma cyclicArc_disjoint_of_offset {k : ℕ} (hk : 0 < k) (w : Fin k → V)
    (hw : Function.Injective w) {s₁ s₂ : Fin k} {off l₁ l₂ : ℕ}
    (hs : s₂ = s₁ + ⟨off % k, Nat.mod_lt off hk⟩) (h1 : l₁ ≤ off) (h2 : off + l₂ ≤ k) :
    Disjoint (cyclicArc hk w s₁ l₁) (cyclicArc hk w s₂ l₂) := by
  rw [Set.disjoint_left]
  rintro _ ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, heq⟩
  have hval := congrArg Fin.val (hw heq)
  rw [hs] at hval
  change (s₁.val + d₁ % k) % k = ((s₁.val + off % k) % k + d₂ % k) % k at hval
  rw [Nat.mod_eq_of_lt (by omega : d₁ < k), Nat.mod_eq_of_lt (by omega : off < k),
    Nat.mod_eq_of_lt (by omega : d₂ < k), Nat.mod_add_mod, Nat.add_assoc] at hval
  have heq_d := nat_add_mod_eq_cancel s₁.isLt (by omega : d₁ < k) (by omega : off + d₂ < k) hval
  omega

private lemma cyclicArc_adj_next {G : SimpleGraph V} {k : ℕ} (hk : 0 < k) [NeZero k]
    (w : Fin k → V) (hadj : ∀ i : Fin k, G.Adj (w i) (w (i + 1)))
    (s₁ s₂ : Fin k) {len : ℕ} (hlen : 1 ≤ len) (hle : len ≤ k)
    (hs : s₂ = s₁ + ⟨len % k, Nat.mod_lt len hk⟩) :
    ∃ x ∈ cyclicArc hk w s₁ len, G.Adj x (w s₂) := by
  refine ⟨w (s₁ + ⟨len - 1, by omega⟩), mem_cyclicArc_last hk w s₁ hlen hle, ?_⟩
  have hstep : (s₁ + ⟨len - 1, by omega⟩) + 1 = s₂ := by
    rw [hs]
    apply Fin.ext
    change ((s₁.val + (len - 1)) % k + (1 : Fin k).val) % k = (s₁.val + len % k) % k
    have h1 : (1 : Fin k).val = 1 % k := rfl
    rw [h1, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc,
      show len - 1 + 1 = len by omega, Nat.add_mod_mod]
  exact hstep ▸ hadj _

private lemma exists_max_isCycle [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      ∀ (u' : V) (c' : G.Walk u' u'), c'.IsCycle → c'.length ≤ c.length := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  let m := Fintype.card V
  have h_le : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length ≤ m := fun u c hc ↦ by
    have hsub : c.support.dropLast.length ≤ m := by
      have := hc.nodup_dropLast_support.length_le_card
      simpa [m] using this
    rwa [List.length_dropLast, Walk.length_support, Nat.add_sub_cancel] at hsub
  obtain ⟨u₀, c₀, hc₀, _⟩ :=
    h2.exists_isCycle_forall_mem_support (k := 2) le_rfl (S := ∅) (by simp)
  let P : ℕ → Prop := fun d ↦ ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m - d
  have hex : ∃ d, P d := ⟨m - c₀.length, u₀, c₀, hc₀, by have := h_le u₀ c₀ hc₀; omega⟩
  let d₀ := Nat.find hex
  obtain ⟨u, c, hc, hlen⟩ := Nat.find_spec hex
  refine ⟨u, c, hc, fun u' c' hc' ↦ ?_⟩
  have hc'_le := h_le u' c' hc'
  by_contra hlt
  have hlt_d : m - c'.length < d₀ := by omega
  exact Nat.find_min hex hlt_d ⟨u', c', hc', by omega⟩

private lemma first_hit_on_cycle {G : SimpleGraph V} {u : V} (c : G.Walk u u)
    (hk_pos : 0 < c.length) {z₀ : V} (hz₀ : z₀ ∉ c.support) :
    let K := (G.induce {x | x ∉ c.support}).connectedComponentMk ⟨z₀, hz₀⟩
    let Kset : Set V := Subtype.val '' K.supp
    ∀ {t : V}, t ∈ c.support → ∀ p : G.Walk z₀ t,
      ∃ r : Fin c.length, c.getVert r.val ∈ p.support ∧
        ∃ x ∈ Kset, G.Adj x (c.getVert r.val) := by
  classical
  intro K Kset t ht p
  obtain ⟨b, B, W₂, hsplit, hb, _, hBc⟩ := Walk.exists_eq_append_of_exists_mem_support
    c.support.toFinset p ⟨t, Walk.end_mem_support p, List.mem_toFinset.mpr ht⟩
  have hbC : b ∈ c.support := List.mem_toFinset.mp hb
  have hB_nn : ¬ B.Nil := fun hnil ↦ hz₀ (hnil.eq ▸ hbC)
  have hdrop_supp : B.dropLast.support ++ [b] = B.support := Walk.support_dropLast_concat hB_nn
  have hdrop_zero : B.dropLast.support.countP (· ∈ c.support.toFinset) = 0 := by
    have hpos_b : 0 < [b].countP (· ∈ c.support.toFinset) :=
      List.countP_pos_iff.mpr ⟨b, List.mem_singleton.mpr rfl, decide_eq_true hb⟩
    rw [← hdrop_supp, List.countP_append] at hBc
    omega
  have hdrop_nc : ∀ y ∈ B.dropLast.support, y ∉ c.support := by
    intro y hy hyC
    have hpos : 0 < B.dropLast.support.countP (· ∈ c.support.toFinset) :=
      List.countP_pos_iff.mpr ⟨y, hy, decide_eq_true (List.mem_toFinset.mpr hyC)⟩
    omega
  have hp_mem : B.penultimate ∈ Kset := by
    have hpen_sub : B.penultimate ∈ B.dropLast.support := by
      rw [Walk.support_dropLast hB_nn]
      exact B.penultimate_mem_dropLast_support hB_nn
    refine ⟨⟨B.penultimate, hdrop_nc _ hpen_sub⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, eq_comm]
    have hwalk : (G.induce {x | x ∉ c.support}).Walk ⟨z₀, hz₀⟩
        ⟨B.penultimate, hdrop_nc _ hpen_sub⟩ :=
      B.dropLast.induce {x | x ∉ c.support} hdrop_nc
    exact ConnectedComponent.sound ⟨hwalk⟩
  have hb_supp : b ∈ p.support := by
    rw [hsplit, Walk.mem_support_append_iff]
    exact Or.inr W₂.start_mem_support
  obtain ⟨r, hgr⟩ := closedWalk_exists_fin_getVert_eq hk_pos hbC
  exact ⟨r, hgr ▸ hb_supp, B.penultimate, hp_mem, hgr ▸ B.adj_penultimate hB_nn⟩

private lemma cycle_attachment_ge_two {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    {z₀ : V} (hz₀ : z₀ ∉ c.support) :
    let K := (G.induce {x | x ∉ c.support}).connectedComponentMk ⟨z₀, hz₀⟩
    let Kset : Set V := Subtype.val '' K.supp
    ∃ A : Finset (Fin c.length),
      (∀ r : Fin c.length, r ∈ A ↔ ∃ x ∈ Kset, G.Adj x (c.getVert r.val)) ∧ 2 ≤ A.card := by
  classical
  intro K Kset
  have hk3 : 3 ≤ c.length := hc.three_le_length
  have hk_pos : 0 < c.length := by omega
  let _ : NeZero c.length := ⟨by omega⟩
  have hconnG : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  have hnocut : ∀ v : V, ¬ G.IsCutVertex v := (isVertexConnected_two_iff.mp h2).2.2
  let w : Fin c.length → V := fun i ↦ c.getVert i.val
  let A : Finset (Fin c.length) :=
    Finset.univ.filter fun r : Fin c.length ↦ ∃ x ∈ Kset, G.Adj x (w r)
  have hA_mem : ∀ r : Fin c.length, r ∈ A ↔ ∃ x ∈ Kset, G.Adj x (w r) := fun r ↦ by
    simp [A]
  refine ⟨A, hA_mem, ?_⟩
  have hw_inj : Function.Injective w := cycle_getVert_inj hc
  have hA_ne : A.Nonempty := by
    obtain ⟨p⟩ := hconnG.preconnected z₀ u
    obtain ⟨r, _, x, hx, hadj⟩ := first_hit_on_cycle c hk_pos hz₀ (Walk.start_mem_support c) p
    exact ⟨r, (hA_mem r).mpr ⟨x, hx, hadj⟩⟩
  by_contra hlt
  have hA1 : A.card = 1 := by
    have hpos := Finset.card_pos.mpr hA_ne
    omega
  obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hA1
  let r₁ : Fin c.length := r₀ + 1
  have hr₀_ne_r₁ : r₀ ≠ r₁ := fun h ↦ by
    have hval := congrArg Fin.val h
    rw [fin_add_one_val_eq (by omega)] at hval
    have := r₀.isLt
    split_ifs at hval <;> omega
  have hw_ne : w r₀ ≠ w r₁ := hw_inj.ne hr₀_ne_r₁
  have hz₀_ne : z₀ ≠ w r₀ := fun h ↦ hz₀ (h ▸ c.getVert_mem_support r₀.val)
  have hreach : G.Reachable z₀ (w r₁) := hconnG.preconnected z₀ (w r₁)
  have hcut : G.IsCutVertex (w r₀) := by
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨z₀, w r₁, hz₀_ne, hw_ne.symm, hreach, fun p ↦ ?_⟩
    obtain ⟨r, hr_mem, x, hx, hadj⟩ :=
      first_hit_on_cycle c hk_pos hz₀ (c.getVert_mem_support r₁.val) p
    have hrA : r ∈ A := (hA_mem r).mpr ⟨x, hx, hadj⟩
    rw [hr₀_eq, Finset.mem_singleton] at hrA
    exact hrA ▸ hr_mem
  exact hnocut (w r₀) hcut

private lemma k4_minor_of_three_attachments {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k) [NeZero k]
    (w : Fin k → V) (hw_inj : Function.Injective w)
    (hw_adj : ∀ i : Fin k, G.Adj (w i) (w (i + 1)))
    {Kset : Set V} (hK_ne : Kset.Nonempty) (hK_conn : (G.induce Kset).Connected)
    (hK_disj : ∀ z ∈ Kset, ∀ i : Fin k, z ≠ w i)
    {A : Finset (Fin k)} (hA_def : ∀ r ∈ A, ∃ x ∈ Kset, G.Adj x (w r)) (hA3 : 3 ≤ A.card) :
    IsMinor (completeGraph (Fin 4)) G := by
  classical
  have hk_pos : 0 < k := by omega
  let g : Fin A.card ↪o Fin k := A.orderEmbOfFin rfl
  let r₀ := g ⟨0, by omega⟩
  let r₁ := g ⟨1, by omega⟩
  let r₂ := g ⟨2, by omega⟩
  have hr0A : r₀ ∈ A := A.orderEmbOfFin_mem rfl _
  have hr1A : r₁ ∈ A := A.orderEmbOfFin_mem rfl _
  have hr2A : r₂ ∈ A := A.orderEmbOfFin_mem rfl _
  have h01 : r₀ < r₁ := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h12 : r₁ < r₂ := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
  let l₀ := r₁.val - r₀.val
  let l₁ := r₂.val - r₁.val
  let l₂ := k - (r₂.val - r₀.val)
  have hl₀ : 1 ≤ l₀ := by change r₀.val < r₁.val at h01; omega
  have hl₁ : 1 ≤ l₁ := by change r₁.val < r₂.val at h12; omega
  have hl₂ : 1 ≤ l₂ := by
    change r₀.val < r₁.val at h01; change r₁.val < r₂.val at h12
    have := r₂.isLt; omega
  have hr1_eq : r₁ = r₀ + ⟨l₀ % k, Nat.mod_lt l₀ hk_pos⟩ := fin_eq_add_diff hk_pos h01.le
  have hr2_eq : r₂ = r₀ + ⟨(r₂.val - r₀.val) % k, Nat.mod_lt _ hk_pos⟩ :=
    fin_eq_add_diff hk_pos (h01.trans h12).le
  have hr2_eq1 : r₂ = r₁ + ⟨l₁ % k, Nat.mod_lt l₁ hk_pos⟩ := fin_eq_add_diff hk_pos h12.le
  have hr0_eq2 : r₀ = r₂ + ⟨l₂ % k, Nat.mod_lt l₂ hk_pos⟩ :=
    fin_eq_add_wrap hk_pos (h01.trans h12)
  let B : Fin 4 → Set V := fun i ↦ match i with
    | 0 => cyclicArc hk_pos w r₀ l₀
    | 1 => cyclicArc hk_pos w r₁ l₁
    | 2 => cyclicArc hk_pos w r₂ l₂
    | 3 => Kset
  have hB_disj_K : ∀ s : Fin 4, s ≠ 3 → Disjoint (B s) Kset := by
    intro s hs; rw [Set.disjoint_left]
    rintro z hz hzK
    fin_cases s
    · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
    · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
    · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
    · exact hs rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ hl₀⟩
    · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ hl₁⟩
    · exact ⟨w r₂, mem_cyclicArc_zero hk_pos w r₂ hl₂⟩
    · exact hK_ne
  · intro i; fin_cases i
    · exact cyclicArc_connected hk_pos w hw_adj r₀ hl₀
    · exact cyclicArc_connected hk_pos w hw_adj r₁ hl₁
    · exact cyclicArc_connected hk_pos w hw_adj r₂ hl₂
    · exact hK_conn
  · intro i j hij
    have hd01 : Disjoint (B 0) (B 1) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj hr1_eq (le_refl l₀)
        (by change r₀.val < r₁.val at h01; change r₁.val < r₂.val at h12; omega)
    have hd02 : Disjoint (B 0) (B 2) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj hr2_eq
        (by change r₀.val < r₁.val at h01; change r₁.val < r₂.val at h12; omega) (by omega)
    have hd12 : Disjoint (B 1) (B 2) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj hr2_eq1 (le_refl l₁)
        (by change r₀.val < r₁.val at h01; change r₁.val < r₂.val at h12; omega)
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hd01
    · exact hd02
    · exact hB_disj_K 0 (by decide)
    · exact hd01.symm
    · exact absurd rfl hij
    · exact hd12
    · exact hB_disj_K 1 (by decide)
    · exact hd02.symm
    · exact hd12.symm
    · exact absurd rfl hij
    · exact hB_disj_K 2 (by decide)
    · exact (hB_disj_K 0 (by decide)).symm
    · exact (hB_disj_K 1 (by decide)).symm
    · exact (hB_disj_K 2 (by decide)).symm
    · exact absurd rfl hij
  · intro i j hij
    obtain ⟨x₀, hx₀K, hadj₀⟩ := hA_def r₀ hr0A
    obtain ⟨x₁, hx₁K, hadj₁⟩ := hA_def r₁ hr1A
    obtain ⟨x₂, hx₂K, hadj₂⟩ := hA_def r₂ hr2A
    have hr₂_lt := r₂.isLt
    obtain ⟨p₀, hp₀, hadj01⟩ :=
      cyclicArc_adj_next hk_pos w hw_adj r₀ r₁ hl₀ (by omega) hr1_eq
    obtain ⟨p₁, hp₁, hadj12⟩ :=
      cyclicArc_adj_next hk_pos w hw_adj r₁ r₂ hl₁ (by omega) hr2_eq1
    obtain ⟨p₂, hp₂, hadj20⟩ :=
      cyclicArc_adj_next hk_pos w hw_adj r₂ r₀ hl₂ (by omega) hr0_eq2
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij.ne
    · exact ⟨p₀, hp₀, w r₁, mem_cyclicArc_zero hk_pos w r₁ hl₁, hadj01⟩
    · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ hl₀, p₂, hp₂, hadj20.symm⟩
    · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ hl₀, x₀, hx₀K, hadj₀.symm⟩
    · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ hl₁, p₀, hp₀, hadj01.symm⟩
    · exact absurd rfl hij.ne
    · exact ⟨p₁, hp₁, w r₂, mem_cyclicArc_zero hk_pos w r₂ hl₂, hadj12⟩
    · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ hl₁, x₁, hx₁K, hadj₁.symm⟩
    · exact ⟨p₂, hp₂, w r₀, mem_cyclicArc_zero hk_pos w r₀ hl₀, hadj20⟩
    · exact ⟨w r₂, mem_cyclicArc_zero hk_pos w r₂ hl₂, p₁, hp₁, hadj12.symm⟩
    · exact absurd rfl hij.ne
    · exact ⟨w r₂, mem_cyclicArc_zero hk_pos w r₂ hl₂, x₂, hx₂K, hadj₂.symm⟩
    · exact ⟨x₀, hx₀K, w r₀, mem_cyclicArc_zero hk_pos w r₀ hl₀, hadj₀⟩
    · exact ⟨x₁, hx₁K, w r₁, mem_cyclicArc_zero hk_pos w r₁ hl₁, hadj₁⟩
    · exact ⟨x₂, hx₂K, w r₂, mem_cyclicArc_zero hk_pos w r₂ hl₂, hadj₂⟩
    · exact absurd rfl hij.ne

private lemma k23_minor_of_two_nonconsec_attachments {G : SimpleGraph V} {k : ℕ} (hk3 : 3 ≤ k)
    [NeZero k] (w : Fin k → V) (hw_inj : Function.Injective w)
    (hw_adj : ∀ i : Fin k, G.Adj (w i) (w (i + 1)))
    {Kset : Set V} (hK_ne : Kset.Nonempty) (hK_conn : (G.induce Kset).Connected)
    (hK_disj : ∀ z ∈ Kset, ∀ i : Fin k, z ≠ w i)
    {A : Finset (Fin k)} (hA_def : ∀ r ∈ A, ∃ x ∈ Kset, G.Adj x (w r))
    (hconsec : ∀ r : Fin k, ¬ (r ∈ A ∧ r + 1 ∈ A)) (hA2 : A.card = 2) :
    IsMinor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  classical
  have hk_pos : 0 < k := by omega
  let g : Fin A.card ↪o Fin k := A.orderEmbOfFin rfl
  let r₀ := g ⟨0, by omega⟩
  let r₁ := g ⟨1, by omega⟩
  have hr0A : r₀ ∈ A := A.orderEmbOfFin_mem rfl _
  have hr1A : r₁ ∈ A := A.orderEmbOfFin_mem rfl _
  have h01 : r₀ < r₁ := g.strictMono (Fin.mk_lt_mk.mpr (by omega))
  have h01_val : r₀.val < r₁.val := h01
  have hr0_1_ne : r₀ + 1 ≠ r₁ := fun h ↦ hconsec r₀ ⟨hr0A, h ▸ hr1A⟩
  have hr1_1_ne : r₁ + 1 ≠ r₀ := fun h ↦ hconsec r₁ ⟨hr1A, h ▸ hr0A⟩
  have hgap1 : 2 ≤ r₁.val - r₀.val := by
    by_contra hlt
    have heq : r₀ + 1 = r₁ := Fin.ext <| by
      rw [fin_add_one_val_eq (by omega)]
      have := r₁.isLt
      split_ifs <;> omega
    exact hr0_1_ne heq
  have hgap2 : r₁.val - r₀.val + 2 ≤ k := by
    by_contra hlt
    have hr1_lt := r₁.isLt
    have heq : r₁ + 1 = r₀ := Fin.ext <| by
      rw [fin_add_one_val_eq (by omega)]
      split_ifs <;> omega
    exact hr1_1_ne heq
  let l₀ := r₁.val - r₀.val - 1
  let l₁ := k - (r₁.val - r₀.val) - 1
  have hl₀ : 1 ≤ l₀ := by omega
  have hl₁ : 1 ≤ l₁ := by omega
  let B : Fin 2 ⊕ Fin 3 → Set V := fun u ↦ match u with
    | Sum.inl 0 => cyclicArc hk_pos w r₀ 1
    | Sum.inl 1 => cyclicArc hk_pos w r₁ 1
    | Sum.inr 0 => cyclicArc hk_pos w (r₀ + 1) l₀
    | Sum.inr 1 => cyclicArc hk_pos w (r₁ + 1) l₁
    | Sum.inr 2 => Kset
  have h_s1 : r₀ + 1 = r₀ + ⟨1 % k, Nat.mod_lt 1 hk_pos⟩ := Fin.ext <| by
    change (r₀.val + (1 : Fin k).val) % k = (r₀.val + 1 % k) % k
    rfl
  have h_s2 : r₁ = r₀ + ⟨(r₁.val - r₀.val) % k, Nat.mod_lt _ hk_pos⟩ :=
    fin_eq_add_diff hk_pos h01.le
  have h_s3 : r₁ + 1 = r₀ + ⟨(r₁.val - r₀.val + 1) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext <| by
    rw [fin_add_one_val_eq (by omega)]
    have hlt_s3 : r₁.val - r₀.val + 1 < k := by omega
    change (if r₁.val + 1 < k then r₁.val + 1 else 0) =
      (r₀.val + (r₁.val - r₀.val + 1) % k) % k
    rw [Nat.mod_eq_of_lt hlt_s3]
    have hr1_lt := r₁.isLt
    split_ifs with hlt1
    · rw [show r₀.val + (r₁.val - r₀.val + 1) = r₁.val + 1 by omega, Nat.mod_eq_of_lt hlt1]
    · rw [show r₀.val + (r₁.val - r₀.val + 1) = k by omega, Nat.mod_self]
  have h_r1_01 : r₁ = (r₀ + 1) + ⟨l₀ % k, Nat.mod_lt l₀ hk_pos⟩ := Fin.ext <| by
    have hr01 : (r₀ + 1).val = r₀.val + 1 := by
      rw [fin_add_one_val_eq (by omega)]
      have := r₁.isLt
      split_ifs <;> omega
    change r₁.val = ((r₀ + 1).val + l₀ % k) % k
    rw [hr01, Nat.mod_eq_of_lt (by omega : l₀ < k),
      show r₀.val + 1 + l₀ = r₁.val by omega, Nat.mod_eq_of_lt r₁.isLt]
  have h_r0_11 : r₀ = (r₁ + 1) + ⟨l₁ % k, Nat.mod_lt l₁ hk_pos⟩ := Fin.ext <| by
    change r₀.val = ((r₁.val + (1 : Fin k).val) % k + l₁ % k) % k
    have h1 : (1 : Fin k).val = 1 % k := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega : 1 < k), Nat.mod_eq_of_lt (by omega : l₁ < k),
      Nat.mod_add_mod, show r₁.val + 1 + l₁ = r₀.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt r₀.isLt]
  have h_s3_s1 : r₁ + 1 = (r₀ + 1) + ⟨(r₁.val - r₀.val) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext <| by
    have hr01 : (r₀ + 1).val = r₀.val + 1 := by
      rw [fin_add_one_val_eq (by omega)]
      have := r₁.isLt
      split_ifs <;> omega
    rw [fin_add_one_val_eq (by omega)]
    change (if r₁.val + 1 < k then r₁.val + 1 else 0) =
      ((r₀ + 1).val + (r₁.val - r₀.val) % k) % k
    rw [hr01, Nat.mod_eq_of_lt (by omega : r₁.val - r₀.val < k)]
    have hr1_lt := r₁.isLt
    split_ifs with hlt1
    · rw [show r₀.val + 1 + (r₁.val - r₀.val) = r₁.val + 1 by omega, Nat.mod_eq_of_lt hlt1]
    · rw [show r₀.val + 1 + (r₁.val - r₀.val) = k by omega, Nat.mod_self]
  have h_s3_s2 : r₁ + 1 = r₁ + ⟨1 % k, Nat.mod_lt 1 hk_pos⟩ := Fin.ext <| by
    change (r₁.val + (1 : Fin k).val) % k = (r₁.val + 1 % k) % k
    rfl
  have hB_disj_K : ∀ u : Fin 2 ⊕ Fin 3, u ≠ Sum.inr 2 → Disjoint (B u) Kset := by
    intro u hu; rw [Set.disjoint_left]; rintro z hz hzK
    rcases u with a | b
    · fin_cases a <;> · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
    · fin_cases b
      · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
      · obtain ⟨_, _, rfl⟩ := hz; exact hK_disj _ hzK _ rfl
      · exact hu rfl
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro u; rcases u with a | b
    · fin_cases a <;> exact ⟨_, mem_cyclicArc_zero hk_pos w _ le_rfl⟩
    · fin_cases b
      · exact ⟨_, mem_cyclicArc_zero hk_pos w _ (by omega)⟩
      · exact ⟨_, mem_cyclicArc_zero hk_pos w _ (by omega)⟩
      · exact hK_ne
  · intro u; rcases u with a | b
    · fin_cases a
      · exact cyclicArc_connected hk_pos w hw_adj r₀ le_rfl
      · exact cyclicArc_connected hk_pos w hw_adj r₁ le_rfl
    · fin_cases b
      · exact cyclicArc_connected hk_pos w hw_adj (r₀ + 1) hl₀
      · exact cyclicArc_connected hk_pos w hw_adj (r₁ + 1) hl₁
      · exact hK_conn
  · intro u v huv
    have hd_0_r0 : Disjoint (B (Sum.inl 0)) (B (Sum.inr 0)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_s1 (le_refl 1) (by omega)
    have hd_0_1 : Disjoint (B (Sum.inl 0)) (B (Sum.inl 1)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_s2 (by omega) (by omega)
    have hd_0_r1 : Disjoint (B (Sum.inl 0)) (B (Sum.inr 1)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_s3 (by omega) (by omega)
    have hd_r0_1 : Disjoint (B (Sum.inr 0)) (B (Sum.inl 1)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_r1_01 (le_refl l₀)
        (by omega)
    have hd_r0_r1 : Disjoint (B (Sum.inr 0)) (B (Sum.inr 1)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_s3_s1 (by omega)
        (by omega)
    have hd_1_r1 : Disjoint (B (Sum.inl 1)) (B (Sum.inr 1)) := by
      dsimp only [B]; exact cyclicArc_disjoint_of_offset hk_pos w hw_inj h_s3_s2 (le_refl 1)
        (by omega)
    rcases u with a | b <;> rcases v with a' | b'
    · fin_cases a <;> fin_cases a'
      · exact absurd rfl huv
      · exact hd_0_1
      · exact hd_0_1.symm
      · exact absurd rfl huv
    · fin_cases a <;> fin_cases b'
      · exact hd_0_r0
      · exact hd_0_r1
      · exact hB_disj_K (Sum.inl 0) Sum.inl_ne_inr
      · exact hd_r0_1.symm
      · exact hd_1_r1
      · exact hB_disj_K (Sum.inl 1) Sum.inl_ne_inr
    · fin_cases b <;> fin_cases a'
      · exact hd_0_r0.symm
      · exact hd_r0_1
      · exact hd_0_r1.symm
      · exact hd_1_r1.symm
      · exact (hB_disj_K (Sum.inl 0) Sum.inl_ne_inr).symm
      · exact (hB_disj_K (Sum.inl 1) Sum.inl_ne_inr).symm
    · fin_cases b <;> fin_cases b'
      · exact absurd rfl huv
      · exact hd_r0_r1
      · exact hB_disj_K (Sum.inr 0) (by decide)
      · exact hd_r0_r1.symm
      · exact absurd rfl huv
      · exact hB_disj_K (Sum.inr 1) (by decide)
      · exact (hB_disj_K (Sum.inr 0) (by decide)).symm
      · exact (hB_disj_K (Sum.inr 1) (by decide)).symm
      · exact absurd rfl huv
  · intro u v huv
    obtain ⟨x₀, hx₀K, hadj₀⟩ := hA_def r₀ hr0A
    obtain ⟨x₁, hx₁K, hadj₁⟩ := hA_def r₁ hr1A
    obtain ⟨p₀, hp₀, hadj_r0_1⟩ :=
      cyclicArc_adj_next hk_pos w hw_adj (r₀ + 1) r₁ hl₀ (by omega) h_r1_01
    obtain ⟨p₁, hp₁, hadj_r1_0⟩ :=
      cyclicArc_adj_next hk_pos w hw_adj (r₁ + 1) r₀ hl₁ (by omega) h_r0_11
    have edge_lr : ∀ (a : Fin 2) (b : Fin 3),
        ∃ x ∈ B (Sum.inl a), ∃ y ∈ B (Sum.inr b), G.Adj x y := fun a b ↦ by
      fin_cases a <;> fin_cases b
      · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ le_rfl,
          w (r₀ + 1), mem_cyclicArc_zero hk_pos w (r₀ + 1) hl₀, hw_adj r₀⟩
      · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ le_rfl, p₁, hp₁, hadj_r1_0.symm⟩
      · exact ⟨w r₀, mem_cyclicArc_zero hk_pos w r₀ le_rfl, x₀, hx₀K, hadj₀.symm⟩
      · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ le_rfl, p₀, hp₀, hadj_r0_1.symm⟩
      · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ le_rfl,
          w (r₁ + 1), mem_cyclicArc_zero hk_pos w (r₁ + 1) hl₁, hw_adj r₁⟩
      · exact ⟨w r₁, mem_cyclicArc_zero hk_pos w r₁ le_rfl, x₁, hx₁K, hadj₁.symm⟩
    rcases u with a | b <;> rcases v with a' | b'
    · simp [completeBipartiteGraph] at huv
    · exact edge_lr a b'
    · obtain ⟨x, hx, y, hy, hxy⟩ := edge_lr a' b
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · simp [completeBipartiteGraph] at huv

private lemma cycle_full_of_isOuterplanar_isVertexConnected {G : SimpleGraph V}
    (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle)
    (hmax : ∀ (u' : V) (c' : G.Walk u' u'), c'.IsCycle → c'.length ≤ c.length) :
    ∀ z : V, z ∈ c.support := by
  classical
  intro z₀
  by_contra hz₀
  let K := (G.induce {x | x ∉ c.support}).connectedComponentMk ⟨z₀, hz₀⟩
  let Kset : Set V := Subtype.val '' K.supp
  let w : Fin c.length → V := fun i ↦ c.getVert i.val
  have hk3 : 3 ≤ c.length := hc.three_le_length
  let _ : NeZero c.length := ⟨by omega⟩
  have hw_inj : Function.Injective w := cycle_getVert_inj hc
  have hw_adj : ∀ i : Fin c.length, G.Adj (w i) (w (i + 1)) := cycle_getVert_adj_add_one c hc
  have hK_ne : Kset.Nonempty := ⟨z₀, ⟨z₀, hz₀⟩, K.mem_supp_iff _ |>.mpr rfl, rfl⟩
  have hK_conn : (G.induce Kset).Connected := by
    let iso : K.toSimpleGraph ≃g G.induce Kset :=
      { toEquiv := Equiv.Set.image Subtype.val K.supp Subtype.val_injective
        map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mp K.connected_toSimpleGraph
  have hK_disj_w : ∀ z ∈ Kset, ∀ i : Fin c.length, z ≠ w i := by
    rintro _ ⟨⟨z, hz⟩, _, rfl⟩ i rfl
    exact hz (c.getVert_mem_support i.val)
  obtain ⟨A, hA_iff, hA2⟩ := cycle_attachment_ge_two h2 hc hz₀
  have hA_def : ∀ r ∈ A, ∃ x ∈ Kset, G.Adj x (w r) := fun r hr ↦ (hA_iff r).mp hr
  by_cases hconsec : ∃ r : Fin c.length, r ∈ A ∧ r + 1 ∈ A
  · obtain ⟨r, hr0, hr1⟩ := hconsec
    obtain ⟨x₀, hx₀, hadj₀⟩ := hA_def r hr0
    obtain ⟨x₁, hx₁, hadj₁⟩ := hA_def (r + 1) hr1
    have hK_reach : (G.induce Kset).Reachable ⟨x₁, hx₁⟩ ⟨x₀, hx₀⟩ :=
      hK_conn.preconnected ⟨x₁, hx₁⟩ ⟨x₀, hx₀⟩
    let pK := hK_reach.some.toPath
    let embK : G.induce Kset ↪g G :=
      { toEmbedding := ⟨Subtype.val, Subtype.val_injective⟩, map_rel_iff' := Iff.rfl }
    let Q : G.Walk x₁ x₀ := pK.val.map embK.toHom
    have hQ : Q.IsPath := pK.property.map embK.injective
    have hQ_supp : ∀ z ∈ Q.support, z ∈ Kset := by
      intro z hz
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨y, _, rfl⟩ := hz
      exact y.property
    obtain ⟨P, hP, hPlen, hPsupp⟩ := cycle_arc_path c hc r
    have hPQ_disj : P.support.Disjoint Q.support := List.disjoint_left.mpr fun z hzP hzQ ↦ by
      rcases hQ_supp z hzQ with ⟨⟨z', hz'⟩, _, rfl⟩
      exact hz' ((hPsupp z').mp hzP)
    have hr1_ne_r : w (r + 1) ≠ w r := hw_inj.ne fun h ↦ by
      have hval := congrArg Fin.val h
      rw [fin_add_one_val_eq (by omega)] at hval
      split_ifs at hval <;> omega
    have hs_ne : s(w (r + 1), x₁) ≠ s(x₀, w r) := by
      rw [ne_eq, Sym2.eq_iff]
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact hK_disj_w x₀ hx₀ (r + 1) h.symm
      · exact hr1_ne_r h
    let c' := Walk.cons hadj₁.symm (Q.append (Walk.cons hadj₀ P.reverse))
    have hc' : c'.IsCycle := hP.isCycle_cons_append_cons_reverse hQ hPQ_disj hadj₁.symm hadj₀ hs_ne
    have hlen_gt : c.length < c'.length := by
      simp [c', Walk.length_cons, Walk.length_append, Walk.length_reverse, hPlen]
      omega
    exact absurd (hmax _ c' hc') (by omega)
  · push Not at hconsec
    by_cases hA3 : 3 ≤ A.card
    · exact absurd
        (k4_minor_of_three_attachments hk3 w hw_inj hw_adj hK_ne hK_conn hK_disj_w hA_def hA3) hO.1
    · exact absurd
        (k23_minor_of_two_nonconsec_attachments hk3 w hw_inj hw_adj hK_ne hK_conn hK_disj_w hA_def
          (fun r h ↦ hconsec r h.1 h.2) (by omega)) hO.2

private lemma hasNoncrossingEdges_of_hamiltonian_isOuterplanar {m : ℕ} {H : SimpleGraph (Fin m)}
    [NeZero m] (hO : H.IsOuterplanar) (hadj : ∀ i : Fin m, H.Adj i (i + 1)) :
    H.HasNoncrossingEdges := by
  rintro ⟨i, j, k, l, hij, hjk, hkl, hik, hjl⟩
  have hlt_ij : i.val < j.val := hij
  have hlt_jk : j.val < k.val := hjk
  have hlt_kl : k.val < l.val := hkl
  have hm4 : 4 ≤ m := by have := l.isLt; omega
  have hm_pos : 0 < m := by omega
  let l₀ := j.val - i.val
  let l₁ := k.val - j.val
  let l₂ := l.val - k.val
  let l₃ := m - (l.val - i.val)
  have hl₀ : 1 ≤ l₀ := by omega
  have hl₁ : 1 ≤ l₁ := by omega
  have hl₂ : 1 ≤ l₂ := by omega
  have hl₃ : 1 ≤ l₃ := by omega
  have hj_eq : j = i + ⟨l₀ % m, Nat.mod_lt l₀ hm_pos⟩ := fin_eq_add_diff hm_pos hij.le
  have hk_eq : k = i + ⟨(k.val - i.val) % m, Nat.mod_lt _ hm_pos⟩ :=
    fin_eq_add_diff hm_pos (hij.trans hjk).le
  have hl_eq : l = i + ⟨(l.val - i.val) % m, Nat.mod_lt _ hm_pos⟩ :=
    fin_eq_add_diff hm_pos (hij.trans (hjk.trans hkl)).le
  have hk_eq1 : k = j + ⟨l₁ % m, Nat.mod_lt l₁ hm_pos⟩ := fin_eq_add_diff hm_pos hjk.le
  have hl_eq1 : l = j + ⟨(l.val - j.val) % m, Nat.mod_lt _ hm_pos⟩ :=
    fin_eq_add_diff hm_pos (hjk.trans hkl).le
  have hl_eq2 : l = k + ⟨l₂ % m, Nat.mod_lt l₂ hm_pos⟩ := fin_eq_add_diff hm_pos hkl.le
  have hi_eq3 : i = l + ⟨l₃ % m, Nat.mod_lt l₃ hm_pos⟩ :=
    fin_eq_add_wrap hm_pos (hij.trans (hjk.trans hkl))
  let B : Fin 4 → Set (Fin m) := fun t ↦ match t with
    | 0 => cyclicArc hm_pos id i l₀
    | 1 => cyclicArc hm_pos id j l₁
    | 2 => cyclicArc hm_pos id k l₂
    | 3 => cyclicArc hm_pos id l l₃
  have hK4 : IsMinor (completeGraph (Fin 4)) H := by
    refine ⟨B, ?_, ?_, ?_, ?_⟩
    · intro t; fin_cases t
      · exact ⟨i, mem_cyclicArc_zero hm_pos id i hl₀⟩
      · exact ⟨j, mem_cyclicArc_zero hm_pos id j hl₁⟩
      · exact ⟨k, mem_cyclicArc_zero hm_pos id k hl₂⟩
      · exact ⟨l, mem_cyclicArc_zero hm_pos id l hl₃⟩
    · intro t; fin_cases t
      · exact cyclicArc_connected hm_pos id hadj i hl₀
      · exact cyclicArc_connected hm_pos id hadj j hl₁
      · exact cyclicArc_connected hm_pos id hadj k hl₂
      · exact cyclicArc_connected hm_pos id hadj l hl₃
    · intro s t hst
      have hl_lt := l.isLt
      have hd01 : Disjoint (B 0) (B 1) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hj_eq (le_refl l₀) (by omega)
      have hd02 : Disjoint (B 0) (B 2) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hk_eq (by omega) (by omega)
      have hd03 : Disjoint (B 0) (B 3) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hl_eq (by omega) (by omega)
      have hd12 : Disjoint (B 1) (B 2) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hk_eq1 (le_refl l₁) (by omega)
      have hd13 : Disjoint (B 1) (B 3) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hl_eq1 (by omega) (by omega)
      have hd23 : Disjoint (B 2) (B 3) := by
        dsimp only [B]; exact cyclicArc_disjoint_of_offset hm_pos id Function.injective_id
          hl_eq2 (le_refl l₂) (by omega)
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst
      · exact hd01
      · exact hd02
      · exact hd03
      · exact hd01.symm
      · exact absurd rfl hst
      · exact hd12
      · exact hd13
      · exact hd02.symm
      · exact hd12.symm
      · exact absurd rfl hst
      · exact hd23
      · exact hd03.symm
      · exact hd13.symm
      · exact hd23.symm
      · exact absurd rfl hst
    · intro s t hst
      have hl_lt := l.isLt
      obtain ⟨p₀, hp₀, hadj01⟩ := cyclicArc_adj_next hm_pos id hadj i j hl₀ (by omega) hj_eq
      obtain ⟨p₁, hp₁, hadj12⟩ := cyclicArc_adj_next hm_pos id hadj j k hl₁ (by omega) hk_eq1
      obtain ⟨p₂, hp₂, hadj23⟩ := cyclicArc_adj_next hm_pos id hadj k l hl₂ (by omega) hl_eq2
      obtain ⟨p₃, hp₃, hadj30⟩ := cyclicArc_adj_next hm_pos id hadj l i hl₃ (by omega) hi_eq3
      fin_cases s <;> fin_cases t
      · exact absurd rfl hst.ne
      · exact ⟨p₀, hp₀, j, mem_cyclicArc_zero hm_pos id j hl₁, hadj01⟩
      · exact ⟨i, mem_cyclicArc_zero hm_pos id i hl₀, k, mem_cyclicArc_zero hm_pos id k hl₂, hik⟩
      · exact ⟨i, mem_cyclicArc_zero hm_pos id i hl₀, p₃, hp₃, hadj30.symm⟩
      · exact ⟨j, mem_cyclicArc_zero hm_pos id j hl₁, p₀, hp₀, hadj01.symm⟩
      · exact absurd rfl hst.ne
      · exact ⟨p₁, hp₁, k, mem_cyclicArc_zero hm_pos id k hl₂, hadj12⟩
      · exact ⟨j, mem_cyclicArc_zero hm_pos id j hl₁, l, mem_cyclicArc_zero hm_pos id l hl₃, hjl⟩
      · exact ⟨k, mem_cyclicArc_zero hm_pos id k hl₂, i, mem_cyclicArc_zero hm_pos id i hl₀,
          hik.symm⟩
      · exact ⟨k, mem_cyclicArc_zero hm_pos id k hl₂, p₁, hp₁, hadj12.symm⟩
      · exact absurd rfl hst.ne
      · exact ⟨p₂, hp₂, l, mem_cyclicArc_zero hm_pos id l hl₃, hadj23⟩
      · exact ⟨p₃, hp₃, i, mem_cyclicArc_zero hm_pos id i hl₀, hadj30⟩
      · exact ⟨l, mem_cyclicArc_zero hm_pos id l hl₃, j, mem_cyclicArc_zero hm_pos id j hl₁,
          hjl.symm⟩
      · exact ⟨l, mem_cyclicArc_zero hm_pos id l hl₃, p₂, hp₂, hadj23.symm⟩
      · exact absurd rfl hst.ne
  exact hO.1 hK4

/-- **Hamiltonian non-crossing characterization of $2$-connected outerplanar graphs**: every finite
$2$-vertex-connected outerplanar simple graph on $m = \lvert V \rvert \ge 3$ vertices admits a
bijection `e : Fin m ≃ V` starting at any prescribed `v₀` such that `G.comap e.toEmbedding` is a
non-crossing interval graph with closing edge $0 \sim m - 1$. -/
theorem IsOuterplanar.exists_noncrossingInterval_equiv_of_isVertexConnected
    [Finite V] {G : SimpleGraph V} (hO : G.IsOuterplanar)
    (h2 : G.IsVertexConnected 2) (v₀ : V) :
    ∃ (e : Fin (Nat.card V) ≃ V),
      e ⟨0, by have := h2.add_one_le_natCard; omega⟩ = v₀ ∧
      (G.comap e.toEmbedding).IsNoncrossingInterval ∧
      (G.comap e.toEmbedding).Adj
        ⟨0, by have := h2.add_one_le_natCard; omega⟩
        ⟨Nat.card V - 1, by have := h2.add_one_le_natCard; omega⟩ := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hm3 : 3 ≤ Fintype.card V := by
    have := h2.add_one_le_natCard
    rwa [Nat.card_eq_fintype_card] at this
  have hcard_eq : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card).symm
  let _ : NeZero (Nat.card V) := ⟨by omega⟩
  obtain ⟨u, c, hc, hmax⟩ := exists_max_isCycle h2
  have hc3 : 3 ≤ c.length := hc.three_le_length
  let _ : NeZero c.length := ⟨by omega⟩
  have hfull : ∀ z : V, z ∈ c.support :=
    cycle_full_of_isOuterplanar_isVertexConnected hO h2 hc hmax
  let w : Fin c.length → V := fun i ↦ c.getVert i.val
  have hw_inj : Function.Injective w := cycle_getVert_inj hc
  have hw_surj : Function.Surjective w := fun z ↦
    closedWalk_exists_fin_getVert_eq (by omega) (hfull z)
  let e_base : Fin c.length ≃ V := Equiv.ofBijective w ⟨hw_inj, hw_surj⟩
  have hk_eq : c.length = Fintype.card V := by
    rw [← Fintype.card_fin c.length]
    exact Fintype.card_congr e_base
  let e_k : Fin (Nat.card V) ≃ Fin c.length := finCongr (hcard_eq.symm.trans hk_eq.symm)
  let s : Fin c.length := e_base.symm v₀
  let e : Fin (Nat.card V) ≃ V := (e_k.trans (finCycle s)).trans e_base
  have he0 : e ⟨0, by omega⟩ = v₀ := by
    change e_base (finCycle s (e_k ⟨0, by omega⟩)) = v₀
    have hek0 : e_k ⟨0, by omega⟩ = 0 := Fin.ext (by simp [e_k])
    rw [hek0]
    simp [finCycle, s]
  have hw_adj : ∀ i : Fin c.length, G.Adj (w i) (w (i + 1)) := cycle_getVert_adj_add_one c hc
  have he_adj : ∀ i : Fin (Nat.card V), (G.comap e.toEmbedding).Adj i (i + 1) := by
    intro i
    change G.Adj (e_base (e_k i + s)) (e_base (e_k (i + 1) + s))
    have hk_add : e_k (i + 1) = e_k i + 1 := Fin.ext <| by
      change ((i.val + (1 : Fin (Nat.card V)).val) % Nat.card V) =
        ((i.val + (1 : Fin c.length).val) % c.length)
      have h1V : (1 : Fin (Nat.card V)).val = 1 := fin_val_one (by omega)
      have h1c : (1 : Fin c.length).val = 1 := fin_val_one (by omega)
      rw [h1V, h1c, hk_eq, hcard_eq]
    rw [hk_add, add_right_comm]
    exact hw_adj (e_k i + s)
  let iso : G.comap e.toEmbedding ≃g G := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hO_H : (G.comap e.toEmbedding).IsOuterplanar := iso.isOuterplanar_iff.mpr hO
  have hNC : (G.comap e.toEmbedding).HasNoncrossingEdges :=
    hasNoncrossingEdges_of_hamiltonian_isOuterplanar hO_H he_adj
  have hNI : (G.comap e.toEmbedding).IsNoncrossingInterval := by
    refine ⟨by omega, hNC, fun i hi ↦ ?_⟩
    have hi1 : i + 1 = ⟨i.val + 1, hi⟩ := Fin.ext <| by
      rw [Fin.val_add, fin_val_one (by omega), Nat.mod_eq_of_lt hi]
    rw [← hi1]
    exact he_adj i
  have hclose : (G.comap e.toEmbedding).Adj
      ⟨0, by omega⟩ ⟨Nat.card V - 1, by omega⟩ := by
    have hadd : (⟨Nat.card V - 1, by omega⟩ : Fin (Nat.card V)) + 1 = ⟨0, by omega⟩ := Fin.ext <| by
      rw [Fin.val_add, fin_val_one (by omega)]
      dsimp
      rw [show Nat.card V - 1 + 1 = Nat.card V by omega, Nat.mod_self]
    exact (hadd ▸ he_adj ⟨Nat.card V - 1, by omega⟩).symm
  exact ⟨e, he0, hNI, hclose⟩

/-- Cut-vertex-free formulation of `exists_noncrossingInterval_equiv_of_isVertexConnected` for
finite connected outerplanar simple graphs on at least $3$ vertices without cut vertices. -/
theorem IsOuterplanar.exists_noncrossingInterval_equiv_of_not_isCutVertex
    [Finite V] {G : SimpleGraph V} (hO : G.IsOuterplanar) (hconn : G.Connected)
    (hcut : ∀ v : V, ¬ G.IsCutVertex v) (hcard : 3 ≤ Nat.card V) (v₀ : V) :
    ∃ (e : Fin (Nat.card V) ≃ V),
      e ⟨0, by omega⟩ = v₀ ∧
      (G.comap e.toEmbedding).IsNoncrossingInterval ∧
      (G.comap e.toEmbedding).Adj ⟨0, by omega⟩ ⟨Nat.card V - 1, by omega⟩ := by
  have h2 : G.IsVertexConnected 2 := by
    rw [isVertexConnected_two_iff]
    refine ⟨?_, hconn, hcut⟩
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  exact hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 v₀

end BiconnectedHamiltonian

end SimpleGraph
