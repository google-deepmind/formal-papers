module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarCheck
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarChopping
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarReduce

/-!
# Simultaneous Induction and Proof of the Chen--Yu Planar Circumference Theorem

This module completes the pure-proof under standard Lean axioms of the Chen--Yu (2002) planar
circumference theorem:

* `stmtA_three`: base case `StmtA 3` for $3$-vertex circuit graphs.
* `stmtA_step`: inductive step proving `StmtA n` from `∀ m < n, 3 ≤ m → StmtA m ∧ StmtB m` for
  $n \ge 4$ via degree-$2$ reduction and the outer-face chopping loop.
* `stmtAB_all`: simultaneous strong induction establishing `StmtA n ∧ StmtB n` for all $n \ge 3$.
* `exists_chenYu_cycle_walk`: every finite $3$-vertex-connected topologically planar simple graph
  contains a cycle walk of length $m \ge |V|^{\log_3 2}$ (giving constant $D = 1$).
-/

@[expose] public section

namespace ChenYuPlanar

open SimpleGraph Set Real
open PaperLib.Combinatorics.StructuralDecomposition (OuterBlockDecomp)

/-! ### 1. Local lifting, weight-splitting, and triangle helpers -/

section LocalHelpers

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

private lemma lift_walk_induce {V : Type*} {G : SimpleGraph V} {B : Set V}
    {r v : V} (hr : r ∈ B) (hv : v ∈ B) (pB : (G.induce B).Walk ⟨r, hr⟩ ⟨v, hv⟩) :
    ∃ P : G.Walk r v,
      (pB.IsPath → P.IsPath) ∧
      (∀ z ∈ P.support, z ∈ B) ∧
      ∀ w : V → ℝ, pathWeight w P = pathWeight (w ∘ Subtype.val) pB := by
  let P : G.Walk r v := pB.map (Embedding.induce B).toHom
  have hsupp : P.support = pB.support.map Subtype.val :=
    Walk.support_map (Embedding.induce B).toHom pB
  refine ⟨P, fun hp ↦ ?_, fun z hz ↦ ?_, fun w ↦ pathWeight_map (Embedding.induce B).toHom w pB⟩
  · rw [Walk.isPath_def, hsupp]
    exact hp.support_nodup.map Subtype.val_injective
  · rw [hsupp, List.mem_map] at hz
    obtain ⟨t, -, rfl⟩ := hz
    exact t.property

private lemma betaWeight_induce_compl_pair {V : Type*} [Finite V] (w : V → ℝ) {B : Set V}
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    betaWeight (w ∘ Subtype.val) (univ \ ({⟨a, ha⟩, ⟨b, hb⟩} : Set B)) =
      betaWeight w (B \ {a, b}) := by
  have himg : Subtype.val '' (univ \ ({⟨a, ha⟩, ⟨b, hb⟩} : Set B)) = B \ {a, b} := by
    ext z
    simp only [mem_image, mem_sdiff, mem_univ, mem_insert_iff, mem_singleton_iff, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x.property, ?_⟩
      rintro (h | h)
      · exact hx (Or.inl (Subtype.ext h))
      · exact hx (Or.inr (Subtype.ext h))
    · rintro ⟨hzB, hzn⟩
      refine ⟨⟨z, hzB⟩, ?_, rfl⟩
      rintro (h | h)
      · exact hzn (Or.inl (congrArg Subtype.val h))
      · exact hzn (Or.inr (congrArg Subtype.val h))
  rw [← betaWeight_image w Subtype.val_injective, himg]

private lemma betaWeight_split_B {V : Type} [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v) (w : V → ℝ) :
    betaWeight w (univ \ ({u, v} : Set V)) =
      betaWeight w (s.Bᶜ \ {u}) + betaWeight w (s.B \ {v}) ∧
    betaWeight w (s.B \ {v}) =
      (w s.aT) ^ logb 2 3 + betaWeight w (s.B \ {s.aT, v}) := by
  constructor
  · have hunion : univ \ ({u, v} : Set V) = (s.Bᶜ \ {u}) ∪ (s.B \ {v}) := by
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, mem_union,
        mem_compl_iff]
      by_cases hzB : z ∈ s.B
      · have hzu : z ≠ u := fun h ↦ s.u_notMem_B (h ▸ hzB)
        tauto
      · have hzv : z ≠ v := fun h ↦ hzB (h ▸ s.v_mem_B)
        tauto
    have hdisj : Disjoint (s.Bᶜ \ {u}) (s.B \ {v}) := by
      rw [Set.disjoint_left]
      rintro z ⟨h1, -⟩ ⟨h2, -⟩
      exact h1 h2
    rw [hunion, betaWeight_union w hdisj]
  · have hins : s.B \ ({v} : Set V) = insert s.aT (s.B \ {s.aT, v}) := by
      ext z
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
      by_cases hza : z = s.aT
      · subst hza; simp [s.aT_mem_B, s.hav]
      · tauto
    rw [hins, betaWeight_insert w (by simp)]

private lemma walk_eq_single_edge_of_support_le_two {V : Type*} {G : SimpleGraph V}
    {a b : V} (p : G.Walk a b) (hab : a ≠ b) (hlen : p.support.length ≤ 2) :
    ∃ h : G.Adj a b, p = Walk.cons h Walk.nil := by
  cases p with
  | nil => exact (hab rfl).elim
  | cons h q =>
    cases q with
    | nil => exact ⟨h, rfl⟩
    | cons _ _ => simp at hlen

private lemma triangle_path_of_card_three {V : Type*} [Finite V] {G : SimpleGraph V}
    {C : List V} (hC : IsSimpleCycle G C) (hcard : Nat.card V = 3)
    {u v : V} (huv : u ≠ v) :
    ∃ (z : V) (p : G.Walk u v),
      z ≠ u ∧ z ≠ v ∧ univ \ ({u, v} : Set V) = {z} ∧
      p.IsPath ∧ s(u, v) ∉ p.edges ∧ ∀ w : V → ℝ, pathWeight w p = w z := by
  classical
  have hC_ge3 : 3 ≤ C.length := hC.2.1
  have hC_le3 : C.length ≤ 3 := by
    have hfin := Fintype.ofFinite V
    have h1 : C.toFinset.card ≤ Fintype.card V := Finset.card_le_univ _
    rw [List.toFinset_card_of_nodup hC.1, ← Nat.card_eq_fintype_card, hcard] at h1
    exact h1
  have hC_len : C.length = 3 := by omega
  rcases hC_eq : C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [hC_eq] at hC_len
  · simp [hC_eq] at hC_len
  · simp [hC_eq] at hC_len
  · have hnd : [a, b, c].Nodup := hC_eq ▸ hC.1
    have hab : a ≠ b := (by simpa using hnd : (a ≠ b ∧ a ≠ c) ∧ b ≠ c).1.1
    have hac : a ≠ c := (by simpa using hnd : (a ≠ b ∧ a ≠ c) ∧ b ≠ c).1.2
    have hbc : b ≠ c := (by simpa using hnd : (a ≠ b ∧ a ≠ c) ∧ b ≠ c).2
    have hall : ∀ x : V, x = a ∨ x = b ∨ x = c := by
      have hfin := Fintype.ofFinite V
      have hsub : ([a, b, c] : List V).toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnd, ← Nat.card_eq_fintype_card, hcard]; rfl
      intro x
      have hx : x ∈ ([a, b, c] : List V) := by
        rw [← List.mem_toFinset, hsub]; exact Finset.mem_univ x
      simpa using hx
    have hstep : ∀ i (hi : i < 3), G.Adj ([a, b, c][i]'hi) ([a, b, c][(i + 1) % 3]'(Nat.mod_lt _
        (by omega))) := fun i hi ↦ by
      have h := hC.2.2 i (by rw [hC_eq]; exact hi)
      simpa [hC_eq] using h
    have hab_adj : G.Adj a b := hstep 0 (by omega)
    have hbc_adj : G.Adj b c := hstep 1 (by omega)
    have hca_adj : G.Adj c a := hstep 2 (by omega)
    have hadj_all : ∀ x y : V, x ≠ y → G.Adj x y := fun x y hxy ↦ by
      rcases hall x with rfl | rfl | rfl <;> rcases hall y with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab_adj
      · exact hca_adj.symm
      · exact hab_adj.symm
      · exact (hxy rfl).elim
      · exact hbc_adj
      · exact hca_adj
      · exact hbc_adj.symm
      · exact (hxy rfl).elim
    have hz_ex : ∃ z : V, z ≠ u ∧ z ≠ v := by
      by_cases ha : a ≠ u ∧ a ≠ v
      · exact ⟨a, ha⟩
      · by_cases hb : b ≠ u ∧ b ≠ v
        · exact ⟨b, hb⟩
        · refine ⟨c, ?_, ?_⟩ <;> rcases hall u with rfl | rfl | rfl <;>
            rcases hall v with rfl | rfl | rfl <;> simp_all [ne_comm]
    obtain ⟨z, hzu, hzv⟩ := hz_ex
    have hcompl : univ \ ({u, v} : Set V) = {z} := by
      ext x
      simp only [mem_sdiff, mem_univ, true_and, mem_insert_iff, mem_singleton_iff, not_or]
      constructor
      · rintro ⟨hxu, hxv⟩
        rcases hall x with rfl | rfl | rfl <;> rcases hall u with rfl | rfl | rfl <;>
          rcases hall v with rfl | rfl | rfl <;> rcases hall z with rfl | rfl | rfl <;>
          simp_all
      · rintro rfl; exact ⟨hzu, hzv⟩
    let p : G.Walk u v := Walk.cons (hadj_all u z hzu.symm) (Walk.cons (hadj_all z v hzv) Walk.nil)
    have hp : p.IsPath := by
      rw [Walk.isPath_def]
      simp [p, hzu.symm, hzv, huv]
    refine ⟨z, p, hzu, hzv, hcompl, hp, notMem_edges_of_isPath_two_le hp (by simp [p]),
      fun w ↦ by
        rw [pathWeight_cons_of_not_nil w _ _ (not_nil_of_ne _ hzv),
          pathWeight_cons_nil, add_zero]⟩
  · simp [hC_eq] at hC_len

end LocalHelpers

/-! ### 2. Base case `StmtA 3` and inductive step `stmtA_step` -/

section SimultaneousInduction

/-- Base case `StmtA 3` for $3$-vertex circuit graphs. -/
theorem stmtA_three : StmtA 3 := by
  intro V _ G ν γ C hcard hG u v huv w hw
  have huv_ne : u ≠ v := (hG.outer.cycle.adj_of_mem_cycleEdgeSet huv).ne
  obtain ⟨z, p, -, -, hcompl, hp, hnoE, hwt⟩ :=
    triangle_path_of_card_three hG.outer.cycle hcard huv_ne
  refine ⟨p, hp, hnoE, ?_⟩
  rw [hcompl, betaWeight_singleton, hwt w, ← rpow_mul (hw z), mul_comm, ← inv_logb 2 3,
    inv_mul_cancel₀ (ne_of_gt beta_pos), rpow_one]

/-- Inductive step for Statement (A): for `4 ≤ n`, proves `StmtA n` from the simultaneous
strong induction hypothesis `∀ m < n, 3 ≤ m → StmtA m ∧ StmtB m`. -/
theorem stmtA_step {n : ℕ} (hn : 4 ≤ n)
    (ih : ∀ m < n, 3 ≤ m → StmtA m ∧ StmtB m) : StmtA n := by
  intro V _ G ν γ C hcard hG u v huv w hw
  classical
  have ih' : ∀ m < Nat.card V, 3 ≤ m → StmtA m ∧ StmtB m := hcard ▸ ih
  obtain ⟨C₁, hG₁, hC1_edges, hdeg2 | hne⟩ := initChoppingState hG huv
  · -- Branch A0: `v` has degree $2$ with neighbors `u`, `a₁`; smooth via `degTwoReduce_circuit`
    obtain ⟨a₁, hua1, hvu, hva1, hdeg⟩ := hdeg2
    have hvC1 : v ∈ C₁ := (mem_of_mem_cycleEdgeSet (hC1_edges.symm ▸ huv)).2
    obtain ⟨C', γ', hC'_circ, hC'_edge⟩ :=
      degTwoReduce_circuit hG₁ (by omega) hvC1 hua1 hvu hva1 hdeg
    let Vv : Set V := {x : V | x ≠ v}
    have hVv_lt : Nat.card Vv < Nat.card V := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard
        (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ by
          have : v ∈ Vv := hEq.symm ▸ mem_univ v
          exact this rfl⟩)
        (Set.toFinite univ)
    obtain ⟨q, hq_p, hq_noE, hq_wt⟩ := (ih' _ hVv_lt hC'_circ.three_le_natCard).1
      rfl hC'_circ hC'_edge (w ∘ Subtype.val) (fun x ↦ hw x.val)
    obtain ⟨p0, hp0_p, -, -, hp0_sub, -, hp0_w⟩ := lift_addEdge_avoiding q hq_noE
    have hp0_isPath : p0.IsPath := hp0_p hq_p
    have hp0_nn : ¬ p0.Nil := not_nil_of_ne p0 hua1
    let p : G.Walk u v := p0.concat hva1.symm
    have hp_path : p.IsPath :=
      isPath_concat_of_notMem hp0_isPath hva1.symm (fun hm ↦ hp0_sub v hm rfl)
    have hp_len : 2 ≤ p.length := by
      rw [Walk.length_concat]
      cases h0 : p0 with
      | nil => exact (hp0_nn (h0 ▸ Walk.Nil.nil)).elim
      | cons _ _ => simp
    have hbeta : betaWeight (w ∘ Subtype.val)
        (univ \ ({⟨u, hvu.ne.symm⟩, ⟨a₁, hva1.ne.symm⟩} : Set Vv)) =
        betaWeight w (univ \ ({u, v} : Set V)) - (w a₁) ^ logb 2 3 := by
      rw [betaWeight_induce_compl_pair w hvu.ne.symm hva1.ne.symm]
      have hset : Vv \ ({u, a₁} : Set V) = (univ \ ({u, v} : Set V)) \ {a₁} := by
        ext z
        simp only [Vv, mem_sdiff, mem_ofPred_eq, mem_univ, true_and, mem_insert_iff,
          mem_singleton_iff]
        tauto
      have ha1_mem : a₁ ∈ univ \ ({u, v} : Set V) :=
        ⟨mem_univ _, fun h ↦ h.elim (fun h1 ↦ hua1 h1.symm) (fun h2 ↦ hva1.ne h2.symm)⟩
      rw [hset, betaWeight_diff_singleton w ha1_mem]
    have ha1_le : (w a₁) ^ logb 2 3 ≤ betaWeight w (univ \ ({u, v} : Set V)) :=
      betaWeight_le_of_mem (fun y _ ↦ hw y)
        ⟨mem_univ _, fun h ↦ h.elim (fun h1 ↦ hua1 h1.symm) (fun h2 ↦ hva1.ne h2.symm)⟩
    have hstep := add_rpow_alpha_sub_ge (hw a₁) ha1_le
    rw [hbeta, ← hp0_w w] at hq_wt
    refine ⟨p, hp_path, notMem_edges_of_isPath_two_le hp_path hp_len, ?_⟩
    rw [pathWeight_concat w p0 hp0_nn hva1.symm]
    linarith
  · -- Branch A1: outer-face chopping loop by strong induction on `Nat.card s.B`
    obtain ⟨s0⟩ := hne
    have hloop : ∀ m : ℕ, ∀ (s : OuterBlockDecomp G ν γ C₁ u v), Nat.card s.B = m →
        ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧
          (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 ≤ pathWeight w p := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ihB =>
        intro s hm
        have hW_split := betaWeight_split_B s w
        have hW1_0 : 0 ≤ betaWeight w (s.Bᶜ \ {u}) := betaWeight_nonneg fun x _ ↦ hw x
        have hWB_0 : 0 ≤ betaWeight w (s.B \ {v}) := betaWeight_nonneg fun x _ ↦ hw x
        have hWBint_0 : 0 ≤ betaWeight w (s.B \ {s.aT, v}) := betaWeight_nonneg fun x _ ↦ hw x
        have hB3 : 3 ≤ Nat.card s.B := s.three_le_card_B
        -- Shared helper for Inner 2 and Inner 3: IH (A) on `s.B` when `s(aT', v')` is on `s.cB`
        have hB_path_A :
            s((⟨s.aT, s.aT_mem_B⟩ : s.B), ⟨v, s.v_mem_B⟩) ∈ cycleEdgeSet s.cB →
            ∃ P2 : G.Walk s.aT v, P2.IsPath ∧ (∀ z ∈ P2.support, z ∈ s.B) ∧
              (betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤ pathWeight w P2 := by
          intro hedge
          obtain ⟨PB, hPB_p, -, hPB_wt⟩ := (ih' _ s.card_B_lt hB3).1
            rfl s.hB_circ hedge (w ∘ Subtype.val) (fun x ↦ hw x.val)
          obtain ⟨P2, hP2_p, hP2_in, hP2_w⟩ := lift_walk_induce s.aT_mem_B s.v_mem_B PB
          rw [betaWeight_induce_compl_pair w s.aT_mem_B s.v_mem_B, ← hP2_w w] at hPB_wt
          exact ⟨P2, hP2_p hPB_p, hP2_in, hPB_wt⟩
        by_cases hcard3 : Nat.card s.B = 3
        · -- Inner 0: `s.B` is a triangle; contract outside and traverse the third vertex of `s.B`
          obtain ⟨r, P1, -, hrB, hrv, hP1_p, hP1_out, hP1_wt⟩ :=
            contract_out_path hG₁ s ih' w hw
          have hrv' : (⟨r, hrB⟩ : s.B) ≠ ⟨v, s.v_mem_B⟩ := fun h ↦ hrv (congrArg Subtype.val h)
          obtain ⟨zB, PB, hzr, hzv, hcomplB, hPB_p, -, hPB_wt⟩ :=
            triangle_path_of_card_three s.hB_circ.outer.cycle hcard3 hrv'
          obtain ⟨P2, hP2_p, hP2_in, hP2_w⟩ := lift_walk_induce hrB s.v_mem_B PB
          have hP_path : (P1.append P2).IsPath :=
            isPath_append_of_inter_eq_singleton hP1_p (hP2_p hPB_p) fun x hx1 hx2 ↦ by
              by_contra hxr; exact hP1_out x hx1 hxr (hP2_in x hx2)
          have hP1_nn : ¬ P1.Nil := not_nil_of_ne P1 (fun h ↦ s.u_notMem_B (h ▸ hrB))
          have hP2_nn : ¬ P2.Nil := not_nil_of_ne P2 hrv
          have hP_len : 2 ≤ (P1.append P2).length := two_le_length_append_of_not_nil hP1_nn hP2_nn
          have hB_wt : betaWeight w (s.B \ {v}) = (w r) ^ logb 2 3 + (w zB.val) ^ logb 2 3 := by
            have h1 : s.B \ ({r, v} : Set V) = (s.B \ {v}) \ {r} := by
              ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
            have h2 := betaWeight_induce_compl_pair w hrB s.v_mem_B
            rw [hcomplB, betaWeight_singleton, h1,
              betaWeight_diff_singleton w (show r ∈ s.B \ {v} from ⟨hrB, hrv⟩)] at h2
            change (w zB.val) ^ logb 2 3 = betaWeight w (s.B \ {v}) - (w r) ^ logb 2 3 at h2
            linarith
          have h3 := add_three_rpow_alpha_ge hW1_0 (hw r) (rpow_nonneg (hw zB.val) (logb 2 3))
          have hzb_pow : ((w zB.val) ^ logb 2 3) ^ logb 3 2 = w zB.val := by
            rw [← rpow_mul (hw zB.val), mul_comm, ← inv_logb 2 3,
              inv_mul_cancel₀ (ne_of_gt beta_pos), rpow_one]
          rw [hzb_pow] at h3
          refine ⟨P1.append P2, hP_path, notMem_edges_of_isPath_two_le hP_path hP_len, ?_⟩
          rw [pathWeight_append w P1 P2 hP1_nn hP2_nn, hP2_w w, hPB_wt (w ∘ Subtype.val),
            hW_split.1, hB_wt, ← add_assoc]
          change (betaWeight w (s.Bᶜ \ {u}) + (w r) ^ logb 2 3 + (w zB.val) ^ logb 2 3) ^ logb 3 2 ≤
            pathWeight w P1 + w r + w zB.val
          linarith
        · have h4B : 4 ≤ Nat.card s.B := by omega
          by_cases hcase1 :
              betaWeight w (s.B \ {v}) ≤ (2 / 3 : ℝ) * betaWeight w (univ \ ({u, v} : Set V))
          · -- Inner 1 (Case 1): `W_B ≤ (2 / 3) W`; contract outside + IH (B) on `s.B`
            obtain ⟨r, P1, hr_pBot, hrB, hrv, hP1_p, hP1_out, hP1_wt⟩ :=
              contract_out_path hG₁ s ih' w hw
            have hr_cB : (⟨r, hrB⟩ : s.B) ∈ s.cB := by
              obtain ⟨y, hy, hyr⟩ :=
                List.mem_map.mp ((s.hCB_verts r).mpr (Or.inr hr_pBot))
              exact (Subtype.ext hyr : y = ⟨r, hrB⟩) ▸ hy
            have hv_cB : (⟨v, s.v_mem_B⟩ : s.B) ∈ s.cB := by
              obtain ⟨y, hy, hyv⟩ :=
                List.mem_map.mp ((s.hCB_verts v).mpr (Or.inl s.pTop.end_mem_support))
              exact (Subtype.ext hyv : y = ⟨v, s.v_mem_B⟩) ▸ hy
            have hrv' : (⟨r, hrB⟩ : s.B) ≠ ⟨v, s.v_mem_B⟩ := fun h ↦ hrv (congrArg Subtype.val h)
            obtain ⟨PB, hPB_p, -, hPB_wt⟩ := (ih' _ s.card_B_lt hB3).2
              rfl s.hB_circ hr_cB hv_cB hrv' (w ∘ Subtype.val) (fun x ↦ hw x.val)
            obtain ⟨P2, hP2_p, hP2_in, hP2_w⟩ := lift_walk_induce hrB s.v_mem_B PB
            have hP_path : (P1.append P2).IsPath :=
              isPath_append_of_inter_eq_singleton hP1_p (hP2_p hPB_p) fun x hx1 hx2 ↦ by
                by_contra hxr; exact hP1_out x hx1 hxr (hP2_in x hx2)
            have hP1_nn : ¬ P1.Nil := not_nil_of_ne P1 (fun h ↦ s.u_notMem_B (h ▸ hrB))
            have hP2_nn : ¬ P2.Nil := not_nil_of_ne P2 hrv
            have hP_len : 2 ≤ (P1.append P2).length :=
              two_le_length_append_of_not_nil hP1_nn hP2_nn
            have hbetaB : betaWeight (w ∘ Subtype.val)
                (univ \ ({⟨r, hrB⟩, ⟨v, s.v_mem_B⟩} : Set s.B)) =
                betaWeight w (s.B \ {v}) - (w r) ^ logb 2 3 := by
              rw [betaWeight_induce_compl_pair w hrB s.v_mem_B]
              have h1 : s.B \ ({r, v} : Set V) = (s.B \ {v}) \ {r} := by
                ext x; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]; tauto
              rw [h1, betaWeight_diff_singleton w (show r ∈ s.B \ {v} from ⟨hrB, hrv⟩)]
            have hwr_le : (w r) ^ logb 2 3 ≤ betaWeight w (s.B \ {v}) :=
              betaWeight_le_of_mem (fun y _ ↦ hw y) ⟨hrB, hrv⟩
            have hsub := add_two_rpow_neg_alpha_sub_ge (hw r) hwr_le
            have hc1 := caseOne_bound hW1_0 hWB_0 (hW_split.1 ▸ hcase1)
            rw [hbetaB, ← hP2_w w] at hPB_wt
            refine ⟨P1.append P2, hP_path, notMem_edges_of_isPath_two_le hP_path hP_len, ?_⟩
            rw [pathWeight_append w P1 P2 hP1_nn hP2_nn, hW_split.1]
            linarith
          · by_cases hpBot2 : s.pBot.support.length ≤ 2
            · -- Inner 2 (Check 1): `pBot` is single edge `s(aT, v)`
              obtain ⟨hBot_adj, hpBot_eq⟩ :=
                walk_eq_single_edge_of_support_le_two s.pBot s.hav hpBot2
              have hedge : s((⟨s.aT, s.aT_mem_B⟩ : s.B), ⟨v, s.v_mem_B⟩) ∈ cycleEdgeSet s.cB :=
                (cycleEdgeSet_map_val_iff (C := s.cB)).mp
                  ((s.hCB_edges _).mpr (Or.inr (by rw [hpBot_eq]; simp)))
              obtain ⟨r, P1, hr_pBot, -, hrv, hP1_p, hP1_out, hP1_wt⟩ :=
                contract_out_path hG₁ s ih' w hw
              have hr_eq : r = s.aT := by
                rw [hpBot_eq] at hr_pBot
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_nil_iff,
                  or_false] at hr_pBot
                exact hr_pBot.resolve_right hrv
              let P1' : G.Walk u s.aT := P1.copy rfl hr_eq
              have hP1'_p : P1'.IsPath := (Walk.isPath_copy _ _ _).mpr hP1_p
              have hP1'_out : ∀ z ∈ P1'.support, z ≠ s.aT → z ∉ s.B := fun z hz hza ↦
                hP1_out z (by rwa [Walk.support_copy] at hz) (hr_eq.symm ▸ hza)
              obtain ⟨P2, hP2_p, hP2_in, hP2_wt⟩ := hB_path_A hedge
              have hP_path : (P1'.append P2).IsPath :=
                isPath_append_of_inter_eq_singleton hP1'_p hP2_p fun x hx1 hx2 ↦ by
                  by_contra hxa; exact hP1'_out x hx1 hxa (hP2_in x hx2)
              have hP1'_nn : ¬ P1'.Nil := not_nil_of_ne P1'
                (fun h ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) h) s.aT_mem_B))
              have hP2_nn : ¬ P2.Nil := not_nil_of_ne P2 s.hav
              have hP_len : 2 ≤ (P1'.append P2).length :=
                two_le_length_append_of_not_nil hP1'_nn hP2_nn
              have h3 := add_three_rpow_alpha_ge hW1_0 (hw s.aT) hWBint_0
              refine ⟨P1'.append P2, hP_path, notMem_edges_of_isPath_two_le hP_path hP_len, ?_⟩
              rw [pathWeight_append w P1' P2 hP1'_nn hP2_nn, pathWeight_copy, hW_split.1,
                hW_split.2, ← add_assoc]
              linarith
            · have hpBot3 : 3 ≤ s.pBot.support.length := by omega
              by_cases hpTop2 : s.pTop.support.length ≤ 2
              · -- Inner 3 (Check 2b): `pTop` is single edge `s(aT, v)`
                obtain ⟨hTop_adj, hpTop_eq⟩ :=
                  walk_eq_single_edge_of_support_le_two s.pTop s.hav hpTop2
                have hedge : s((⟨s.aT, s.aT_mem_B⟩ : s.B), ⟨v, s.v_mem_B⟩) ∈ cycleEdgeSet s.cB :=
                  (cycleEdgeSet_map_val_iff (C := s.cB)).mp
                    ((s.hCB_edges _).mpr (Or.inl (by rw [hpTop_eq]; simp)))
                obtain ⟨p0, q0, P_p0, P_c1, hp0_0, hq0_0, hPp0_p, hPp0_out, hPp0_wt, hleg,
                  hPc1_p, hPc1_noE, hPc1_wt⟩ := modContract_caseTwo_paths hG₁ s h4B ih' w hw
                obtain ⟨P_B, hPB_p, hPB_in, hPB_wt⟩ := hB_path_A hedge
                let P2 : G.Walk u v := P_p0.append P_B
                have hP2_p : P2.IsPath :=
                  isPath_append_of_inter_eq_singleton hPp0_p hPB_p fun x hx1 hx2 ↦ by
                    by_contra hxa; exact hPp0_out x hx1 hxa (hPB_in x hx2)
                have hPp0_nn : ¬ P_p0.Nil := not_nil_of_ne P_p0
                  (fun h ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) h) s.aT_mem_B))
                have hPB_nn : ¬ P_B.Nil := not_nil_of_ne P_B s.hav
                have hP2_len : 2 ≤ P2.length := two_le_length_append_of_not_nil hPp0_nn hPB_nn
                have hP2_wt : p0 + w s.aT + (betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤
                    pathWeight w P2 := by
                  rw [pathWeight_append w P_p0 P_B hPp0_nn hPB_nn, hPp0_wt]; linarith
                have hbound :=
                  caseTwo_bound hW1_0 le_rfl hWBint_0 (hw s.aT) hp0_0 hq0_0 hleg
                have hW_eq : betaWeight w (univ \ ({u, v} : Set V)) =
                    betaWeight w (s.Bᶜ \ {u}) + (w s.aT) ^ logb 2 3 + 0 +
                      betaWeight w (s.B \ {s.aT, v}) := by
                  rw [hW_split.1, hW_split.2]; ring
                have h0a : (0 : ℝ) ^ logb 3 2 = 0 := zero_rpow alpha_pos.ne'
                have hWBint_a0 : 0 ≤ (betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 :=
                  rpow_nonneg hWBint_0 _
                have hPc1' : q0 + (2 : ℝ) ^ (-logb 3 2) *
                    ((w s.aT) ^ logb 2 3 + 0 + betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤
                    pathWeight w P_c1 := by simpa only [add_zero] using hPc1_wt
                have hT3 : p0 + w s.aT + (0 : ℝ) ^ logb 3 2 ≤ pathWeight w P2 := by
                  rw [h0a]; linarith
                have hT4 : (0 : ℝ) ^ logb 3 2 + w s.aT +
                    (betaWeight w (s.B \ {s.aT, v})) ^ logb 3 2 ≤ pathWeight w P2 := by
                  rw [h0a]; linarith
                have htot : (betaWeight w (univ \ ({u, v} : Set V))) ^ logb 3 2 ≤
                    max (pathWeight w P_c1) (pathWeight w P2) := by
                  rw [hW_eq]
                  refine hbound.trans (max_le ?_ ?_)
                  · exact max_le (hPc1'.trans (le_max_left _ _)) (hP2_wt.trans (le_max_right _ _))
                  · exact max_le (hT3.trans (le_max_right _ _)) (hT4.trans (le_max_right _ _))
                rcases le_total (pathWeight w P_c1) (pathWeight w P2) with h1 | h2
                · rw [max_eq_right h1] at htot
                  exact ⟨P2, hP2_p, notMem_edges_of_isPath_two_le hP2_p hP2_len, htot⟩
                · rw [max_eq_left h2] at htot
                  exact ⟨P_c1, hPc1_p, hPc1_noE, htot⟩
              · have hpTop3 : 3 ≤ s.pTop.support.length := by omega
                by_cases hcut :
                    ((G.induce s.B).induce ({x : s.B | x.val ≠ s.aT} : Set s.B)).IsCutVertex
                      ⟨⟨v, s.v_mem_B⟩, s.hav.symm⟩
                · -- Inner 4 (Check 3A): cut-vertex split inside `s.B`
                  exact chopping_check3A hG₁ s hpTop3 hpBot3 hcut ih' w hw
                · -- Inner 5 (Check 3B): advance to strictly smaller chopping state
                  obtain ⟨s', -, -, -, hlt⟩ := stepChoppingState hG₁ s hpTop3 hpBot3 hcut
                  exact ihB (Nat.card s'.B) (hm ▸ hlt) s' rfl
    exact hloop (Nat.card s0.B) s0 rfl

/-- Simultaneous strong induction: `StmtA n ∧ StmtB n` holds for every order `n ≥ 3`. -/
theorem stmtAB_all : ∀ n : ℕ, 3 ≤ n → StmtA n ∧ StmtB n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h3
    by_cases hn3 : n = 3
    · subst hn3
      exact ⟨stmtA_three, stmtB_of_stmtA_and_ih stmtA_three (fun _ hm h3' ↦ by omega)⟩
    · have hA : StmtA n := stmtA_step (by omega) ih
      exact ⟨hA, stmtB_of_stmtA_and_ih hA ih⟩

end SimultaneousInduction

/-! ### 3. Main Chen--Yu (2002) Planar Circumference Theorem (`D = 1`) -/

section MainTheorem

/-- **Chen--Yu Planar Circumference Theorem (walk form, constant `D = 1`)**: every finite
$3$-vertex-connected topologically planar simple graph $G$ contains a simple cycle of length
$m \ge |V|^{\log_3 2}$. -/
theorem exists_chenYu_cycle_walk {V : Type} [Finite V] (G : SimpleGraph V)
    (h3 : G.IsVertexConnected 3) (hpl : G.IsTopologicallyPlanar) :
    ∃ (m : ℕ) (u : V) (c : G.Walk u u), c.IsCycle ∧ c.length = m ∧
      (Nat.card V : ℝ) ^ Real.logb 3 2 ≤ (m : ℝ) := by
  have h4 : 4 ≤ Nat.card V := h3.add_one_le_natCard (n := 3)
  obtain ⟨ν, γ, C, hG⟩ := IsCircuitGraph.of_isVertexConnected_three h3 hpl
  have hC3 : 3 ≤ C.length := hG.outer.cycle.2.1
  let u : V := C[0]'(by omega)
  let v : V := C[1]'(by omega)
  have huv_edge : s(u, v) ∈ cycleEdgeSet C := by
    refine ⟨0, by omega, ?_⟩
    have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[1]'(by omega) :=
      list_getElem_eq _ _ (Nat.mod_eq_of_lt (by omega))
    rw [h1]
  have huv_adj : G.Adj u v := hG.outer.cycle.adj_of_mem_cycleEdgeSet huv_edge
  obtain ⟨p, hp_path, hp_noE, hp_wt⟩ :=
    (stmtAB_all (Nat.card V) (by omega)).1 rfl hG huv_edge (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
  have hp_nn : ¬ p.Nil := not_nil_of_ne p huv_adj.ne
  rw [betaWeight_ones_compl_pair huv_adj.ne, pathWeight_ones p hp_nn] at hp_wt
  have hp_len1 : 1 ≤ p.length :=
    Nat.one_le_iff_ne_zero.mpr fun h0 ↦ hp_nn (Walk.length_eq_zero_iff.mp h0)
  let c : G.Walk u u := Walk.cons huv_adj p.reverse
  have hc_cycle : c.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨hp_path.reverse, ?_⟩
    rw [Walk.edges_reverse, List.mem_reverse]
    exact hp_noE
  have hc_len : c.length = p.length + 1 := by simp [c]
  have hcast : ((p.length - 1 : ℕ) : ℝ) + 2 = (c.length : ℝ) := by
    rw [hc_len]
    have hnat : p.length - 1 + 2 = p.length + 1 := by omega
    exact_mod_cast hnat
  have hfinal := final_cycle_bound h4
  refine ⟨c.length, u, c, hc_cycle, rfl, ?_⟩
  linarith

end MainTheorem

end ChenYuPlanar
