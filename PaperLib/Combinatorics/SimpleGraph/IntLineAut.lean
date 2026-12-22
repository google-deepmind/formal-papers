module

public import PaperLib.Probability.Independence.DependencyGraph

/-!
# Automorphisms of the Integer Line Graph and Periodic Sign-Reversing Sequences

Structural and symmetry theory for `SimpleGraph.intLineGraph` (imported from
`PaperLib.Probability.Independence.DependencyGraph`):
1. Neighbor sets/finsets `{a - 1, a + 1}`, degree `2`, `2`-regularity, and connectedness.
   (Named `degree_intLineGraph`, `ncard_neighborSet_intLineGraph`, and
   `isRegularOfDegree_two_intLineGraph` to avoid colliding with `intLineGraph_degree` /
   `isRegularOfDegree_intLineGraph` in `ContactProcessPhaseTransition.PhaseTransition`.)
2. Pinned and unpinned classification of infinite connected `2`-regular simple graphs as
   `SimpleGraph.intLineGraph`, plus bipartite parity identification.
3. Infinite dihedral classification of `intLineGraph ≃g intLineGraph` into shifts
   (`intLineGraphShift k`) and reflections (`intLineGraphReflect k`), parity-preserving refinement,
   shift criteria, and additive-character homomorphisms `A →+ ℤ` for abelian group actions.
4. Exact divisibility criterion `Even (ν / Nat.gcd ν s.natAbs)` for `ν`-periodic sign-reversing
   sequences on `ℤ` (signed and Boolean forms) and period-`2`, odd-period, and `ν = 2 * m`
   specializations, together with nontrivial positive and negative witnesses.

## Main declarations

- Basic `intLineGraph`: `SimpleGraph.intLineGraph_neighborSet`,
  `SimpleGraph.intLineGraph_neighborFinset`, `SimpleGraph.degree_intLineGraph`,
  `SimpleGraph.ncard_neighborSet_intLineGraph`, `SimpleGraph.isRegularOfDegree_two_intLineGraph`,
  `SimpleGraph.connected_intLineGraph`.
- Classification: `SimpleGraph.exists_iso_intLineGraph_of_connected_infinite_twoRegular_pinned`,
  `SimpleGraph.nonempty_iso_intLineGraph_of_connected_infinite_twoRegular`,
  `SimpleGraph.nonempty_iso_intLineGraph_of_connected_infinite_isRegularOfDegree_two`,
  `SimpleGraph.Iso.even_iff_mem_of_bipartite`, `SimpleGraph.Iso.odd_iff_notMem_of_bipartite`.
- Automorphisms & actions: `SimpleGraph.intLineGraphShift`, `SimpleGraph.intLineGraphReflect` (with
  `_def`, `_apply`, `_zero`, `_add`, `_symm`, `_comp_reflect`),
  `SimpleGraph.intLineGraph_aut_eq_shift_or_reflect`,
  `SimpleGraph.intLineGraph_aut_parity_preserving`,
  `SimpleGraph.intLineGraph_aut_eq_shift_of_not_involutive`,
  `SimpleGraph.intLineGraph_aut_eq_shift_of_comm_nonzero_shift`,
  `SimpleGraph.exists_addMonoidHom_intLineGraph_shift_of_addCommGroup_action`,
  `SimpleGraph.exists_addMonoidHom_intLineGraph_evenShift_of_addCommGroup_action`.
- Periodic sign-reversing sequences: `Int.exists_periodic_signReversing_iff`,
  `Int.exists_periodic_signReversing_bool_iff`, `Int.exists_twoPeriodic_signReversing_iff`,
  `Int.not_exists_periodic_signReversing_of_odd`,
  `Int.exists_evenPeriodic_signReversing_mul_iff`,
  `Int.exists_evenPeriodic_signReversing_neg_mul_iff`.
- Witnesses: `SimpleGraph.nonempty_iso_intLineGraph_self`,
  `SimpleGraph.isEmpty_iso_intLineGraph_top_fin_two`,
  `SimpleGraph.intLineGraphShift_one_ne_reflect`, `SimpleGraph.intLineGraphReflect_zero_involutive`,
  `Int.exists_periodic_signReversing_two_one`, `Int.exists_periodic_signReversing_four_two`,
  `Int.not_exists_periodic_signReversing_two_two`,
  `Int.not_exists_periodic_signReversing_three_one`,
  `Int.not_exists_periodic_signReversing_four_four`.

## References

* Eyal Neuman, Sturmius Tuschmann, *Stochastic Games on Large Sparse Graphs*, arXiv:2602.15557
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Basic Properties of `SimpleGraph.intLineGraph` -/

section IntLineBasic

/-- The neighbor set of `a : ℤ` in `SimpleGraph.intLineGraph` is `{a - 1, a + 1}`. -/
@[simp]
theorem intLineGraph_neighborSet (a : ℤ) : intLineGraph.neighborSet a = {a - 1, a + 1} := by
  ext b
  simp only [mem_neighborSet, intLineGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- The neighbor finset of `a : ℤ` in `SimpleGraph.intLineGraph` is `{a - 1, a + 1}`. -/
@[simp]
theorem intLineGraph_neighborFinset (a : ℤ) : intLineGraph.neighborFinset a = {a - 1, a + 1} := by
  ext b
  simp only [mem_neighborFinset, intLineGraph_adj, Finset.mem_insert, Finset.mem_singleton]
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- Every integer vertex has degree `2` in `SimpleGraph.intLineGraph`. -/
theorem degree_intLineGraph (a : ℤ) : intLineGraph.degree a = 2 := by
  rw [← intLineGraph.card_neighborFinset_eq_degree, intLineGraph_neighborFinset,
    Finset.card_pair (by omega)]

/-- Every integer vertex has `ncard` equal to `2` for its neighborhood in `intLineGraph`. -/
theorem ncard_neighborSet_intLineGraph (a : ℤ) : (intLineGraph.neighborSet a).ncard = 2 := by
  rw [intLineGraph_neighborSet, Set.ncard_pair (by omega)]

/-- The integer line graph `SimpleGraph.intLineGraph` is `2`-regular. -/
theorem isRegularOfDegree_two_intLineGraph : intLineGraph.IsRegularOfDegree 2 :=
  degree_intLineGraph

/-- The integer line graph `SimpleGraph.intLineGraph` is connected. -/
theorem connected_intLineGraph : intLineGraph.Connected :=
  Connected.mk fun u v ↦ reachable_of_edist_ne_top <| by
    rw [edist_intLineGraph]; exact ENat.natCast_ne_top _

end IntLineBasic

/-! ### 2. Classification of Infinite Connected $2$-Regular Graphs -/

section InfiniteTwoRegular

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk_intLine {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma eq_univ_of_connected_of_nonempty_of_adj_closed {G : SimpleGraph V}
    (hconn : G.Connected) {S : Set V} (hne : S.Nonempty)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : S = Set.univ := by
  ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; by_contra hv
  obtain ⟨u, hu⟩ := hne; obtain ⟨p⟩ := hconn u v
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_notMem_of_walk_intLine p hu hv
  exact hy (hclosed x hx y hxy)

private lemma exists_other_neighbor_of_ncard_two {G : SimpleGraph V} {v u : V}
    (hcard : (G.neighborSet v).ncard = 2) (hu : G.Adj v u) : ∃ w : V, G.Adj v w ∧ w ≠ u := by
  have hdiff : (G.neighborSet v \ {u}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show u ∈ G.neighborSet v from hu), hcard]
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v \ {u}).ncard ≠ 0)
  exact ⟨w, hw.1, hw.2⟩

private lemma adj_eq_or_eq_of_ncard_two {G : SimpleGraph V} {v u w x : V}
    (hcard : (G.neighborSet v).ncard = 2) (hu : G.Adj v u) (hw : G.Adj v w) (huv : u ≠ w)
    (hx : G.Adj v x) : x = u ∨ x = w := by
  have hfin : (G.neighborSet v).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hsub : ({u, w} : Set V) ⊆ G.neighborSet v := by rintro z (rfl | rfl) <;> assumption
  have heq : G.neighborSet v = {u, w} :=
    (Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, Set.ncard_pair huv]) hfin).symm
  have hmem : x ∈ ({u, w} : Set V) := heq ▸ hx
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

private noncomputable def nextStepTwoReg (G : SimpleGraph V)
    (hreg : ∀ v, (G.neighborSet v).ncard = 2) (prev curr : V) : V :=
  let _ : Decidable (G.Adj curr prev) := Classical.propDecidable _
  if h : G.Adj curr prev then Classical.choose (exists_other_neighbor_of_ncard_two (hreg curr) h)
  else curr

private lemma nextStepTwoReg_spec {G : SimpleGraph V} (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    {prev curr : V} (h : G.Adj curr prev) :
    G.Adj curr (nextStepTwoReg G hreg prev curr) ∧ nextStepTwoReg G hreg prev curr ≠ prev := by
  unfold nextStepTwoReg; simp only [h, ↓reduceDIte]
  exact Classical.choose_spec (exists_other_neighbor_of_ncard_two (hreg curr) h)

private noncomputable def rayTwoReg (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    (v₀ v₁ : V) : ℕ → V
  | 0 => v₀
  | 1 => v₁
  | n + 2 => nextStepTwoReg G hreg (rayTwoReg G hreg v₀ v₁ n) (rayTwoReg G hreg v₀ v₁ (n + 1))

private lemma rayTwoReg_adj_and_ne {G : SimpleGraph V} (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    {v₀ v₁ : V} (h01 : G.Adj v₀ v₁) :
    ∀ n : ℕ, G.Adj (rayTwoReg G hreg v₀ v₁ n) (rayTwoReg G hreg v₀ v₁ (n + 1)) ∧
      rayTwoReg G hreg v₀ v₁ (n + 2) ≠ rayTwoReg G hreg v₀ v₁ n
  | 0 => ⟨h01, by simpa only [rayTwoReg] using (nextStepTwoReg_spec hreg h01.symm).2⟩
  | n + 1 => by
    have ih := rayTwoReg_adj_and_ne hreg h01 n
    have hadj : G.Adj (rayTwoReg G hreg v₀ v₁ (n + 1)) (rayTwoReg G hreg v₀ v₁ (n + 2)) := by
      simpa only [rayTwoReg] using (nextStepTwoReg_spec hreg ih.1.symm).1
    exact ⟨hadj, by simpa only [rayTwoReg] using (nextStepTwoReg_spec hreg hadj.symm).2⟩

private noncomputable def biRayTwoReg (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    (v₀ v₁ vNeg : V) : ℤ → V
  | Int.ofNat n => rayTwoReg G hreg v₀ v₁ n
  | Int.negSucc n => rayTwoReg G hreg v₀ vNeg (n + 1)

private lemma biRayTwoReg_adj_succ {G : SimpleGraph V} (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    {v₀ v₁ vNeg : V} (h01 : G.Adj v₀ v₁) (h0n : G.Adj v₀ vNeg) (k : ℤ) :
    G.Adj (biRayTwoReg G hreg v₀ v₁ vNeg k) (biRayTwoReg G hreg v₀ v₁ vNeg (k + 1)) := by
  cases k with
  | ofNat n => exact (rayTwoReg_adj_and_ne hreg h01 n).1
  | negSucc n =>
    cases n with
    | zero => exact h0n.symm
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      exact (rayTwoReg_adj_and_ne hreg h0n (m + 1)).1.symm

private lemma biRayTwoReg_step_ne {G : SimpleGraph V} (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    {v₀ v₁ vNeg : V} (h01 : G.Adj v₀ v₁) (h0n : G.Adj v₀ vNeg) (hne : v₁ ≠ vNeg) (k : ℤ) :
    biRayTwoReg G hreg v₀ v₁ vNeg (k + 1) ≠ biRayTwoReg G hreg v₀ v₁ vNeg (k - 1) := by
  cases k with
  | ofNat n =>
    cases n with
    | zero => exact hne
    | succ m =>
      rw [show Int.ofNat (m + 1) + 1 = Int.ofNat (m + 2) from rfl,
        show Int.ofNat (m + 1) - 1 = Int.ofNat m by change ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ); omega]
      exact (rayTwoReg_adj_and_ne hreg h01 m).2
  | negSucc n =>
    rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
    cases n with
    | zero => exact (rayTwoReg_adj_and_ne hreg h0n 0).2.symm
    | succ m =>
      rw [show Int.negSucc (m + 1) + 1 = Int.negSucc m by omega]
      exact (rayTwoReg_adj_and_ne hreg h0n (m + 1)).2.symm

private lemma biRayTwoReg_nbr {G : SimpleGraph V} (hreg : ∀ v, (G.neighborSet v).ncard = 2)
    {v₀ v₁ vNeg : V} (h01 : G.Adj v₀ v₁) (h0n : G.Adj v₀ vNeg) (hne : v₁ ≠ vNeg) (k : ℤ) (y : V)
    (hy : G.Adj (biRayTwoReg G hreg v₀ v₁ vNeg k) y) :
    y = biRayTwoReg G hreg v₀ v₁ vNeg (k + 1) ∨ y = biRayTwoReg G hreg v₀ v₁ vNeg (k - 1) := by
  have h1 := biRayTwoReg_adj_succ hreg h01 h0n k
  have h2 : G.Adj (biRayTwoReg G hreg v₀ v₁ vNeg k) (biRayTwoReg G hreg v₀ v₁ vNeg (k - 1)) := by
    simpa [sub_add_cancel] using (biRayTwoReg_adj_succ hreg h01 h0n (k - 1)).symm
  exact adj_eq_or_eq_of_ncard_two (hreg _) h1 h2 (biRayTwoReg_step_ne hreg h01 h0n hne k) hy

private lemma biRayTwoReg_injective [Infinite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hreg : ∀ v, (G.neighborSet v).ncard = 2) {v₀ v₁ vNeg : V} (h01 : G.Adj v₀ v₁)
    (h0n : G.Adj v₀ vNeg) (hne : v₁ ≠ vNeg) :
    Function.Injective (biRayTwoReg G hreg v₀ v₁ vNeg) := by
  classical
  set φ := biRayTwoReg G hreg v₀ v₁ vNeg
  have hadj : ∀ k, G.Adj (φ k) (φ (k + 1)) := biRayTwoReg_adj_succ hreg h01 h0n
  have hnbr : ∀ k y, G.Adj (φ k) y → y = φ (k + 1) ∨ y = φ (k - 1) :=
    biRayTwoReg_nbr hreg h01 h0n hne
  by_contra hnot
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ a : ℤ, φ a = φ (a + d) := by
    rw [Function.Injective] at hnot; push Not at hnot
    obtain ⟨a, b, hab, hneab⟩ := hnot
    rcases lt_or_gt_of_ne hneab with hlt | hgt
    · exact ⟨(b - a).toNat, by omega, a, by rwa [show a + ((b - a).toNat : ℤ) = b by omega]⟩
    · refine ⟨(a - b).toNat, by omega, b, ?_⟩
      rw [show b + ((a - b).toNat : ℤ) = a by omega, hab]
  set d := Nat.find hex with hd_def
  obtain ⟨hd_pos, a, ha⟩ := Nat.find_spec hex; rw [← hd_def] at hd_pos ha
  have hmin : ∀ m : ℕ, 0 < m → m < d → ∀ x : ℤ, φ x ≠ φ (x + m) := fun m hm hlt x heq ↦
    Nat.find_min hex hlt ⟨hm, x, heq⟩
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt; have hd1 : d = 1 := by omega
    rw [hd1, Nat.cast_one] at ha; exact (hadj a).ne ha
  have hstep_ne : φ (a + 1) ≠ φ (a + d - 1) := fun heq ↦ by
    by_cases hd2 : d = 2
    · have hper : φ (a + 2) = φ a := by rw [hd2] at ha; simpa using ha.symm
      have hne_step : φ (a + 1 + 1) ≠ φ (a + 1 - 1) := biRayTwoReg_step_ne hreg h01 h0n hne (a + 1)
      rw [show a + 1 + 1 = a + 2 by omega, show a + 1 - 1 = a by omega, hper] at hne_step
      exact hne_step rfl
    · exact hmin (d - 2) (by omega) (by omega) (a + 1)
        ((show a + 1 + ((d - 2 : ℕ) : ℤ) = a + d - 1 by omega).symm ▸ heq)
  let S : Set V := (fun i : Fin d ↦ φ (a + i.val)) '' Set.univ
  have hS_closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S := by
    rintro x ⟨i, -, rfl⟩ y hxy; dsimp only at hxy
    by_cases hi0 : i.val = 0
    · rw [show φ (a + i.val) = φ a by simp [hi0]] at hxy
      have hadm : G.Adj (φ a) (φ (a + d - 1)) := by
        rw [ha]; simpa [sub_add_cancel] using (hadj (a + d - 1)).symm
      rcases adj_eq_or_eq_of_ncard_two (hreg (φ a)) (hadj a) hadm hstep_ne hxy with rfl | rfl
      · exact ⟨⟨1, by omega⟩, trivial, by simp⟩
      · exact ⟨⟨d - 1, by omega⟩, trivial, by
          dsimp only; rw [show a + ((d - 1 : ℕ) : ℤ) = a + d - 1 by omega]⟩
    · rcases hnbr (a + i.val) y hxy with rfl | rfl
      · by_cases hilast : i.val + 1 = d
        · refine ⟨⟨0, hd_pos⟩, trivial, ?_⟩
          dsimp only; rw [show a + (i.val : ℤ) + 1 = a + d by omega, ← ha]; simp
        · exact ⟨⟨i.val + 1, by omega⟩, trivial, by
            dsimp only; rw [show a + ((i.val + 1 : ℕ) : ℤ) = a + i.val + 1 by omega]⟩
      · exact ⟨⟨i.val - 1, by omega⟩, trivial, by
          dsimp only; rw [show a + ((i.val - 1 : ℕ) : ℤ) = a + i.val - 1 by omega]⟩
  have hS_fin : S.Finite := Set.finite_univ.image _
  have hS_univ : S = Set.univ := eq_univ_of_connected_of_nonempty_of_adj_closed hconn
    ⟨φ (a + 0), ⟨⟨0, hd_pos⟩, trivial, rfl⟩⟩ hS_closed
  exact Set.infinite_univ (hS_univ ▸ hS_fin)

/-- **Pinned classification of infinite connected $2$-regular graphs**: every infinite connected
simple graph `G` in which every vertex has exactly two neighbors (`(G.neighborSet v).ncard = 2`)
admits a graph isomorphism `e : G ≃g SimpleGraph.intLineGraph` sending a prescribed base vertex
`v₀` to `0`. -/
theorem exists_iso_intLineGraph_of_connected_infinite_twoRegular_pinned [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : ∀ v : V, (G.neighborSet v).ncard = 2)
    (v₀ : V) :
    ∃ e : G ≃g intLineGraph, e v₀ = 0 := by
  obtain ⟨v₁, hv₁⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hreg v₀]; omega)
  obtain ⟨vNeg, hvNeg, hne⟩ := exists_other_neighbor_of_ncard_two (hreg v₀) hv₁
  set φ := biRayTwoReg G hreg v₀ v₁ vNeg
  have hadj : ∀ k : ℤ, G.Adj (φ k) (φ (k + 1)) := biRayTwoReg_adj_succ hreg hv₁ hvNeg
  have hnbr : ∀ (k : ℤ) (y : V), G.Adj (φ k) y → y = φ (k + 1) ∨ y = φ (k - 1) :=
    biRayTwoReg_nbr hreg hv₁ hvNeg hne.symm
  have hinj : Function.Injective φ := biRayTwoReg_injective hconn hreg hv₁ hvNeg hne.symm
  have hsurj : Function.Surjective φ := fun v ↦ by
    have hrange : Set.range φ = Set.univ :=
      eq_univ_of_connected_of_nonempty_of_adj_closed hconn ⟨v₀, 0, rfl⟩ fun _ hx y hxy ↦ by
        obtain ⟨k, rfl⟩ := hx
        exact (hnbr k y hxy).elim (fun h ↦ ⟨k + 1, h.symm⟩) (fun h ↦ ⟨k - 1, h.symm⟩)
    have hv : v ∈ Set.range φ := hrange ▸ trivial
    exact hv
  let iso : intLineGraph ≃g G :=
    { toEquiv := Equiv.ofBijective φ ⟨hinj, hsurj⟩
      map_rel_iff' := fun {a b} ↦ by
        change G.Adj (φ a) (φ b) ↔ intLineGraph.Adj a b
        rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]
        refine ⟨fun hab ↦ (hnbr a (φ b) hab).elim (fun h ↦ Or.inr (by have := hinj h; omega))
            (fun h ↦ Or.inl (by have := hinj h; omega)),
          fun hab ↦ hab.elim (fun h ↦ ?_) (fun h ↦ ?_)⟩
        · rw [show b = a - 1 by omega]; simpa [sub_add_cancel] using (hadj (a - 1)).symm
        · rw [show b = a + 1 by omega]; exact hadj a }
  refine ⟨iso.symm, iso.injective ?_⟩
  rw [RelIso.apply_symm_apply]
  rfl

/-- Every infinite connected simple graph in which every vertex has two neighbors is isomorphic to
`SimpleGraph.intLineGraph`. -/
theorem nonempty_iso_intLineGraph_of_connected_infinite_twoRegular [Infinite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hreg : ∀ v : V, (G.neighborSet v).ncard = 2) :
    Nonempty (G ≃g intLineGraph) :=
  let ⟨v₀⟩ := hconn.nonempty
  let ⟨e, _⟩ := exists_iso_intLineGraph_of_connected_infinite_twoRegular_pinned hconn hreg v₀
  ⟨e⟩

/-- Every infinite connected locally finite `2`-regular simple graph is isomorphic to
`SimpleGraph.intLineGraph`. -/
theorem nonempty_iso_intLineGraph_of_connected_infinite_isRegularOfDegree_two [Infinite V]
    {G : SimpleGraph V} [LocallyFinite G] (hconn : G.Connected) (hreg : G.IsRegularOfDegree 2) :
    Nonempty (G ≃g intLineGraph) :=
  nonempty_iso_intLineGraph_of_connected_infinite_twoRegular hconn fun v ↦ by
    rw [← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree, hreg v]

/-- **Bipartite parity identification along `intLineGraph`**: if `e : G ≃g intLineGraph` maps
`v₀ ∈ A` to `0` and every edge of `G` flips membership in `A`, then `v ∈ A ↔ Even (e v)`. -/
theorem Iso.even_iff_mem_of_bipartite {G : SimpleGraph V} (e : G ≃g intLineGraph) {v₀ : V}
    (hv₀ : e v₀ = 0) {A : Set V} (hA₀ : v₀ ∈ A)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) (v : V) :
    v ∈ A ↔ Even (e v) := by
  have hstep : ∀ k : ℤ, e.symm k ∈ A ↔ e.symm (k + 1) ∉ A := fun k ↦
    hbip _ _ <| e.symm.map_adj_iff.mpr <| by
      rw [intLineGraph_adj, show k - (k + 1) = -1 by omega]; norm_num
  have hzero : e.symm 0 ∈ A := by rwa [show e.symm 0 = v₀ by rw [← hv₀, RelIso.symm_apply_apply]]
  have hnat : ∀ n : ℕ, e.symm (n : ℤ) ∈ A ↔ Even (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by omega, Int.even_add_one, ← ih]
      have hs := hstep (n : ℤ); tauto
  have hneg : ∀ n : ℕ, e.symm (-(n : ℤ)) ∈ A ↔ Even (-(n : ℤ)) := fun n ↦ by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      have hs := hstep (-((n + 1 : ℕ) : ℤ))
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by omega] at hs
      have hpar : Even (-((n + 1 : ℕ) : ℤ)) ↔ ¬ Even (-(n : ℤ)) := by
        rw [even_neg, even_neg, Int.natCast_succ, Int.even_add_one]
      rwa [hpar, ← ih]
  have hall : ∀ k : ℤ, e.symm k ∈ A ↔ Even k := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩ <;> [exact hnat n; exact hneg n]
  simpa only [RelIso.symm_apply_apply] using hall (e v)

/-- Complementary parity identification along `intLineGraph`: under the hypotheses of
`SimpleGraph.Iso.even_iff_mem_of_bipartite`, `v ∉ A ↔ Odd (e v)`. -/
theorem Iso.odd_iff_notMem_of_bipartite {G : SimpleGraph V} (e : G ≃g intLineGraph) {v₀ : V}
    (hv₀ : e v₀ = 0) {A : Set V} (hA₀ : v₀ ∈ A)
    (hbip : ∀ u v : V, G.Adj u v → (u ∈ A ↔ v ∉ A)) (v : V) :
    v ∉ A ↔ Odd (e v) := by
  rw [e.even_iff_mem_of_bipartite hv₀ hA₀ hbip v, Int.not_even_iff_odd]

end InfiniteTwoRegular

/-! ### 3. Automorphism Group $D_\infty$ of `SimpleGraph.intLineGraph` and Abelian Actions -/

section IntLineAutGroup

/-- Translation automorphism $n \mapsto n + k$ of `SimpleGraph.intLineGraph`. -/
def intLineGraphShift (k : ℤ) : intLineGraph ≃g intLineGraph where
  toFun n := n + k
  invFun n := n - k
  left_inv n := add_sub_cancel_right n k
  right_inv n := sub_add_cancel n k
  map_rel_iff' := fun {_ _} ↦ by
    simp only [Equiv.coe_fn_mk, intLineGraph_adj, add_sub_add_right_eq_sub]

/-- Definitional unfolding of `SimpleGraph.intLineGraphShift`. -/
theorem intLineGraphShift_def (k : ℤ) : (intLineGraphShift k : ℤ → ℤ) = fun n ↦ n + k := rfl

/-- Pointwise evaluation of `SimpleGraph.intLineGraphShift k`. -/
@[simp, grind =]
theorem intLineGraphShift_apply (k n : ℤ) : intLineGraphShift k n = n + k := rfl

/-- Shifting by `0` is the identity automorphism of `SimpleGraph.intLineGraph`. -/
@[simp]
theorem intLineGraphShift_zero : intLineGraphShift 0 = Iso.refl := by ext n; simp

/-- Composition of two shifts adds their offsets. -/
@[simp]
theorem intLineGraphShift_add (k₁ k₂ : ℤ) :
    (intLineGraphShift k₁).trans (intLineGraphShift k₂) = intLineGraphShift (k₁ + k₂) := by
  ext n; simp only [RelIso.trans_apply, intLineGraphShift_apply]; omega

/-- The inverse of `intLineGraphShift k` is `intLineGraphShift (-k)`. -/
@[simp]
theorem intLineGraphShift_symm (k : ℤ) : (intLineGraphShift k).symm = intLineGraphShift (-k) := by
  ext n; simp only [intLineGraphShift_apply]; apply (intLineGraphShift k).injective
  simp only [RelIso.apply_symm_apply, intLineGraphShift_apply]; omega

/-- Reflection automorphism $n \mapsto k - n$ of `SimpleGraph.intLineGraph`. -/
def intLineGraphReflect (k : ℤ) : intLineGraph ≃g intLineGraph where
  toFun n := k - n
  invFun n := k - n
  left_inv n := sub_sub_cancel k n
  right_inv n := sub_sub_cancel k n
  map_rel_iff' := fun {a b} ↦ by
    simp only [Equiv.coe_fn_mk, intLineGraph_adj]
    rw [show k - a - (k - b) = -(a - b) by omega, abs_neg]

/-- Definitional unfolding of `SimpleGraph.intLineGraphReflect`. -/
theorem intLineGraphReflect_def (k : ℤ) : (intLineGraphReflect k : ℤ → ℤ) = fun n ↦ k - n := rfl

/-- Pointwise evaluation of `SimpleGraph.intLineGraphReflect k`. -/
@[simp, grind =]
theorem intLineGraphReflect_apply (k n : ℤ) : intLineGraphReflect k n = k - n := rfl

/-- Every reflection `intLineGraphReflect k` is its own inverse. -/
@[simp]
theorem intLineGraphReflect_symm (k : ℤ) :
    (intLineGraphReflect k).symm = intLineGraphReflect k := by
  ext n; apply (intLineGraphReflect k).injective
  simp only [RelIso.apply_symm_apply, intLineGraphReflect_apply]; omega

/-- Composing two reflections yields a shift by `k₂ - k₁`. -/
@[simp]
theorem intLineGraphReflect_comp_reflect (k₁ k₂ : ℤ) :
    (intLineGraphReflect k₁).trans (intLineGraphReflect k₂) = intLineGraphShift (k₂ - k₁) := by
  ext n; simp only [RelIso.trans_apply, intLineGraphReflect_apply, intLineGraphShift_apply]; omega

private lemma intLineGraph_aut_step_of_zero_one (g : intLineGraph ≃g intLineGraph) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (h1 : g 1 = g 0 + ε) : ∀ n : ℤ, g n = g 0 + ε * n := by
  have hadj : ∀ k : ℤ, g (k + 1) = g k + 1 ∨ g (k + 1) = g k - 1 := fun k ↦ by
    have h : intLineGraph.Adj (g k) (g (k + 1)) := by
      rw [g.map_adj_iff, intLineGraph_adj, show k - (k + 1) = -1 by omega]; norm_num
    rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h; omega
  have hnat : ∀ n : ℕ, g (n : ℤ) = g 0 + ε * (n : ℤ) ∧
      g ((n + 1 : ℕ) : ℤ) = g 0 + ε * ((n + 1 : ℕ) : ℤ) := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp, by simpa using h1⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      have hstep := hadj ((m + 1 : ℕ) : ℤ)
      have hcast : ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 := by omega
      have hinj : g ((m + 2 : ℕ) : ℤ) ≠ g (m : ℤ) := fun h ↦ by have := g.injective h; omega
      have h1' := ih.1; have h2' := ih.2; rw [hcast] at hinj ⊢
      rcases hε with rfl | rfl <;> rcases hstep with h | h <;> omega
  have hneg : ∀ n : ℕ, g (-(n : ℤ)) = g 0 + ε * (-(n : ℤ)) ∧
      g (-(n : ℤ) + 1) = g 0 + ε * (-(n : ℤ) + 1) := fun n ↦ by
    induction n with
    | zero => exact ⟨by simp, by simpa using h1⟩
    | succ m ih =>
      have hcast : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by omega
      refine ⟨?_, by rw [hcast]; exact ih.1⟩
      have hstep := hadj (-((m + 1 : ℕ) : ℤ)); rw [hcast] at hstep
      have hinj : g (-((m + 1 : ℕ) : ℤ)) ≠ g (-(m : ℤ) + 1) := fun h ↦ by
        have := g.injective h; omega
      have h1' := ih.1; have h2' := ih.2
      rcases hε with rfl | rfl <;> rcases hstep with h | h <;> omega
  intro n; rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩ <;> [exact (hnat m).1; exact (hneg m).1]

/-- **Infinite dihedral classification of $\mathrm{Aut}(G_{\mathbb{Z}})$**: every graph automorphism
of `SimpleGraph.intLineGraph` is either a shift `intLineGraphShift k` ($n \mapsto n + k$) or a
reflection `intLineGraphReflect k` ($n \mapsto k - n$). -/
theorem intLineGraph_aut_eq_shift_or_reflect (g : intLineGraph ≃g intLineGraph) :
    (∃ k : ℤ, g = intLineGraphShift k) ∨ (∃ k : ℤ, g = intLineGraphReflect k) := by
  have h01 : intLineGraph.Adj (g 0) (g 1) := by rw [g.map_adj_iff, intLineGraph_adj]; norm_num
  rw [intLineGraph_adj, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h01
  rcases h01 with h | h
  · right; refine ⟨g 0, ?_⟩; ext n
    have hfn := intLineGraph_aut_step_of_zero_one g (Or.inr rfl) (by omega) n
    simp only [intLineGraphReflect_apply]; omega
  · left; refine ⟨g 0, ?_⟩; ext n
    have hfn := intLineGraph_aut_step_of_zero_one g (Or.inl rfl) (by omega) n
    simp only [intLineGraphShift_apply]; omega

/-- Every parity-preserving automorphism of `SimpleGraph.intLineGraph` is either an even shift
`intLineGraphShift (2 * s)` or an even reflection `intLineGraphReflect (2 * s)`. -/
theorem intLineGraph_aut_parity_preserving (g : intLineGraph ≃g intLineGraph)
    (hpar : ∀ n : ℤ, Even (g n) ↔ Even n) :
    (∃ s : ℤ, g = intLineGraphShift (2 * s)) ∨ (∃ s : ℤ, g = intLineGraphReflect (2 * s)) := by
  obtain ⟨s, hs⟩ := (hpar 0).mpr Even.zero
  rcases intLineGraph_aut_eq_shift_or_reflect g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left; refine ⟨s, ?_⟩
    rw [show k = 2 * s by simp only [intLineGraphShift_apply, zero_add] at hs; omega]
  · right; refine ⟨s, ?_⟩
    rw [show k = 2 * s by simp only [intLineGraphReflect_apply, sub_zero] at hs; omega]

/-- Any non-involutive automorphism of `SimpleGraph.intLineGraph` is a shift. -/
theorem intLineGraph_aut_eq_shift_of_not_involutive {g : intLineGraph ≃g intLineGraph} {n : ℤ}
    (h : g (g n) ≠ n) : ∃ k : ℤ, g = intLineGraphShift k := by
  rcases intLineGraph_aut_eq_shift_or_reflect g with hk | ⟨k, rfl⟩
  · exact hk
  · exfalso; apply h; simp only [intLineGraphReflect_apply]; omega

/-- Any automorphism of `SimpleGraph.intLineGraph` commuting with a nonzero shift is itself a
shift. -/
theorem intLineGraph_aut_eq_shift_of_comm_nonzero_shift {g : intLineGraph ≃g intLineGraph} {d : ℤ}
    (hd : d ≠ 0) (hcomm : ∀ n : ℤ, g (n + d) = g n + d) : ∃ k : ℤ, g = intLineGraphShift k := by
  rcases intLineGraph_aut_eq_shift_or_reflect g with hk | ⟨k, rfl⟩
  · exact hk
  · exfalso; have h0 := hcomm 0; simp only [intLineGraphReflect_apply, zero_add, sub_zero] at h0
    omega

/-- **Abelian group actions on `SimpleGraph.intLineGraph`**: if an additive abelian group `A` acts
by graph automorphisms on `SimpleGraph.intLineGraph` and at least one element acts non-involutively,
then every element acts by a shift `n ↦ n + ψ a` for a group homomorphism `ψ : A →+ ℤ`. -/
theorem exists_addMonoidHom_intLineGraph_shift_of_addCommGroup_action {A : Type*} [AddCommGroup A]
    (ρ : A → (intLineGraph ≃g intLineGraph)) (hact : ∀ a b n, ρ (a + b) n = ρ a (ρ b n))
    (hnoninv : ∃ a₀ n, ρ a₀ (ρ a₀ n) ≠ n) :
    ∃ ψ : A →+ ℤ, ∀ a n, ρ a n = n + ψ a := by
  obtain ⟨a₀, n₀, hn₀⟩ := hnoninv
  obtain ⟨k₀, hk₀⟩ := intLineGraph_aut_eq_shift_of_not_involutive hn₀
  have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ hn₀ <| by rw [hk₀, h0]; simp
  have hall_shift : ∀ a : A, ∃ k : ℤ, ρ a = intLineGraphShift k := fun a ↦
    intLineGraph_aut_eq_shift_of_comm_nonzero_shift hk₀_ne fun n ↦ by
      have heq : ρ a (ρ a₀ n) = ρ a₀ (ρ a n) :=
        (hact a a₀ n).symm.trans (add_comm a₀ a ▸ hact a₀ a n)
      simpa only [hk₀, intLineGraphShift_apply] using heq
  have hform : ∀ a n, ρ a n = n + ρ a 0 := fun a n ↦ by
    obtain ⟨k, hk⟩ := hall_shift a; simp only [hk, intLineGraphShift_apply, zero_add]
  have hzero : ρ 0 0 = 0 := by have h00 := hact 0 0 0; rw [add_zero, hform 0 (ρ 0 0)] at h00; omega
  refine ⟨⟨⟨fun a ↦ ρ a 0, hzero⟩, fun a b ↦ ?_⟩, hform⟩
  change ρ (a + b) 0 = ρ a 0 + ρ b 0; have hab := hact a b 0; rw [hform a (ρ b 0)] at hab; omega

/-- **Parity-preserving abelian actions on `SimpleGraph.intLineGraph`**: under the hypotheses of
`exists_addMonoidHom_intLineGraph_shift_of_addCommGroup_action`, if every `ρ a` preserves parity,
then `ρ a n = n + 2 * ψ a` for a group homomorphism `ψ : A →+ ℤ`. -/
theorem exists_addMonoidHom_intLineGraph_evenShift_of_addCommGroup_action {A : Type*}
    [AddCommGroup A] (ρ : A → (intLineGraph ≃g intLineGraph))
    (hact : ∀ a b n, ρ (a + b) n = ρ a (ρ b n)) (hnoninv : ∃ a₀ n, ρ a₀ (ρ a₀ n) ≠ n)
    (hpar : ∀ a n, Even (ρ a n) ↔ Even n) :
    ∃ ψ : A →+ ℤ, ∀ a n, ρ a n = n + 2 * ψ a := by
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_intLineGraph_shift_of_addCommGroup_action ρ hact hnoninv
  have hdiv : ∀ a : A, 2 * (φ a / 2) = φ a := fun a ↦ by
    have h0 : Even (ρ a 0) := (hpar a 0).mpr Even.zero
    rw [hφ a 0, zero_add] at h0; obtain ⟨s, hs⟩ := h0; omega
  refine ⟨⟨⟨fun a ↦ φ a / 2, by simp⟩, fun a b ↦ ?_⟩, fun a n ↦ ?_⟩
  · change φ (a + b) / 2 = φ a / 2 + φ b / 2
    have ha := hdiv a; have hb := hdiv b; have hab := hdiv (a + b)
    have hadd : φ (a + b) = φ a + φ b := map_add φ a b; omega
  · change ρ a n = n + 2 * (φ a / 2); rw [hφ a n, hdiv a]

end IntLineAutGroup

end SimpleGraph

namespace Int

/-! ### 4. Periodic Sign-Reversing Sequences on $\mathbb{Z}$ -/

section PeriodicSignReversing

private lemma periodic_add_mul {α : Type*} {f : ℤ → α} {p : ℤ} (hf : ∀ k, f (k + p) = f k)
    (k m : ℤ) : f (k + m * p) = f k := by
  have hsub : ∀ x, f (x - p) = f x := fun x ↦ by
    have h := hf (x - p); rw [sub_add_cancel] at h; exact h.symm
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [show k + ((n + 1 : ℕ) : ℤ) * p = (k + (n : ℤ) * p) + p by push_cast; ring, hf, ih]
  · induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [show k + -((n + 1 : ℕ) : ℤ) * p = (k + -(n : ℤ) * p) - p by push_cast; ring, hsub, ih]

private lemma signReversing_add_mul {t : ℤ → ℤ} {s : ℤ} (hs : ∀ k, t (k + s) = -t k) (k m : ℤ) :
    t (k + m * s) = (-1 : ℤ) ^ m.natAbs * t k := by
  have hsub : ∀ x, t (x - s) = -t x := fun x ↦ by
    have h := hs (x - s); rw [sub_add_cancel] at h; omega
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp only [Int.natAbs_natCast]
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [show k + ((n + 1 : ℕ) : ℤ) * s = (k + (n : ℤ) * s) + s by push_cast; ring, hs, ih,
        pow_succ]
      ring
  · simp only [Int.natAbs_neg, Int.natAbs_natCast]
    induction n generalizing k with
    | zero => simp
    | succ n ih =>
      rw [show k + -((n + 1 : ℕ) : ℤ) * s = (k + -(n : ℤ) * s) - s by push_cast; ring, hsub, ih,
        pow_succ]
      ring

private lemma odd_iff_odd_natAbs (z : ℤ) : Odd z ↔ Odd z.natAbs := by
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · simp [Int.odd_natCast]
  · simp [odd_neg, Int.odd_natCast]

/-- **Periodic sign-reversing sequence theorem (signed form)**: for $\nu > 0$ and
$s \in \mathbb{Z}$, there exists a $\nu$-periodic sequence $t : \mathbb{Z} \to \{-1, 1\}$
satisfying $t(k + s) = -t(k)$ for all $k \in \mathbb{Z}$ if and only if
$\nu / \gcd(\nu, |s|)$ is even. -/
theorem exists_periodic_signReversing_iff (ν : ℕ) (hν : 0 < ν) (s : ℤ) :
    (∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + ν) = t k) ∧
      (∀ k : ℤ, t (k + s) = -t k)) ↔ Even (ν / Nat.gcd ν s.natAbs) := by
  set g := Nat.gcd ν s.natAbs; set q := ν / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left s.natAbs hν
  have hg_dvd_ν : g ∣ ν := Nat.gcd_dvd_left ν s.natAbs
  have hg_dvd_s : g ∣ s.natAbs := Nat.gcd_dvd_right ν s.natAbs
  have hg_dvd_sz : (g : ℤ) ∣ s := Int.ofNat_dvd_left.mpr hg_dvd_s
  have hν_eq : ν = g * q := (Nat.mul_div_cancel' hg_dvd_ν).symm
  constructor
  · rintro ⟨t, ht_pm, hper, hrev⟩; obtain ⟨r, hr⟩ := hg_dvd_sz
    have hms : (q : ℤ) * s = (r : ℤ) * (ν : ℤ) := by rw [hr, hν_eq]; push_cast; ring
    have h1 : t (0 + (q : ℤ) * s) = (-1 : ℤ) ^ q * t 0 := by
      simpa only [Int.natAbs_natCast] using signReversing_add_mul hrev 0 (q : ℤ)
    have h2 : t (0 + (q : ℤ) * s) = t 0 := by rw [hms]; exact periodic_add_mul hper 0 r
    have hpow : (-1 : ℤ) ^ q = 1 := by
      rcases ht_pm 0 with h0 | h0 <;> rw [h0] at h1 h2 <;> omega
    exact neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤ) ≠ 1) |>.mp hpow
  · intro hq_even; obtain ⟨u, hu⟩ := hg_dvd_sz
    have hg_cop : Nat.Coprime q (s.natAbs / g) := by
      have hgcd_div := Nat.gcd_div hg_dvd_ν hg_dvd_s; rwa [Nat.div_self hg_pos] at hgcd_div
    have hu_natAbs : u.natAbs = s.natAbs / g := by
      rw [show s.natAbs = g * u.natAbs by rw [hu, Int.natAbs_mul, Int.natAbs_natCast],
        Nat.mul_div_cancel_left _ hg_pos]
    have hu_odd : Odd u := by
      rw [odd_iff_odd_natAbs, hu_natAbs]; by_contra hnot; rw [Nat.not_odd_iff_even] at hnot
      obtain ⟨a, ha⟩ := hq_even; obtain ⟨b, hb⟩ := hnot
      have h2g : 2 ∣ Nat.gcd q (s.natAbs / g) := Nat.dvd_gcd ⟨a, by omega⟩ ⟨b, by omega⟩
      rw [hg_cop] at h2g; exact absurd (Nat.le_of_dvd (by decide) h2g) (by decide)
    let t : ℤ → ℤ := fun k ↦ if Even (k / (g : ℤ)) then 1 else -1
    refine ⟨t, fun k ↦ by dsimp only [t]; split_ifs <;> simp, fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [t]
      have hdiv : (k + (ν : ℤ)) / (g : ℤ) = k / (g : ℤ) + (q : ℤ) := by
        rw [show (ν : ℤ) = (q : ℤ) * (g : ℤ) by rw [hν_eq]; push_cast; ring,
          Int.add_mul_ediv_right _ _ (Int.ofNat_ne_zero.mpr hg_pos.ne')]
      have hpar : Even (k / (g : ℤ) + (q : ℤ)) ↔ Even (k / (g : ℤ)) := by
        rw [Int.even_add]; obtain ⟨r, hr⟩ := hq_even
        have hqz : Even (q : ℤ) := ⟨r, by omega⟩; tauto
      rw [hdiv]; by_cases hk : Even (k / (g : ℤ))
      · simp [hk, hpar.mpr hk]
      · simp [hk, show ¬ Even (k / (g : ℤ) + (q : ℤ)) from fun h ↦ hk (hpar.mp h)]
    · dsimp only [t]
      have hdiv : (k + s) / (g : ℤ) = k / (g : ℤ) + u := by
        rw [show s = u * (g : ℤ) by rw [hu, mul_comm],
          Int.add_mul_ediv_right _ _ (Int.ofNat_ne_zero.mpr hg_pos.ne')]
      have hpar : Even (k / (g : ℤ) + u) ↔ ¬ Even (k / (g : ℤ)) := by
        rw [Int.even_add]; have hu_ne : ¬ Even u := Int.not_even_iff_odd.mpr hu_odd; tauto
      rw [hdiv]; by_cases hk : Even (k / (g : ℤ))
      · simp [hk, show ¬ Even (k / (g : ℤ) + u) from fun h ↦ hpar.mp h hk]
      · simp [hk, hpar.mpr hk]

/-- **Periodic sign-reversing sequence theorem (Boolean form)**: for $\nu > 0$ and
$s \in \mathbb{Z}$, there exists a $\nu$-periodic Boolean sequence
$b : \mathbb{Z} \to \mathrm{Bool}$ satisfying $b(k + s) = !b(k)$ for all $k \in \mathbb{Z}$
if and only if $\nu / \gcd(\nu, |s|)$ is even. -/
theorem exists_periodic_signReversing_bool_iff (ν : ℕ) (hν : 0 < ν) (s : ℤ) :
    (∃ b : ℤ → Bool, (∀ k : ℤ, b (k + ν) = b k) ∧ (∀ k : ℤ, b (k + s) = !b k)) ↔
      Even (ν / Nat.gcd ν s.natAbs) := by
  rw [← exists_periodic_signReversing_iff ν hν s]
  refine ⟨fun ⟨b, hper, hrev⟩ ↦ ⟨fun k ↦ if b k then 1 else -1, fun k ↦ by cases b k <;> simp,
      fun k ↦ by dsimp only; rw [hper k], fun k ↦ by dsimp only; rw [hrev k]; cases b k <;> rfl⟩,
    fun ⟨t, ht_pm, hper, hrev⟩ ↦ ⟨fun k ↦ decide (t k = 1), fun k ↦ by dsimp only; rw [hper k],
      fun k ↦ by dsimp only; rw [hrev k]; rcases ht_pm k with hk | hk <;> simp [hk]⟩⟩

/-- A $2$-periodic sign-reversing sequence for shift $s \in \mathbb{Z}$ exists if and only if $s$
is odd. -/
theorem exists_twoPeriodic_signReversing_iff (s : ℤ) :
    (∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + 2) = t k) ∧
      (∀ k : ℤ, t (k + s) = -t k)) ↔ Odd s := by
  have h := exists_periodic_signReversing_iff 2 (by omega) s
  rw [show ((2 : ℕ) : ℤ) = 2 by rfl] at h; rw [h, odd_iff_odd_natAbs]
  rcases Nat.even_or_odd s.natAbs with ⟨k, hk⟩ | ho
  · rw [Nat.gcd_eq_left ⟨k, by omega⟩, Nat.div_self (by decide)]
    exact ⟨fun h1 ↦ absurd h1 (by decide),
      fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr ⟨k, hk⟩)⟩
  · have hg : Nat.gcd 2 s.natAbs = 1 := by
      have hle := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left 2 s.natAbs)
      have hpos := Nat.gcd_pos_of_pos_left s.natAbs (by decide : 0 < 2)
      have hne2 : Nat.gcd 2 s.natAbs ≠ 2 := fun h2 ↦
        Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr (h2 ▸ Nat.gcd_dvd_right 2 s.natAbs))
      omega
    rw [hg, Nat.div_one]; exact ⟨fun _ ↦ ho, fun _ ↦ even_two⟩

/-- No odd-period sign-reversing sequence exists on $\mathbb{Z}$ for any shift
$s \in \mathbb{Z}$. -/
theorem not_exists_periodic_signReversing_of_odd (ν : ℕ) (hν : Odd ν) (s : ℤ) :
    ¬ ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + ν) = t k) ∧
      (∀ k : ℤ, t (k + s) = -t k) := by
  have hpos : 0 < ν := by obtain ⟨k, rfl⟩ := hν; omega
  rw [exists_periodic_signReversing_iff ν hpos s]
  exact fun heven ↦ Nat.not_even_iff_odd.mpr hν (even_iff_two_dvd.mpr
    (dvd_trans (even_iff_two_dvd.mp heven) (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ν s.natAbs))))

/-- For $\nu = 2 m$ ($m > 0$) and $s = m \cdot a$, a $\nu$-periodic sign-reversing sequence exists
if and only if $a$ is odd. -/
theorem exists_evenPeriodic_signReversing_mul_iff (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧
      (∀ k : ℤ, t (k + (2 * m : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + (m : ℤ) * a) = -t k)) ↔ Odd a := by
  rw [exists_periodic_signReversing_iff (2 * m) (by omega) ((m : ℤ) * a)]
  have hgcd : Nat.gcd (2 * m) ((m : ℤ) * a).natAbs = m * Nat.gcd 2 a.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm 2 m, Nat.gcd_mul_left]
  rw [hgcd, mul_comm 2 m, Nat.mul_div_mul_left _ _ hm, ← exists_periodic_signReversing_iff 2
    (by decide) a]
  exact exists_twoPeriodic_signReversing_iff a

/-- For $\nu = 2 m$ ($m > 0$) and $s = -(m \cdot a)$, a $\nu$-periodic sign-reversing sequence
exists if and only if $a$ is odd. -/
theorem exists_evenPeriodic_signReversing_neg_mul_iff (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧
      (∀ k : ℤ, t (k + (2 * m : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + -((m : ℤ) * a)) = -t k)) ↔ Odd a := by
  rw [show -((m : ℤ) * a) = (m : ℤ) * (-a) by ring,
    exists_evenPeriodic_signReversing_mul_iff m hm (-a), odd_neg]

end PeriodicSignReversing

end Int

/-! ### 5. Concrete `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

namespace SimpleGraph

/-- Positive witness: `SimpleGraph.intLineGraph` satisfies the infinite connected $2$-regular
classification hypotheses and is isomorphic to itself. -/
theorem nonempty_iso_intLineGraph_self : Nonempty (intLineGraph ≃g intLineGraph) :=
  nonempty_iso_intLineGraph_of_connected_infinite_isRegularOfDegree_two
    connected_intLineGraph isRegularOfDegree_two_intLineGraph

/-- Negative witness: no finite graph on `Fin 2` (such as $K_2$) is isomorphic to `intLineGraph`. -/
theorem isEmpty_iso_intLineGraph_top_fin_two :
    IsEmpty ((⊤ : SimpleGraph (Fin 2)) ≃g intLineGraph) :=
  ⟨fun e ↦ @not_finite ℤ _ (Finite.of_equiv (Fin 2) e.toEquiv)⟩

/-- Positive non-involutivity witness: the unit shift `intLineGraphShift 1` is not a reflection. -/
theorem intLineGraphShift_one_ne_reflect (k : ℤ) :
    intLineGraphShift 1 ≠ intLineGraphReflect k := fun h ↦ by
  have h0 := congrArg (fun f : intLineGraph ≃g intLineGraph ↦ f 0) h
  have h1 := congrArg (fun f : intLineGraph ≃g intLineGraph ↦ f 1) h
  simp only [intLineGraphShift_apply, intLineGraphReflect_apply] at h0 h1; omega

/-- Negative shift witness: the reflection `intLineGraphReflect 0` is involutive and not a shift. -/
theorem intLineGraphReflect_zero_involutive :
    (∀ n : ℤ, intLineGraphReflect 0 (intLineGraphReflect 0 n) = n) ∧
      ∀ k : ℤ, intLineGraphReflect 0 ≠ intLineGraphShift k :=
  ⟨fun _ ↦ by simp, fun _ h ↦ by
    have h0 := congrArg (fun f : intLineGraph ≃g intLineGraph ↦ f 0) h
    have h1 := congrArg (fun f : intLineGraph ≃g intLineGraph ↦ f 1) h
    simp only [intLineGraphShift_apply, intLineGraphReflect_apply] at h0 h1; omega⟩

end SimpleGraph

namespace Int

/-- Positive witness for `Int.exists_periodic_signReversing_iff`: $\nu = 2, s = 1$. -/
theorem exists_periodic_signReversing_two_one :
    ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + (2 : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + 1) = -t k) :=
  (exists_periodic_signReversing_iff 2 (by decide) 1).mpr (by decide)

/-- Positive witness for `Int.exists_periodic_signReversing_iff`: $\nu = 4, s = 2$. -/
theorem exists_periodic_signReversing_four_two :
    ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + (4 : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + 2) = -t k) :=
  (exists_periodic_signReversing_iff 4 (by decide) 2).mpr (by decide)

/-- Negative witness for `Int.exists_periodic_signReversing_iff`: $\nu = 2, s = 2$. -/
theorem not_exists_periodic_signReversing_two_two :
    ¬ ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + (2 : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + 2) = -t k) := by
  rw [exists_periodic_signReversing_iff 2 (by decide) 2]; decide

/-- Negative witness for `Int.exists_periodic_signReversing_iff`: odd period $\nu = 3, s = 1$. -/
theorem not_exists_periodic_signReversing_three_one :
    ¬ ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + (3 : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + 1) = -t k) :=
  not_exists_periodic_signReversing_of_odd 3 (by decide) 1

/-- Negative witness for `Int.exists_periodic_signReversing_iff`: $\nu = 4, s = 4$. -/
theorem not_exists_periodic_signReversing_four_four :
    ¬ ∃ t : ℤ → ℤ, (∀ k : ℤ, t k = 1 ∨ t k = -1) ∧ (∀ k : ℤ, t (k + (4 : ℕ)) = t k) ∧
      (∀ k : ℤ, t (k + 4) = -t k) := by
  rw [exists_periodic_signReversing_iff 4 (by decide) 4]; decide

end Int

end Witnesses
