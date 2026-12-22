module

public import PaperLib.Optimization.Combinatorial.SubtourElimination.Basic

/-!
# Dantzig–Fulkerson–Johnson Subtour Elimination and Rooted Directed Tours

Reusable combinatorial optimization infrastructure for Dantzig–Fulkerson–Johnson (DFJ)
subtour elimination constraints and rooted directed tours on `Option N` (with depot `none` and
customer set `N`), over arbitrary finite types `N`:

1. **DFJ rooted tour flows** (`PaperLib.Optimization.IsDFJTourFlow`,
   `PaperLib.Optimization.isDFJTourFlow_def`, `PaperLib.Optimization.isDFJTourFlow_iff`):
   binary loopless arc flows `x : Option N → Option N → ℝ` coupled with vertex-activation
   variables `u : Option N → ℝ` (`u none ∈ {0, 1}`, `0 ≤ u (some j) ≤ u none`), directed in-degree
   and out-degree balance `∑ b, x a b = u a` and `∑ a, x a b = u b`, and exponentially many
   subtour elimination cuts `∑ i ∈ H, ∑ j ∈ H, [i ≠ j] x (some i) (some j) ≤ |H| - 1` over all
   nonempty customer subsets `H ⊆ N`.
2. **Basic properties and canonical tour flows**
   (`PaperLib.Optimization.IsDFJTourFlow.eq_zero_of_u_none_eq_zero`,
   `PaperLib.Optimization.isDFJTourFlow_zero`, `PaperLib.Optimization.isDFJTourFlow_tourArcFlow`):
   collapse `(x, u) = (0, 0)` when the depot is inactive (`u none = 0`), feasibility of the
   zero flow `(0, 0)`, and feasibility of canonical tour arc flows `tourArcFlow L` for nonempty
   duplicate-free customer lists `L`.
3. **Equivalence with MTZ tour flows and unique tour reconstruction**
   (`PaperLib.Optimization.isDFJTourFlow_iff_exists_isMTZTourFlow`,
   `PaperLib.Optimization.IsDFJTourFlow.existsUnique_tourList`):
   exact equivalence when `u none = 1` with Miller–Tucker–Zemlin tour flows `IsMTZTourFlow x p`,
   proved via permutation 1-factor cycle decomposition (`Digraph.IsOneFactor`,
   `Digraph.permCycleList`) on the active vertex subtype `{a : Option N // u a = 1}` and ruling
   out depot-disjoint cycles with DFJ cuts.
4. **Cycle separation for violated DFJ subtour inequalities**
   (`PaperLib.Optimization.exists_subtour_cycle_of_not_dfj`):
   under binary, loopless, depot-activation, and directed degree-balance conditions, failure of
   the DFJ cuts holds if and only if the induced customer digraph
   `{ Adj i j := x (some i) (some j) = 1 }` contains a directed cycle `C`, and any such cycle's
   vertex set `C.toFinset` violates the DFJ cut.
5. **Concrete witnesses on `Fin 2` and `Fin 3`**
   (`PaperLib.Optimization.exists_isDFJTourFlow_fin3`,
   `PaperLib.Optimization.exists_degreeFlow_not_isDFJTourFlow_fin3`,
   `PaperLib.Optimization.exists_sumDegree_eq_two_not_directedFlow_fin2`):
   a 3-customer Hamiltonian DFJ tour witness, a 3-customer degree-balanced flow with a
   disconnected 2-cycle violating the DFJ cut on `{1, 2}`, and a 2-customer undirected-degree-2
   flow satisfying all DFJ cuts while violating directed degree balance.

## Main declarations

- `PaperLib.Optimization.IsDFJTourFlow`, `PaperLib.Optimization.isDFJTourFlow_def`,
  `PaperLib.Optimization.isDFJTourFlow_iff`
- `PaperLib.Optimization.IsDFJTourFlow.isBinary`,
  `PaperLib.Optimization.IsDFJTourFlow.self_eq_zero`,
  `PaperLib.Optimization.IsDFJTourFlow.isBinary_u_none`,
  `PaperLib.Optimization.IsDFJTourFlow.u_some_nonneg`,
  `PaperLib.Optimization.IsDFJTourFlow.u_some_le_u_none`,
  `PaperLib.Optimization.IsDFJTourFlow.sum_out_eq`,
  `PaperLib.Optimization.IsDFJTourFlow.sum_in_eq`,
  `PaperLib.Optimization.IsDFJTourFlow.dfj_cut`,
  `PaperLib.Optimization.IsDFJTourFlow.isBinary_u`
- `PaperLib.Optimization.IsDFJTourFlow.eq_zero_of_u_none_eq_zero`,
  `PaperLib.Optimization.isDFJTourFlow_zero`, `PaperLib.Optimization.isDFJTourFlow_tourArcFlow`
- `PaperLib.Optimization.isDFJTourFlow_iff_exists_isMTZTourFlow`,
  `PaperLib.Optimization.IsDFJTourFlow.existsUnique_tourList`
- `PaperLib.Optimization.exists_subtour_cycle_of_not_dfj`
- `PaperLib.Optimization.exists_isDFJTourFlow_fin3`,
  `PaperLib.Optimization.exists_degreeFlow_not_isDFJTourFlow_fin3`,
  `PaperLib.Optimization.exists_sumDegree_eq_two_not_directedFlow_fin2`

## References

- G. Dantzig, R. Fulkerson, and S. Johnson, *Solution of a Large-Scale Traveling-Salesman
  Problem*, Journal of the Operations Research Society of America, 1954,
  `doi:10.1287/opre.2.4.393`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer, 1993, `doi:10.1007/978-3-642-78240-4`.
- M. Padberg and G. Rinaldi, *A Branch-and-Cut Algorithm for the Resolution of Large-Scale
  Symmetric Traveling Salesman Problems*, SIAM Review, 1991, `doi:10.1137/1033004`.
- M. Held and R. M. Karp, *The traveling-salesman problem and minimum spanning trees: Part II*,
  Mathematical Programming, 1971, `doi:10.1007/bf01584070`.
- U. Pferschy and R. Staněk, *Generating subtour elimination constraints for the TSP from pure
  integer solutions*, Central European Journal of Operations Research, 2017,
  `doi:10.1007/s10100-016-0437-8`.
* Roberto Montemanni, Mauro Dell'Amico, Andrea Corsini, *Parallel drone scheduling vehicle
  routing problems with collective drones*, arXiv:2307.03523 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.Optimization

open _root_.Optimization (IsBinary isBinary_iff isBinary_zero isBinary_one isBinary_ite)

/-! ### Auxiliary binary-sum and tour-arc helpers -/

private lemma sum_binary_eq_card_filter {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) := by
  classical
  have hrew : ∑ a ∈ s, f a = ∑ a ∈ s, (if f a = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rcases hf a ha with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [hrew, Finset.sum_boole]

private lemma isBinary_sum_of_le_one {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) (hle : ∑ a ∈ s, f a ≤ 1) : IsBinary (∑ a ∈ s, f a) := by
  rw [sum_binary_eq_card_filter s hf] at hle ⊢
  have hc : (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card ≤ 1 := by
    exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1 <;>
    [simp [h0, isBinary_iff]; simp [h1, isBinary_iff]]

private lemma sum_binary_eq_one_iff {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, IsBinary (f a)) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 ∧ ∀ b ∈ s, b ≠ a → f b = 0 := by
  classical
  rw [sum_binary_eq_card_filter s hf]
  have hnat : ((@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card : ℝ) = 1 ↔
      (@Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s).card = 1 := by
    exact_mod_cast Iff.rfl
  rw [hnat, Finset.card_eq_one]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨a, ha, ha1, hother⟩ ↦ ⟨a, Finset.ext fun b ↦ ?_⟩⟩
  · have haMem : a ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      ha ▸ Finset.mem_singleton_self a
    rw [Finset.mem_filter] at haMem
    refine ⟨a, haMem.1, haMem.2, fun b hb hba ↦ (hf b hb).eq_zero_of_ne_one fun hb1 ↦ ?_⟩
    have hbMem : b ∈ @Finset.filter α (fun a ↦ f a = 1) (Classical.decPred _) s :=
      Finset.mem_filter.mpr ⟨hb, hb1⟩
    rw [ha, Finset.mem_singleton] at hbMem; exact hba hbMem
  · simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hb, _⟩ ↦ by_contra fun hba ↦ by linarith [hother b hb hba],
      fun hEq ↦ hEq ▸ ⟨ha, ha1⟩⟩

private lemma existsUnique_of_sum_binary_eq_one {α : Type*} [Fintype α] {f : α → ℝ}
    (hf : ∀ a, IsBinary (f a)) (hsum : ∑ a : α, f a = 1) : ∃! a : α, f a = 1 := by
  obtain ⟨a, _, ha1, ha0⟩ := (sum_binary_eq_one_iff Finset.univ (fun a _ ↦ hf a)).mp hsum
  exact ⟨a, ha1, fun b hb ↦ by_contra fun hne ↦ by linarith [ha0 b (Finset.mem_univ b) hne]⟩

private lemma sum_tourArcFlow_out_none {N : Type*} [Fintype N] {L : List N} (hne : L ≠ []) :
    ∑ b : Option N, tourArcFlow L none b = 1 := by
  classical
  have hrew : (fun b : Option N ↦ tourArcFlow L none b) =
      fun b ↦ if b = some (L.head hne) then (1 : ℝ) else 0 := by
    funext b; by_cases hb : b = some (L.head hne)
    · simp only [hb, ↓reduceIte, tourArcFlow_eq_one_iff, isTourArc_none_left_iff_of_ne_nil hne]
    · simp only [hb, ↓reduceIte, tourArcFlow_eq_zero_iff, isTourArc_none_left_iff_of_ne_nil hne,
        not_false_eq_true]
  simp [hrew]

private lemma sum_tourArcFlow_in_none {N : Type*} [Fintype N] {L : List N} (hne : L ≠ []) :
    ∑ a : Option N, tourArcFlow L a none = 1 := by
  classical
  have hrew : (fun a : Option N ↦ tourArcFlow L a none) =
      fun a ↦ if a = some (L.getLast hne) then (1 : ℝ) else 0 := by
    funext a; by_cases ha : a = some (L.getLast hne)
    · simp only [ha, ↓reduceIte, tourArcFlow_eq_one_iff, isTourArc_none_right_iff_of_ne_nil hne]
    · simp only [ha, ↓reduceIte, tourArcFlow_eq_zero_iff, isTourArc_none_right_iff_of_ne_nil hne,
        not_false_eq_true]
  simp [hrew]

/-! ### DFJ rooted tour-flow formulation -/

section DFJFormulation

/-- Dantzig–Fulkerson–Johnson (DFJ) rooted tour-flow formulation on `Option N` (`none` depot, `N`
finite customer set): binary loopless arc flow `x`, binary depot activation `u none`, customer
activation bounds `0 ≤ u (some j) ≤ u none`, directed in-degree and out-degree conservation
`∑ b, x a b = u a` and `∑ a, x a b = u b`, and subtour elimination cuts
`∑ i ∈ H, ∑ j ∈ H, [i ≠ j] x (some i) (some j) ≤ |H| - 1` for every nonempty `H : Finset N`. -/
@[expose]
def IsDFJTourFlow {N : Type*} [Fintype N]
    (x : Option N → Option N → ℝ) (u : Option N → ℝ) : Prop :=
  (∀ a b : Option N, IsBinary (x a b)) ∧
  (∀ a : Option N, x a a = 0) ∧
  IsBinary (u none) ∧
  (∀ j : N, 0 ≤ u (some j) ∧ u (some j) ≤ u none) ∧
  (∀ a : Option N, ∑ b : Option N, x a b = u a) ∧
  (∀ b : Option N, ∑ a : Option N, x a b = u b) ∧
  (∀ H : Finset N, H.Nonempty →
    ∑ i ∈ H, ∑ j ∈ H,
      @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
        (H.card : ℝ) - 1)

/-- Definitional unfolding of `PaperLib.Optimization.IsDFJTourFlow`. -/
lemma isDFJTourFlow_def {N : Type*} [Fintype N]
    (x : Option N → Option N → ℝ) (u : Option N → ℝ) :
    IsDFJTourFlow x u =
      ((∀ a b : Option N, IsBinary (x a b)) ∧
        (∀ a : Option N, x a a = 0) ∧
        IsBinary (u none) ∧
        (∀ j : N, 0 ≤ u (some j) ∧ u (some j) ≤ u none) ∧
        (∀ a : Option N, ∑ b : Option N, x a b = u a) ∧
        (∀ b : Option N, ∑ a : Option N, x a b = u b) ∧
        (∀ H : Finset N, H.Nonempty →
          ∑ i ∈ H, ∑ j ∈ H,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
              (H.card : ℝ) - 1)) := by rfl

/-- Characterization of `PaperLib.Optimization.IsDFJTourFlow`. -/
@[grind =]
lemma isDFJTourFlow_iff {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ} :
    IsDFJTourFlow x u ↔
      (∀ a b : Option N, IsBinary (x a b)) ∧
      (∀ a : Option N, x a a = 0) ∧
      IsBinary (u none) ∧
      (∀ j : N, 0 ≤ u (some j) ∧ u (some j) ≤ u none) ∧
      (∀ a : Option N, ∑ b : Option N, x a b = u a) ∧
      (∀ b : Option N, ∑ a : Option N, x a b = u b) ∧
      (∀ H : Finset N, H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
            (H.card : ℝ) - 1) := by rfl

section Projections

variable {N : Type*} [Fintype N] {x : Option N → Option N → ℝ} {u : Option N → ℝ}

/-- Every arc variable `x a b` in a DFJ rooted tour flow is binary. -/
lemma IsDFJTourFlow.isBinary (h : IsDFJTourFlow x u) (a b : Option N) : IsBinary (x a b) := h.1 a b

/-- Self-loop arc variables `x a a` vanish in a DFJ rooted tour flow. -/
lemma IsDFJTourFlow.self_eq_zero (h : IsDFJTourFlow x u) (a : Option N) : x a a = 0 := h.2.1 a

/-- The depot activation variable `u none` in a DFJ rooted tour flow is binary. -/
lemma IsDFJTourFlow.isBinary_u_none (h : IsDFJTourFlow x u) : IsBinary (u none) := h.2.2.1

/-- Every customer activation variable `u (some j)` is nonnegative. -/
lemma IsDFJTourFlow.u_some_nonneg (h : IsDFJTourFlow x u) (j : N) : 0 ≤ u (some j) :=
  (h.2.2.2.1 j).1

/-- Every customer activation variable `u (some j)` is bounded above by `u none`. -/
lemma IsDFJTourFlow.u_some_le_u_none (h : IsDFJTourFlow x u) (j : N) : u (some j) ≤ u none :=
  (h.2.2.2.1 j).2

/-- Outgoing arc sum at `a` equals `u a` in a DFJ rooted tour flow. -/
lemma IsDFJTourFlow.sum_out_eq (h : IsDFJTourFlow x u) (a : Option N) :
    ∑ b : Option N, x a b = u a := h.2.2.2.2.1 a

/-- Incoming arc sum at `b` equals `u b` in a DFJ rooted tour flow. -/
lemma IsDFJTourFlow.sum_in_eq (h : IsDFJTourFlow x u) (b : Option N) :
    ∑ a : Option N, x a b = u b := h.2.2.2.2.2.1 b

/-- Subtour elimination cut on every nonempty customer subset `H : Finset N`. -/
lemma IsDFJTourFlow.dfj_cut (h : IsDFJTourFlow x u) {H : Finset N} (hH : H.Nonempty) :
    ∑ i ∈ H, ∑ j ∈ H,
      @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
        (H.card : ℝ) - 1 := h.2.2.2.2.2.2 H hH

/-- Every vertex activation variable `u a` in a DFJ rooted tour flow is binary. -/
lemma IsDFJTourFlow.isBinary_u (h : IsDFJTourFlow x u) (a : Option N) : IsBinary (u a) := by
  cases a with
  | none => exact h.isBinary_u_none
  | some j =>
    rw [← h.sum_out_eq (some j)]
    refine isBinary_sum_of_le_one Finset.univ (fun b _ ↦ h.isBinary (some j) b) ?_
    rw [h.sum_out_eq (some j)]
    exact (h.u_some_le_u_none j).trans h.isBinary_u_none.le_one

end Projections

/-- When the depot is inactive (`u none = 0`), any DFJ rooted tour flow collapses to `(0, 0)`. -/
theorem IsDFJTourFlow.eq_zero_of_u_none_eq_zero {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ}
    (h : IsDFJTourFlow x u) (hu0 : u none = 0) : x = 0 ∧ u = 0 := by
  have hu : u = 0 := by
    funext a
    cases a with
    | none => exact hu0
    | some j =>
      have h0 : (0 : ℝ) ≤ u (some j) := h.u_some_nonneg j
      have h1 : u (some j) ≤ u none := h.u_some_le_u_none j
      dsimp only [Pi.zero_apply]; linarith
  have hx : x = 0 := by
    funext a b
    have hsum : ∑ b' : Option N, x a b' = 0 := by rw [h.sum_out_eq a, hu]; rfl
    exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ (h.isBinary a b').nonneg).mp
      hsum b (Finset.mem_univ b)
  exact ⟨hx, hu⟩

/-- The zero pair `(0, 0)` is a DFJ rooted tour flow on any finite customer type `N`. -/
theorem isDFJTourFlow_zero {N : Type*} [Fintype N] :
    IsDFJTourFlow (0 : Option N → Option N → ℝ) (0 : Option N → ℝ) := by
  refine ⟨fun _ _ ↦ isBinary_zero, fun _ ↦ rfl, isBinary_zero,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun _ ↦ Finset.sum_const_zero,
    fun _ ↦ Finset.sum_const_zero, fun H hH ↦ ?_⟩
  have hzero : ∑ i ∈ H, ∑ j ∈ H,
      @ite ℝ (i ≠ j) (Classical.propDecidable _)
        ((0 : Option N → Option N → ℝ) (some i) (some j)) 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by split_ifs <;> rfl
  rw [hzero]
  have hcard : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
  linarith

private lemma tourArcFlow_dfj_cut {N : Type*} {L : List N}
    (hnd : L.Nodup) {H : Finset N} (hH : H.Nonempty) :
    ∑ i ∈ H, ∑ j ∈ H,
      @ite ℝ (i ≠ j) (Classical.propDecidable _) (tourArcFlow L (some i) (some j)) 0 ≤
        (H.card : ℝ) - 1 := by
  classical
  let f : N × N → ℝ := fun p ↦ if p.1 ≠ p.2 then tourArcFlow L (some p.1) (some p.2) else 0
  have hsum_pair :
      (∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (tourArcFlow L (some i) (some j)) 0) =
      ∑ p ∈ H ×ˢ H, f p := by
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp [f]; split_ifs <;> rfl
  let S : Finset ℕ := (Finset.range (L.length - 1)).filter fun k ↦
    ∃ hk : k + 1 < L.length, L[k] ∈ H ∧ L[k + 1] ∈ H
  let g : ℕ → N × N := fun k ↦
    if hk : k + 1 < L.length then (L[k], L[k + 1]) else (hH.choose, hH.choose)
  have hg_mem : ∀ k ∈ S, g k ∈ (H ×ˢ H).filter fun p ↦ f p = 1 := by
    intro k hkS
    obtain ⟨_, hk, hiH, hjH⟩ := Finset.mem_filter.mp hkS
    have hgk : g k = (L[k], L[k + 1]) := by simp only [g, hk, ↓reduceDIte]
    rw [hgk, Finset.mem_filter, Finset.mem_product]
    have hne : L[k] ≠ L[k + 1] := (List.Nodup.getElem_inj_iff hnd).ne.mpr (by omega)
    have harc : IsTourArc L (some L[k]) (some L[k + 1]) :=
      isTourArc_some_some_iff_getElem.mpr ⟨k, hk, rfl, rfl⟩
    exact ⟨⟨hiH, hjH⟩, by simp [f, hne, tourArcFlow_eq_one_iff.mpr harc]⟩
  have hg_inj : Set.InjOn g ↑S := by
    intro k₁ hk₁ k₂ hk₂ hEq
    obtain ⟨_, hlt₁, _, _⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨_, hlt₂, _, _⟩ := Finset.mem_filter.mp hk₂
    simp only [g, hlt₁, hlt₂, ↓reduceDIte, Prod.mk.injEq] at hEq
    exact (List.Nodup.getElem_inj_iff hnd).mp hEq.1
  have hg_surj : ∀ p ∈ (H ×ˢ H).filter fun p ↦ f p = 1, ∃ k ∈ S, g k = p := by
    intro ⟨i, j⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hiH, hjH⟩, hf1⟩
    have hij : i ≠ j := fun heq ↦ by simp [f, heq] at hf1
    have harc1 : tourArcFlow L (some i) (some j) = 1 := by simpa [f, hij] using hf1
    obtain ⟨k, hk, hi, hj⟩ := isTourArc_some_some_iff_getElem.mp (tourArcFlow_eq_one_iff.mp harc1)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hk, hi ▸ hiH, hj ▸ hjH⟩⟩,
      by simp only [g, hk, ↓reduceDIte, hi, hj]⟩
  have hf_bin : ∀ p ∈ H ×ˢ H, IsBinary (f p) := by
    intro p _
    dsimp [f]
    split_ifs
    · exact isBinary_zero
    · exact isBinary_tourArcFlow L _ _
  have hsum_card : ∑ p ∈ H ×ˢ H, f p = (S.card : ℝ) := by
    rw [sum_binary_eq_card_filter (H ×ˢ H) hf_bin]
    have hcard_eq : S.card =
        (@Finset.filter (N × N) (fun p ↦ f p = 1) (Classical.decPred _) (H ×ˢ H)).card := by
      convert Finset.card_bij (fun k _ ↦ g k) (fun k hk ↦ ?_)
        (fun k₁ hk₁ k₂ hk₂ h ↦ hg_inj hk₁ hk₂ h) (fun p hp ↦ ?_)
      · convert hg_mem k hk
      · obtain ⟨k, hkS, hgk⟩ := hg_surj p (by convert hp)
        exact ⟨k, hkS, hgk⟩
    exact_mod_cast hcard_eq.symm
  let T : Finset ℕ := (Finset.range L.length).filter fun k ↦ ∃ hk : k < L.length, L[k] ∈ H
  have hT_le_H : T.card ≤ H.card := by
    let idxVal : ℕ → N := fun k ↦ if hk : k < L.length then L[k] else hH.choose
    refine Finset.card_le_card_of_injOn idxVal
      (fun k hk ↦ let ⟨_, hlt, hkH⟩ := Finset.mem_filter.mp hk; by simpa [idxVal, hlt] using hkH)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ ?_)
    obtain ⟨_, hlt₁, _⟩ := Finset.mem_filter.mp hk₁
    obtain ⟨_, hlt₂, _⟩ := Finset.mem_filter.mp hk₂
    simp only [idxVal, hlt₁, hlt₂, ↓reduceDIte] at hEq
    exact (List.Nodup.getElem_inj_iff hnd).mp hEq
  rw [hsum_pair, hsum_card]
  rcases S.eq_empty_or_nonempty with hS0 | hSne
  · rw [hS0, Finset.card_empty, Nat.cast_zero]
    have hcard : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
    linarith
  · let kmax : ℕ := S.max' hSne
    obtain ⟨_, hkmax_lt, _, hkmax_succ_H⟩ := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hST : S ⊆ T := fun k hk ↦
      let ⟨_, hlt, hkH, _⟩ := Finset.mem_filter.mp hk
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨by omega, hkH⟩⟩
    have hsucc_mem_T : kmax + 1 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkmax_lt, ⟨hkmax_lt, hkmax_succ_H⟩⟩
    have hsucc_not_S : kmax + 1 ∉ S := fun hmem ↦ by
      have hle := Finset.le_max' S (kmax + 1) hmem; omega
    have hlt_card : S.card < T.card :=
      Finset.card_lt_card ⟨hST, fun hTS ↦ hsucc_not_S (hTS hsucc_mem_T)⟩
    have hScard_real : (S.card : ℝ) + 1 ≤ (H.card : ℝ) := by
      exact_mod_cast (show S.card + 1 ≤ H.card by omega)
    linarith

/-- For any nonempty duplicate-free customer list `L`, the canonical arc flow `tourArcFlow L`
paired with the visit-indicator vector `u_L` is a DFJ rooted tour flow. -/
theorem isDFJTourFlow_tourArcFlow {N : Type*} [Fintype N] {L : List N}
    (hne : L ≠ []) (hnd : L.Nodup) :
    IsDFJTourFlow (tourArcFlow L)
      (fun a ↦ match a with
        | none => 1
        | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0) := by
  classical
  refine ⟨isBinary_tourArcFlow L, tourArcFlow_self hne hnd, isBinary_one,
    fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_, fun H hH ↦ tourArcFlow_dfj_cut hnd hH⟩
  · dsimp only
    split_ifs <;> norm_num
  · cases a with
    | none => exact sum_tourArcFlow_out_none hne
    | some i =>
      rw [sum_tourArcFlow_out_some hnd i]
      dsimp only
      split_ifs <;> rfl
  · cases b with
    | none => exact sum_tourArcFlow_in_none hne
    | some i =>
      rw [sum_tourArcFlow_in_some hnd i]
      dsimp only
      split_ifs <;> rfl

/-! ### Cycle decomposition, MTZ equivalence, and separation -/

private lemma map_some_filterMap_of_ne_none {N : Type*} {P : Option N → Prop}
    (C : List {a : Option N // P a}) (hnone : ∀ w ∈ C, w.val ≠ none) :
    (C.filterMap Subtype.val).map some = C.map Subtype.val := by
  induction C with
  | nil => rfl
  | cons w ws ih =>
    have hw : w.val ≠ none := hnone w (List.mem_cons_self ..)
    have hws : ∀ z ∈ ws, z.val ≠ none := fun z hz ↦ hnone z (List.mem_cons_of_mem w hz)
    cases hval : w.val with
    | none => exact (hw hval).elim
    | some i =>
      rw [List.filterMap_cons, hval, List.map_cons, List.map_cons, hval, ih hws]

private lemma directedCycle_violates_dfj_cut {N : Type*} [DecidableEq N]
    {x : Option N → Option N → ℝ}
    (hbin : ∀ a b : Option N, IsBinary (x a b))
    (hdiag : ∀ a : Option N, x a a = 0)
    {C : List N}
    (hC : ({ Adj := fun i j ↦ x (some i) (some j) = 1 } : Digraph N).IsDirectedCycle C) :
    C.toFinset.Nonempty ∧
      (C.toFinset.card : ℝ) - 1 <
        ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 := by
  classical
  let Dcust : Digraph N := { Adj := fun i j ↦ x (some i) (some j) = 1 }
  have hloop : Dcust.IsLoopless := fun i hi ↦ by
    have h0 := hdiag (some i)
    dsimp [Dcust] at hi
    linarith
  have hlen2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hloop
  let H : Finset N := C.toFinset
  have hHcard : H.card = C.length := List.toFinset_card_of_nodup hC.nodup
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨hHne, ?_⟩
  have hex_nxt : ∀ i ∈ H, ∃ j ∈ H, i ≠ j ∧ x (some i) (some j) = 1 := by
    intro i hiH
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hiH)
    by_cases hk1 : k + 1 < C.length
    · exact ⟨C[k + 1], List.mem_toFinset.mpr (List.getElem_mem hk1),
        (List.Nodup.getElem_inj_iff hC.nodup).ne.mpr (by omega),
        (List.isChain_iff_getElem.mp hC.isChain) k hk1⟩
    · have hk_last : k = C.length - 1 := by omega
      have hlast_eq : C.getLast hC.ne_nil = C[k] := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hclose := hC.adj_getLast_head
      rw [hlast_eq, List.head_eq_getElem_zero] at hclose
      exact ⟨C[0]'(by omega), List.mem_toFinset.mpr (List.getElem_mem (by omega)),
        (List.Nodup.getElem_inj_iff hC.nodup).ne.mpr (by omega), hclose⟩
  have hrow : ∀ i ∈ H,
      (1 : ℝ) ≤ ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 := by
    intro i hiH
    obtain ⟨j, hjH, hne, hadj⟩ := hex_nxt i hiH
    have hnonneg : ∀ j' ∈ H,
        (0 : ℝ) ≤ @ite ℝ (i ≠ j') (Classical.propDecidable _) (x (some i) (some j')) 0 := by
      intro j' _
      split_ifs
      · exact (hbin (some i) (some j')).nonneg
      · exact le_rfl
    have hterm :
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 = 1 := by
      simp [hne, hadj]
    calc (1 : ℝ) = @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 :=
          hterm.symm
      _ ≤ ∑ j' ∈ H, @ite ℝ (i ≠ j') (Classical.propDecidable _) (x (some i) (some j')) 0 :=
          Finset.single_le_sum hnonneg hjH
  have hsum_ge :
      (H.card : ℝ) ≤ ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 := by
    calc (H.card : ℝ) = ∑ _ ∈ H, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ H, ∑ j ∈ H,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 :=
          Finset.sum_le_sum hrow
  linarith

private lemma active_perm_cycle_or_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ}
    (hbin : ∀ a b : Option N, IsBinary (x a b))
    (hdiag : ∀ a : Option N, x a a = 0)
    (hunone : IsBinary (u none))
    (hubd : ∀ j : N, 0 ≤ u (some j) ∧ u (some j) ≤ u none)
    (hout : ∀ a : Option N, ∑ b : Option N, x a b = u a)
    (hin : ∀ b : Option N, ∑ a : Option N, x a b = u b)
    (hu_none : u none = 1) :
    (∃ C : List N,
        ({ Adj := fun i j ↦ x (some i) (some j) = 1 } : Digraph N).IsDirectedCycle C) ∨
      (∃ L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L ∧
        u = fun a ↦ match a with
          | none => 1
          | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0) := by
  classical
  let Act := {a : Option N // u a = 1}
  have hu_le_one : ∀ a : Option N, u a ≤ 1 := by
    intro a
    cases a with
    | none => exact hunone.le_one
    | some j => exact (hubd j).2.trans hunone.le_one
  have hex_succ : ∀ a : Act, ∃! b : Act, x a.val b.val = 1 := by
    intro a
    obtain ⟨b, hb1, hbuniq⟩ :=
      existsUnique_of_sum_binary_eq_one (fun b ↦ hbin a.val b) ((hout a.val).trans a.property)
    have hub : u b = 1 := by
      have hge : 1 ≤ u b := by
        rw [← hin b, ← hb1]
        exact Finset.single_le_sum (fun a' _ ↦ (hbin a' b).nonneg) (Finset.mem_univ a.val)
      exact le_antisymm (hu_le_one b) hge
    refine ⟨⟨b, hub⟩, hb1, fun b' hb' ↦ Subtype.ext (hbuniq b'.val hb')⟩
  have hex_pred : ∀ b : Act, ∃! a : Act, x a.val b.val = 1 := by
    intro b
    obtain ⟨a, ha1, hauniq⟩ :=
      existsUnique_of_sum_binary_eq_one (fun a ↦ hbin a b.val) ((hin b.val).trans b.property)
    have hua : u a = 1 := by
      have hge : 1 ≤ u a := by
        rw [← hout a, ← ha1]
        exact Finset.single_le_sum (fun b' _ ↦ (hbin a b').nonneg) (Finset.mem_univ b.val)
      exact le_antisymm (hu_le_one a) hge
    refine ⟨⟨a, hua⟩, ha1, fun a' ha' ↦ Subtype.ext (hauniq a'.val ha')⟩
  let σ : Equiv.Perm Act :=
    { toFun := fun a ↦ (hex_succ a).choose
      invFun := fun b ↦ (hex_pred b).choose
      left_inv := fun a ↦
        (hex_pred (hex_succ a).choose).unique
          (hex_pred (hex_succ a).choose).choose_spec.1
          (hex_succ a).choose_spec.1
      right_inv := fun b ↦
        (hex_succ (hex_pred b).choose).unique
          (hex_succ (hex_pred b).choose).choose_spec.1
          (hex_pred b).choose_spec.1 }
  let Dact : Digraph Act := { Adj := fun a b ↦ x a.val b.val = 1 }
  have hσ : Dact.IsOneFactor σ := fun a ↦ (hex_succ a).choose_spec.1
  have hloop_act : Dact.IsLoopless := fun a ha ↦ by
    have h0 := hdiag a.val
    dsimp [Dact] at ha
    linarith
  let depot : Act := ⟨none, hu_none⟩
  by_cases hall_depot : ∀ v : Act, depot ∈ Digraph.permCycleList σ v
  · right
    let C₀ : List Act := Digraph.permCycleList σ depot
    have hC₀ : Dact.IsDirectedCycle C₀ := hσ.isDirectedCycle_permCycleList depot
    have hC₀_len : 2 ≤ C₀.length := hC₀.two_le_length_of_isLoopless hloop_act
    have hC₀_head : C₀.head hC₀.ne_nil = depot := by
      rw [List.head_eq_getElem_zero]
      simp [C₀, Digraph.permCycleList_def]
    have hC₀_cons : C₀ = depot :: C₀.tail := by
      cases hC₀_eq : C₀ with
      | nil => exact (hC₀.ne_nil hC₀_eq).elim
      | cons w ws =>
        have hw : w = depot := by simpa [hC₀_eq] using hC₀_head
        simp [hw]
    have htail_not_depot : ∀ w ∈ C₀.tail, w.val ≠ none := by
      intro w hw hwnone
      have hw_eq : w = depot := Subtype.ext hwnone
      have hnd := hC₀.nodup
      rw [hC₀_cons, List.nodup_cons] at hnd
      exact hnd.1 (hw_eq ▸ hw)
    let L : List N := C₀.tail.filterMap Subtype.val
    have hL_map : L.map some = C₀.tail.map Subtype.val :=
      map_some_filterMap_of_ne_none C₀.tail htail_not_depot
    have hL_none_cons : none :: L.map some = C₀.map Subtype.val := by
      conv_rhs => rw [hC₀_cons]
      simp [depot, hL_map]
    have hL_len : L.length + 1 = C₀.length := by
      have := congrArg List.length hL_none_cons
      simpa using this
    have hL_ne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hL_nd : L.Nodup := by
      have hmap_nd : (none :: L.map some).Nodup := by
        rw [hL_none_cons]
        exact hC₀.nodup.map Subtype.val_injective
      exact (List.nodup_cons.mp hmap_nd).2.of_map some
    have htour_eq_C₀ : tourNodes L = C₀.map Subtype.val ++ [none] := by
      rw [tourNodes_def, hL_none_cons]
    have hcover : ∀ v : Act, v ∈ C₀ := fun v ↦
      (Digraph.mem_permCycleList_iff_sameCycle σ depot v).mpr
        ((Digraph.mem_permCycleList_iff_sameCycle σ v depot).mp (hall_depot v)).symm
    have htour_getElem : ∀ (m : ℕ) (hm : m < (tourNodes L).length),
        (tourNodes L)[m]'hm = if hm0 : m < C₀.length then C₀[m].val else none := by
      intro m hm
      simp only [htour_eq_C₀] at hm ⊢
      split_ifs with hm0
      · rw [List.getElem_append_left (by simp [hm0]), List.getElem_map]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_singleton]
    have hσ_getElem : ∀ (k : ℕ) (hk : k < C₀.length),
        (σ C₀[k]).val = (tourNodes L)[k + 1]'(by rw [htour_eq_C₀]; simp; omega) := by
      intro k hk
      by_cases hk1 : k + 1 < C₀.length
      · have hadj : x (C₀[k].val) (C₀[k + 1].val) = 1 :=
          (List.isChain_iff_getElem.mp hC₀.isChain) k hk1
        have hσCk : σ C₀[k] = C₀[k + 1] :=
          (hex_succ C₀[k]).unique (hex_succ C₀[k]).choose_spec.1 hadj
        simp only [hσCk, htour_getElem, hk1, ↓reduceDIte]
      · have hk_last : k = C₀.length - 1 := by omega
        have hlast_eq : C₀.getLast hC₀.ne_nil = C₀[k] := by
          rw [List.getLast_eq_getElem]; congr 1; omega
        have hclose : x (C₀.getLast hC₀.ne_nil).val (C₀.head hC₀.ne_nil).val = 1 :=
          hC₀.adj_getLast_head
        rw [hlast_eq] at hclose
        have hσCk : σ C₀[k] = C₀.head hC₀.ne_nil :=
          (hex_succ C₀[k]).unique (hex_succ C₀[k]).choose_spec.1 hclose
        simp only [hσCk, hC₀_head, htour_getElem, hk1, ↓reduceDIte, depot]
    have harc_iff : ∀ a b : Option N, x a b = 1 ↔ IsTourArc L a b := by
      intro a b
      constructor
      · intro hx1
        have hua : u a = 1 := by
          have hge : 1 ≤ u a := by
            rw [← hout a, ← hx1]
            exact Finset.single_le_sum (fun b' _ ↦ (hbin a b').nonneg) (Finset.mem_univ b)
          exact le_antisymm (hu_le_one a) hge
        have hub : u b = 1 := by
          have hge : 1 ≤ u b := by
            rw [← hin b, ← hx1]
            exact Finset.single_le_sum (fun a' _ ↦ (hbin a' b).nonneg) (Finset.mem_univ a)
          exact le_antisymm (hu_le_one b) hge
        let a' : Act := ⟨a, hua⟩
        let b' : Act := ⟨b, hub⟩
        obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem (hcover a')
        have hb'_eq : b' = σ a' :=
          (hex_succ a').unique hx1 (hex_succ a').choose_spec.1
        have ha_val : a = (tourNodes L)[k]'(by rw [htour_eq_C₀]; simp; omega) := by
          rw [show a = C₀[k].val from congrArg Subtype.val hCk.symm]
          simp only [htour_getElem, hk, ↓reduceDIte]
        have hb_val : b = (tourNodes L)[k + 1]'(by rw [htour_eq_C₀]; simp; omega) := by
          have hb1 : b = (σ a').val := congrArg Subtype.val hb'_eq
          have hb2 : (σ a').val = (σ C₀[k]).val := congrArg (fun v : Act ↦ (σ v).val) hCk.symm
          rw [hb1, hb2, hσ_getElem k hk]
        exact isTourArc_iff_getElem.mpr
          ⟨k, by rw [htour_eq_C₀]; simp; omega, ha_val.symm, hb_val.symm⟩
      · intro harc
        obtain ⟨k, hk, ha, hb⟩ := isTourArc_iff_getElem.mp harc
        have hk' : k < C₀.length := by rw [htour_eq_C₀] at hk; simp at hk; omega
        have ha_eq : a = C₀[k].val := by
          rw [← ha]; simp only [htour_getElem, hk', ↓reduceDIte]
        rw [ha_eq, ← hb, ← hσ_getElem k hk']
        exact (hex_succ C₀[k]).choose_spec.1
    have hx_eq : x = tourArcFlow L := by
      funext a b
      rcases hbin a b with h0 | h1
      · rw [h0, eq_comm, tourArcFlow_eq_zero_iff]
        intro harc
        have := (harc_iff a b).mpr harc
        linarith
      · rw [h1, eq_comm, tourArcFlow_eq_one_iff]
        exact (harc_iff a b).mp h1
    have hu_eq : u = fun a ↦ match a with
        | none => 1
        | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0 := by
      funext a
      cases a with
      | none => exact hu_none
      | some i =>
        rw [← hout (some i), hx_eq, sum_tourArcFlow_out_some hL_nd i]
        dsimp only
        split_ifs <;> rfl
    exact ⟨L, hL_ne, hL_nd, hx_eq, hu_eq⟩
  · left
    push Not at hall_depot
    obtain ⟨v, hv_not⟩ := hall_depot
    let Cact : List Act := Digraph.permCycleList σ v
    have hCact : Dact.IsDirectedCycle Cact := hσ.isDirectedCycle_permCycleList v
    have hne_none : ∀ w ∈ Cact, w.val ≠ none := by
      intro w hw hwnone
      have hw_eq : w = depot := Subtype.ext hwnone
      exact hv_not (hw_eq ▸ hw)
    let C : List N := Cact.filterMap Subtype.val
    have hC_map : C.map some = Cact.map Subtype.val :=
      map_some_filterMap_of_ne_none Cact hne_none
    have hC_len : C.length = Cact.length := by
      have := congrArg List.length hC_map
      simpa using this
    have hC_ne : C ≠ [] := List.ne_nil_of_length_pos (by
      rw [hC_len]; exact List.length_pos_of_ne_nil hCact.ne_nil)
    have hC_nd : C.Nodup := by
      have hmap_nd : (C.map some).Nodup := by
        rw [hC_map]; exact hCact.nodup.map Subtype.val_injective
      exact hmap_nd.of_map some
    have hC_getElem : ∀ (k : ℕ) (hk : k < C.length),
        some C[k] = (Cact[k]'(by omega)).val := by
      intro k hk
      have h1 : (C.map some)[k]'(by simp [hk]) = (Cact.map Subtype.val)[k]'(by simp; omega) := by
        simp only [hC_map]
      simpa using h1
    have hC_chain : C.IsChain (fun i j ↦ x (some i) (some j) = 1) := by
      rw [List.isChain_iff_getElem]
      intro k hk
      rw [hC_getElem k (by omega), hC_getElem (k + 1) hk]
      exact (List.isChain_iff_getElem.mp hCact.isChain) k (by omega)
    have hC_close : x (some (C.getLast hC_ne)) (some (C.head hC_ne)) = 1 := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      rw [hC_getElem (C.length - 1) (Nat.sub_lt (List.length_pos_of_ne_nil hC_ne) Nat.one_pos)]
      rw [hC_getElem 0 (List.length_pos_of_ne_nil hC_ne)]
      have hclose : x (Cact.getLast hCact.ne_nil).val (Cact.head hCact.ne_nil).val = 1 :=
        hCact.adj_getLast_head
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hclose
      convert hclose using 2
      simp only [hC_len]
    exact ⟨C, hC_ne, hC_nd, hC_chain, hC_close⟩

private lemma IsDFJTourFlow.exists_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ}
    (h : IsDFJTourFlow x u) (hu_none : u none = 1) :
    ∃ L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L ∧
      u = fun a ↦ match a with
        | none => 1
        | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0 := by
  classical
  rcases active_perm_cycle_or_tourList h.isBinary h.self_eq_zero h.isBinary_u_none
    (fun j ↦ ⟨h.u_some_nonneg j, h.u_some_le_u_none j⟩) h.sum_out_eq h.sum_in_eq hu_none with
    ⟨C, hC⟩ | ⟨L, hLne, hLnd, hx_eq, hu_eq⟩
  · exfalso
    obtain ⟨hHne, hviol⟩ := directedCycle_violates_dfj_cut h.isBinary h.self_eq_zero hC
    have hcut := h.dfj_cut hHne
    linarith
  · exact ⟨L, hLne, hLnd, hx_eq, hu_eq⟩

/-- Equivalence between DFJ rooted tour flows and MTZ tour flows when the depot is active
(`u none = 1`): `(x, u)` is a DFJ rooted tour flow if and only if there exists an MTZ order
potential `p : N → ℝ` such that `IsMTZTourFlow x p` and `u (some i) = ∑ b, x (some i) b` for all
`i : N`. -/
theorem isDFJTourFlow_iff_exists_isMTZTourFlow {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ} (hu_none : u none = 1) :
    IsDFJTourFlow x u ↔
      ∃ p : N → ℝ, IsMTZTourFlow x p ∧ ∀ i : N, u (some i) = ∑ b : Option N, x (some i) b := by
  classical
  constructor
  · intro h
    obtain ⟨L, hLne, hLnd, hx_eq, _⟩ := h.exists_tourList hu_none
    exact ⟨tourOrderPotential L, hx_eq ▸ isMTZTourFlow_tourArcFlow_tourOrderPotential hLne hLnd,
      fun i ↦ (h.sum_out_eq (some i)).symm⟩
  · rintro ⟨p, hp, hu_some⟩
    obtain ⟨L, hLne, hLnd, hx_eq, _, _⟩ := hp.exists_tourList
    have hu_eq : u = fun a ↦ match a with
        | none => 1
        | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0 := by
      funext a; cases a with
      | none => exact hu_none
      | some i =>
        rw [hu_some i, hx_eq, sum_tourArcFlow_out_some hLnd i]; dsimp only; split_ifs <;> rfl
    rw [hx_eq, hu_eq]; exact isDFJTourFlow_tourArcFlow hLne hLnd

/-- Unique tour reconstruction: every DFJ rooted tour flow `(x, u)` with active depot
(`u none = 1`) arises from a unique nonempty duplicate-free customer list `L` via
`x = tourArcFlow L` and `u = u_L`. -/
theorem IsDFJTourFlow.existsUnique_tourList {N : Type*} [Fintype N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ}
    (h : IsDFJTourFlow x u) (hu_none : u none = 1) :
    ∃! L : List N, L ≠ [] ∧ L.Nodup ∧ x = tourArcFlow L ∧
      u = fun a ↦ match a with
        | none => 1
        | some i => @ite ℝ (i ∈ L) (Classical.propDecidable _) 1 0 := by
  obtain ⟨L, hLne, hLnd, hx_eq, hu_eq⟩ := h.exists_tourList hu_none
  exact ⟨L, ⟨hLne, hLnd, hx_eq, hu_eq⟩, fun L' ⟨hLne', hLnd', hx_eq', _⟩ ↦
    (tourArcFlow_eq_iff hLne' hLnd' hLne hLnd).mp (hx_eq'.symm.trans hx_eq)⟩

/-- Cycle separation for violated DFJ subtour inequalities: under the binary, loopless,
depot-activation, and directed degree-balance conditions, `(x, u)` fails the DFJ cuts if and only
if the induced customer digraph `{ Adj i j := x (some i) (some j) = 1 }` contains a directed
cycle `C`, and the vertex set `C.toFinset` of every such directed cycle is nonempty and violates
the DFJ cut. -/
theorem exists_subtour_cycle_of_not_dfj {N : Type*} [Fintype N] [DecidableEq N]
    {x : Option N → Option N → ℝ} {u : Option N → ℝ}
    (hbin : ∀ a b : Option N, IsBinary (x a b))
    (hdiag : ∀ a : Option N, x a a = 0)
    (hunone : IsBinary (u none))
    (hubd : ∀ j : N, 0 ≤ u (some j) ∧ u (some j) ≤ u none)
    (hout : ∀ a : Option N, ∑ b : Option N, x a b = u a)
    (hin : ∀ b : Option N, ∑ a : Option N, x a b = u b) :
    ((¬ ∀ H : Finset N, H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
            (H.card : ℝ) - 1) ↔
      ∃ C : List N,
        ({ Adj := fun i j ↦ x (some i) (some j) = 1 } : Digraph N).IsDirectedCycle C) ∧
    (∀ C : List N,
      ({ Adj := fun i j ↦ x (some i) (some j) = 1 } : Digraph N).IsDirectedCycle C →
        C.toFinset.Nonempty ∧
        (C.toFinset.card : ℝ) - 1 <
          ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0) := by
  have hviol : ∀ C : List N,
      ({ Adj := fun i j ↦ x (some i) (some j) = 1 } : Digraph N).IsDirectedCycle C →
        C.toFinset.Nonempty ∧
        (C.toFinset.card : ℝ) - 1 <
          ∑ i ∈ C.toFinset, ∑ j ∈ C.toFinset,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 :=
    fun C hC ↦ directedCycle_violates_dfj_cut hbin hdiag hC
  refine ⟨⟨fun hnot_cut ↦ ?_, fun ⟨C, hC⟩ hall_cut ↦ ?_⟩, hviol⟩
  · rcases hunone with hu0 | hu1
    · exfalso; apply hnot_cut
      have hu_eq : u = 0 := by
        funext a; cases a with
        | none => exact hu0
        | some j =>
          have h0 := (hubd j).1; have h1 := (hubd j).2; dsimp only [Pi.zero_apply]; linarith
      have hx_eq : x = 0 := by
        funext a b
        have hsum : ∑ b' : Option N, x a b' = 0 := by rw [hout a, hu_eq]; rfl
        exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ (hbin a b').nonneg).mp
          hsum b (Finset.mem_univ b)
      rw [hx_eq]; exact fun H hH ↦ (isDFJTourFlow_zero (N := N)).dfj_cut hH
    · rcases active_perm_cycle_or_tourList hbin hdiag (hu1 ▸ isBinary_one) hubd hout hin hu1 with
        ⟨C, hC⟩ | ⟨L, hLne, hLnd, hx_eq, _⟩
      · exact ⟨C, hC⟩
      · exfalso; apply hnot_cut
        rw [hx_eq]; exact fun H hH ↦ (isDFJTourFlow_tourArcFlow hLne hLnd).dfj_cut hH
  · obtain ⟨hHne, hlt⟩ := hviol C hC; linarith [hall_cut C.toFinset hHne]

end DFJFormulation

/-! ### Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Concrete 3-customer non-vacuity witness on `Fin 3`: the single tour `none → 0 → 1 → 2 → none`
defines a valid DFJ rooted tour flow with all customers active. -/
theorem exists_isDFJTourFlow_fin3 :
    ∃ (x : Option (Fin 3) → Option (Fin 3) → ℝ) (u : Option (Fin 3) → ℝ),
      IsDFJTourFlow x u ∧ u none = 1 ∧ (∀ i : Fin 3, u (some i) = 1) ∧
      x none (some 0) = 1 ∧ x (some 0) (some 1) = 1 ∧
      x (some 1) (some 2) = 1 ∧ x (some 2) none = 1 := by
  let L : List (Fin 3) := [0, 1, 2]
  refine ⟨tourArcFlow L, _, isDFJTourFlow_tourArcFlow (List.cons_ne_nil _ _) (by decide),
    rfl, fun i ↦ by fin_cases i <;> simp [L], ?_, ?_, ?_, ?_⟩
  all_goals
    rw [tourArcFlow_eq_one_iff]
    first
    | exact isTourArc_iff_getElem.mpr ⟨0, by decide, rfl, rfl⟩
    | exact isTourArc_iff_getElem.mpr ⟨1, by decide, rfl, rfl⟩
    | exact isTourArc_iff_getElem.mpr ⟨2, by decide, rfl, rfl⟩
    | exact isTourArc_iff_getElem.mpr ⟨3, by decide, rfl, rfl⟩

/-- Concrete 3-customer subtour-separation witness on `Fin 3`: the union of `none → 0 → none` and
the disconnected 2-cycle `1 ↔ 2` satisfies all binary, loopless, activation, and directed
degree-balance conditions while violating the DFJ cut on `{1, 2}`. -/
theorem exists_degreeFlow_not_isDFJTourFlow_fin3 :
    ∃ (x : Option (Fin 3) → Option (Fin 3) → ℝ) (u : Option (Fin 3) → ℝ),
      (∀ a b : Option (Fin 3), IsBinary (x a b)) ∧
      (∀ a : Option (Fin 3), x a a = 0) ∧
      IsBinary (u none) ∧
      (∀ j : Fin 3, 0 ≤ u (some j) ∧ u (some j) ≤ u none) ∧
      (∀ a : Option (Fin 3), ∑ b : Option (Fin 3), x a b = u a) ∧
      (∀ b : Option (Fin 3), ∑ a : Option (Fin 3), x a b = u b) ∧
      x none (some 0) = 1 ∧ x (some 0) none = 1 ∧
      x (some 1) (some 2) = 1 ∧ x (some 2) (some 1) = 1 ∧
      ¬ IsDFJTourFlow x u := by
  let x : Option (Fin 3) → Option (Fin 3) → ℝ := fun a b ↦
    if (a = none ∧ b = some 0) ∨ (a = some 0 ∧ b = none) ∨
        (a = some 1 ∧ b = some 2) ∨ (a = some 2 ∧ b = some 1) then 1 else 0
  let u : Option (Fin 3) → ℝ := fun _ ↦ 1
  refine ⟨x, u, fun _ _ ↦ isBinary_ite _, ?_, isBinary_one, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
    ?_, ?_, by simp [x], by simp [x], by simp [x], by simp [x], fun h ↦ ?_⟩
  · intro a; rcases a with _ | i
    · simp [x]
    · fin_cases i <;> simp [x]
  · intro a; rcases a with _ | i
    · simp [x, u]
    · fin_cases i <;> simp [x, u]
  · intro b; rcases b with _ | i
    · simp [x, u]
    · fin_cases i <;> simp [x, u]
  · let H : Finset (Fin 3) := {1, 2}
    have hcut := h.dfj_cut (H := H) ⟨1, by simp [H]⟩
    have hcard : H.card = 2 := by decide
    have hsum : ∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 = 2 := by
      simp only [H, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), ne_eq, not_true_eq_false]
      simp [x]; norm_num
    rw [hsum, hcard] at hcut; norm_num at hcut

/-- Concrete 2-customer undirected-degree witness on `Fin 2`: the arc assignment
`none → 0`, `1 → none`, and `1 → 0` satisfies total incident degree `2` at every vertex and
every DFJ subtour inequality, yet violates directed degree balance at `some 0` and `some 1`. -/
theorem exists_sumDegree_eq_two_not_directedFlow_fin2 :
    ∃ x : Option (Fin 2) → Option (Fin 2) → ℝ,
      (∀ a b : Option (Fin 2), IsBinary (x a b)) ∧
      (∀ a : Option (Fin 2), x a a = 0) ∧
      (∀ v : Option (Fin 2),
        (∑ a ∈ Finset.univ.erase v, x a v) + (∑ b ∈ Finset.univ.erase v, x v b) = 2) ∧
      (∀ H : Finset (Fin 2), H.Nonempty →
        ∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (x (some i) (some j)) 0 ≤
            (H.card : ℝ) - 1) ∧
      (∑ a : Option (Fin 2), x a (some 0) = 2 ∧ ∑ b : Option (Fin 2), x (some 0) b = 0) ∧
      (∑ a : Option (Fin 2), x a (some 1) = 0 ∧ ∑ b : Option (Fin 2), x (some 1) b = 2) ∧
      ¬ ∃ u : Option (Fin 2) → ℝ, IsDFJTourFlow x u := by
  let x : Option (Fin 2) → Option (Fin 2) → ℝ := fun a b ↦
    if (a = none ∧ b = some 0) ∨ (a = some 1 ∧ b = none) ∨
        (a = some 1 ∧ b = some 0) then 1 else 0
  have hx_diag : ∀ a : Option (Fin 2), x a a = 0 := by
    intro a; rcases a with _ | i
    · simp [x]
    · fin_cases i <;> simp [x]
  refine ⟨x, fun _ _ ↦ isBinary_ite _, hx_diag, fun v ↦ ?_, fun H hH ↦ ?_,
    ⟨by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x],
      by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]⟩,
    ⟨by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x],
      by simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]⟩,
    fun ⟨u, hu⟩ ↦ ?_⟩
  · have herase_in : ∑ a ∈ Finset.univ.erase v, x a v = ∑ a : Option (Fin 2), x a v := by
      rw [← Finset.add_sum_erase Finset.univ (fun a ↦ x a v) (Finset.mem_univ v), hx_diag v,
        zero_add]
    have herase_out : ∑ b ∈ Finset.univ.erase v, x v b = ∑ b : Option (Fin 2), x v b := by
      rw [← Finset.add_sum_erase Finset.univ (fun b ↦ x v b) (Finset.mem_univ v), hx_diag v,
        zero_add]
    rw [herase_in, herase_out]
    rcases v with _ | i
    · simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
    · fin_cases i <;> · simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
  · have hle2 : H.card ≤ 2 := by simpa using H.card_le_univ
    rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show H.card = 1 by have := hH.card_pos; omega); simp
    · rw [Finset.eq_univ_of_card H (by simpa using heq2), Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]; norm_num [x]
  · have h0_eq : ∑ b : Option (Fin 2), x (some 0) b = ∑ a : Option (Fin 2), x a (some 0) :=
      (hu.sum_out_eq (some 0)).trans (hu.sum_in_eq (some 0)).symm
    have h1 : ∑ a : Option (Fin 2), x a (some 0) = 2 := by
      simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
    have h2 : ∑ b : Option (Fin 2), x (some 0) b = 0 := by
      simp only [Fintype.sum_option, Fin.sum_univ_two]; norm_num [x]
    linarith

end Witnesses

end PaperLib.Optimization
