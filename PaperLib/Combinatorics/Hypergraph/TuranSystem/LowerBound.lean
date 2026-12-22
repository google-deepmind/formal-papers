module

public import PaperLib.Combinatorics.Hypergraph.CoveringSystem

import PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds

/-!
# Classical Lower Bounds on Turán System Densities `t(r + 1, r)`

Proofs under standard Lean axioms of classical lower bounds on the Turán system numbers
`turanSystemNumber (r + 1) r n` (`T(n, r + 1, r)`) and densities `turanSystemDensity (r + 1) r`
(`t(r + 1, r)`), building on `PaperLib.Combinatorics.Hypergraph.CoveringSystem` and
`PaperLib.Combinatorics.Hypergraph.CoveringSystemBounds`:

1. **Subedge counts and double-counting primitives**: `subedgeCount` (`|E(H[K])|`), positivity and
   upper bounds in `(n, r + 1, r)`-systems, `sum_subedgeCount`, `sum_codegree_powersetCard_pred`,
   `sum_subedgeCount_mul_pred`, `cs_subedgeCount_ineq`, and `subedgeCount_sub_one_sum`.
2. **de Caen's `(r + 1, r)` density corollary**: `inv_le_turanSystemDensity_succ` (`1 / r ≤ t(r + 1,
   r)` for all `1 ≤ r`), specialized from `deCaen_turanSystemDensity_lower_bound`.
3. **Odd-`r` parity improvement**: for every odd `r ≥ 3`, double counting `(r + 2)`-subsets shows
   that at least a `1 / (r + 2)` fraction of `(r + 1)`-subsets contain at least two hyperedges,
   yielding the quadratic density bound `odd_turanSystemDensity_lower_quad` and the explicit
   `(1 / r + (1 - o(1)) / r ^ 2)` lower bounds `inv_add_odd_le_turanSystemDensity` and
   `inv_add_inv_sq_sub_le_turanSystemDensity_odd`, together with the concrete `r = 3` lower bound
   `turanSystemDensity_four_three_ge_356` (`0.356 ≤ t(4, 3)`).

## Main declarations

- `TauCeti.UniformHypergraph.subedgeCount`, `subedgeCount_def`, `subedgeCount_pos`,
  `subedgeCount_le`, `one_lt_subedgeCount_of_mem`, `subset_edges_of_subedgeCount_eq_succ`,
  `subedgeCount_lt_succ_of_not_mem`, `sum_subedgeCount`, `sum_codegree_powersetCard_pred`,
  `sum_subedgeCount_mul_pred`, `cs_subedgeCount_ineq`, `subedgeCount_sub_one_sum`
- `TauCeti.UniformHypergraph.inv_le_turanSystemDensity_succ`
- `TauCeti.UniformHypergraph.odd_turanSystemDensity_lower_quad`
- `TauCeti.UniformHypergraph.inv_add_odd_le_turanSystemDensity`
- `TauCeti.UniformHypergraph.inv_add_inv_sq_sub_le_turanSystemDensity_odd`
- `TauCeti.UniformHypergraph.turanSystemDensity_four_three_ge_356`

## References

* Oleg Pikhurko, Oleg Verbitsky, Maksim Zhukovskii, *New Bounds for the Optimal Density of
  Covering Single-Insertion Codes via the Turán Density*, arXiv:2409.06425 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset Filter
open PaperLib.UniformHypergraph

namespace TauCeti.UniformHypergraph

/-! ### Double-counting primitives for Turán `(n, r + 1, r)`-systems -/

section DoubleCounting

private lemma mul_choose_succ_eq {n r : ℕ} (hrn : r ≤ n) :
    (r + 1) * n.choose (r + 1) = (n - r) * n.choose r := by
  by_cases hlt : r + 1 ≤ n
  · refine Nat.eq_of_mul_eq_mul_right
      (show 0 < r.factorial * (n - r - 1).factorial by positivity) ?_
    have hfac_n : (n - r).factorial = (n - r) * (n - r - 1).factorial := by
      calc (n - r).factorial
          = (n - r - 1 + 1).factorial := by congr 1; omega
        _ = (n - r - 1 + 1) * (n - r - 1).factorial := Nat.factorial_succ _
        _ = (n - r) * (n - r - 1).factorial := by rw [show n - r - 1 + 1 = n - r by omega]
    calc (r + 1) * n.choose (r + 1) * (r.factorial * (n - r - 1).factorial)
        = n.choose (r + 1) * ((r + 1) * r.factorial) * (n - r - 1).factorial := by ring
      _ = n.choose (r + 1) * (r + 1).factorial * (n - (r + 1)).factorial := by
            rw [← Nat.factorial_succ, Nat.sub_sub]
      _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hlt
      _ = n.choose r * r.factorial * (n - r).factorial :=
            (Nat.choose_mul_factorial_mul_factorial hrn).symm
      _ = n.choose r * r.factorial * ((n - r) * (n - r - 1).factorial) := by rw [hfac_n]
      _ = (n - r) * n.choose r * (r.factorial * (n - r - 1).factorial) := by ring
  · have hEq : n = r := by omega
    subst hEq
    simp

private lemma sub_add_one_mul_choose_pred_eq {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    (n - r + 1) * n.choose (r - 1) = r * n.choose r := by
  have h := mul_choose_succ_eq (n := n) (r := r - 1) (by omega)
  rw [show r - 1 + 1 = r by omega, show n - (r - 1) = n - r + 1 by omega] at h
  exact h.symm

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) ^ 2 ≤ #s * ∑ x ∈ s, (f x) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      (f x : ℤ) ^ 2 - 2 * (f x : ℤ) * (f y : ℤ) + (f y : ℤ) ^ 2 := fun _ _ ↦ by ring
  have hexpand : ∑ x ∈ s, ∑ y ∈ s, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
      2 * (#s : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 - 2 * (∑ x ∈ s, (f x : ℤ)) ^ 2 := by
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul,
      mul_assoc]
    rw [← mul_sum, sq]
    ring
  exact_mod_cast (show (∑ x ∈ s, (f x : ℤ)) ^ 2 ≤
    (#s : ℤ) * ∑ x ∈ s, (f x : ℤ) ^ 2 by linarith)

private lemma nat_mul_pred_add_self (d : ℕ) : d * (d - 1) + d = d ^ 2 := by
  cases d with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; ring

/-- Number of hyperedges of an `r`-uniform hypergraph `H` contained in a vertex subset `K`. -/
def subedgeCount {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (K : Finset V) : ℕ :=
  #(H.edges.filter (· ⊆ K))

/-- Definitional unfolding of `subedgeCount H K`. -/
lemma subedgeCount_def {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (K : Finset V) :
    subedgeCount H K = #(H.edges.filter (· ⊆ K)) := by rfl

/-- In a Turán `(n, r + 1, r)`-system `H`, every `(r + 1)`-element vertex set `K` has
`1 ≤ subedgeCount H K`. -/
theorem subedgeCount_pos {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} (hH : IsTuranSystem H (r + 1)) {K : Finset V}
    (hK : #K = r + 1) : 1 ≤ subedgeCount H K := by
  rcases isTuranSystem_iff.mp hH K hK with ⟨e, heH, heK⟩
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heH, heK⟩⟩

/-- For any `r`-uniform hypergraph `H` and any `(r + 1)`-element vertex set `K`,
`subedgeCount H K ≤ r + 1`. -/
theorem subedgeCount_le {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) {K : Finset V} (hK : #K = r + 1) :
    subedgeCount H K ≤ r + 1 := by
  have hsub : H.edges.filter (· ⊆ K) ⊆ K.powersetCard r := fun e he ↦
    mem_powersetCard.mpr ⟨(mem_filter.mp he).2, H.edge_card e (mem_filter.mp he).1⟩
  have hcard : #(K.powersetCard r) = r + 1 := by
    rw [card_powersetCard, hK, Nat.choose_succ_self_right]
  exact (card_le_card hsub).trans_eq hcard

/-- Distinct hyperedges `e₁ ≠ e₂` of `H` contained in `K` force `2 ≤ subedgeCount H K`. -/
theorem one_lt_subedgeCount_of_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {K e₁ e₂ : Finset V}
    (he₁ : e₁ ∈ H.edges) (he₁K : e₁ ⊆ K)
    (he₂ : e₂ ∈ H.edges) (he₂K : e₂ ⊆ K) (hne : e₁ ≠ e₂) :
    2 ≤ subedgeCount H K := by
  rw [subedgeCount_def]
  exact one_lt_card.mpr
    ⟨e₁, mem_filter.mpr ⟨he₁, he₁K⟩, e₂, mem_filter.mpr ⟨he₂, he₂K⟩, hne⟩

/-- When `#K = r + 1` and `subedgeCount H K = r + 1`, every `r`-element subset of `K` is a
hyperedge of `H`. -/
theorem subset_edges_of_subedgeCount_eq_succ {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {K : Finset V} (hK : #K = r + 1)
    (hfull : subedgeCount H K = r + 1) :
    ∀ e ∈ K.powersetCard r, e ∈ H.edges := by
  have hsub : K.powersetCard r ⊆ H.edges.filter (· ⊆ K) :=
    (eq_of_subset_of_card_le
      (fun f hf ↦ mem_powersetCard.mpr ⟨(mem_filter.mp hf).2, H.edge_card f (mem_filter.mp hf).1⟩)
      (by
        rw [← subedgeCount_def, hfull, card_powersetCard, hK,
          Nat.choose_succ_self_right])).symm.subset
  intro e he
  exact (mem_filter.mp (hsub he)).1

/-- An `r`-element subset `e ⊆ K` absent from `H.edges` forces `subedgeCount H K < r + 1` whenever
`#K = r + 1`. -/
theorem subedgeCount_lt_succ_of_not_mem {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {K e : Finset V} (hK : #K = r + 1)
    (he : e ∈ K.powersetCard r) (hnot : e ∉ H.edges) :
    subedgeCount H K < r + 1 := by
  have hssub : H.edges.filter (· ⊆ K) ⊂ K.powersetCard r := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun f hf ↦ mem_powersetCard.mpr
      ⟨(mem_filter.mp hf).2, H.edge_card f (mem_filter.mp hf).1⟩, fun hEq ↦ hnot ?_⟩
    exact (mem_filter.mp (hEq.symm ▸ he)).1
  have hlt := card_lt_card hssub
  rw [card_powersetCard, hK, Nat.choose_succ_self_right] at hlt
  exact hlt

private lemma card_powersetCard_succ_filter_superset {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {e : Finset V} (he : #e = r) :
    #(((univ : Finset V).powersetCard (r + 1)).filter (e ⊆ ·)) = Fintype.card V - r := by
  have hbij : #(univ \ e) = #(((univ : Finset V).powersetCard (r + 1)).filter (e ⊆ ·)) := by
    refine card_bij (fun x _ ↦ insert x e) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ _ hEq ↦ ?_)
      (fun K hK ↦ ?_)
    · have hxe : x ∉ e := (Finset.mem_sdiff.mp hx).2
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_notMem hxe, he]⟩, subset_insert x e⟩
    · exact (mem_insert.mp (hEq ▸ mem_insert_self x₁ e)).resolve_right (Finset.mem_sdiff.mp hx₁).2
    · rcases mem_filter.mp hK with ⟨hKcard, heK⟩
      have hKsize : #K = r + 1 := (mem_powersetCard.mp hKcard).2
      have hdiff : #(K \ e) = 1 := by
        rw [card_sdiff_of_subset heK, hKsize, he, Nat.add_sub_cancel_left]
      rcases card_eq_one.mp hdiff with ⟨x, hx⟩
      have hxK : x ∈ K := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
      have hxe : x ∉ e := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
      exact ⟨x, Finset.mem_sdiff.mpr ⟨mem_univ x, hxe⟩, eq_of_subset_of_card_le
        (insert_subset hxK heK) (by rw [card_insert_of_notMem hxe, he, hKsize])⟩
  rw [← hbij, card_sdiff_of_subset (subset_univ e), card_univ, he]

/-- Sum of `subedgeCount H K` over all `(r + 1)`-element vertex subsets `K` equals
`(Fintype.card V - r) * #H.edges`. -/
theorem sum_subedgeCount {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K =
      (Fintype.card V - r) * #H.edges := by
  calc ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K
      = ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
          ∑ e ∈ H.edges, if e ⊆ K then 1 else 0 := sum_congr rfl fun K _ ↦ by
          rw [subedgeCount, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ H.edges, ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
          if e ⊆ K then 1 else 0 := sum_comm
    _ = ∑ e ∈ H.edges, (Fintype.card V - r) := sum_congr rfl fun e he ↦ by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          exact card_powersetCard_succ_filter_superset (H.edge_card e he)
    _ = (Fintype.card V - r) * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]

/-- For `1 ≤ r`, the sum of `H.codegree A` over all `(r - 1)`-element vertex subsets `A` equals
`r * #H.edges`. -/
theorem sum_codegree_powersetCard_pred {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A = r * #H.edges := by
  calc ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A
      = ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
          ∑ e ∈ H.edges, if A ⊆ e then 1 else 0 := sum_congr rfl fun A _ ↦ by
          rw [H.codegree_def, card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ H.edges, ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
          if A ⊆ e then 1 else 0 := sum_comm
    _ = ∑ _e ∈ H.edges, r := sum_congr rfl fun e he ↦ by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hfilt : ((univ : Finset V).powersetCard (r - 1)).filter (· ⊆ e) =
              e.powersetCard (r - 1) := by
            ext A
            simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
            exact ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩
          rw [hfilt, card_powersetCard, H.edge_card e he, Nat.choose_symm hr,
            Nat.choose_one_right]
    _ = r * #H.edges := by rw [sum_const, smul_eq_mul, mul_comm]

private lemma card_mul_pred_eq_card_offDiag {α : Type*} (s : Finset α) :
    #s * (#s - 1) = #(s.offDiag) := by
  classical
  rw [offDiag_card, mul_tsub, mul_one, ← sq]

/-- Double-counting identity for ordered pairs of distinct hyperedges:
`∑ K ∈ powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) =
  ∑ A ∈ powersetCard (r - 1), H.codegree A * (H.codegree A - 1)`. -/
theorem sum_subedgeCount_mul_pred {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) :
    ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) =
      ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A * (H.codegree A - 1) := by
  have hLHS :
      ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) =
        #(H.edges.offDiag.filter fun p ↦ #(p.1 ∪ p.2) = r + 1) := by
    calc ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
            subedgeCount H K * (subedgeCount H K - 1)
        = ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
            #((H.edges.filter (· ⊆ K)).offDiag) := sum_congr rfl fun K _ ↦
            card_mul_pred_eq_card_offDiag _
      _ = ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
            ∑ p ∈ H.edges.offDiag, if p.1 ⊆ K ∧ p.2 ⊆ K then 1 else 0 :=
          sum_congr rfl fun K _ ↦ by
            have hfilt : H.edges.offDiag.filter (fun p ↦ p.1 ⊆ K ∧ p.2 ⊆ K) =
                (H.edges.filter (· ⊆ K)).offDiag := by
              ext p; simp only [mem_filter, mem_offDiag]; tauto
            rw [← hfilt, card_eq_sum_ones, sum_filter]
      _ = ∑ p ∈ H.edges.offDiag, ∑ K ∈ (univ : Finset V).powersetCard (r + 1),
            if p.1 ⊆ K ∧ p.2 ⊆ K then 1 else 0 := sum_comm
      _ = ∑ p ∈ H.edges.offDiag, if #(p.1 ∪ p.2) = r + 1 then 1 else 0 := by
          refine sum_congr rfl fun p hp ↦ ?_
          rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
          have h1 : #p.1 = r := H.edge_card p.1 hp1
          have h2 : #p.2 = r := H.edge_card p.2 hp2
          have hge : r + 1 ≤ #(p.1 ∪ p.2) := by
            by_contra hlt
            have he1 : p.1 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_left (by omega)
            have he2 : p.2 = p.1 ∪ p.2 := eq_of_subset_of_card_le subset_union_right (by omega)
            exact hne (he1.trans he2.symm)
          split_ifs with hunion
          · have hsing : ((univ : Finset V).powersetCard (r + 1)).filter
                (fun K ↦ p.1 ⊆ K ∧ p.2 ⊆ K) = {p.1 ∪ p.2} := by
              ext K; simp only [mem_filter, mem_singleton, mem_powersetCard]
              refine ⟨fun ⟨⟨_, hKcard⟩, hK1, hK2⟩ ↦
                (eq_of_subset_of_card_le (union_subset hK1 hK2) (by omega)).symm, fun hEq ↦
                ⟨⟨subset_univ _, hEq ▸ hunion⟩, hEq ▸ subset_union_left, hEq ▸ subset_union_right⟩⟩
            rw [← sum_filter, hsing, sum_singleton]
          · refine sum_eq_zero fun K hK ↦ ite_eq_right_iff.mpr fun ⟨hK1, hK2⟩ ↦ ?_
            have hle : #(p.1 ∪ p.2) ≤ r + 1 :=
              (card_le_card (union_subset hK1 hK2)).trans_eq (mem_powersetCard.mp hK).2
            exact absurd (le_antisymm hle hge) hunion
      _ = #(H.edges.offDiag.filter fun p ↦ #(p.1 ∪ p.2) = r + 1) := by
          rw [card_eq_sum_ones, sum_filter]
  have hRHS :
      ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A * (H.codegree A - 1) =
        #(H.edges.offDiag.filter fun p ↦ #(p.1 ∩ p.2) = r - 1) := by
    calc ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A * (H.codegree A - 1)
        = ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
            #((H.edges.filter (A ⊆ ·)).offDiag) := sum_congr rfl fun A _ ↦ by
            rw [H.codegree_def]; exact card_mul_pred_eq_card_offDiag _
      _ = ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
            ∑ p ∈ H.edges.offDiag, if A ⊆ p.1 ∧ A ⊆ p.2 then 1 else 0 :=
          sum_congr rfl fun A _ ↦ by
            have hfilt : H.edges.offDiag.filter (fun p ↦ A ⊆ p.1 ∧ A ⊆ p.2) =
                (H.edges.filter (A ⊆ ·)).offDiag := by
              ext p; simp only [mem_filter, mem_offDiag]; tauto
            rw [← hfilt, card_eq_sum_ones, sum_filter]
      _ = ∑ p ∈ H.edges.offDiag, ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
            if A ⊆ p.1 ∧ A ⊆ p.2 then 1 else 0 := sum_comm
      _ = ∑ p ∈ H.edges.offDiag, if #(p.1 ∩ p.2) = r - 1 then 1 else 0 := by
          refine sum_congr rfl fun p hp ↦ ?_
          rcases mem_offDiag.mp hp with ⟨hp1, hp2, hne⟩
          have h1 : #p.1 = r := H.edge_card p.1 hp1
          have h2 : #p.2 = r := H.edge_card p.2 hp2
          have hle : #(p.1 ∩ p.2) ≤ r - 1 := by
            by_contra hgt
            have he1 : p.1 ∩ p.2 = p.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
            have he2 : p.1 ∩ p.2 = p.2 := eq_of_subset_of_card_le inter_subset_right (by omega)
            exact hne (he1.symm.trans he2)
          split_ifs with hinter
          · have hsing : ((univ : Finset V).powersetCard (r - 1)).filter
                (fun A ↦ A ⊆ p.1 ∧ A ⊆ p.2) = {p.1 ∩ p.2} := by
              ext A; simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_singleton]
              refine ⟨fun ⟨hAcard, hA1, hA2⟩ ↦
                eq_of_subset_of_card_le (subset_inter hA1 hA2) (by omega), fun hEq ↦
                ⟨hEq ▸ hinter, hEq ▸ inter_subset_left, hEq ▸ inter_subset_right⟩⟩
            rw [← sum_filter, hsing, sum_singleton]
          · refine sum_eq_zero fun A hA ↦ ite_eq_right_iff.mpr fun ⟨hA1, hA2⟩ ↦ ?_
            have hge : r - 1 ≤ #(p.1 ∩ p.2) :=
              (mem_powersetCard.mp hA).2 ▸ card_le_card (subset_inter hA1 hA2)
            exact absurd (le_antisymm hle hge) hinter
      _ = #(H.edges.offDiag.filter fun p ↦ #(p.1 ∩ p.2) = r - 1) := by
          rw [card_eq_sum_ones, sum_filter]
  rw [hLHS, hRHS]
  congr 1
  ext p
  simp only [mem_filter, mem_offDiag, and_congr_right_iff]
  intro hp
  have h1 : #p.1 = r := H.edge_card p.1 hp.1
  have h2 : #p.2 = r := H.edge_card p.2 hp.2.1
  have hadd := card_inter_add_card_union p.1 p.2
  rw [h1, h2] at hadd
  have hle : #(p.1 ∩ p.2) ≤ r := (card_le_card inter_subset_left).trans_eq h1
  have hge1 : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq] at h1 h2
    exact hp.2.2 ((card_eq_zero.mp h1).trans (card_eq_zero.mp h2).symm)
  omega

/-- Cauchy–Schwarz inequality on `(r - 1)`-codegrees rewritten via `subedgeCount` on
`(r + 1)`-subsets. -/
theorem cs_subedgeCount_ineq {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    (r * #H.edges) ^ 2 ≤
      (Fintype.card V).choose (r - 1) *
        (∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) +
          r * #H.edges) := by
  have hcs := sq_sum_le_card_mul_sum_sq ((univ : Finset V).powersetCard (r - 1)) H.codegree
  rw [sum_codegree_powersetCard_pred hr H, card_powersetCard, card_univ] at hcs
  have hsum_sq :
      ∑ A ∈ (univ : Finset V).powersetCard (r - 1), (H.codegree A) ^ 2 =
        ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) +
          r * #H.edges := by
    calc ∑ A ∈ (univ : Finset V).powersetCard (r - 1), (H.codegree A) ^ 2
        = ∑ A ∈ (univ : Finset V).powersetCard (r - 1),
            (H.codegree A * (H.codegree A - 1) + H.codegree A) :=
          sum_congr rfl fun A _ ↦ (nat_mul_pred_add_self _).symm
      _ = ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A * (H.codegree A - 1) +
            ∑ A ∈ (univ : Finset V).powersetCard (r - 1), H.codegree A := sum_add_distrib
      _ = ∑ K ∈ (univ : Finset V).powersetCard (r + 1), subedgeCount H K * (subedgeCount H K - 1) +
            r * #H.edges := by rw [sum_subedgeCount_mul_pred H, sum_codegree_powersetCard_pred hr H]
  rwa [hsum_sq] at hcs

/-- Total excess subedge count over `(r + 1)`-element vertex subsets in a Turán
`(n, r + 1, r)`-system. -/
theorem subedgeCount_sub_one_sum {n r : ℕ}
    {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) :
    ∑ K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), (subedgeCount H K - 1) +
        n.choose (r + 1) = (n - r) * #H.edges := by
  calc ∑ K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), (subedgeCount H K - 1) +
          n.choose (r + 1)
      = ∑ K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), (subedgeCount H K - 1) +
          ∑ _K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), 1 := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    _ = ∑ K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), ((subedgeCount H K - 1) + 1) :=
        sum_add_distrib.symm
    _ = ∑ K ∈ (univ : Finset (Fin n)).powersetCard (r + 1), subedgeCount H K :=
        sum_congr rfl fun K hK ↦
          Nat.sub_add_cancel (subedgeCount_pos hH (mem_powersetCard.mp hK).2)
    _ = (n - r) * #H.edges := by simpa using sum_subedgeCount H

end DoubleCounting

/-! ### de Caen's lower bound -/

section DeCaen

/-- **de Caen / Sidorenko / Tazawa–Shirakura lower bound**: for every `r ≥ 1`,
`1 / r ≤ turanSystemDensity (r + 1) r`. -/
theorem inv_le_turanSystemDensity_succ {r : ℕ} (hr : 1 ≤ r) :
    (1 : ℝ) / (r : ℝ) ≤ turanSystemDensity (r + 1) r := by
  have h := deCaen_turanSystemDensity_lower_bound (k := r + 1) (r := r) hr (Nat.le_succ r)
  rwa [Nat.add_sub_cancel, Nat.choose_symm hr, Nat.choose_one_right] at h

end DeCaen

/-! ### Odd-`r` parity improvement -/

section OddParity

private lemma exists_two_subedges_of_odd {n r : ℕ} (hrodd : Odd r)
    {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) {L : Finset (Fin n)}
    (hL : #L = r + 2) :
    ∃ K ∈ L.powersetCard (r + 1), 2 ≤ subedgeCount H K := by
  by_contra! hlt
  have hconst : ∀ K ∈ L.powersetCard (r + 1), subedgeCount H K = 1 := fun K hK ↦ by
    have h1 := subedgeCount_pos hH (mem_powersetCard.mp hK).2
    have h2 := hlt K hK
    omega
  have hsum_odd : ∑ K ∈ L.powersetCard (r + 1), subedgeCount H K = r + 2 := by
    calc ∑ K ∈ L.powersetCard (r + 1), subedgeCount H K
        = ∑ _K ∈ L.powersetCard (r + 1), 1 := sum_congr rfl hconst
      _ = #(L.powersetCard (r + 1)) := by rw [sum_const, smul_eq_mul, mul_one]
      _ = r + 2 := by rw [card_powersetCard, hL, Nat.choose_succ_self_right]
  have hsum_even :
      ∑ K ∈ L.powersetCard (r + 1), subedgeCount H K = 2 * #(H.edges.filter (· ⊆ L)) := by
    calc ∑ K ∈ L.powersetCard (r + 1), subedgeCount H K
        = ∑ K ∈ L.powersetCard (r + 1),
            ∑ e ∈ H.edges.filter (· ⊆ L), if e ⊆ K then 1 else 0 := by
          refine sum_congr rfl fun K hK ↦ ?_
          have hKL : K ⊆ L := (mem_powersetCard.mp hK).1
          rw [subedgeCount, card_eq_sum_ones, ← sum_filter]
          have hfilt : (H.edges.filter (· ⊆ L)).filter (· ⊆ K) = H.edges.filter (· ⊆ K) := by
            ext e; simp only [mem_filter]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hKL⟩, h.2⟩⟩
          rw [hfilt, sum_filter]
      _ = ∑ e ∈ H.edges.filter (· ⊆ L),
            ∑ K ∈ L.powersetCard (r + 1), if e ⊆ K then 1 else 0 := sum_comm
      _ = ∑ _e ∈ H.edges.filter (· ⊆ L), 2 := by
          refine sum_congr rfl fun e he ↦ ?_
          have heL : e ⊆ L := (mem_filter.mp he).2
          have her : #e = r := H.edge_card e (mem_filter.mp he).1
          have hdiff : #(L \ e) = 2 := by rw [card_sdiff_of_subset heL, hL, her]; omega
          have hbij : #(L \ e) = #((L.powersetCard (r + 1)).filter (e ⊆ ·)) := by
            refine card_bij (fun x _ ↦ insert x e) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ _ hEq ↦ ?_)
              (fun K hK ↦ ?_)
            · have hxL : x ∈ L := (Finset.mem_sdiff.mp hx).1
              have hxe : x ∉ e := (Finset.mem_sdiff.mp hx).2
              exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hxL heL,
                by rw [card_insert_of_notMem hxe, her]⟩, subset_insert x e⟩
            · exact (mem_insert.mp (hEq ▸ mem_insert_self x₁ e)).resolve_right
                (Finset.mem_sdiff.mp hx₁).2
            · rcases mem_filter.mp hK with ⟨hKcard, heK⟩
              rcases mem_powersetCard.mp hKcard with ⟨hKL, hKsize⟩
              have hd : #(K \ e) = 1 := by rw [card_sdiff_of_subset heK, hKsize, her]; omega
              rcases card_eq_one.mp hd with ⟨x, hx⟩
              have hxK : x ∈ K := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
              have hxe : x ∉ e := (Finset.mem_sdiff.mp (hx ▸ mem_singleton_self x)).2
              exact ⟨x, Finset.mem_sdiff.mpr ⟨hKL hxK, hxe⟩, eq_of_subset_of_card_le
                (insert_subset hxK heK) (by rw [card_insert_of_notMem hxe, her, hKsize])⟩
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one, ← hbij, hdiff]
      _ = 2 * #(H.edges.filter (· ⊆ L)) := by rw [sum_const, smul_eq_mul, mul_comm]
  rw [hsum_odd] at hsum_even
  rcases hrodd with ⟨m, rfl⟩
  omega

private lemma card_subedgeCount_ge_two_lower {n r : ℕ} (hrodd : Odd r) (hn : r + 2 ≤ n)
    {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) :
    n.choose (r + 1) ≤
      (r + 2) * #(((univ : Finset (Fin n)).powersetCard (r + 1)).filter
        (2 ≤ subedgeCount H ·)) := by
  let S2 : Finset (Finset (Fin n)) :=
    ((univ : Finset (Fin n)).powersetCard (r + 1)).filter (2 ≤ subedgeCount H ·)
  have hcount :
      n.choose (r + 2) ≤
        ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2), #(S2.filter (· ⊆ L)) := by
    calc n.choose (r + 2)
        = ∑ _L ∈ (univ : Finset (Fin n)).powersetCard (r + 2), 1 := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2), #(S2.filter (· ⊆ L)) := by
          refine sum_le_sum fun L hL ↦ card_pos.mpr ?_
          rcases exists_two_subedges_of_odd hrodd hH (mem_powersetCard.mp hL).2 with ⟨K, hKL, hK2⟩
          exact ⟨K, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
            ⟨subset_univ _, (mem_powersetCard.mp hKL).2⟩, hK2⟩, (mem_powersetCard.mp hKL).1⟩⟩
  have hswap :
      ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2), #(S2.filter (· ⊆ L)) =
        (n - r - 1) * #S2 := by
    calc ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2), #(S2.filter (· ⊆ L))
        = ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2),
            ∑ K ∈ S2, if K ⊆ L then 1 else 0 := sum_congr rfl fun L _ ↦ by
            rw [card_eq_sum_ones, sum_filter]
      _ = ∑ K ∈ S2, ∑ L ∈ (univ : Finset (Fin n)).powersetCard (r + 2),
            if K ⊆ L then 1 else 0 := sum_comm
      _ = ∑ _K ∈ S2, (n - r - 1) := sum_congr rfl fun K hK ↦ by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hKcard : #K = r + 1 := (mem_powersetCard.mp (mem_filter.mp hK).1).2
          simpa [Nat.sub_sub] using card_powersetCard_succ_filter_superset (V := Fin n) hKcard
      _ = (n - r - 1) * #S2 := by rw [sum_const, smul_eq_mul, mul_comm]
  have hbin : (r + 2) * n.choose (r + 2) = (n - r - 1) * n.choose (r + 1) := by
    simpa [Nat.sub_sub] using mul_choose_succ_eq (n := n) (r := r + 1) (by omega)
  have hmul : (n - r - 1) * n.choose (r + 1) ≤ (n - r - 1) * ((r + 2) * #S2) := by
    calc (n - r - 1) * n.choose (r + 1)
        = (r + 2) * n.choose (r + 2) := hbin.symm
      _ ≤ (r + 2) * ((n - r - 1) * #S2) := Nat.mul_le_mul_left _ (hcount.trans_eq hswap)
      _ = (n - r - 1) * ((r + 2) * #S2) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

private lemma pointwise_odd_parity_ineq {r w : ℕ} (hw1 : 1 ≤ w) (hwr : w ≤ r + 1) :
    w * (w - 1) + (if 2 ≤ w then r else 0) ≤ (r + 2) * (w - 1) := by
  by_cases hw2 : 2 ≤ w
  · simp only [hw2, ↓reduceIte]
    have hz : (0 : ℤ) ≤ ((w : ℤ) - 2) * ((r : ℤ) + 1 - (w : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have hle : ((w * (w - 1) + r : ℕ) : ℤ) ≤ (((r + 2) * (w - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast; linarith
    exact_mod_cast hle
  · have hw_eq : w = 1 := by omega
    subst hw_eq; simp

private lemma odd_finite_quad_ineq {n r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) (hn : r + 2 ≤ n)
    {H : UniformHypergraph r (Fin n)} (hH : IsTuranSystem H (r + 1)) :
    (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) *
        (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 +
      (r : ℝ) ≤
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (1 / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) +
        ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by
  let Kset := (univ : Finset (Fin n)).powersetCard (r + 1)
  let S2 := Kset.filter (2 ≤ subedgeCount H ·)
  have hpt :
      ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) + r * #S2 ≤
        (r + 2) * ∑ K ∈ Kset, (subedgeCount H K - 1) := by
    have hS2 : r * #S2 = ∑ K ∈ Kset, if 2 ≤ subedgeCount H K then r else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    calc ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) + r * #S2
        = ∑ K ∈ Kset, (subedgeCount H K * (subedgeCount H K - 1) +
            if 2 ≤ subedgeCount H K then r else 0) := by rw [hS2, ← sum_add_distrib]
      _ ≤ ∑ K ∈ Kset, (r + 2) * (subedgeCount H K - 1) := sum_le_sum fun K hK ↦
          pointwise_odd_parity_ineq (subedgeCount_pos hH (mem_powersetCard.mp hK).2)
            (subedgeCount_le H (mem_powersetCard.mp hK).2)
      _ = (r + 2) * ∑ K ∈ Kset, (subedgeCount H K - 1) := (mul_sum _ _ _).symm
  have hS2_low : n.choose (r + 1) ≤ (r + 2) * #S2 := card_subedgeCount_ge_two_lower hrodd hn hH
  have hw_sum := subedgeCount_sub_one_sum hH
  have hcs := cs_subedgeCount_ineq (by omega : 1 ≤ r) H
  simp only [Fintype.card_fin] at hcs
  have hnat_main :
      (r + 2) * ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) + r * n.choose (r + 1) ≤
        (r + 2) ^ 2 * ∑ K ∈ Kset, (subedgeCount H K - 1) := by
    calc (r + 2) * ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) + r * n.choose (r + 1)
        ≤ (r + 2) * ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) +
            r * ((r + 2) * #S2) := Nat.add_le_add_left (Nat.mul_le_mul_left r hS2_low) _
      _ = (r + 2) * (∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) + r * #S2) := by ring
      _ ≤ (r + 2) * ((r + 2) * ∑ K ∈ Kset, (subedgeCount H K - 1)) := Nat.mul_le_mul_left _ hpt
      _ = (r + 2) ^ 2 * ∑ K ∈ Kset, (subedgeCount H K - 1) := by ring
  let S2fall : ℝ := ((∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) : ℕ) : ℝ)
  let Sw1 : ℝ := ((∑ K ∈ Kset, (subedgeCount H K - 1) : ℕ) : ℝ)
  have hsum2_r : ((r : ℝ) + 2) * S2fall + (r : ℝ) * (n.choose (r + 1) : ℝ) ≤
      ((r : ℝ) + 2) ^ 2 * Sw1 := by
    have hz : (((r + 2) * ∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) +
          r * n.choose (r + 1) : ℕ) : ℝ) ≤
        (((r + 2) ^ 2 * ∑ K ∈ Kset, (subedgeCount H K - 1) : ℕ) : ℝ) := by exact_mod_cast hnat_main
    push_cast at hz
    simpa [S2fall, Sw1] using hz
  have hw_r : Sw1 = ((n : ℝ) - (r : ℝ)) * (#H.edges : ℝ) - (n.choose (r + 1) : ℝ) := by
    have hz : (Sw1 + (n.choose (r + 1) : ℝ)) = ((n - r : ℕ) : ℝ) * (#H.edges : ℝ) := by
      dsimp only [Sw1, Kset]
      exact_mod_cast hw_sum
    rw [Nat.cast_sub (by omega)] at hz
    linarith
  have hcs_r : ((r : ℝ) * (#H.edges : ℝ)) ^ 2 ≤
      (n.choose (r - 1) : ℝ) * (S2fall + (r : ℝ) * (#H.edges : ℝ)) := by
    have hz : (((r * #H.edges) ^ 2 : ℕ) : ℝ) ≤
        ((n.choose (r - 1) * (∑ K ∈ Kset, subedgeCount H K * (subedgeCount H K - 1) +
          r * #H.edges) : ℕ) : ℝ) := by exact_mod_cast hcs
    push_cast at hz
    simpa [S2fall] using hz
  have hch_succ : (n.choose (r + 1) : ℝ) * ((r : ℝ) + 1) =
      ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) := by
    have h : ((r + 1 : ℕ) : ℝ) * (n.choose (r + 1) : ℝ) =
        ((n - r : ℕ) : ℝ) * (n.choose r : ℝ) := by exact_mod_cast mul_choose_succ_eq (by omega)
    rw [Nat.cast_sub (by omega)] at h
    push_cast at h
    linarith
  have hch_pred : (n.choose (r - 1) : ℝ) * ((n : ℝ) - (r : ℝ) + 1) =
      (r : ℝ) * (n.choose r : ℝ) := by
    have h : ((n - r + 1 : ℕ) : ℝ) * (n.choose (r - 1) : ℝ) =
        (r : ℝ) * (n.choose r : ℝ) := by
      exact_mod_cast sub_add_one_mul_choose_pred_eq (by omega) (by omega)
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at h
    linarith
  have hch_r_pos : (0 : ℝ) < (n.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch_r1_pos : (0 : ℝ) < (n.choose (r + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hch_pred_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hnr_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) := by
    have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnr1_pos : (0 : ℝ) < (n : ℝ) - (r : ℝ) + 1 := by linarith
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hS_lower :
      (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
        (r : ℝ) * ((r : ℝ) + 1) / ((n : ℝ) - (r : ℝ)) * ((#H.edges : ℝ) / (n.choose r : ℝ)) ≤
      S2fall / (n.choose (r + 1) : ℝ) := by
    have hdiv_cs :
        ((r : ℝ) * (#H.edges : ℝ)) ^ 2 / (n.choose (r - 1) : ℝ) - (r : ℝ) * (#H.edges : ℝ) ≤
          S2fall := by
      have h0 : ((r : ℝ) * (#H.edges : ℝ)) ^ 2 ≤
          (S2fall + (r : ℝ) * (#H.edges : ℝ)) * (n.choose (r - 1) : ℝ) := by linarith [hcs_r]
      have h1 := (div_le_iff₀ hch_pred_pos).mpr h0
      linarith
    have hdiv_cs' := div_le_div_of_nonneg_right hdiv_cs hch_r1_pos.le
    have hpred_eq : (n.choose (r - 1) : ℝ) =
        (r : ℝ) * (n.choose r : ℝ) / ((n : ℝ) - (r : ℝ) + 1) :=
      eq_div_of_mul_eq hnr1_pos.ne' hch_pred
    have hr1_eq : (n.choose (r + 1) : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) / ((r : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) hch_succ
    have hid :
        (((r : ℝ) * (#H.edges : ℝ)) ^ 2 / (n.choose (r - 1) : ℝ) - (r : ℝ) * (#H.edges : ℝ)) /
            (n.choose (r + 1) : ℝ) =
          (r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
            (r : ℝ) * ((r : ℝ) + 1) / ((n : ℝ) - (r : ℝ)) *
              ((#H.edges : ℝ) / (n.choose r : ℝ)) := by
      rw [hpred_eq, hr1_eq]
      field_simp [hch_r_pos.ne', hnr_pos.ne', hnr1_pos.ne', hr_pos.ne']
    linarith [hid, hdiv_cs']
  have hsum2_div :
      ((r : ℝ) + 2) * (S2fall / (n.choose (r + 1) : ℝ)) + (r : ℝ) ≤
        ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by
    rw [hw_r] at hsum2_r
    have hdiv2 := div_le_div_of_nonneg_right hsum2_r hch_r1_pos.le
    have hr1_eq : (n.choose (r + 1) : ℝ) =
        ((n : ℝ) - (r : ℝ)) * (n.choose r : ℝ) / ((r : ℝ) + 1) :=
      eq_div_of_mul_eq (by positivity) hch_succ
    have h1 : (((r : ℝ) + 2) * S2fall + (r : ℝ) * (n.choose (r + 1) : ℝ)) /
          (n.choose (r + 1) : ℝ) =
        ((r : ℝ) + 2) * (S2fall / (n.choose (r + 1) : ℝ)) + (r : ℝ) := by
      field_simp [hch_r1_pos.ne']
    have h2 : (((r : ℝ) + 2) ^ 2 *
          (((n : ℝ) - (r : ℝ)) * (#H.edges : ℝ) - (n.choose (r + 1) : ℝ))) /
          (n.choose (r + 1) : ℝ) =
        ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * ((#H.edges : ℝ) / (n.choose r : ℝ)) - 1) := by
      rw [hr1_eq]; field_simp [hch_r_pos.ne', hnr_pos.ne']
    linarith [hdiv2, h1, h2]
  have hmul_r2 := mul_le_mul_of_nonneg_left hS_lower (show (0 : ℝ) ≤ (r : ℝ) + 2 by positivity)
  have hleft_exp :
      ((r : ℝ) + 2) * ((r : ℝ) * ((r : ℝ) + 1) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
        (r : ℝ) * ((r : ℝ) + 1) / ((n : ℝ) - (r : ℝ)) * ((#H.edges : ℝ) / (n.choose r : ℝ))) =
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) ^ 2 -
        (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (1 / ((n : ℝ) - (r : ℝ))) *
          ((#H.edges : ℝ) / (n.choose r : ℝ)) := by ring
  linarith [hmul_r2, hsum2_div, hleft_exp]

/-- **Quadratic odd-`r` lower bound**: for every odd `r ≥ 3`,
`r * (r + 1) * (r + 2) * t(r + 1, r) ^ 2 - (r + 1) * (r + 2) ^ 2 * t(r + 1, r) +
  (r + 2) ^ 2 + r ≤ 0`. -/
theorem odd_turanSystemDensity_lower_quad {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (turanSystemDensity (r + 1) r) ^ 2 -
      ((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2 * turanSystemDensity (r + 1) r +
      ((r : ℝ) + 2) ^ 2 + (r : ℝ) ≤ 0 := by
  let t : ℕ → ℝ := fun n ↦ (turanSystemNumber (r + 1) r n : ℝ) / (n.choose r : ℝ)
  have ht : Tendsto t atTop (nhds (turanSystemDensity (r + 1) r)) :=
    tendsto_turanSystemNumber_div_choose (r + 1) r
  have hratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ)))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ ↦ (1 : ℝ) - ((r : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (r : ℝ) - 1).div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (r : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds (x := (r : ℝ)).div_atTop tendsto_natCast_atTop_atTop)
    have hquot :
        Tendsto (fun n : ℕ ↦ ((1 : ℝ) - ((r : ℝ) - 1) / (n : ℝ)) /
            ((1 : ℝ) - (r : ℝ) / (n : ℝ)))
          atTop (nhds 1) := by
      simpa [Pi.div_def] using hnum.div hden one_ne_zero
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop (r + 2)] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn0 : (n : ℝ) ≠ 0 := hnpos.ne'
    have hnr0 : (n : ℝ) - (r : ℝ) ≠ 0 := by
      have : (r : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    field_simp [hn0, hnr0]
    ring
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - (r : ℝ))) atTop (nhds 0) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) - (r : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop hden
  have hLHS :
      Tendsto (fun n : ℕ ↦
          (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) *
              (((n : ℝ) - (r : ℝ) + 1) / ((n : ℝ) - (r : ℝ))) * (t n) ^ 2 +
            (r : ℝ))
        atTop
        (nhds ((r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) *
          (turanSystemDensity (r + 1) r) ^ 2 + (r : ℝ))) := by
    simpa using (((tendsto_const_nhds.mul hratio).mul (ht.pow 2)).add tendsto_const_nhds)
  have hRHS :
      Tendsto (fun n : ℕ ↦
          (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (1 / ((n : ℝ) - (r : ℝ))) * (t n) +
            ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * (t n) - 1))
        atTop
        (nhds (((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * turanSystemDensity (r + 1) r - 1))) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (1 / ((n : ℝ) - (r : ℝ))) * (t n))
        atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul hinv).mul ht
    have h2 : Tendsto (fun n : ℕ ↦ ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * (t n) - 1))
        atTop
        (nhds (((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * turanSystemDensity (r + 1) r - 1))) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul ht).sub tendsto_const_nhds)
    simpa using h1.add h2
  have hlim :
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (turanSystemDensity (r + 1) r) ^ 2 + (r : ℝ) ≤
        ((r : ℝ) + 2) ^ 2 * (((r : ℝ) + 1) * turanSystemDensity (r + 1) r - 1) := by
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [eventually_ge_atTop (r + 2)] with n hn
    rcases exists_isTuranSystem_card_edges_eq_turanSystemNumber
      (k := r + 1) (r := r) (n := n) (Or.inl (by omega)) with ⟨H, hHT, hHcard⟩
    have hineq := odd_finite_quad_ineq hr hrodd hn hHT
    simpa [t, hHcard] using hineq
  linarith

/-- **Explicit odd-`r` strict improvement over `1 / r`**: for every odd `r ≥ 3`,
`1 / r + (r ^ 2 - r - 2) / (r ^ 2 * (r + 1) * (r + 2)) ≤ turanSystemDensity (r + 1) r`. -/
theorem inv_add_odd_le_turanSystemDensity {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (1 : ℝ) / (r : ℝ) +
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤
      turanSystemDensity (r + 1) r := by
  let T : ℝ := turanSystemDensity (r + 1) r
  let d : ℝ := T - 1 / (r : ℝ)
  have hd0 : 0 ≤ d := sub_nonneg.mpr (inv_le_turanSystemDensity_succ (by omega))
  have hT1 : T ≤ 1 := turanSystemDensity_le_one (r + 1) r
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hd1 : d ≤ 1 := by
    have : 0 < (1 : ℝ) / (r : ℝ) := by positivity
    dsimp only [d]; linarith
  have hquad :
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * T ^ 2 -
        ((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2 * T +
        ((r : ℝ) + 2) ^ 2 + (r : ℝ) ≤ 0 := odd_turanSystemDensity_lower_quad hr hrodd
  have hid :
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * (1 / (r : ℝ) + d) ^ 2 -
          ((r : ℝ) + 1) * ((r : ℝ) + 2) ^ 2 * (1 / (r : ℝ) + d) +
          ((r : ℝ) + 2) ^ 2 + (r : ℝ) =
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) / (r : ℝ) -
          (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d * (1 - d) := by
    field_simp [hrpos.ne']
    ring
  have hTd : T = 1 / (r : ℝ) + d := by simp [d]
  rw [hTd, hid] at hquad
  have hle1 : (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d * (1 - d) ≤
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d := by
    have hcoeff : 0 ≤ (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d := by positivity
    nlinarith
  have hbound : ((r : ℝ) ^ 2 - (r : ℝ) - 2) / (r : ℝ) ≤
      (r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d := by linarith
  have hd_ge : ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) ≤ d := by
    rw [div_le_iff₀ (by positivity)]
    calc ((r : ℝ) ^ 2 - (r : ℝ) - 2 : ℝ)
        = (r : ℝ) * (((r : ℝ) ^ 2 - (r : ℝ) - 2) / (r : ℝ)) := by field_simp [hrpos.ne']
      _ ≤ (r : ℝ) * ((r : ℝ) * ((r : ℝ) + 1) * ((r : ℝ) + 2) * d) :=
          mul_le_mul_of_nonneg_left hbound hrpos.le
      _ = d * ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by ring
  dsimp only [d, T] at hd_ge
  linarith

/-- **Asymptotic `1 / r + (1 - o(1)) / r ^ 2` lower bound for odd `r ≥ 3`**:
for every odd `r ≥ 3`,
`1 / r + 1 / r ^ 2 - 4 / r ^ 3 ≤ turanSystemDensity (r + 1) r`. -/
theorem inv_add_inv_sq_sub_le_turanSystemDensity_odd {r : ℕ} (hr : 3 ≤ r) (hrodd : Odd r) :
    (1 : ℝ) / (r : ℝ) + (1 : ℝ) / (r : ℝ) ^ 2 - (4 : ℝ) / (r : ℝ) ^ 3 ≤
      turanSystemDensity (r + 1) r := by
  have hmain := inv_add_odd_le_turanSystemDensity hr hrodd
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hnonneg :
      0 ≤ ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) -
        ((1 : ℝ) / (r : ℝ) ^ 2 - (4 : ℝ) / (r : ℝ) ^ 3) := by
    have hid :
        ((r : ℝ) ^ 2 - (r : ℝ) - 2) / ((r : ℝ) ^ 2 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) -
          ((1 : ℝ) / (r : ℝ) ^ 2 - (4 : ℝ) / (r : ℝ) ^ 3) =
          (8 * (r : ℝ) + 8) / ((r : ℝ) ^ 3 * ((r : ℝ) + 1) * ((r : ℝ) + 2)) := by
      field_simp [hrpos.ne']
      ring
    rw [hid]
    positivity
  linarith

/-- **Concrete `r = 3` lower bound under standard Lean axioms**:
`0.356 ≤ turanSystemDensity 4 3`. -/
theorem turanSystemDensity_four_three_ge_356 : (0.356 : ℝ) ≤ turanSystemDensity 4 3 := by
  have hquad := odd_turanSystemDensity_lower_quad (r := 3) (by omega) ⟨1, rfl⟩
  have hle : turanSystemDensity 4 3 ≤ 4 / 9 := turanSystemDensity_three_four_le
  norm_num at hquad
  nlinarith

end OddParity

end TauCeti.UniformHypergraph
