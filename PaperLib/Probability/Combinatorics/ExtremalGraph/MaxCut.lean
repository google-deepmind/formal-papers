module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Probability.Distributions.SetBernoulli

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Uniform.Finite.Hoeffding
import TauCeti.Probability.Distributions.Uniform.Finite.Inclusion
import TauCeti.Probability.Distributions.Uniform.Finite.Moments
import TauCeti.Probability.Distributions.Uniform.Finite.TotalVariation

/-!
# Erdős's Random Max-Cut and Balanced-Cut Theorems

Probabilistic lower bounds for cuts and spanning bipartite subgraphs of finite simple graphs
(`SimpleGraph V`) via `SimpleGraph.between S Sᶜ`:

1. **Fair random `2`-cut**: under `setBer(Set.univ, 1 / 2)`, the expected cut size equals
   $|E(G)| / 2$, yielding a cut and a spanning bipartite subgraph $H \le G$ with
   $|E(G)| \le 2 |E(H)|$.
2. **Fixed-size and balanced cuts**: under
   `ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}`, the expected $k$-cut size equals
   $\frac{2 k (|V| - k)}{|V| (|V| - 1)} |E(G)|$, yielding Erdős's balanced-cut improvement
   $\frac{m}{2 m - 1} |E(G)| \le |E_G(S, V \setminus S)|$ when $|V| = 2 m$.

## Main declarations
- `SimpleGraph.integral_ncard_edgeSet_between_compl_setBernoulli_half`,
  `SimpleGraph.exists_ncard_edgeSet_le_two_mul_between_compl`,
  `SimpleGraph.exists_isBipartite_le_and_ncard_edgeSet_le_two_mul`,
  `SimpleGraph.exists_isBipartite_le_and_card_edgeFinset_le_two_mul`
- `SimpleGraph.isProbabilityMeasure_uniformOn_ncard_eq`,
  `SimpleGraph.integral_ncard_edgeSet_between_compl_uniformOn_ncard_eq`,
  `SimpleGraph.exists_ncard_eq_and_le_ncard_edgeSet_between_compl`,
  `SimpleGraph.exists_card_eq_and_le_card_edgeFinset_between_compl`,
  `SimpleGraph.exists_balanced_cut_ncard_edgeSet_ge`,
  `SimpleGraph.exists_balanced_cut_card_edgeFinset_ge`

## References

* Jozsef Solymosi, *Wickets in 3-uniform Hypergraphs*, arXiv:2305.01193 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset

private lemma exists_mem_le_integral_uniformOn_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {K : Finset α} (hK : K.Nonempty) (f : α → ℝ) :
    ∃ x ∈ K, (∫ y, f y ∂ProbabilityTheory.uniformOn (K : Set α)) ≤ f x := by
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image K f hK
  refine ⟨x₀, hx₀, ?_⟩
  rw [Finset.integral_uniformOn_finset, smul_eq_mul]
  have hsum : ∑ x ∈ K, f x ≤ (#K : ℝ) * f x₀ :=
    (Finset.sum_le_sum fun x hx ↦ hmax x hx).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hpos : (0 : ℝ) < (#K : ℝ) := Nat.cast_pos.mpr hK.card_pos
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq
    (inv_mul_cancel_left₀ hpos.ne' _)

namespace SimpleGraph

section ErdosMaxCut

private lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeSet.ncard = #G.edgeFinset := by
  have h := Set.ncard_coe_finset G.edgeFinset; rwa [G.coe_edgeFinset] at h

private lemma ncard_edgeSet_between_compl_eq_sum {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    ((G.between S Sᶜ).edgeSet.ncard : ℝ) =
      ∑ e ∈ G.edgeFinset,
        {T : Set V | e ∈ (G.between T Tᶜ).edgeSet}.indicator (1 : Set V → ℝ) S := by
  classical
  rw [(G.between S Sᶜ).ncard_edgeSet_eq_card_edgeFinset,
    show (G.between S Sᶜ).edgeFinset =
        G.edgeFinset.filter (fun e ↦ e ∈ (G.between S Sᶜ).edgeSet) by
      ext e; simp only [mem_edgeFinset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨edgeSet_mono (G.between_le (s := S) (t := Sᶜ)) h, h⟩, (·.2)⟩,
    Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by
    by_cases he : e ∈ (G.between S Sᶜ).edgeSet <;> simp [Set.indicator, he]

private lemma cut_event_eq_union {V : Type*} (G : SimpleGraph V) {u w : V} (hadj : G.Adj u w) :
    {S : Set V | s(u, w) ∈ (G.between S Sᶜ).edgeSet} =
      {S : Set V | u ∈ S ∧ w ∉ S} ∪ {S : Set V | w ∈ S ∧ u ∉ S} := by
  ext S; simp only [Set.mem_ofPred_eq, Set.mem_union, mem_edgeSet, between_adj, Set.mem_compl_iff]
  tauto

/-- **Erdős's fair random `2`-cut expectation**: on any finite vertex type $V$, under
`setBer(Set.univ, 1 / 2)`, $\mathbb{E}[|E_G(S, V \setminus S)|] = |E(G)| / 2$. -/
theorem integral_ncard_edgeSet_between_compl_setBernoulli_half {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∫ S : Set V, ((G.between S Sᶜ).edgeSet.ncard : ℝ)
        ∂setBer((Set.univ : Set V), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) =
      (G.edgeSet.ncard : ℝ) / 2 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure (Set V) := setBer((Set.univ : Set V), half)
  simp_rw [G.ncard_edgeSet_between_compl_eq_sum]
  rw [integral_finsetSum G.edgeFinset
    (f := fun (e : Sym2 V) (S : Set V) ↦
      {T : Set V | e ∈ (G.between T Tᶜ).edgeSet}.indicator (1 : Set V → ℝ) S)
    (fun _ _ ↦ Integrable.of_finite)]
  have hterm : ∀ e ∈ G.edgeFinset,
      (∫ S, {T : Set V | e ∈ (G.between T Tᶜ).edgeSet}.indicator (1 : Set V → ℝ) S ∂P) =
        1 / 2 := fun e he ↦ by
    rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))]
    induction e with | _ u w =>
      have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
      have hne : u ≠ w := G.ne_of_adj hadj
      let E (x y : V) : Set (Set V) := {S : Set V | x ∈ S ∧ y ∉ S}
      have hsingle {x y : V} (hxy : x ≠ y) : P.real (E x y) = 1 / 4 := by
        rw [show E x y = {S : Set V | (({x} : Finset V) : Set V) ⊆ S ∧
            Disjoint (({y} : Finset V) : Set V) S} by ext; simp [E],
          setBernoulli_real_subset_inter_disjoint_finset half (Set.subset_univ _)
            (Set.subset_univ _) (Finset.disjoint_singleton.mpr hxy)]
        norm_num [half]
      have hdisj : Disjoint (E u w) (E w u) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
      change P.real {S : Set V | s(u, w) ∈ (G.between S Sᶜ).edgeSet} = 1 / 2
      rw [G.cut_event_eq_union hadj, measureReal_union (μ := P) hdisj
        ((measurableSet_mem w).inter (measurableSet_notMem u))
        (measure_ne_top P _) (measure_ne_top P _), hsingle hne, hsingle hne.symm]
      norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
    ← G.ncard_edgeSet_eq_card_edgeFinset]; ring

/-- **Erdős's $|E(G)| / 2$ max-cut theorem** (vertex-subset form): every finite simple graph $G$
admits a vertex subset $S \subseteq V$ with $|E(G)| \le 2 |E_G(S, V \setminus S)|$. -/
theorem exists_ncard_edgeSet_le_two_mul_between_compl {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ S : Set V, G.edgeSet.ncard ≤ 2 * (G.between S Sᶜ).edgeSet.ncard := by
  let P : Measure (Set V) :=
    setBer((Set.univ : Set V), (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
  by_contra hno; push Not at hno
  have hstrict (S : Set V) :
      ((G.between S Sᶜ).edgeSet.ncard : ℝ) ≤ ((G.edgeSet.ncard : ℝ) - 1) / 2 := by
    have hlt :
        (2 : ℝ) * ((G.between S Sᶜ).edgeSet.ncard : ℝ) + 1 ≤ (G.edgeSet.ncard : ℝ) := by
      exact_mod_cast (hno S : 2 * (G.between S Sᶜ).edgeSet.ncard + 1 ≤ G.edgeSet.ncard)
    linarith
  have hint_le : (∫ S : Set V, ((G.between S Sᶜ).edgeSet.ncard : ℝ) ∂P) ≤
      ((G.edgeSet.ncard : ℝ) - 1) / 2 :=
    (integral_mono Integrable.of_finite (integrable_const _) hstrict).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [G.integral_ncard_edgeSet_between_compl_setBernoulli_half] at hint_le; linarith

/-- **Erdős's $|E(G)| / 2$ bipartite-subgraph theorem** (`ncard` form): every finite simple graph
$G$ contains a spanning bipartite subgraph $H \le G$ with $|E(G)| \le 2 |E(H)|$. -/
theorem exists_isBipartite_le_and_ncard_edgeSet_le_two_mul {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ H : SimpleGraph V,
      H ≤ G ∧ H.IsBipartite ∧ G.edgeSet.ncard ≤ 2 * H.edgeSet.ncard := by
  obtain ⟨S, hS⟩ := G.exists_ncard_edgeSet_le_two_mul_between_compl
  exact ⟨G.between S Sᶜ, G.between_le, G.between_isBipartite disjoint_compl_right, hS⟩

/-- **Erdős's $|E(G)| / 2$ bipartite-subgraph theorem** (`edgeFinset` form): every finite simple
graph $G$ contains a spanning bipartite subgraph $H \le G$ with $|E(G)| \le 2 |E(H)|$. -/
theorem exists_isBipartite_le_and_card_edgeFinset_le_two_mul {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      H ≤ G ∧ H.IsBipartite ∧ #G.edgeFinset ≤ 2 * #H.edgeFinset := by
  classical
  obtain ⟨H, hle, hbip, hcard⟩ := G.exists_isBipartite_le_and_ncard_edgeSet_le_two_mul
  rw [G.ncard_edgeSet_eq_card_edgeFinset, H.ncard_edgeSet_eq_card_edgeFinset] at hcard
  exact ⟨H, inferInstance, hle, hbip, hcard⟩

private lemma set_ncard_eq_coe_powersetCard {V : Type*} [Fintype V] [DecidableEq (Set V)]
    (k : ℕ) :
    {S : Set V | S.ncard = k} =
      ((((Finset.univ : Finset V).powersetCard k).image
        (fun s : Finset V ↦ (s : Set V))) : Set (Set V)) := by
  ext S; simp only [Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe,
    Finset.mem_powersetCard_univ]
  exact ⟨fun hk ↦ ⟨(Set.toFinite S).toFinset,
      by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hk],
      Set.Finite.coe_toFinset (Set.toFinite S)⟩,
    fun ⟨s, hs, hcoe⟩ ↦ by rw [← hcoe, Set.ncard_coe_finset, hs]⟩

/-- For $0 \le k \le |V|$, `ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}` is a probability
measure. -/
theorem isProbabilityMeasure_uniformOn_ncard_eq {V : Type*} [Fintype V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}) := by
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ⟨(s : Set V), ?_⟩
  rw [Set.mem_ofPred_eq, Set.ncard_coe_finset, hs]

private lemma card_k_subsets_mem_notMem {V : Type*} [Fintype V] [DecidableEq V] {u w : V}
    (hne : u ≠ w) {k : ℕ} (hk1 : 1 ≤ k) :
    #(((Finset.univ : Finset V).powersetCard k).filter (fun s ↦ u ∈ s ∧ w ∉ s)) =
      (Fintype.card V - 2).choose (k - 1) := by
  let U : Finset V := (Finset.univ.erase u).erase w
  have hU_card : #U = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ w⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]; omega
  rw [← hU_card, ← Finset.card_powersetCard (k - 1) U]
  refine Finset.card_bij (fun s _ ↦ s.erase u)
    (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_) (fun t ht ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powersetCard_univ] at hs
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
      by rw [Finset.card_erase_of_mem hs.2.1, hs.1]⟩
    exact Finset.mem_erase.mpr ⟨fun h ↦ hs.2.2 (h ▸ (Finset.mem_erase.mp hx).2),
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩⟩
  · simp only [Finset.mem_filter] at hs₁ hs₂
    rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, heq]
  · rw [Finset.mem_powersetCard] at ht
    have hut : u ∉ t := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (ht.1 h)).2).1 rfl
    have hwt : w ∉ t := fun h ↦ (Finset.mem_erase.mp (ht.1 h)).1 rfl
    refine ⟨insert u t, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr ?_,
      Finset.mem_insert_self u t, by simp [hne.symm, hwt]⟩, Finset.erase_insert hut⟩
    rw [Finset.card_insert_of_notMem hut, ht.2]; omega

private lemma two_mul_choose_pred_div_choose {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkn : k ≤ n - 1) :
    (2 * ((n - 2).choose (k - 1) : ℝ)) / (n.choose k : ℝ) =
      (2 * (k : ℝ) * ((n - k : ℕ) : ℝ)) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
  have hid1 : n * (n - 1).choose (k - 1) = k * n.choose k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    rwa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega, mul_comm (n.choose k) k] at h
  have hid2 : (n - 1) * (n - 2).choose (k - 1) = (n - k) * (n - 1).choose (k - 1) := by
    have h3 := Nat.add_one_mul_choose_eq (n - 2) (n - k - 1)
    rw [show n - 2 + 1 = n - 1 by omega, show n - k - 1 + 1 = n - k by omega,
      show (n - 1).choose (n - k) = (n - 1).choose (k - 1) by
        rw [show n - k = n - 1 - (k - 1) by omega]; exact Nat.choose_symm (by omega),
      show (n - 2).choose (n - k - 1) = (n - 2).choose (k - 1) by
        rw [show n - k - 1 = n - 2 - (k - 1) by omega]; exact Nat.choose_symm (by omega)] at h3
    linarith
  have hprod : n * (n - 1) * (n - 2).choose (k - 1) = k * (n - k) * n.choose k := by
    calc n * (n - 1) * (n - 2).choose (k - 1)
        = (n - k) * (n * (n - 1).choose (k - 1)) := by rw [mul_assoc, hid2]; ring
      _ = k * (n - k) * n.choose k := by rw [hid1]; ring
  have hprod_r : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (k - 1) : ℝ) =
      (k : ℝ) * ((n - k : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast hprod
  have hc_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnn_pos : (0 : ℝ) < (n : ℝ) * ((n - 1 : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  rw [div_eq_div_iff hc_pos.ne' hnn_pos.ne']; linarith

/-- **Fixed-size $k$-cut expectation**: for $|V| \ge 2$ and $0 \le k \le |V|$, under
`ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}`,
$\mathbb{E}[|E_G(S, V \setminus S)|] = \frac{2 k (|V| - k)}{|V| (|V| - 1)} |E(G)|$. -/
theorem integral_ncard_edgeSet_between_compl_uniformOn_ncard_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∫ S : Set V, ((G.between S Sᶜ).edgeSet.ncard : ℝ)
        ∂(ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}) =
      (2 * (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) *
        (G.edgeSet.ncard : ℝ) := by
  classical
  let K : Finset (Set V) :=
    ((Finset.univ : Finset V).powersetCard k).image (fun s : Finset V ↦ (s : Set V))
  have hμ_eq : ProbabilityTheory.uniformOn {S : Set V | S.ncard = k} =
      ProbabilityTheory.uniformOn (K : Set (Set V)) := by rw [set_ncard_eq_coe_powersetCard]
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hemp : (G.between (∅ : Set V) (∅ : Set V)ᶜ).edgeSet = ∅ := by
      ext e; induction e with | _ u w => simp [mem_edgeSet, between_adj]
    rw [hμ_eq, show K = {∅} by ext; simp [K], Finset.integral_uniformOn_finset,
      Finset.sum_singleton, hemp, Set.ncard_empty]; simp
  · rcases eq_or_lt_of_le hk with rfl | hlt_n
    · have hKn : K = {Set.univ} := by
        ext S; simp only [K, Finset.mem_image, Finset.mem_powersetCard_univ, Finset.mem_singleton]
        exact ⟨fun ⟨s, hs, hcoe⟩ ↦ by
            rw [← hcoe, Finset.eq_univ_of_card s hs, Finset.coe_univ],
          fun h ↦ ⟨Finset.univ, Finset.card_univ, by rw [h, Finset.coe_univ]⟩⟩
      have hemp : (G.between (Set.univ : Set V) (Set.univ : Set V)ᶜ).edgeSet = ∅ := by
        ext e; induction e with | _ u w => simp [mem_edgeSet, between_adj]
      rw [hμ_eq, hKn, Finset.integral_uniformOn_finset, Finset.sum_singleton, hemp,
        Set.ncard_empty]
      simp
    · let μ : Measure (Set V) := ProbabilityTheory.uniformOn {S : Set V | S.ncard = k}
      have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOn_ncard_eq hk
      change ∫ S : Set V, ((G.between S Sᶜ).edgeSet.ncard : ℝ) ∂μ = _
      simp_rw [G.ncard_edgeSet_between_compl_eq_sum]
      rw [integral_finsetSum G.edgeFinset
        (f := fun (e : Sym2 V) (S : Set V) ↦
          {T : Set V | e ∈ (G.between T Tᶜ).edgeSet}.indicator (1 : Set V → ℝ) S)
        (fun _ _ ↦ Integrable.of_finite)]
      have hterm : ∀ e ∈ G.edgeFinset,
          (∫ S, {T : Set V | e ∈ (G.between T Tᶜ).edgeSet}.indicator
            (1 : Set V → ℝ) S ∂μ) =
            (2 * (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) /
              ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) := fun e he ↦ by
        rw [integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _)),
          show μ = ProbabilityTheory.uniformOn (K : Set (Set V)) from hμ_eq]
        induction e with | _ u w =>
          have hadj : G.Adj u w := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
          have hne : u ≠ w := G.ne_of_adj hadj
          let F (x y : V) : Finset (Set V) :=
            (((Finset.univ : Finset V).powersetCard k).filter (fun s ↦ x ∈ s ∧ y ∉ s)).image
              (fun s : Finset V ↦ (s : Set V))
          have hdisj : Disjoint (F u w) (F w u) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
            obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp h2; cases Finset.coe_injective heq
            exact (Finset.mem_filter.mp hs₁).2.2 (Finset.mem_filter.mp hs₂).2.1
          have hinter : (K : Set (Set V)) ∩
              {T : Set V | s(u, w) ∈ (G.between T Tᶜ).edgeSet} =
              ((F u w ∪ F w u : Finset (Set V)) : Set (Set V)) := by
            ext S; rw [G.cut_event_eq_union hadj]
            simp only [K, F, Finset.coe_union, Finset.coe_image, Set.mem_inter_iff, Set.mem_union,
              Set.mem_image, Finset.mem_coe, Finset.mem_powersetCard_univ, Finset.mem_filter,
              Set.mem_ofPred_eq]
            exact ⟨fun ⟨⟨s, hs, hcoe⟩, h⟩ ↦ by
                subst hcoe
                exact h.elim (fun hh ↦ .inl ⟨s, ⟨hs, hh⟩, rfl⟩)
                  (fun hh ↦ .inr ⟨s, ⟨hs, hh⟩, rfl⟩),
              fun h ↦ h.elim
                (fun ⟨s, ⟨hs, hh⟩, hcoe⟩ ↦ by
                  subst hcoe; exact ⟨⟨s, hs, rfl⟩, .inl hh⟩)
                (fun ⟨s, ⟨hs, hh⟩, hcoe⟩ ↦ by
                  subst hcoe; exact ⟨⟨s, hs, rfl⟩, .inr hh⟩)⟩
          have hc {x y : V} (hxy : x ≠ y) : #(F x y) = (Fintype.card V - 2).choose (k - 1) :=
            (Finset.card_image_of_injective _ Finset.coe_injective).trans
              (card_k_subsets_mem_notMem hxy hk_pos)
          have hK_card : #K = (Fintype.card V).choose k := by
            rw [Finset.card_image_of_injective _ Finset.coe_injective, Finset.card_powersetCard,
              Finset.card_univ]
          rw [measureReal_def, ← ProbabilityTheory.uniformOn_inter_self K.finite_toSet, hinter,
            ProbabilityTheory.uniformOn_apply_finset, Finset.inter_eq_right.mpr
              (Finset.coe_subset.mp (by rw [← hinter]; exact Set.inter_subset_left)),
            ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
            Finset.card_union_of_disjoint hdisj, hc hne, hc hne.symm, hK_card, Nat.cast_add,
            ← two_mul]
          exact two_mul_choose_pred_div_choose hV hk_pos (by omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ← G.ncard_edgeSet_eq_card_edgeFinset, mul_comm]

/-- **Existence of a large fixed-size $k$-cut** (`Set` / `ncard` form): for $|V| \ge 2$ and
$k \le |V|$, there exists $S \subseteq V$ with $|S| = k$ and
$\frac{2 k (|V| - k)}{|V| (|V| - 1)} |E(G)| \le |E_G(S, V \setminus S)|$. -/
theorem exists_ncard_eq_and_le_ncard_edgeSet_between_compl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hV : 2 ≤ Fintype.card V) {k : ℕ} (hk : k ≤ Fintype.card V) :
    ∃ S : Set V, S.ncard = k ∧
      (2 * (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
        ((G.between S Sᶜ).edgeSet.ncard : ℝ) := by
  classical
  let K : Finset (Set V) :=
    ((Finset.univ : Finset V).powersetCard k).image (fun s : Finset V ↦ (s : Set V))
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (by simpa using hk)
  obtain ⟨S₀, hS₀K, hle⟩ := exists_mem_le_integral_uniformOn_finset
    ⟨(s : Set V), Finset.mem_image.mpr ⟨s, Finset.mem_powersetCard_univ.mpr hs, rfl⟩⟩
    (fun S : Set V ↦ ((G.between S Sᶜ).edgeSet.ncard : ℝ))
  refine ⟨S₀, ?_, ?_⟩
  · have h := Finset.mem_coe.mpr hS₀K
    rwa [← set_ncard_eq_coe_powersetCard] at h
  · rwa [← set_ncard_eq_coe_powersetCard,
      G.integral_ncard_edgeSet_between_compl_uniformOn_ncard_eq hV hk] at hle

/-- **Existence of a large fixed-size $k$-cut** (`Finset` / `edgeFinset` form): for $|V| \ge 2$
and $k \le |V|$, some $S$ with $|S| = k$ satisfies $\frac{2 k (|V| - k)}{|V| (|V| - 1)} |E(G)| \le
|E_G(S, Sᶜ)|$. -/
theorem exists_card_eq_and_le_card_edgeFinset_between_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 2 ≤ Fintype.card V) {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    ∃ S : Finset V, #S = k ∧
      (2 * (k : ℝ) * ((Fintype.card V - k : ℕ) : ℝ)) /
        ((Fintype.card V : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ)) * (#G.edgeFinset : ℝ) ≤
        (#(G.between (S : Set V) (Sᶜ : Finset V)).edgeFinset : ℝ) := by
  obtain ⟨T, hT_card, hT_le⟩ := G.exists_ncard_eq_and_le_ncard_edgeSet_between_compl hV hk
  let S := (Set.toFinite T).toFinset; have hST := Set.Finite.coe_toFinset (Set.toFinite T)
  refine ⟨S, by rw [← Set.ncard_coe_finset, hST, hT_card], ?_⟩
  rwa [← (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).ncard_edgeSet_eq_card_edgeFinset,
    Finset.coe_compl, hST, ← G.ncard_edgeSet_eq_card_edgeFinset]

/-- **Erdős's balanced-cut improvement on even-order graphs** (`Set` / `ncard` form): if
$|V| = 2 m$ with $m \ge 1$, there exists $S \subseteq V$ with $|S| = |V \setminus S| = m$ and
$\frac{m}{2 m - 1} |E(G)| \le |E_G(S, V \setminus S)|$. -/
theorem exists_balanced_cut_ncard_edgeSet_ge {V : Type*} [Fintype V] (G : SimpleGraph V) {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = 2 * m) :
    ∃ S : Set V, S.ncard = m ∧ Sᶜ.ncard = m ∧
      ((m : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) * (G.edgeSet.ncard : ℝ) ≤
        ((G.between S Sᶜ).edgeSet.ncard : ℝ) := by
  obtain ⟨S, hS_card, hS_le⟩ := G.exists_ncard_eq_and_le_ncard_edgeSet_between_compl
    (by omega) (k := m) (by omega)
  refine ⟨S, hS_card, by
    rw [Set.ncard_compl S (Set.toFinite _), Nat.card_eq_fintype_card, hcard, hS_card]; omega, ?_⟩
  rw [show Fintype.card V - m = m by omega, show Fintype.card V - 1 = 2 * m - 1 by omega,
    hcard, Nat.cast_mul, Nat.cast_ofNat] at hS_le
  have hm_ne : (2 : ℝ) * (m : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  rwa [mul_div_mul_left (m : ℝ) ((2 * m - 1 : ℕ) : ℝ) hm_ne] at hS_le

/-- **Erdős's balanced-cut improvement** (`Finset` / `edgeFinset` form): if $|V| = 2 m$ ($m \ge
1$), some $S$ with $|S| = |Sᶜ| = m$ satisfies $\frac{m}{2 m - 1} |E(G)| \le |E_G(S, Sᶜ)|$. -/
theorem exists_balanced_cut_card_edgeFinset_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = 2 * m) :
    ∃ S : Finset V, #S = m ∧ #Sᶜ = m ∧
      ((m : ℝ) / ((2 * m - 1 : ℕ) : ℝ)) * (#G.edgeFinset : ℝ) ≤
        (#(G.between (S : Set V) (Sᶜ : Finset V)).edgeFinset : ℝ) := by
  obtain ⟨T, hT, hTc, hle⟩ := G.exists_balanced_cut_ncard_edgeSet_ge hm hcard
  let S := (Set.toFinite T).toFinset; have hST := Set.Finite.coe_toFinset (Set.toFinite T)
  refine ⟨S, by rw [← Set.ncard_coe_finset, hST, hT],
    by rw [← Set.ncard_coe_finset, Finset.coe_compl, hST, hTc], ?_⟩
  rwa [← (G.between (S : Set V) ((Sᶜ : Finset V) : Set V)).ncard_edgeSet_eq_card_edgeFinset,
    Finset.coe_compl, hST, ← G.ncard_edgeSet_eq_card_edgeFinset]

end ErdosMaxCut

end SimpleGraph
