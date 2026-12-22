module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.SimpleGraph.Recoloring
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases

/-!
# Three-Colorings of Rectangular Grids, Height Functions, and Median Flip Distance

This module develops the $\ell_1$ median dispersion functional `Combinatorics.Grid.l1MedianDisp`,
graph height functions `Combinatorics.Grid.IsHeightFn`, normalized rectangular-grid height
functions `Combinatorics.Grid.RectGridHeightFn`, the Cereceda--van den Heuvel--Johnson (2009)
bijection between cyclic-shift classes of proper $3$-colorings of
`Combinatorics.Grid.rectGridGraph` and `Combinatorics.Grid.RectGridHeightFn`, the height-flip
graph `Combinatorics.Grid.heightFlipGraph`, connectedness of the height-flip and
recoloring-quotient graphs, and the exact median-dispersion shortest-path distance formula
(Cereceda--van den Heuvel--Johnson 2011; Johnson et al. 2016).

## Main declarations

- `Combinatorics.Grid.l1MedianDisp`, `Combinatorics.Grid.l1MedianDisp_two_mul`,
  `Combinatorics.Grid.l1MedianDisp_two_mul_of_even`,
  `Combinatorics.Grid.l1MedianDisp_eq_sum_levelCrossing`,
  `Combinatorics.Grid.l1MedianDisp_eq_of_map_eq`,
  `Combinatorics.Grid.l1MedianDisp_triangle_diff`: the $\ell_1$ median dispersion of an integer
  function on a finite type, invariance, scaling by $2$, level-crossing decomposition, multiset
  invariance, and triangle-inequality stability.
- `Combinatorics.Grid.IsHeightFn`, `Combinatorics.Grid.RectGridHeightFn`,
  `Combinatorics.Grid.RectGridHeightFn.parity_eq_rectGridDist`,
  `Combinatorics.Grid.RectGridHeightFn.even_sub`: unit-step integer height functions on simple
  graphs, origin-normalized height functions on $m \times n$ rectangular grids, and parity
  invariance.
- `Combinatorics.Grid.colorShiftSetoid`, `Combinatorics.Grid.recoloringQuotientGraph`,
  `Combinatorics.Grid.coloringToHeightFn`, `Combinatorics.Grid.heightFnToColoring`,
  `Combinatorics.Grid.recoloringQuotientEquivHeightFn`,
  `Combinatorics.Grid.recoloringQuotientIsoHeightGraph`: cyclic-shift equivalence of proper
  $3$-colorings, the quotient recoloring graph, the explicit Cereceda--van den Heuvel--Johnson
  bijection, and the graph isomorphism onto `Combinatorics.Grid.heightFlipGraph`.
- `Combinatorics.Grid.heightFlipGraph_connected`,
  `Combinatorics.Grid.two_mul_dist_heightFlipGraph`, `Combinatorics.Grid.dist_heightFlipGraph_eq`,
  `Combinatorics.Grid.recoloringQuotientGraph_connected`,
  `Combinatorics.Grid.two_mul_dist_recoloringQuotientGraph`: connectedness and exact shortest-path
  metric formulas, together with a $3 \times 3$ distance-$8$ witness.

## References

* Chakshu Gupta, *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and
  diameter*, arXiv:2606.22614 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

section L1MedianDisp

/-- The $\ell_1$ median dispersion $\min_{K \in \mathbb{Z}} \sum_{v \in V} |\varphi(v) - K|$
of an integer-valued function $\varphi : V \to \mathbb{Z}$ on a finite type $V$. -/
noncomputable def l1MedianDisp {V : Type*} [Fintype V] (φ : V → ℤ) : ℕ :=
  sInf {d : ℕ | ∃ K : ℤ, d = ∑ v : V, (φ v - K).natAbs}

/-- Definitional expansion of `Combinatorics.Grid.l1MedianDisp`. -/
lemma l1MedianDisp_def {V : Type*} [Fintype V] (φ : V → ℤ) :
    l1MedianDisp φ = sInf {d : ℕ | ∃ K : ℤ, d = ∑ v : V, (φ v - K).natAbs} := by rfl

/-- For every integer shift $K$, `Combinatorics.Grid.l1MedianDisp` $\varphi$ is at most
$\sum_{v \in V} |\varphi(v) - K|$. -/
lemma l1MedianDisp_le {V : Type*} [Fintype V] (φ : V → ℤ) (K : ℤ) :
    l1MedianDisp φ ≤ ∑ v : V, (φ v - K).natAbs := by
  unfold l1MedianDisp; exact Nat.sInf_le ⟨K, rfl⟩

/-- There exists an integer median $K$ attaining `Combinatorics.Grid.l1MedianDisp` $\varphi$. -/
lemma exists_l1MedianDisp_eq {V : Type*} [Fintype V] (φ : V → ℤ) :
    ∃ K : ℤ, l1MedianDisp φ = ∑ v : V, (φ v - K).natAbs := by
  unfold l1MedianDisp
  exact Nat.sInf_mem (⟨_, ⟨0, rfl⟩⟩ : {d : ℕ | ∃ K : ℤ, d = ∑ v : V, (φ v - K).natAbs}.Nonempty)

/-- Constant functions have $\ell_1$ median dispersion $0$. -/
@[simp] lemma l1MedianDisp_const {V : Type*} [Fintype V] (c : ℤ) :
    l1MedianDisp (fun _ : V ↦ c) = 0 :=
  Nat.eq_zero_of_le_zero ((l1MedianDisp_le _ c).trans_eq (by simp))

/-- Adding a constant leaves `Combinatorics.Grid.l1MedianDisp` unchanged. -/
@[simp] lemma l1MedianDisp_add_const {V : Type*} [Fintype V] (φ : V → ℤ) (c : ℤ) :
    l1MedianDisp (fun v ↦ φ v + c) = l1MedianDisp φ := by
  rw [l1MedianDisp_def, l1MedianDisp_def]
  congr 1; ext d
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨K - c, hK.trans ?_⟩, fun ⟨K, hK⟩ ↦ ⟨K + c, hK.trans ?_⟩⟩
  · exact Finset.sum_congr rfl fun v _ ↦ congrArg Int.natAbs (by ring)
  · exact Finset.sum_congr rfl fun v _ ↦ congrArg Int.natAbs (by ring)

/-- Subtracting a constant leaves `Combinatorics.Grid.l1MedianDisp` unchanged. -/
@[simp] lemma l1MedianDisp_sub_const {V : Type*} [Fintype V] (φ : V → ℤ) (c : ℤ) :
    l1MedianDisp (fun v ↦ φ v - c) = l1MedianDisp φ := by
  simpa only [sub_eq_add_neg] using l1MedianDisp_add_const φ (-c)

/-- Negating a function leaves `Combinatorics.Grid.l1MedianDisp` unchanged. -/
@[simp] lemma l1MedianDisp_neg {V : Type*} [Fintype V] (φ : V → ℤ) :
    l1MedianDisp (fun v ↦ -φ v) = l1MedianDisp φ := by
  rw [l1MedianDisp_def, l1MedianDisp_def]
  congr 1; ext d
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨-K, hK.trans ?_⟩, fun ⟨K, hK⟩ ↦ ⟨-K, hK.trans ?_⟩⟩
  · exact Finset.sum_congr rfl fun v _ ↦ by
      rw [← Int.natAbs_neg]; exact congrArg Int.natAbs (by ring)
  · exact Finset.sum_congr rfl fun v _ ↦ by
      rw [← Int.natAbs_neg]; exact congrArg Int.natAbs (by ring)

private lemma sum_two_mul_natAbs_sub {V : Type*} [Fintype V] (φ : V → ℤ) (k : ℤ) :
    ∑ v : V, (2 * φ v - 2 * k).natAbs = 2 * ∑ v : V, (φ v - k).natAbs := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hmul : (2 * φ v - 2 * k).natAbs = (2 * (φ v - k)).natAbs := congrArg Int.natAbs (by ring)
  rw [hmul, Int.natAbs_mul]; rfl

/-- Doubling an integer-valued function doubles its `Combinatorics.Grid.l1MedianDisp`. -/
theorem l1MedianDisp_two_mul {V : Type*} [Fintype V] (φ : V → ℤ) :
    l1MedianDisp (fun v ↦ 2 * φ v) = 2 * l1MedianDisp φ := by
  apply le_antisymm
  · obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq φ
    exact (l1MedianDisp_le _ (2 * K)).trans_eq (by rw [sum_two_mul_natAbs_sub, hK])
  · obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq (fun v ↦ 2 * φ v)
    rcases Int.even_or_odd' K with ⟨k, rfl | rfl⟩
    · rw [hK, sum_two_mul_natAbs_sub]; exact Nat.mul_le_mul_left 2 (l1MedianDisp_le φ k)
    · have hpair : ∀ v : V,
          (2 * φ v - 2 * k).natAbs + (2 * φ v - (2 * k + 2)).natAbs =
            2 * (2 * φ v - (2 * k + 1)).natAbs := fun v ↦ by omega
      have h4 : 4 * l1MedianDisp φ ≤ 2 * l1MedianDisp (fun v ↦ 2 * φ v) := by
        calc 4 * l1MedianDisp φ = 2 * l1MedianDisp φ + 2 * l1MedianDisp φ := by ring
          _ ≤ 2 * (∑ v : V, (φ v - k).natAbs) + 2 * (∑ v : V, (φ v - (k + 1)).natAbs) :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 (l1MedianDisp_le φ k))
                (Nat.mul_le_mul_left 2 (l1MedianDisp_le φ (k + 1)))
          _ = (∑ v : V, (2 * φ v - 2 * k).natAbs) +
              (∑ v : V, (2 * φ v - (2 * k + 2)).natAbs) := by
              rw [sum_two_mul_natAbs_sub]
              congr 1
              simpa [mul_add] using (sum_two_mul_natAbs_sub φ (k + 1)).symm
          _ = ∑ v : V, ((2 * φ v - 2 * k).natAbs + (2 * φ v - (2 * k + 2)).natAbs) :=
              (Finset.sum_add_distrib).symm
          _ = ∑ v : V, 2 * (2 * φ v - (2 * k + 1)).natAbs :=
              Finset.sum_congr rfl fun v _ ↦ hpair v
          _ = 2 * l1MedianDisp (fun v ↦ 2 * φ v) := by rw [← Finset.mul_sum, hK]
      omega

/-- If $g(v)$ is everywhere even, then `Combinatorics.Grid.l1MedianDisp` $g$ equals twice
`Combinatorics.Grid.l1MedianDisp` $(v \mapsto g(v) / 2)$. -/
theorem l1MedianDisp_two_mul_of_even {V : Type*} [Fintype V] {g : V → ℤ}
    (hg : ∀ v : V, Even (g v)) :
    l1MedianDisp g = 2 * l1MedianDisp (fun v ↦ g v / 2) := by
  have heq : g = fun v ↦ 2 * (g v / 2) := funext fun v ↦ by obtain ⟨r, hr⟩ := hg v; omega
  conv_lhs => rw [heq]
  exact l1MedianDisp_two_mul (fun v ↦ g v / 2)

private lemma natAbs_sub_eq_sum_Ico (x K a b : ℤ)
    (hx : a ≤ x ∧ x ≤ b) (hK : a ≤ K ∧ K ≤ b) :
    (x - K).natAbs =
      ∑ ℓ ∈ Finset.Ico a b,
        if ℓ < K then (if x ≤ ℓ then 1 else 0) else (if ¬ x ≤ ℓ then 1 else 0) := by
  have hboole :
      (∑ ℓ ∈ Finset.Ico a b,
        if ℓ < K then (if x ≤ ℓ then 1 else 0) else (if ¬ x ≤ ℓ then 1 else 0)) =
      ((Finset.Ico a b).filter
        (fun ℓ ↦ (ℓ < K ∧ x ≤ ℓ) ∨ (K ≤ ℓ ∧ ¬ x ≤ ℓ))).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    by_cases h1 : ℓ < K <;> by_cases h2 : x ≤ ℓ <;> simp [h1, h2]
  rw [hboole]
  by_cases hxk : x ≤ K
  · have hfilt : (Finset.Ico a b).filter
        (fun ℓ ↦ (ℓ < K ∧ x ≤ ℓ) ∨ (K ≤ ℓ ∧ ¬ x ≤ ℓ)) = Finset.Ico x K := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Int.card_Ico]; omega
  · have hfilt : (Finset.Ico a b).filter
        (fun ℓ ↦ (ℓ < K ∧ x ≤ ℓ) ∨ (K ≤ ℓ ∧ ¬ x ≤ ℓ)) = Finset.Ico K x := by
      ext ℓ; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Int.card_Ico]; omega

private lemma sum_natAbs_sub_eq_sum_level {V : Type*} [Fintype V] (φ : V → ℤ)
    {a b K : ℤ} (hφ : ∀ v : V, a ≤ φ v ∧ φ v ≤ b) (hK : a ≤ K ∧ K ≤ b) :
    ∑ v : V, (φ v - K).natAbs =
      ∑ ℓ ∈ Finset.Ico a b,
        if ℓ < K then (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card
        else Fintype.card V - (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card := by
  calc ∑ v : V, (φ v - K).natAbs
      = ∑ v : V, ∑ ℓ ∈ Finset.Ico a b,
          if ℓ < K then (if φ v ≤ ℓ then 1 else 0) else (if ¬ φ v ≤ ℓ then 1 else 0) :=
        Finset.sum_congr rfl fun v _ ↦ natAbs_sub_eq_sum_Ico (φ v) K a b (hφ v) hK
    _ = ∑ ℓ ∈ Finset.Ico a b, ∑ v : V,
          if ℓ < K then (if φ v ≤ ℓ then 1 else 0) else (if ¬ φ v ≤ ℓ then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ ℓ ∈ Finset.Ico a b,
          if ℓ < K then (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card
          else Fintype.card V - (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        split_ifs with hℓ
        · rw [Finset.card_filter]
        · have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun v ↦ φ v ≤ ℓ)
          rw [Finset.card_univ] at hadd
          have hnot : (Finset.univ.filter fun v : V ↦ ¬ φ v ≤ ℓ).card =
              ∑ x : V, if ¬ φ x ≤ ℓ then 1 else 0 := Finset.card_filter _ _
          omega

/-- **Level-Crossing Cut Formula**: if $\varphi(v) \in [a, b]$ for every $v \in V$, then
`Combinatorics.Grid.l1MedianDisp` $\varphi$ equals the sum over integer thresholds
$\ell \in [a, b)$ of the smaller side of the cut $\{v \mid \varphi(v) \le \ell\}$. -/
theorem l1MedianDisp_eq_sum_levelCrossing {V : Type*} [Fintype V] (φ : V → ℤ)
    {a b : ℤ} (hφ : ∀ v : V, a ≤ φ v ∧ φ v ≤ b) :
    l1MedianDisp φ =
      ∑ ℓ ∈ Finset.Ico a b,
        min (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card
          (Fintype.card V - (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card) := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hab : a ≤ b := (hφ v₀).1.trans (hφ v₀).2
    let c : ℤ → ℕ := fun ℓ ↦ (Finset.univ.filter fun v : V ↦ φ v ≤ ℓ).card
    have hc_le : ∀ ℓ, c ℓ ≤ Fintype.card V := fun ℓ ↦
      (Finset.card_filter_le _ _).trans_eq Finset.card_univ
    apply le_antisymm
    · let T : Finset ℤ := (Finset.Icc a b).filter fun ℓ ↦ Fintype.card V ≤ 2 * c ℓ
      have hb_mem : b ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab, le_rfl⟩, by
        have hcb : c b = Fintype.card V := by
          simp [c, Finset.filter_true_of_mem fun v _ ↦ (hφ v).2]
        omega⟩
      have hT : T.Nonempty := ⟨b, hb_mem⟩
      let K : ℤ := T.min' hT
      have hKT := Finset.min'_mem T hT
      have hK_icc : a ≤ K ∧ K ≤ b := Finset.mem_Icc.mp (Finset.mem_filter.mp hKT).1
      have hK_ge : Fintype.card V ≤ 2 * c K := (Finset.mem_filter.mp hKT).2
      refine (l1MedianDisp_le φ K).trans_eq ?_
      rw [sum_natAbs_sub_eq_sum_level φ hφ hK_icc]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      obtain ⟨haℓ, hℓb⟩ := Finset.mem_Ico.mp hℓ
      have hle_card := hc_le ℓ
      split_ifs with hlt
      · have hnot : ℓ ∉ T := fun hmem ↦ (not_le_of_gt hlt) (Finset.min'_le T ℓ hmem)
        simp only [T, Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hnot
        have hlt2 := hnot ⟨haℓ, hℓb.le⟩
        dsimp only [c] at hlt2 hle_card
        exact (Nat.min_eq_left (by omega)).symm
      · have hc_mono : c K ≤ c ℓ := Finset.card_le_card fun v hv ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv.trans (not_lt.mp hlt)
        have hge2 : Fintype.card V ≤ 2 * c ℓ := hK_ge.trans (Nat.mul_le_mul_left 2 hc_mono)
        dsimp only [c] at hge2 hle_card
        exact (Nat.min_eq_right (by omega)).symm
    · obtain ⟨K₀, hK₀⟩ := exists_l1MedianDisp_eq φ
      let K : ℤ := max a (min b K₀)
      have hK_icc : a ≤ K ∧ K ≤ b := by omega
      calc ∑ ℓ ∈ Finset.Ico a b, min (c ℓ) (Fintype.card V - c ℓ)
          ≤ ∑ ℓ ∈ Finset.Ico a b, if ℓ < K then c ℓ else Fintype.card V - c ℓ :=
            Finset.sum_le_sum fun ℓ _ ↦ by
              split_ifs <;> [exact Nat.min_le_left _ _; exact Nat.min_le_right _ _]
        _ = ∑ v : V, (φ v - K).natAbs := (sum_natAbs_sub_eq_sum_level φ hφ hK_icc).symm
        _ ≤ ∑ v : V, (φ v - K₀).natAbs :=
            Finset.sum_le_sum fun v _ ↦ by have hv := hφ v; omega
        _ = l1MedianDisp φ := hK₀.symm
  · have hE : IsEmpty V := not_nonempty_iff.mp hne
    have hdisp0 : l1MedianDisp φ = 0 :=
      Nat.eq_zero_of_le_zero ((l1MedianDisp_le φ 0).trans_eq (by simp [Finset.univ_eq_empty]))
    rw [hdisp0]
    exact (Finset.sum_eq_zero fun ℓ _ ↦ by simp [Fintype.card_eq_zero, Finset.univ_eq_empty]).symm

/-- Functions inducing the same multiset of values on finite domains have equal
`Combinatorics.Grid.l1MedianDisp`. -/
theorem l1MedianDisp_eq_of_map_eq {V W : Type*} [Fintype V] [Fintype W]
    (φ : V → ℤ) (ψ : W → ℤ)
    (hmap : Multiset.map φ Finset.univ.val = Multiset.map ψ Finset.univ.val) :
    l1MedianDisp φ = l1MedianDisp ψ := by
  have hsum : ∀ K : ℤ, ∑ v : V, (φ v - K).natAbs = ∑ w : W, (ψ w - K).natAbs := fun K ↦ by
    change (Finset.univ.val.map fun v ↦ (φ v - K).natAbs).sum =
      (Finset.univ.val.map fun w ↦ (ψ w - K).natAbs).sum
    have h1 : (Finset.univ.val.map fun v ↦ (φ v - K).natAbs) =
        (Finset.univ.val.map φ).map (fun x : ℤ ↦ (x - K).natAbs) := by
      rw [Multiset.map_map]; rfl
    have h2 : (Finset.univ.val.map fun w ↦ (ψ w - K).natAbs) =
        (Finset.univ.val.map ψ).map (fun x : ℤ ↦ (x - K).natAbs) := by
      rw [Multiset.map_map]; rfl
    rw [h1, h2, hmap]
  rw [l1MedianDisp_def, l1MedianDisp_def]
  congr 1; ext d
  exact ⟨fun ⟨K, hK⟩ ↦ ⟨K, hK.trans (hsum K)⟩, fun ⟨K, hK⟩ ↦ ⟨K, hK.trans (hsum K).symm⟩⟩

/-- `Combinatorics.Grid.l1MedianDisp` $\varphi$ is bounded above by $\sum_v |\varphi(v)|$. -/
lemma l1MedianDisp_le_sum_abs {V : Type*} [Fintype V] (φ : V → ℤ) :
    l1MedianDisp φ ≤ ∑ v : V, (φ v).natAbs := by
  simpa using l1MedianDisp_le φ 0

/-- Triangle bound for `Combinatorics.Grid.l1MedianDisp` under pointwise $\ell_1$ perturbation. -/
theorem l1MedianDisp_le_add {V : Type*} [Fintype V] (φ ψ : V → ℤ) :
    l1MedianDisp φ ≤ l1MedianDisp ψ + ∑ v : V, (φ v - ψ v).natAbs := by
  obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq ψ
  calc l1MedianDisp φ ≤ ∑ v : V, (φ v - K).natAbs := l1MedianDisp_le φ K
    _ ≤ ∑ v : V, ((ψ v - K).natAbs + (φ v - ψ v).natAbs) :=
        Finset.sum_le_sum fun v _ ↦ by omega
    _ = l1MedianDisp ψ + ∑ v : V, (φ v - ψ v).natAbs := by rw [Finset.sum_add_distrib, hK]

/-- Symmetric $\ell_1$-Lipschitz stability of `Combinatorics.Grid.l1MedianDisp`. -/
theorem l1MedianDisp_triangle_diff {V : Type*} [Fintype V] (φ ψ : V → ℤ) :
    ((l1MedianDisp φ : ℤ) - l1MedianDisp ψ).natAbs ≤ ∑ v : V, (φ v - ψ v).natAbs := by
  have h1 := l1MedianDisp_le_add φ ψ
  have h2 := l1MedianDisp_le_add ψ φ
  have hsym : ∑ v : V, (ψ v - φ v).natAbs = ∑ v : V, (φ v - ψ v).natAbs :=
    Finset.sum_congr rfl fun v _ ↦ by omega
  rw [hsym] at h2
  omega

end L1MedianDisp

section GraphHeightFn

/-- An integer-valued function $h : V \to \mathbb{Z}$ on the vertices of a simple graph $G$ is a
*graph height function* (`Combinatorics.Grid.IsHeightFn` $G$ $h$) if $|h(u) - h(v)| = 1$ across
every edge $u \sim_G v$. -/
def IsHeightFn {V : Type*} (G : SimpleGraph V) (h : V → ℤ) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → (h u - h v).natAbs = 1

/-- Definitional expansion of `Combinatorics.Grid.IsHeightFn`. -/
lemma isHeightFn_def {V : Type*} (G : SimpleGraph V) (h : V → ℤ) :
    IsHeightFn G h = (∀ ⦃u v : V⦄, G.Adj u v → (h u - h v).natAbs = 1) := by rfl

/-- Characterization of `Combinatorics.Grid.IsHeightFn`. -/
@[simp, grind =] lemma isHeightFn_iff {V : Type*} {G : SimpleGraph V} {h : V → ℤ} :
    IsHeightFn G h ↔ ∀ ⦃u v : V⦄, G.Adj u v → (h u - h v).natAbs = 1 := by rfl

/-- Negating a graph height function yields a graph height function. -/
lemma IsHeightFn.neg {V : Type*} {G : SimpleGraph V} {h : V → ℤ} (hh : IsHeightFn G h) :
    IsHeightFn G (fun v ↦ -h v) := by
  rw [isHeightFn_iff] at hh ⊢; intro u v huv; have := hh huv; omega

/-- Adding a constant to a graph height function yields a graph height function. -/
lemma IsHeightFn.add_const {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) (c : ℤ) : IsHeightFn G (fun v ↦ h v + c) := by
  rw [isHeightFn_iff] at hh ⊢; intro u v huv; have := hh huv; omega

/-- Subtracting a constant from a graph height function yields a graph height function. -/
lemma IsHeightFn.sub_const {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) (c : ℤ) : IsHeightFn G (fun v ↦ h v - c) := by
  rw [isHeightFn_iff] at hh ⊢; intro u v huv; have := hh huv; omega

/-- Adjacent values of a graph height function differ by at most $1$. -/
lemma IsHeightFn.lipschitz {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) {u v : V} (huv : G.Adj u v) : (h u - h v).natAbs ≤ 1 :=
  (isHeightFn_iff.mp hh huv).le

/-- Along any walk $w$ from $u$ to $v$ in $G$, a graph height function satisfies
$|h(u) - h(v)| \le \mathrm{length}(w)$ and $h(v) - h(u) \equiv \mathrm{length}(w) \pmod 2$. -/
lemma IsHeightFn.walk_lipschitz_and_parity {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) {u v : V} (w : G.Walk u v) :
    (h u - h v).natAbs ≤ w.length ∧ Even (h v - h u - (w.length : ℤ)) := by
  induction w with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hstep := isHeightFn_iff.mp hh hadj
    obtain ⟨ih1, ⟨r, hr⟩⟩ := ih
    rw [SimpleGraph.Walk.length_cons]
    rcases (by omega : h b - h a = 1 ∨ h b - h a = -1) with hpos | hneg
    · exact ⟨by omega, ⟨r, by omega⟩⟩
    · exact ⟨by omega, ⟨r - 1, by omega⟩⟩

/-- Every graph height function is $1$-Lipschitz along walks. -/
lemma IsHeightFn.natAbs_sub_le_walk_length {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) {u v : V} (w : G.Walk u v) :
    (h u - h v).natAbs ≤ w.length :=
  (hh.walk_lipschitz_and_parity w).1

/-- On reachable vertices of $G$, every graph height function satisfies
$|h(u) - h(v)| \le \mathrm{dist}_G(u, v)$. -/
lemma IsHeightFn.natAbs_sub_le_dist {V : Type*} {G : SimpleGraph V} {h : V → ℤ}
    (hh : IsHeightFn G h) {u v : V} (huv : G.Reachable u v) :
    (h u - h v).natAbs ≤ G.dist u v := by
  obtain ⟨w, hw⟩ := huv.exists_walk_length_eq_dist
  exact (hh.natAbs_sub_le_walk_length w).trans_eq hw

end GraphHeightFn

section RectGridHeightFnSection

/-- An origin-normalized graph height function on the $m \times n$ rectangular grid graph
`Combinatorics.Grid.rectGridGraph` $m$ $n$: an integer assignment $h : \mathrm{Fin}\,m \times
\mathrm{Fin}\,n \to \mathbb{Z}$ changing by $\pm 1$ along every grid edge and vanishing at the
origin $(0, 0)$ whenever $m > 0$ and $n > 0$. -/
structure RectGridHeightFn (m n : ℕ) where
  /-- Underlying integer-valued function on grid cells. -/
  toFun : Fin m × Fin n → ℤ
  /-- Unit-step height condition along every edge of `Combinatorics.Grid.rectGridGraph`. -/
  isHeight' : IsHeightFn (rectGridGraph m n) toFun
  /-- Origin normalization at $(0, 0)$ when the grid is nonempty. -/
  origin_zero' : ∀ (hm : 0 < m) (hn : 0 < n), toFun (⟨0, hm⟩, ⟨0, hn⟩) = 0

/-- Function-like coercion from `Combinatorics.Grid.RectGridHeightFn` $m$ $n$ to
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n \to \mathbb{Z}$. -/
instance instDFunLikeRectGridHeightFn (m n : ℕ) :
    DFunLike (RectGridHeightFn m n) (Fin m × Fin n) (fun _ ↦ ℤ) where
  coe := RectGridHeightFn.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace RectGridHeightFn

/-- Coercion of a `Combinatorics.Grid.RectGridHeightFn` constructed via `mk` recovers the
underlying function. -/
@[simp, grind =] lemma coe_mk {m n : ℕ} (f : Fin m × Fin n → ℤ)
    (hf : IsHeightFn (rectGridGraph m n) f)
    (h0 : ∀ (hm : 0 < m) (hn : 0 < n), f (⟨0, hm⟩, ⟨0, hn⟩) = 0) :
    ⇑(mk f hf h0) = f := by rfl

/-- The `toFun` projection equals the function coercion. -/
lemma toFun_eq_coe {m n : ℕ} (h : RectGridHeightFn m n) : h.toFun = ⇑h := by rfl

/-- Pointwise extensionality for `Combinatorics.Grid.RectGridHeightFn`. -/
@[ext] theorem ext {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n} (H : ∀ v, h₁ v = h₂ v) :
    h₁ = h₂ :=
  DFunLike.ext h₁ h₂ H

/-- Decidable equality on `Combinatorics.Grid.RectGridHeightFn` $m$ $n$. -/
instance instDecidableEqRectGridHeightFn (m n : ℕ) : DecidableEq (RectGridHeightFn m n) :=
  fun h₁ h₂ ↦ decidable_of_iff (∀ v, h₁ v = h₂ v) DFunLike.ext_iff.symm

/-- Every `Combinatorics.Grid.RectGridHeightFn` $m$ $n$ is a graph height function on
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
lemma isHeight {m n : ℕ} (h : RectGridHeightFn m n) : IsHeightFn (rectGridGraph m n) h :=
  h.isHeight'

/-- Every `Combinatorics.Grid.RectGridHeightFn` $m$ $n$ vanishes at $(0, 0)$ when
$0 < m$ and $0 < n$. -/
@[simp, grind =] lemma origin_zero {m n : ℕ} (h : RectGridHeightFn m n)
    (hm : 0 < m) (hn : 0 < n) : h (⟨0, hm⟩, ⟨0, hn⟩) = 0 :=
  h.origin_zero' hm hn

/-- Finiteness of `Combinatorics.Grid.RectGridHeightFn` $m$ $n$: every cell value is bounded in
absolute value by $m + n$. -/
noncomputable instance instFintypeRectGridHeightFn (m n : ℕ) :
    Fintype (RectGridHeightFn m n) :=
  Fintype.ofInjective
    (fun (h : RectGridHeightFn m n) (v : Fin m × Fin n) ↦
      (⟨h v, Finset.mem_Icc.mpr (by
        have hle := h.isHeight.natAbs_sub_le_dist
          (reachable_rectGridGraph v (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩))
        rw [h.origin_zero v.1.pos v.2.pos, sub_zero, rectGridGraph_dist,
          rectGridDist_def] at hle
        simp only [Nat.cast_zero, sub_zero] at hle
        have := v.1.isLt; have := v.2.isLt; omega)⟩ :
        ↥(Finset.Icc (-(m + n : ℤ)) (m + n))))
    (fun _ _ heq ↦ ext fun v ↦ congrArg Subtype.val (congrFun heq v))

/-- Pointwise negation of a `Combinatorics.Grid.RectGridHeightFn`. -/
def neg {m n : ℕ} (h : RectGridHeightFn m n) : RectGridHeightFn m n where
  toFun v := -h v
  isHeight' := h.isHeight.neg
  origin_zero' hm hn := by simp [h.origin_zero hm hn]

/-- Negation instance on `Combinatorics.Grid.RectGridHeightFn` $m$ $n$. -/
instance instNegRectGridHeightFn (m n : ℕ) : Neg (RectGridHeightFn m n) :=
  ⟨RectGridHeightFn.neg⟩

/-- Definitional unfolding of `-h` on `Combinatorics.Grid.RectGridHeightFn`. -/
lemma neg_def {m n : ℕ} (h : RectGridHeightFn m n) : -h = h.neg := by rfl

/-- Pointwise evaluation of `-h` on `Combinatorics.Grid.RectGridHeightFn`. -/
@[simp, grind =] lemma neg_apply {m n : ℕ} (h : RectGridHeightFn m n) (v : Fin m × Fin n) :
    (-h) v = -h v := by rfl

/-- Double negation on `Combinatorics.Grid.RectGridHeightFn` is the identity. -/
@[simp, grind =] lemma neg_neg {m n : ℕ} (h : RectGridHeightFn m n) : -(-h) = h := by
  ext v; simp

/-- The standard Manhattan-gradient height function $(i, j) \mapsto i + j$ in
`Combinatorics.Grid.RectGridHeightFn` $m$ $n$. -/
def standard (m n : ℕ) : RectGridHeightFn m n where
  toFun v := (v.1 : ℤ) + v.2
  isHeight' := by
    rw [isHeightFn_iff]; intro u v huv
    rw [rectGridGraph_adj, rectGridDist_def] at huv; omega
  origin_zero' _ _ := by simp

/-- Definitional unfolding of `Combinatorics.Grid.RectGridHeightFn.standard`. -/
lemma standard_def (m n : ℕ) : (standard m n : Fin m × Fin n → ℤ) = fun v ↦ (v.1 : ℤ) + v.2 := by
  rfl

/-- Pointwise evaluation of `Combinatorics.Grid.RectGridHeightFn.standard`. -/
@[simp, grind =] lemma standard_apply {m n : ℕ} (v : Fin m × Fin n) :
    standard m n v = (v.1 : ℤ) + v.2 := by rfl

/-- Canonical inhabitant `Combinatorics.Grid.RectGridHeightFn.standard` of
`Combinatorics.Grid.RectGridHeightFn` $m$ $n$. -/
instance instInhabitedRectGridHeightFn (m n : ℕ) : Inhabited (RectGridHeightFn m n) :=
  ⟨standard m n⟩

/-- For any cell $v$ of a nonempty $m \times n$ grid, $h(v) - \mathrm{dist}((0, 0), v)$ is even. -/
theorem even_sub_rectGridDist {m n : ℕ} (h : RectGridHeightFn m n)
    (hm : 0 < m) (hn : 0 < n) (v : Fin m × Fin n) :
    Even (h v - (rectGridDist (⟨0, hm⟩, ⟨0, hn⟩) v : ℤ)) := by
  obtain ⟨w, hw⟩ := (reachable_rectGridGraph (⟨0, hm⟩, ⟨0, hn⟩) v).exists_walk_length_eq_dist
  have hpar := (h.isHeight.walk_lipschitz_and_parity w).2
  rwa [h.origin_zero hm hn, sub_zero, hw, rectGridGraph_dist] at hpar

/-- Modulo $2$, every `Combinatorics.Grid.RectGridHeightFn` equals the Manhattan distance from
$(0, 0)$. -/
theorem parity_eq_rectGridDist {m n : ℕ} (h : RectGridHeightFn m n)
    (hm : 0 < m) (hn : 0 < n) (v : Fin m × Fin n) :
    (h v : ZMod 2) = (rectGridDist (⟨0, hm⟩, ⟨0, hn⟩) v : ZMod 2) := by
  obtain ⟨k, hk⟩ := h.even_sub_rectGridDist hm hn v
  have hcast : h v = (rectGridDist (⟨0, hm⟩, ⟨0, hn⟩) v : ℤ) + 2 * k := by omega
  rw [hcast]; push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

/-- Any two origin-normalized height functions on `Combinatorics.Grid.rectGridGraph` $m$ $n$
have everywhere even pointwise difference. -/
theorem even_sub {m n : ℕ} (h h' : RectGridHeightFn m n) (v : Fin m × Fin n) :
    Even (h' v - h v) := by
  obtain ⟨k₁, hk₁⟩ := h.even_sub_rectGridDist v.1.pos v.2.pos v
  obtain ⟨k₂, hk₂⟩ := h'.even_sub_rectGridDist v.1.pos v.2.pos v
  exact ⟨k₂ - k₁, by omega⟩

end RectGridHeightFn

end RectGridHeightFnSection

section ColorShiftAndLift

/-- Cyclic-shift equivalence on proper $\mathbb{Z}/3\mathbb{Z}$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$: $c_1 \sim c_2$ iff $c_2 = c_1 + k$ for some
constant shift $k \in \mathbb{Z}/3\mathbb{Z}$. -/
def colorShiftSetoid (m n : ℕ) : Setoid ((rectGridGraph m n).Coloring (ZMod 3)) where
  r c₁ c₂ := ∃ k : ZMod 3, ∀ v : Fin m × Fin n, c₂ v = c₁ v + k
  iseqv :=
    ⟨fun _ ↦ ⟨0, fun _ ↦ (add_zero _).symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨-k, fun v ↦ by rw [hk v, add_neg_cancel_right]⟩,
      fun ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₁ + k₂, fun v ↦ by rw [hk₂ v, hk₁ v, add_assoc]⟩⟩

/-- Definitional expansion of the relation of `Combinatorics.Grid.colorShiftSetoid`. -/
lemma colorShiftSetoid_def (m n : ℕ) :
    (colorShiftSetoid m n).r =
      fun c₁ c₂ ↦ ∃ k : ZMod 3, ∀ v : Fin m × Fin n, c₂ v = c₁ v + k := by rfl

/-- Characterization of the relation of `Combinatorics.Grid.colorShiftSetoid`. -/
@[simp, grind =] lemma colorShiftSetoid_rel_iff {m n : ℕ}
    {c₁ c₂ : (rectGridGraph m n).Coloring (ZMod 3)} :
    (colorShiftSetoid m n).r c₁ c₂ ↔ ∃ k : ZMod 3, ∀ v : Fin m × Fin n, c₂ v = c₁ v + k := by
  rfl

/-- Quotient of the $3$-recoloring graph of `Combinatorics.Grid.rectGridGraph` $m$ $n$ by
`Combinatorics.Grid.colorShiftSetoid` $m$ $n$. -/
def recoloringQuotientGraph (m n : ℕ) :
    SimpleGraph (Quotient (colorShiftSetoid m n)) :=
  ((rectGridGraph m n).recoloringGraph (ZMod 3)).quotientGraph (colorShiftSetoid m n)

/-- Definitional expansion of `Combinatorics.Grid.recoloringQuotientGraph`. -/
lemma recoloringQuotientGraph_def (m n : ℕ) :
    recoloringQuotientGraph m n =
      ((rectGridGraph m n).recoloringGraph (ZMod 3)).quotientGraph (colorShiftSetoid m n) := by
  rfl

/-- Adjacency characterization for `Combinatorics.Grid.recoloringQuotientGraph`. -/
@[simp, grind =] lemma recoloringQuotientGraph_adj_iff {m n : ℕ}
    {q₁ q₂ : Quotient (colorShiftSetoid m n)} :
    (recoloringQuotientGraph m n).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ c₁ c₂ : (rectGridGraph m n).Coloring (ZMod 3),
        ((rectGridGraph m n).recoloringGraph (ZMod 3)).Adj c₁ c₂ ∧
          Quotient.mk (colorShiftSetoid m n) c₁ = q₁ ∧
          Quotient.mk (colorShiftSetoid m n) c₂ = q₂ := by rfl

private def stepDelta (a b : ZMod 3) : ℤ :=
  if b - a = 1 then 1 else if a - b = 1 then -1 else 0

private lemma stepDelta_swap (a b : ZMod 3) : stepDelta b a = -stepDelta a b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma stepDelta_add_const (a b k : ZMod 3) :
    stepDelta (a + k) (b + k) = stepDelta a b := by
  simp only [stepDelta, add_sub_add_right_eq_sub]

private lemma stepDelta_natAbs_of_ne {a b : ZMod 3} (hne : a ≠ b) :
    (stepDelta a b).natAbs = 1 := by
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

private lemma stepDelta_cast_of_ne {a b : ZMod 3} (hne : a ≠ b) :
    (stepDelta a b : ZMod 3) = b - a := by
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

private lemma stepDelta_eq_ite_of_ne {a b : ZMod 3} (hne : a ≠ b) :
    stepDelta a b = if b - a = 1 then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

private lemma stepDelta_four_cycle {a b d e : ZMod 3}
    (hab : a ≠ b) (hbd : b ≠ d) (hde : d ≠ e) (hea : e ≠ a) :
    stepDelta a b + stepDelta b d + stepDelta d e + stepDelta e a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;>
    first | exact (hab rfl).elim | exact (hbd rfl).elim | exact (hde rfl).elim |
      exact (hea rfl).elim | decide

private def gridCellColor {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    (i j : ℕ) : ZMod 3 :=
  if h : i < m ∧ j < n then c (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

private lemma gridCellColor_eq {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    {i j : ℕ} (hi : i < m) (hj : j < n) :
    gridCellColor c i j = c (⟨i, hi⟩, ⟨j, hj⟩) := by
  simp [gridCellColor, hi, hj]

private def rawHeight {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    (i j : ℕ) : ℤ :=
  (∑ r ∈ Finset.range i, stepDelta (gridCellColor c r 0) (gridCellColor c (r + 1) 0)) +
    ∑ s ∈ Finset.range j, stepDelta (gridCellColor c i s) (gridCellColor c i (s + 1))

private lemma rawHeight_horiz {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    (i j : ℕ) :
    rawHeight c i (j + 1) - rawHeight c i j =
      stepDelta (gridCellColor c i j) (gridCellColor c i (j + 1)) := by
  simp only [rawHeight, Finset.sum_range_succ]; ring

private lemma rawHeight_vert {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    {i : ℕ} (hi : i + 1 < m) :
    ∀ j : ℕ, j < n →
      rawHeight c (i + 1) j - rawHeight c i j =
        stepDelta (gridCellColor c i j) (gridCellColor c (i + 1) j)
  | 0, _ => by simp only [rawHeight, Finset.sum_range_zero, add_zero, Finset.sum_range_succ]; ring
  | j + 1, hj => by
    have hj' : j < n := Nat.lt_of_succ_lt hj
    have ih := rawHeight_vert c hi j hj'
    have h1 := rawHeight_horiz c (i + 1) j
    have h2 := rawHeight_horiz c i j
    have hi' : i < m := Nat.lt_of_succ_lt hi
    have hadj : ∀ {a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ < m) (hb₁ : b₁ < n) (ha₂ : a₂ < m) (hb₂ : b₂ < n),
        ((a₁ : ℤ) - a₂).natAbs + ((b₁ : ℤ) - b₂).natAbs = 1 →
        gridCellColor c a₁ b₁ ≠ gridCellColor c a₂ b₂ := fun ha₁ hb₁ ha₂ hb₂ hd ↦ by
      rw [gridCellColor_eq c ha₁ hb₁, gridCellColor_eq c ha₂ hb₂]
      exact c.valid (rectGridGraph_adj.mpr (by rw [rectGridDist_def]; exact hd))
    have hcyc := stepDelta_four_cycle
      (hadj hi hj' hi' hj' (by omega)) (hadj hi' hj' hi' hj (by omega))
      (hadj hi' hj hi hj (by omega)) (hadj hi hj hi hj' (by omega))
    have hswap1 := stepDelta_swap (gridCellColor c (i + 1) j) (gridCellColor c i j)
    have hswap2 := stepDelta_swap (gridCellColor c (i + 1) (j + 1)) (gridCellColor c (i + 1) j)
    have hswap3 := stepDelta_swap (gridCellColor c i (j + 1)) (gridCellColor c (i + 1) (j + 1))
    omega

private lemma rawHeight_step_of_adj {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    {u v : Fin m × Fin n} (huv : (rectGridGraph m n).Adj u v) :
    rawHeight c v.1.val v.2.val - rawHeight c u.1.val u.2.val = stepDelta (c u) (c v) := by
  rcases rectGridGraph_adj_iff_step.mp huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hv : (v.1 : ℕ) + 1 < m := h1 ▸ u.1.isLt
    have hdiff := rawHeight_vert c hv v.2.val v.2.isLt
    rw [show rawHeight c (v.1.val + 1) v.2.val = rawHeight c u.1.val u.2.val by rw [h1, h2],
      gridCellColor_eq c (by omega) v.2.isLt, gridCellColor_eq c hv v.2.isLt,
      show (⟨v.1.val + 1, hv⟩, ⟨v.2.val, v.2.isLt⟩) = u by ext <;> simp [h1, h2],
      stepDelta_swap (c u) (c v)] at hdiff
    omega
  · have hu : (u.1 : ℕ) + 1 < m := h1 ▸ v.1.isLt
    have hdiff := rawHeight_vert c hu u.2.val u.2.isLt
    rwa [show rawHeight c (u.1.val + 1) u.2.val = rawHeight c v.1.val v.2.val by rw [h1, h2],
      gridCellColor_eq c (by omega) u.2.isLt, gridCellColor_eq c hu u.2.isLt,
      show (⟨u.1.val + 1, hu⟩, ⟨u.2.val, u.2.isLt⟩) = v by ext <;> simp [h1, h2]] at hdiff
  · have hdiff := rawHeight_horiz c v.1.val v.2.val
    rw [show rawHeight c v.1.val (v.2.val + 1) = rawHeight c u.1.val u.2.val by rw [h1, h2],
      gridCellColor_eq c v.1.isLt v.2.isLt, gridCellColor_eq c v.1.isLt (h2 ▸ u.2.isLt),
      show (⟨v.1.val, v.1.isLt⟩, ⟨v.2.val + 1, h2 ▸ u.2.isLt⟩) = u by ext <;> simp [h1, h2],
      stepDelta_swap (c u) (c v)] at hdiff
    omega
  · have hdiff := rawHeight_horiz c u.1.val u.2.val
    rwa [show rawHeight c u.1.val (u.2.val + 1) = rawHeight c v.1.val v.2.val by rw [h1, h2],
      gridCellColor_eq c u.1.isLt u.2.isLt, gridCellColor_eq c u.1.isLt (h2 ▸ v.2.isLt),
      show (⟨u.1.val, u.1.isLt⟩, ⟨u.2.val + 1, h2 ▸ v.2.isLt⟩) = v by
        ext <;> simp [h1, h2]] at hdiff

/-- **Cereceda--van den Heuvel--Johnson Lift**: lift of a proper $\mathbb{Z}/3\mathbb{Z}$-coloring
$c$ of `Combinatorics.Grid.rectGridGraph` $m$ $n$ to the unique origin-normalized height function in
`Combinatorics.Grid.RectGridHeightFn` $m$ $n$ satisfying $h(v) \equiv c(v) - c(0, 0) \pmod 3$. -/
def coloringToHeightFn {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3)) :
    RectGridHeightFn m n where
  toFun v := rawHeight c v.1.val v.2.val
  isHeight' := by
    rw [isHeightFn_iff]; intro u v huv
    have hdiff := rawHeight_step_of_adj c huv
    have hnat := stepDelta_natAbs_of_ne (c.valid huv)
    omega
  origin_zero' hm hn := by simp [rawHeight]

private lemma coloringToHeightFn_step_of_adj {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (ZMod 3)) {u v : Fin m × Fin n}
    (huv : (rectGridGraph m n).Adj u v) :
    coloringToHeightFn c v - coloringToHeightFn c u = stepDelta (c u) (c v) := by
  exact rawHeight_step_of_adj c huv

/-- Definitional characterization of `Combinatorics.Grid.coloringToHeightFn`: it vanishes at
$(0, 0)$ and increments by $\pm 1$ along every grid edge according to $c(v) - c(u) \in
\mathbb{Z}/3\mathbb{Z}$. -/
theorem coloringToHeightFn_def {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    (hm : 0 < m) (hn : 0 < n) :
    coloringToHeightFn c (⟨0, hm⟩, ⟨0, hn⟩) = 0 ∧
      ∀ ⦃u v : Fin m × Fin n⦄, (rectGridGraph m n).Adj u v →
        coloringToHeightFn c v - coloringToHeightFn c u = if c v - c u = 1 then 1 else -1 :=
  ⟨(coloringToHeightFn c).origin_zero hm hn, fun _ _ huv ↦
    (coloringToHeightFn_step_of_adj c huv).trans (stepDelta_eq_ite_of_ne (c.valid huv))⟩

/-- Modulo $3$, `Combinatorics.Grid.coloringToHeightFn` $c$ agrees with $c(v) - c(0, 0)$. -/
theorem coloringToHeightFn_zmod_eq {m n : ℕ} (c : (rectGridGraph m n).Coloring (ZMod 3))
    (hm : 0 < m) (hn : 0 < n) (v : Fin m × Fin n) :
    (coloringToHeightFn c v : ZMod 3) = c v - c (⟨0, hm⟩, ⟨0, hn⟩) := by
  obtain ⟨w⟩ := preconnected_rectGridGraph m n (⟨0, hm⟩, ⟨0, hn⟩) v
  suffices ∀ {x y : Fin m × Fin n}, (rectGridGraph m n).Walk x y →
      (coloringToHeightFn c y : ZMod 3) - (coloringToHeightFn c x : ZMod 3) = c y - c x by
    have hdiff := this w
    rw [(coloringToHeightFn c).origin_zero hm hn] at hdiff
    simpa using hdiff
  intro x y p
  induction p with
  | nil => simp
  | @cons a b d hadj _ ih =>
    have hcast : ((coloringToHeightFn c b - coloringToHeightFn c a : ℤ) : ZMod 3) =
        c b - c a := by
      rw [coloringToHeightFn_step_of_adj c hadj, stepDelta_cast_of_ne (c.valid hadj)]
    have h0 : (coloringToHeightFn c b : ZMod 3) - (coloringToHeightFn c a : ZMod 3) =
        c b - c a := by simpa using hcast
    calc (coloringToHeightFn c d : ZMod 3) - (coloringToHeightFn c a : ZMod 3)
        = ((coloringToHeightFn c d : ZMod 3) - (coloringToHeightFn c b : ZMod 3)) +
            ((coloringToHeightFn c b : ZMod 3) - (coloringToHeightFn c a : ZMod 3)) := by ring
      _ = (c d - c b) + (c b - c a) := by rw [ih, h0]
      _ = c d - c a := by ring

private lemma coloringToHeightFn_zmod_sub_eq {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (ZMod 3)) (u v : Fin m × Fin n) :
    (coloringToHeightFn c v - coloringToHeightFn c u : ZMod 3) = c v - c u := by
  rw [coloringToHeightFn_zmod_eq c u.1.pos u.2.pos v,
    coloringToHeightFn_zmod_eq c u.1.pos u.2.pos u]
  ring

/-- Canonical projection from an origin-normalized grid height function $h \in
\mathrm{Combinatorics.Grid.RectGridHeightFn}$ $m$ $n$ to a proper $\mathbb{Z}/3\mathbb{Z}$-coloring
$v \mapsto h(v) \bmod 3$. -/
def heightFnToColoring {m n : ℕ} (h : RectGridHeightFn m n) :
    (rectGridGraph m n).Coloring (ZMod 3) :=
  SimpleGraph.Coloring.mk (fun v ↦ (h v : ZMod 3)) fun {u v} huv heq ↦ by
    have h1 := isHeightFn_iff.mp h.isHeight huv
    have hsub : ((h u - h v : ℤ) : ZMod 3) = 0 := by push_cast; exact sub_eq_zero.mpr heq
    rcases (by omega : h u - h v = 1 ∨ h u - h v = -1) with hp | hm
    · rw [hp] at hsub; exact absurd hsub (by decide)
    · rw [hm] at hsub; exact absurd hsub (by decide)

/-- Definitional expansion of `Combinatorics.Grid.heightFnToColoring`. -/
lemma heightFnToColoring_def {m n : ℕ} (h : RectGridHeightFn m n) :
    (heightFnToColoring h : Fin m × Fin n → ZMod 3) = fun v ↦ (h v : ZMod 3) := by rfl

/-- Evaluation of `Combinatorics.Grid.heightFnToColoring`. -/
@[simp, grind =] lemma heightFnToColoring_apply {m n : ℕ} (h : RectGridHeightFn m n)
    (v : Fin m × Fin n) : heightFnToColoring h v = (h v : ZMod 3) := by rfl

/-- Cyclic-shift equivalent $3$-colorings lift to the same
`Combinatorics.Grid.RectGridHeightFn`. -/
theorem coloringToHeightFn_eq_of_equiv {m n : ℕ}
    {c₁ c₂ : (rectGridGraph m n).Coloring (ZMod 3)} (h : (colorShiftSetoid m n).r c₁ c₂) :
    coloringToHeightFn c₁ = coloringToHeightFn c₂ := by
  rw [colorShiftSetoid_rel_iff] at h
  obtain ⟨k, hk⟩ := h
  ext v
  change rawHeight c₁ v.1.val v.2.val = rawHeight c₂ v.1.val v.2.val
  simp only [rawHeight]
  have hstep : ∀ a₁ b₁ a₂ b₂ : ℕ, a₁ < m → b₁ < n → a₂ < m → b₂ < n →
      stepDelta (gridCellColor c₂ a₁ b₁) (gridCellColor c₂ a₂ b₂) =
        stepDelta (gridCellColor c₁ a₁ b₁) (gridCellColor c₁ a₂ b₂) :=
    fun a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ↦ by
      rw [gridCellColor_eq c₂ ha₁ hb₁, gridCellColor_eq c₂ ha₂ hb₂,
        gridCellColor_eq c₁ ha₁ hb₁, gridCellColor_eq c₁ ha₂ hb₂, hk, hk, stepDelta_add_const]
  congr 1
  · exact Finset.sum_congr rfl fun r hr ↦ (hstep r 0 (r + 1) 0
      (Nat.lt_trans (Finset.mem_range.mp hr) v.1.isLt) v.2.pos
      (by have := Finset.mem_range.mp hr; have := v.1.isLt; omega) v.2.pos).symm
  · exact Finset.sum_congr rfl fun s hs ↦ (hstep v.1.val s v.1.val (s + 1) v.1.isLt
      (Nat.lt_trans (Finset.mem_range.mp hs) v.2.isLt) v.1.isLt
      (by have := Finset.mem_range.mp hs; have := v.2.isLt; omega)).symm

/-- Two $3$-colorings have equal `Combinatorics.Grid.coloringToHeightFn` lifts if and only if
they differ by a constant shift in `ZMod 3`. -/
theorem coloringToHeightFn_eq_iff {m n : ℕ}
    {c₁ c₂ : (rectGridGraph m n).Coloring (ZMod 3)} :
    coloringToHeightFn c₁ = coloringToHeightFn c₂ ↔ (colorShiftSetoid m n).r c₁ c₂ := by
  refine ⟨fun heq ↦ ?_, coloringToHeightFn_eq_of_equiv⟩
  rw [colorShiftSetoid_rel_iff]
  by_cases hpos : 0 < m ∧ 0 < n
  · obtain ⟨hm, hn⟩ := hpos
    refine ⟨c₂ (⟨0, hm⟩, ⟨0, hn⟩) - c₁ (⟨0, hm⟩, ⟨0, hn⟩), fun v ↦ ?_⟩
    have h1 := coloringToHeightFn_zmod_eq c₁ hm hn v
    have h2 := coloringToHeightFn_zmod_eq c₂ hm hn v
    rw [heq] at h1
    have hdiff := h1.symm.trans h2
    calc c₂ v = (c₂ v - c₂ (⟨0, hm⟩, ⟨0, hn⟩)) + c₂ (⟨0, hm⟩, ⟨0, hn⟩) := by ring
      _ = (c₁ v - c₁ (⟨0, hm⟩, ⟨0, hn⟩)) + c₂ (⟨0, hm⟩, ⟨0, hn⟩) := by rw [← hdiff]
      _ = c₁ v + (c₂ (⟨0, hm⟩, ⟨0, hn⟩) - c₁ (⟨0, hm⟩, ⟨0, hn⟩)) := by ring
  · exact ⟨0, fun v ↦ False.elim (hpos ⟨v.1.pos, v.2.pos⟩)⟩

/-- Lifting `Combinatorics.Grid.heightFnToColoring` $h$ recovers $h$. -/
@[simp, grind =] theorem coloringToHeightFn_heightFnToColoring {m n : ℕ}
    (h : RectGridHeightFn m n) :
    coloringToHeightFn (heightFnToColoring h) = h := by
  ext v
  have hstep : ∀ {a b : Fin m × Fin n}, (rectGridGraph m n).Adj a b →
      stepDelta (heightFnToColoring h a) (heightFnToColoring h b) = h b - h a := by
    intro a b hab
    have ha := isHeightFn_iff.mp h.isHeight hab
    rcases (by omega : h b - h a = 1 ∨ h b - h a = -1) with hpos | hneg
    · have hc : heightFnToColoring h b - heightFnToColoring h a = 1 := by
        simp only [heightFnToColoring_apply, ← Int.cast_sub, hpos]; rfl
      rw [hpos, stepDelta, ite_eq_left_iff.mpr fun hne ↦ absurd hc hne]
    · have hc1 : heightFnToColoring h b - heightFnToColoring h a ≠ 1 := by
        simp only [heightFnToColoring_apply, ← Int.cast_sub, hneg]
        decide
      have hc2 : heightFnToColoring h a - heightFnToColoring h b = 1 := by
        have hba : h a - h b = 1 := by omega
        simp only [heightFnToColoring_apply, ← Int.cast_sub, hba]; rfl
      rw [hneg, stepDelta, ite_eq_right_iff.mpr fun heq ↦ absurd heq hc1,
        ite_eq_left_iff.mpr fun hne ↦ absurd hc2 hne]
  have h00 : coloringToHeightFn (heightFnToColoring h) (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) =
      h (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) := by
    rw [(coloringToHeightFn _).origin_zero v.1.pos v.2.pos, h.origin_zero v.1.pos v.2.pos]
  obtain ⟨w⟩ := preconnected_rectGridGraph m n (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) v
  suffices ∀ {x y : Fin m × Fin n}, (rectGridGraph m n).Walk x y →
      coloringToHeightFn (heightFnToColoring h) y -
        coloringToHeightFn (heightFnToColoring h) x = h y - h x by
    have hdiff := this w; omega
  intro x y p
  induction p with
  | nil => simp
  | @cons a b _ hadj _ ih =>
    have hab := coloringToHeightFn_step_of_adj (heightFnToColoring h) hadj
    rw [hstep hadj] at hab; omega

/-- Projecting `Combinatorics.Grid.coloringToHeightFn` $c$ back to a
$\mathbb{Z}/3\mathbb{Z}$-coloring gives a coloring cyclic-shift equivalent to $c$. -/
theorem heightFnToColoring_coloringToHeightFn_equiv {m n : ℕ}
    (c : (rectGridGraph m n).Coloring (ZMod 3)) :
    (colorShiftSetoid m n).r (heightFnToColoring (coloringToHeightFn c)) c :=
  coloringToHeightFn_eq_iff.mp (coloringToHeightFn_heightFnToColoring (coloringToHeightFn c))

/-- The Cereceda--van den Heuvel--Johnson bijection between cyclic-shift classes of proper
$3$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$ and
`Combinatorics.Grid.RectGridHeightFn` $m$ $n$. -/
def recoloringQuotientEquivHeightFn (m n : ℕ) :
    Quotient (colorShiftSetoid m n) ≃ RectGridHeightFn m n where
  toFun := Quotient.lift coloringToHeightFn fun _ _ h ↦ coloringToHeightFn_eq_of_equiv h
  invFun h := Quotient.mk (colorShiftSetoid m n) (heightFnToColoring h)
  left_inv q := by
    obtain ⟨c, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound (heightFnToColoring_coloringToHeightFn_equiv c)
  right_inv h := coloringToHeightFn_heightFnToColoring h

/-- Definitional expansion of `Combinatorics.Grid.recoloringQuotientEquivHeightFn`. -/
lemma recoloringQuotientEquivHeightFn_def (m n : ℕ) :
    (recoloringQuotientEquivHeightFn m n : Quotient (colorShiftSetoid m n) → RectGridHeightFn m n) =
      Quotient.lift coloringToHeightFn fun _ _ h ↦ coloringToHeightFn_eq_of_equiv h := by
  rfl

/-- Forward evaluation of `Combinatorics.Grid.recoloringQuotientEquivHeightFn` on a quotient
class. -/
@[simp, grind =] lemma recoloringQuotientEquivHeightFn_apply (m n : ℕ)
    (c : (rectGridGraph m n).Coloring (ZMod 3)) :
    recoloringQuotientEquivHeightFn m n (Quotient.mk (colorShiftSetoid m n) c) =
      coloringToHeightFn c := by rfl

/-- Inverse evaluation of `Combinatorics.Grid.recoloringQuotientEquivHeightFn`. -/
@[simp, grind =] lemma recoloringQuotientEquivHeightFn_symm_apply (m n : ℕ)
    (h : RectGridHeightFn m n) :
    (recoloringQuotientEquivHeightFn m n).symm h =
      Quotient.mk (colorShiftSetoid m n) (heightFnToColoring h) := by rfl

end ColorShiftAndLift

section HeightFlipGraphSection

/-- The *height-flip graph* on `Combinatorics.Grid.RectGridHeightFn` $m$ $n$: two distinct
origin-normalized height functions $h_1 \ne h_2$ are adjacent if and only if they agree up to a
constant integer shift $s \in \mathbb{Z}$ away from a single grid cell $v$. -/
def heightFlipGraph (m n : ℕ) : SimpleGraph (RectGridHeightFn m n) where
  Adj h₁ h₂ := h₁ ≠ h₂ ∧ ∃ v : Fin m × Fin n, ∃ s : ℤ,
    ∀ w : Fin m × Fin n, w ≠ v → h₂ w + s = h₁ w
  symm := ⟨fun _ _ ⟨hne, v, s, hs⟩ ↦
    ⟨hne.symm, v, -s, fun w hw ↦ by have h := hs w hw; omega⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `Combinatorics.Grid.heightFlipGraph`. -/
lemma heightFlipGraph_def (m n : ℕ) :
    (heightFlipGraph m n).Adj =
      fun h₁ h₂ ↦ h₁ ≠ h₂ ∧ ∃ v : Fin m × Fin n, ∃ s : ℤ,
        ∀ w : Fin m × Fin n, w ≠ v → h₂ w + s = h₁ w := by rfl

/-- Adjacency characterization for `Combinatorics.Grid.heightFlipGraph`. -/
@[simp, grind =] lemma heightFlipGraph_adj {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n} :
    (heightFlipGraph m n).Adj h₁ h₂ ↔
      h₁ ≠ h₂ ∧ ∃ v : Fin m × Fin n, ∃ s : ℤ,
        ∀ w : Fin m × Fin n, w ≠ v → h₂ w + s = h₁ w := by rfl

/-- Decidability of adjacency in `Combinatorics.Grid.heightFlipGraph`. -/
instance instDecidableRelHeightFlipGraphAdj (m n : ℕ) :
    DecidableRel (heightFlipGraph m n).Adj := fun h₁ h₂ ↦
  decidable_of_iff
    (h₁ ≠ h₂ ∧ ∃ v : Fin m × Fin n, ∀ w₁ : Fin m × Fin n, w₁ ≠ v →
      ∀ w₂ : Fin m × Fin n, w₂ ≠ v → h₁ w₁ - h₂ w₁ = h₁ w₂ - h₂ w₂)
    (by
      rw [heightFlipGraph_adj]
      refine and_congr_right fun _ ↦ exists_congr fun v ↦
        ⟨fun H ↦ ?_, fun ⟨s, hs⟩ w₁ hw₁ w₂ hw₂ ↦ by
          have h1 := hs w₁ hw₁; have h2 := hs w₂ hw₂; omega⟩
      classical
      by_cases hex : ∃ w₀ : Fin m × Fin n, w₀ ≠ v
      · obtain ⟨w₀, hw₀⟩ := hex
        exact ⟨h₁ w₀ - h₂ w₀, fun w hw ↦ by have heq := H w hw w₀ hw₀; omega⟩
      · push Not at hex
        exact ⟨0, fun w hw ↦ absurd (hex w) hw⟩)

private lemma heightFlipGraph_neg_adj {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n} :
    (heightFlipGraph m n).Adj (-h₁) (-h₂) ↔ (heightFlipGraph m n).Adj h₁ h₂ := by
  simp only [heightFlipGraph_adj, RectGridHeightFn.neg_apply]
  refine and_congr
    ⟨fun h heq ↦ h (congrArg Neg.neg heq), fun h heq ↦ h (by simpa using congrArg Neg.neg heq)⟩
    (exists_congr fun v ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨-s, fun w hw ↦ by have := hs w hw; omega⟩,
      fun ⟨s, hs⟩ ↦ ⟨-s, fun w hw ↦ by have := hs w hw; omega⟩⟩)

private lemma eq_of_zmod3_and_two_bound {a b : ℤ}
    (ha : a.natAbs ≤ 2) (hea : Even a)
    (hb : b.natAbs ≤ 2) (heb : Even b)
    (hmod : (a : ZMod 3) = (b : ZMod 3)) : a = b := by
  have hdvd : (3 : ℤ) ∣ a - b :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 3).mp (by push_cast; exact sub_eq_zero.mpr hmod)
  obtain ⟨k, hk⟩ := hdvd
  obtain ⟨ra, hra⟩ := hea
  obtain ⟨rb, hrb⟩ := heb
  omega

/-- Graph isomorphism between the quotient $3$-recoloring graph
`Combinatorics.Grid.recoloringQuotientGraph` $m$ $n$ and the height-flip graph
`Combinatorics.Grid.heightFlipGraph` $m$ $n$. -/
def recoloringQuotientIsoHeightGraph (m n : ℕ) :
    recoloringQuotientGraph m n ≃g heightFlipGraph m n where
  toEquiv := recoloringQuotientEquivHeightFn m n
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨c₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨c₂, rfl⟩ := Quotient.exists_rep q₂
    simp only [recoloringQuotientEquivHeightFn_apply, heightFlipGraph_adj,
      recoloringQuotientGraph_adj_iff]
    constructor
    · rintro ⟨hne, v, s, hs⟩
      have hqne : Quotient.mk (colorShiftSetoid m n) c₁ ≠
          Quotient.mk (colorShiftSetoid m n) c₂ := fun heq ↦
        hne (congrArg (recoloringQuotientEquivHeightFn m n) heq)
      refine ⟨hqne, ?_⟩
      let h₁ := coloringToHeightFn c₁
      let h₂ := coloringToHeightFn c₂
      let d₁ : (rectGridGraph m n).Coloring (ZMod 3) := heightFnToColoring h₁
      let d₂ : (rectGridGraph m n).Coloring (ZMod 3) :=
        SimpleGraph.Coloring.mk (fun w ↦ heightFnToColoring h₂ w + (s : ZMod 3)) fun {a b} hab h ↦
          (heightFnToColoring h₂).valid hab (add_right_cancel h)
      have hd₁ : Quotient.mk (colorShiftSetoid m n) d₁ =
          Quotient.mk (colorShiftSetoid m n) c₁ :=
        Quotient.sound (heightFnToColoring_coloringToHeightFn_equiv c₁)
      have hd₂ : Quotient.mk (colorShiftSetoid m n) d₂ =
          Quotient.mk (colorShiftSetoid m n) c₂ := by
        have hrel1 : (colorShiftSetoid m n).r d₂ (heightFnToColoring h₂) :=
          colorShiftSetoid_rel_iff.mpr ⟨-(s : ZMod 3), fun w ↦ by
            change heightFnToColoring h₂ w =
              (heightFnToColoring h₂ w + (s : ZMod 3)) + -(s : ZMod 3)
            ring⟩
        exact Quotient.sound
          ((colorShiftSetoid m n).iseqv.trans hrel1
            (heightFnToColoring_coloringToHeightFn_equiv c₂))
      have hdne : d₁ ≠ d₂ := fun heq ↦ hqne (hd₁.symm.trans ((congrArg _ heq).trans hd₂))
      refine ⟨d₁, d₂, SimpleGraph.recoloringGraph_adj.mpr ⟨hdne, v, fun w hw ↦ ?_⟩, hd₁, hd₂⟩
      change heightFnToColoring h₁ w = heightFnToColoring h₂ w + (s : ZMod 3)
      simp only [heightFnToColoring_apply]
      have hcast : ((h₂ w + s : ℤ) : ZMod 3) = (h₁ w : ZMod 3) := congrArg Int.cast (hs w hw)
      push_cast at hcast
      exact hcast.symm
    · rintro ⟨hne, c₁', c₂', hadj, hc₁, hc₂⟩
      have hne' : coloringToHeightFn c₁ ≠ coloringToHeightFn c₂ := fun heq ↦
        hne ((recoloringQuotientEquivHeightFn m n).injective heq)
      have h₁ : coloringToHeightFn c₁ = coloringToHeightFn c₁' :=
        coloringToHeightFn_eq_of_equiv ((colorShiftSetoid m n).symm (Quotient.exact hc₁))
      have h₂ : coloringToHeightFn c₂ = coloringToHeightFn c₂' :=
        coloringToHeightFn_eq_of_equiv ((colorShiftSetoid m n).symm (Quotient.exact hc₂))
      rw [h₁, h₂]
      refine ⟨h₁ ▸ h₂ ▸ hne', ?_⟩
      obtain ⟨_, v, hagree⟩ := SimpleGraph.recoloringGraph_adj.mp hadj
      refine ⟨v, ?_⟩
      by_cases hadj_ex : ∃ u₀ : Fin m × Fin n, (rectGridGraph m n).Adj v u₀
      · obtain ⟨u₀, hu₀⟩ := hadj_ex
        let s : ℤ := coloringToHeightFn c₁' u₀ - coloringToHeightFn c₂' u₀
        have hadj_const : ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u →
            coloringToHeightFn c₁' u - coloringToHeightFn c₂' u = s := fun u hu ↦ by
          have ha1 := isHeightFn_iff.mp (coloringToHeightFn c₁').isHeight hu.symm
          have hb1 := isHeightFn_iff.mp (coloringToHeightFn c₁').isHeight hu₀.symm
          have ha2 := isHeightFn_iff.mp (coloringToHeightFn c₂').isHeight hu.symm
          have hb2 := isHeightFn_iff.mp (coloringToHeightFn c₂').isHeight hu₀.symm
          have hmod1 : ((coloringToHeightFn c₁' u - coloringToHeightFn c₁' u₀ : ℤ) : ZMod 3) =
              ((coloringToHeightFn c₂' u - coloringToHeightFn c₂' u₀ : ℤ) : ZMod 3) := by
            push_cast
            rw [coloringToHeightFn_zmod_sub_eq c₁' u₀ u,
              coloringToHeightFn_zmod_sub_eq c₂' u₀ u, hagree u hu.ne', hagree u₀ hu₀.ne']
          have hpar : ∀ f : RectGridHeightFn m n,
              (f u - f v).natAbs = 1 → (f u₀ - f v).natAbs = 1 → Even (f u - f u₀) :=
            fun f hf1 hf2 ↦ by
              rcases (by omega : f u - f v = 1 ∨ f u - f v = -1) with _ | _ <;>
                rcases (by omega : f u₀ - f v = 1 ∨ f u₀ - f v = -1) with _ | _
              · exact ⟨0, by omega⟩
              · exact ⟨1, by omega⟩
              · exact ⟨-1, by omega⟩
              · exact ⟨0, by omega⟩
          have heq_diff := eq_of_zmod3_and_two_bound (by omega)
            (hpar (coloringToHeightFn c₁') ha1 hb1) (by omega)
            (hpar (coloringToHeightFn c₂') ha2 hb2) hmod1
          omega
        let F : Fin m × Fin n → ℤ := fun x ↦
          if x = v then s else coloringToHeightFn c₁' x - coloringToHeightFn c₂' x
        have hF_edge : ∀ {x y : Fin m × Fin n}, (rectGridGraph m n).Adj x y → F x = F y := by
          intro x y hxy
          by_cases hx : x = v
          · rw [hx]; simp only [F, ↓reduceIte, hx ▸ hxy.ne']; exact (hadj_const y (hx ▸ hxy)).symm
          · by_cases hy : y = v
            · rw [hy]; simp only [F, ↓reduceIte, hx]; exact hadj_const x (hy ▸ hxy.symm)
            · simp only [F, hx, hy, ↓reduceIte]
              have h1 := coloringToHeightFn_step_of_adj c₁' hxy
              have h2 := coloringToHeightFn_step_of_adj c₂' hxy
              rw [hagree x hx, hagree y hy] at h1
              omega
        refine ⟨s, fun w hw ↦ ?_⟩
        obtain ⟨p⟩ := preconnected_rectGridGraph m n u₀ w
        have hwalk : ∀ {a b : Fin m × Fin n}, (rectGridGraph m n).Walk a b → F a = F b := by
          intro a b q
          induction q with
          | nil => rfl
          | cons hadj_ab _ ih => exact (hF_edge hadj_ab).trans ih
        have hFw := (hwalk p).symm.trans (by simp [F, s] : F u₀ = s)
        simp only [F, hw, ↓reduceIte] at hFw
        omega
      · push Not at hadj_ex
        refine ⟨0, fun w hw ↦ ?_⟩
        obtain ⟨p⟩ := preconnected_rectGridGraph m n v w
        cases p with
        | nil => exact absurd rfl hw
        | cons hadj_vw _ => exact False.elim (hadj_ex _ hadj_vw)

/-- Definitional expansion of `Combinatorics.Grid.recoloringQuotientIsoHeightGraph`. -/
lemma recoloringQuotientIsoHeightGraph_def (m n : ℕ) :
    (recoloringQuotientIsoHeightGraph m n).toEquiv = recoloringQuotientEquivHeightFn m n := by rfl

/-- Forward evaluation of `Combinatorics.Grid.recoloringQuotientIsoHeightGraph`. -/
@[simp, grind =] lemma recoloringQuotientIsoHeightGraph_apply (m n : ℕ)
    (q : Quotient (colorShiftSetoid m n)) :
    recoloringQuotientIsoHeightGraph m n q = recoloringQuotientEquivHeightFn m n q := by rfl

/-- Inverse evaluation of `Combinatorics.Grid.recoloringQuotientIsoHeightGraph`. -/
@[simp, grind =] lemma recoloringQuotientIsoHeightGraph_symm_apply (m n : ℕ)
    (h : RectGridHeightFn m n) :
    (recoloringQuotientIsoHeightGraph m n).symm h =
      (recoloringQuotientEquivHeightFn m n).symm h := by rfl

private lemma heightFlipGraph_adj_natAbs_eq_two {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n}
    (hne : h₁ ≠ h₂) {v : Fin m × Fin n} {s : ℤ} (hs : ∀ w ≠ v, h₂ w + s = h₁ w) :
    (h₂ v + s - h₁ v).natAbs = 2 := by
  have hne_v : h₂ v + s ≠ h₁ v := by
    intro heq
    have hall : ∀ w : Fin m × Fin n, h₂ w + s = h₁ w := fun w ↦
      if hw : w = v then hw ▸ heq else hs w hw
    have hs0 : s = 0 := by
      have h0 := hall (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩)
      rw [h₁.origin_zero v.1.pos v.2.pos, h₂.origin_zero v.1.pos v.2.pos] at h0; omega
    exact hne (RectGridHeightFn.ext fun w ↦ by have := hall w; omega)
  have hex_adj : ∃ u : Fin m × Fin n, (rectGridGraph m n).Adj v u := by
    by_contra hno
    push Not at hno
    have hv_uniq : ∀ w : Fin m × Fin n, w = v := fun w ↦ by
      obtain ⟨p⟩ := preconnected_rectGridGraph m n v w
      cases p with
      | nil => rfl
      | cons hadj _ => exact False.elim (hno _ hadj)
    have h0v : (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩) = v := hv_uniq _
    exact hne (RectGridHeightFn.ext fun w ↦ by
      rw [hv_uniq w, ← h0v, h₁.origin_zero v.1.pos v.2.pos, h₂.origin_zero v.1.pos v.2.pos])
  obtain ⟨u, hu⟩ := hex_adj
  have hsu := hs u hu.ne'
  have ha1 := isHeightFn_iff.mp h₁.isHeight hu
  have ha2 := isHeightFn_iff.mp h₂.isHeight hu
  omega

private lemma l1MedianDisp_sub_step_le {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n}
    (hadj : (heightFlipGraph m n).Adj h₁ h₂) (h' : RectGridHeightFn m n) :
    l1MedianDisp (fun w ↦ h' w - h₁ w) ≤ l1MedianDisp (fun w ↦ h' w - h₂ w) + 2 := by
  obtain ⟨hne, v, s, hs⟩ := heightFlipGraph_adj.mp hadj
  have h2 := heightFlipGraph_adj_natAbs_eq_two hne hs
  rw [(l1MedianDisp_sub_const (fun w ↦ h' w - h₂ w) s).symm]
  refine (l1MedianDisp_le_add (fun w ↦ h' w - h₁ w) (fun w ↦ h' w - h₂ w - s)).trans_eq
    (congrArg _ ?_)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
  have hsum0 : ∑ w ∈ Finset.univ.erase v, ((h' w - h₁ w) - (h' w - h₂ w - s)).natAbs = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by
      have hsw := hs w (Finset.ne_of_mem_erase hw)
      have heq : (h' w - h₁ w) - (h' w - h₂ w - s) = 0 := by omega
      rw [heq]; rfl
  rw [hsum0, add_zero, show (h' v - h₁ v) - (h' v - h₂ v - s) = h₂ v + s - h₁ v by ring, h2]

private lemma l1MedianDisp_sub_le_two_mul_walk {m n : ℕ} {h₁ h₂ : RectGridHeightFn m n}
    (p : (heightFlipGraph m n).Walk h₁ h₂) :
    l1MedianDisp (fun w ↦ h₂ w - h₁ w) ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons _ _ c hadj _ ih =>
    have hstep := l1MedianDisp_sub_step_le hadj c
    rw [SimpleGraph.Walk.length_cons]
    omega

private lemma exists_heightFlipGraph_adj_of_pos {m n : ℕ} (h h' : RectGridHeightFn m n)
    (hne : h ≠ h') (K : ℤ) (hKeven : Even K)
    (hKdisp : l1MedianDisp (fun w ↦ h' w - h w) = ∑ w, (h' w - (h w + K)).natAbs)
    (w₁ : Fin m × Fin n)
    (hw₁ : h' w₁ - (h w₁ + K) =
      ((Finset.univ.sup (fun w ↦ (h' w - (h w + K)).natAbs) : ℕ) : ℤ)) :
    ∃ h₁ : RectGridHeightFn m n, (heightFlipGraph m n).Adj h h₁ ∧
      l1MedianDisp (fun w ↦ h' w - h₁ w) + 2 ≤ l1MedianDisp (fun w ↦ h' w - h w) := by
  let M : ℕ := Finset.univ.sup (fun w ↦ (h' w - (h w + K)).natAbs)
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have hle1 : M ≤ 1 := by omega
    have hall0 : ∀ w : Fin m × Fin n, h' w = h w + K := fun w ↦ by
      have hle := (Finset.le_sup (f := fun w ↦ (h' w - (h w + K)).natAbs)
        (Finset.mem_univ w)).trans hle1
      obtain ⟨r1, hr1⟩ := h.even_sub h' w
      obtain ⟨r2, hr2⟩ := hKeven
      omega
    have hK0 : K = 0 := by
      have h0 := hall0 (⟨0, w₁.1.pos⟩, ⟨0, w₁.2.pos⟩)
      rw [h.origin_zero w₁.1.pos w₁.2.pos, h'.origin_zero w₁.1.pos w₁.2.pos] at h0; omega
    exact hne (RectGridHeightFn.ext fun w ↦ by have := hall0 w; omega)
  let A : Finset (Fin m × Fin n) := Finset.univ.filter fun w ↦ h' w - (h w + K) = (M : ℤ)
  obtain ⟨v, hvA, hvmin⟩ := Finset.exists_min_image A (fun w ↦ h w + K)
    ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁⟩⟩
  have hv_eq : h' v - (h v + K) = (M : ℤ) := (Finset.mem_filter.mp hvA).2
  have hadj_up : ∀ u : Fin m × Fin n, (rectGridGraph m n).Adj v u → h u = h v + 1 := fun u huv ↦ by
    have hhu := isHeightFn_iff.mp h.isHeight huv
    have hhu' := isHeightFn_iff.mp h'.isHeight huv
    rcases (by omega : h u = h v + 1 ∨ h u = h v - 1) with hpos | hneg
    · exact hpos
    · exfalso
      rcases (by omega : h' u = h' v + 1 ∨ h' u = h' v - 1) with hpos' | hneg'
      · have hle := Finset.le_sup (f := fun w ↦ (h' w - (h w + K)).natAbs) (Finset.mem_univ u)
        change (h' u - (h u + K)).natAbs ≤ M at hle; omega
      · have hle := hvmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩); omega
  let f : Fin m × Fin n → ℤ := fun w ↦ if w = v then h v + 2 else h w
  have hf_height : IsHeightFn (rectGridGraph m n) f := by
    rw [isHeightFn_iff]; intro a b hab
    by_cases ha : a = v
    · rw [ha]
      have hb : b ≠ v := (ha ▸ hab).ne'
      simp only [f, ↓reduceIte, hb, hadj_up b (ha ▸ hab)]; omega
    · by_cases hb : b = v
      · rw [hb]; simp only [f, ↓reduceIte, ha, hadj_up a (hb ▸ hab.symm)]; omega
      · simp only [f, ha, hb, ↓reduceIte]; exact isHeightFn_iff.mp h.isHeight hab
  let o : Fin m × Fin n := (⟨0, v.1.pos⟩, ⟨0, v.2.pos⟩)
  let h₁ : RectGridHeightFn m n :=
    ⟨fun w ↦ f w - f o, hf_height.sub_const (f o), fun hm hn ↦ by
      have ho : (⟨0, hm⟩, ⟨0, hn⟩) = o := rfl
      rw [ho, sub_self]⟩
  have hdisp : l1MedianDisp (fun w ↦ h' w - h₁ w) + 2 ≤ l1MedianDisp (fun w ↦ h' w - h w) := by
    have hle := l1MedianDisp_le (fun w ↦ h' w - h₁ w) (K + f o)
    have hsum1 : ∑ w : Fin m × Fin n, ((h' w - h₁ w) - (K + f o)).natAbs =
        ∑ w : Fin m × Fin n, (h' w - (f w + K)).natAbs :=
      Finset.sum_congr rfl fun w _ ↦ congrArg Int.natAbs (by simp [h₁]; ring)
    rw [hsum1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hle
    have hsum2 := hKdisp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hsum2
    have hrest : ∑ w ∈ Finset.univ.erase v, (h' w - (f w + K)).natAbs =
        ∑ w ∈ Finset.univ.erase v, (h' w - (h w + K)).natAbs :=
      Finset.sum_congr rfl fun w hw ↦ by simp [f, Finset.ne_of_mem_erase hw]
    rw [hrest] at hle
    have hv1 : (h' v - (f v + K)).natAbs + 2 = (h' v - (h v + K)).natAbs := by
      simp only [f, ↓reduceIte]; omega
    omega
  exact ⟨h₁, heightFlipGraph_adj.mpr ⟨fun heq ↦ by rw [← heq] at hdisp; omega,
    v, f o, fun w hw ↦ by simp only [h₁, RectGridHeightFn.coe_mk, f, hw, ↓reduceIte]; ring⟩, hdisp⟩

private lemma exists_heightFlipGraph_adj_disp_le {m n : ℕ} (h h' : RectGridHeightFn m n)
    (hne : h ≠ h') :
    ∃ h₁ : RectGridHeightFn m n, (heightFlipGraph m n).Adj h h₁ ∧
      l1MedianDisp (fun w ↦ h' w - h₁ w) + 2 ≤ l1MedianDisp (fun w ↦ h' w - h w) := by
  have hev_fn : ∀ w : Fin m × Fin n, Even (h' w - h w) := h.even_sub h'
  have htwo := l1MedianDisp_two_mul_of_even hev_fn
  obtain ⟨k, hk⟩ := exists_l1MedianDisp_eq (fun w ↦ (h' w - h w) / 2)
  let K : ℤ := 2 * k
  have hKdisp : l1MedianDisp (fun w ↦ h' w - h w) = ∑ w, (h' w - (h w + K)).natAbs := by
    rw [htwo, hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    obtain ⟨r, hr⟩ := hev_fn w
    have heq : (h' w - (h w + K)).natAbs = (2 * ((h' w - h w) / 2 - k)).natAbs :=
      congrArg Int.natAbs (by omega)
    rw [heq, Int.natAbs_mul]; rfl
  have hex_ne : ∃ x : Fin m × Fin n, h x ≠ h' x := by
    by_contra hno; push Not at hno; exact hne (RectGridHeightFn.ext hno)
  obtain ⟨x, _⟩ := hex_ne
  let M : ℕ := Finset.univ.sup (fun w ↦ (h' w - (h w + K)).natAbs)
  obtain ⟨w₁, _, hw₁⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨x, Finset.mem_univ x⟩
    (fun w ↦ (h' w - (h w + K)).natAbs)
  rcases Int.natAbs_eq (h' w₁ - (h w₁ + K)) with hpos | hneg
  · exact exists_heightFlipGraph_adj_of_pos h h' hne K ⟨k, by omega⟩ hKdisp w₁
      (hpos.trans (congrArg Int.ofNat hw₁.symm))
  · have hKdisp_neg : l1MedianDisp (fun w ↦ (-h') w - (-h) w) =
        ∑ w, ((-h') w - ((-h) w + (-K))).natAbs := by
      have hlhs : l1MedianDisp (fun w ↦ (-h') w - (-h) w) = l1MedianDisp (fun w ↦ h' w - h w) := by
        have heq : (fun w ↦ (-h') w - (-h) w) = fun w ↦ -(h' w - h w) :=
          funext fun w ↦ by simp only [RectGridHeightFn.neg_apply]; ring
        rw [heq, l1MedianDisp_neg]
      rw [hlhs, hKdisp]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Int.natAbs_neg]
      exact congrArg Int.natAbs (by simp only [RectGridHeightFn.neg_apply]; ring)
    have hsup_neg : Finset.univ.sup (fun w ↦ ((-h') w - ((-h) w + (-K))).natAbs) = M :=
      Finset.sup_congr rfl fun w _ ↦ by
        rw [← Int.natAbs_neg]
        exact congrArg Int.natAbs (by simp only [RectGridHeightFn.neg_apply]; ring)
    have hw₁' : (-h') w₁ - ((-h) w₁ + (-K)) =
        ((Finset.univ.sup (fun w ↦ ((-h') w - ((-h) w + (-K))).natAbs) : ℕ) : ℤ) := by
      rw [hsup_neg]; simp only [RectGridHeightFn.neg_apply]; omega
    have hne_neg : -h ≠ -h' := fun heq ↦ hne (by simpa using congrArg Neg.neg heq)
    obtain ⟨ht1, hadj_neg, hdisp_neg⟩ :=
      exists_heightFlipGraph_adj_of_pos (-h) (-h') hne_neg (-K) ⟨-k, by omega⟩
        hKdisp_neg w₁ hw₁'
    refine ⟨-ht1, heightFlipGraph_neg_adj.mp (by simpa using hadj_neg), ?_⟩
    have h1 : l1MedianDisp (fun w ↦ h' w - (-ht1) w) =
        l1MedianDisp (fun w ↦ (-h') w - ht1 w) := by
      have heq : (fun w ↦ (-h') w - ht1 w) = fun w ↦ -(h' w - (-ht1) w) :=
        funext fun w ↦ by simp only [RectGridHeightFn.neg_apply]; ring
      rw [heq, l1MedianDisp_neg]
    have h2 : l1MedianDisp (fun w ↦ h' w - h w) =
        l1MedianDisp (fun w ↦ (-h') w - (-h) w) := by
      have heq : (fun w ↦ (-h') w - (-h) w) = fun w ↦ -(h' w - h w) :=
        funext fun w ↦ by simp only [RectGridHeightFn.neg_apply]; ring
      rw [heq, l1MedianDisp_neg]
    rw [h1, h2]; exact hdisp_neg

private lemma exists_walk_heightFlipGraph_two_mul_le {m n : ℕ} :
    ∀ (d : ℕ) (h h' : RectGridHeightFn m n),
      l1MedianDisp (fun v ↦ h' v - h v) ≤ d →
      ∃ p : (heightFlipGraph m n).Walk h h', 2 * p.length ≤ l1MedianDisp (fun v ↦ h' v - h v)
  | 0, h, h', hd => by
    have hdisp0 : l1MedianDisp (fun v ↦ h' v - h v) = 0 := by omega
    by_cases heq : h = h'
    · subst heq; exact ⟨.nil, by simp⟩
    · obtain ⟨_, _, hdrop⟩ := exists_heightFlipGraph_adj_disp_le h h' heq; omega
  | d + 1, h, h', hd => by
    by_cases heq : h = h'
    · subst heq; exact ⟨.nil, by simp⟩
    · obtain ⟨h₁, hadj, hdrop⟩ := exists_heightFlipGraph_adj_disp_le h h' heq
      obtain ⟨q, hq⟩ := exists_walk_heightFlipGraph_two_mul_le d h₁ h' (by omega)
      refine ⟨.cons hadj q, ?_⟩
      rw [SimpleGraph.Walk.length_cons]; omega

/-- **Connectedness of the Height-Flip Graph** (Cereceda--van den Heuvel--Johnson 2011): for all
$m, n \in \mathbb{N}$, `Combinatorics.Grid.heightFlipGraph` $m$ $n$ is connected. -/
theorem heightFlipGraph_connected (m n : ℕ) : (heightFlipGraph m n).Connected := by
  refine ⟨fun h h' ↦ ?_⟩
  obtain ⟨p, _⟩ := exists_walk_heightFlipGraph_two_mul_le _ h h' le_rfl
  exact ⟨p⟩

/-- For any $h, h' \in \mathrm{Combinatorics.Grid.RectGridHeightFn}$ $m$ $n$, the $\ell_1$ median
dispersion of $h' - h$ is even. -/
theorem even_l1MedianDisp_sub {m n : ℕ} (h h' : RectGridHeightFn m n) :
    Even (l1MedianDisp (fun v ↦ h' v - h v)) := by
  rw [l1MedianDisp_two_mul_of_even (h.even_sub h')]
  exact ⟨l1MedianDisp (fun v ↦ (h' v - h v) / 2), by ring⟩

/-- **Exact Shortest-Path Height-Flip Distance** (Johnson et al. 2016): twice the shortest-path
distance between $h$ and $h'$ in `Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals
`Combinatorics.Grid.l1MedianDisp` $(v \mapsto h'(v) - h(v))$. -/
theorem two_mul_dist_heightFlipGraph {m n : ℕ} (h h' : RectGridHeightFn m n) :
    2 * (heightFlipGraph m n).dist h h' = l1MedianDisp (fun v ↦ h' v - h v) := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := exists_walk_heightFlipGraph_two_mul_le _ h h' le_rfl
    exact (Nat.mul_le_mul_left 2 (SimpleGraph.dist_le p)).trans hp
  · obtain ⟨p, hp⟩ := ((heightFlipGraph_connected m n) h h').exists_walk_length_eq_dist
    simpa [hp] using l1MedianDisp_sub_le_two_mul_walk p

/-- Shortest-path distance in `Combinatorics.Grid.heightFlipGraph` $m$ $n$ equals half the
$\ell_1$ median dispersion of $h' - h$. -/
theorem dist_heightFlipGraph_eq {m n : ℕ} (h h' : RectGridHeightFn m n) :
    (heightFlipGraph m n).dist h h' = l1MedianDisp (fun v ↦ h' v - h v) / 2 := by
  have h2 := two_mul_dist_heightFlipGraph h h'
  omega

/-- **Connectedness of the $3$-Recoloring Quotient Graph**: for all $m, n \in \mathbb{N}$,
`Combinatorics.Grid.recoloringQuotientGraph` $m$ $n$ is connected. -/
theorem recoloringQuotientGraph_connected (m n : ℕ) : (recoloringQuotientGraph m n).Connected :=
  (recoloringQuotientIsoHeightGraph m n).connected_iff.mpr (heightFlipGraph_connected m n)

/-- **Exact Shortest-Path Quotient Recoloring Distance**: twice the shortest-path distance between
cyclic-shift classes $q, q'$ in `Combinatorics.Grid.recoloringQuotientGraph` $m$ $n$ equals the
$\ell_1$ median dispersion of the difference of their height-function lifts. -/
theorem two_mul_dist_recoloringQuotientGraph {m n : ℕ}
    (q q' : Quotient (colorShiftSetoid m n)) :
    2 * (recoloringQuotientGraph m n).dist q q' =
      l1MedianDisp (fun v ↦
        recoloringQuotientEquivHeightFn m n q' v - recoloringQuotientEquivHeightFn m n q v) := by
  rw [← (recoloringQuotientIsoHeightGraph m n).dist_eq q q',
    recoloringQuotientIsoHeightGraph_apply, recoloringQuotientIsoHeightGraph_apply]
  exact two_mul_dist_heightFlipGraph _ _

/-- Shortest-path distance in `Combinatorics.Grid.recoloringQuotientGraph` $m$ $n$ equals half the
$\ell_1$ median dispersion of the lifted height difference. -/
theorem dist_recoloringQuotientGraph_eq {m n : ℕ}
    (q q' : Quotient (colorShiftSetoid m n)) :
    (recoloringQuotientGraph m n).dist q q' =
      l1MedianDisp (fun v ↦
        recoloringQuotientEquivHeightFn m n q' v -
          recoloringQuotientEquivHeightFn m n q v) / 2 := by
  have h2 := two_mul_dist_recoloringQuotientGraph q q'
  omega

end HeightFlipGraphSection

section ConcreteWitness

private lemma l1MedianDisp_standard_three_three :
    l1MedianDisp (fun v : Fin 3 × Fin 3 ↦ RectGridHeightFn.standard 3 3 v) = 8 := by
  apply le_antisymm
  · refine (l1MedianDisp_le _ 2).trans_eq ?_
    simp only [RectGridHeightFn.standard_apply]
    decide
  · obtain ⟨K, hK⟩ := exists_l1MedianDisp_eq (fun v : Fin 3 × Fin 3 ↦
      RectGridHeightFn.standard 3 3 v)
    rw [hK, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, RectGridHeightFn.standard_apply,
      Fin.coe_ofNat_eq_mod, Fin.val_succ, Nat.zero_mod, Nat.cast_zero, Nat.cast_add]
    omega

/-- Concrete $3 \times 3$ non-degenerate witness: the standard Manhattan-gradient height function
$(i, j) \mapsto i + j$ and its negation $-(i + j)$ in `Combinatorics.Grid.RectGridHeightFn` $3$ $3$
have difference $\ell_1$ median dispersion $16$ and exact height-flip distance $8$. -/
theorem dist_heightFlipGraph_standard_neg_three_three :
    l1MedianDisp (fun v : Fin 3 × Fin 3 ↦
        (-RectGridHeightFn.standard 3 3) v - RectGridHeightFn.standard 3 3 v) = 16 ∧
      (heightFlipGraph 3 3).dist (RectGridHeightFn.standard 3 3)
        (-RectGridHeightFn.standard 3 3) = 8 := by
  have hdisp :
      l1MedianDisp (fun v : Fin 3 × Fin 3 ↦
        (-RectGridHeightFn.standard 3 3) v - RectGridHeightFn.standard 3 3 v) = 16 := by
    have heq : (fun v : Fin 3 × Fin 3 ↦
        (-RectGridHeightFn.standard 3 3) v - RectGridHeightFn.standard 3 3 v) =
        fun v : Fin 3 × Fin 3 ↦ -(2 * RectGridHeightFn.standard 3 3 v) := by
      funext v; simp only [RectGridHeightFn.neg_apply]; ring
    rw [heq, l1MedianDisp_neg, l1MedianDisp_two_mul, l1MedianDisp_standard_three_three]
  refine ⟨hdisp, ?_⟩
  rw [dist_heightFlipGraph_eq, hdisp]

/-- Concrete $3 \times 3$ quotient-recoloring witness: the cyclic-shift classes of the standard
gradient coloring and its negation in `Combinatorics.Grid.recoloringQuotientGraph` $3$ $3$ have
exact distance $8$. -/
theorem dist_recoloringQuotientGraph_standard_neg_three_three :
    (recoloringQuotientGraph 3 3).dist
        (Quotient.mk (colorShiftSetoid 3 3) (heightFnToColoring (RectGridHeightFn.standard 3 3)))
        (Quotient.mk (colorShiftSetoid 3 3)
          (heightFnToColoring (-RectGridHeightFn.standard 3 3))) = 8 := by
  rw [dist_recoloringQuotientGraph_eq]
  simp only [recoloringQuotientEquivHeightFn_apply, coloringToHeightFn_heightFnToColoring]
  rw [dist_heightFlipGraph_standard_neg_three_three.1]

end ConcreteWitness

end Combinatorics.Grid
