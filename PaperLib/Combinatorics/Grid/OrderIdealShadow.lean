module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Order.UpperLower.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat

import Mathlib.Tactic.FinCases

/-!
# Grid Order Ideals, Simplicial Order, and the Slowest-Chain Conjecture

This module develops lower sets (order ideals) on the finite $m \times n$ grid poset
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, the vertex-isoperimetric shadow profile
`Combinatorics.Grid.orderIdealShadowMin` in `Combinatorics.Grid.rectGridGraph`, the simplicial
total order and initial segments, $\nu$-chains and chain dispersion, the antidiagonal chain, the
Slowest-Chain Conjecture, unconditional base cases ($n = 1$ and $2 \times 2$), and the
wide-orientation failure of simplicial initial-segment optimality on $G_{3,4}$.

## Main declarations

- **Grid order ideals & shadow profile**: `Combinatorics.Grid.IsGridOrderIdeal`,
  `Combinatorics.Grid.isGridOrderIdeal_closedNeighborFinset`,
  `Combinatorics.Grid.orderIdealShadowMin`, `Combinatorics.Grid.exists_orderIdealShadowMin_eq`,
  `Combinatorics.Grid.orderIdealShadowMin_mono`.
- **Simplicial order & initial segments**: `Combinatorics.Grid.simplicialLT`,
  `Combinatorics.Grid.simplicialRank`, `Combinatorics.Grid.simplicialRank_lt_iff`,
  `Combinatorics.Grid.simplicialInitialSegment`,
  `Combinatorics.Grid.card_simplicialInitialSegment`,
  `Combinatorics.Grid.isGridOrderIdeal_simplicialInitialSegment`.
- **$\nu$-chains & Slowest-Chain Conjecture**: `Combinatorics.Grid.IsNuChain`,
  `Combinatorics.Grid.chainDisp`, `Combinatorics.Grid.chainDisp_eq_sum_Icc`,
  `Combinatorics.Grid.IsNuChain.chainDisp_eq_sum_Icc`,
  `Combinatorics.Grid.antidiagonalChain`, `Combinatorics.Grid.isNuChain_antidiagonalChain`,
  `Combinatorics.Grid.SlowestChainConjectureFor`, `Combinatorics.Grid.SlowestChainConjecture`.
- **Base cases & counterexample**: `Combinatorics.Grid.slowestChainConjectureFor_one_right`,
  `Combinatorics.Grid.slowestChainConjectureFor_two_two`,
  `Combinatorics.Grid.exists_orderIdeal_shadow_lt_simplicialInitialSegment_three_four`,
  `Combinatorics.Grid.orderIdealShadowMin_lt_simplicialInitialSegment_three_four`.

## References

* Chakshu Gupta, *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and
  diameter*, arXiv:2606.22614 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Combinatorics.Grid

section GridOrderIdeals

/-- A subset $A \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ is a *grid order ideal* if it
is a lower set under the componentwise product order. -/
def IsGridOrderIdeal {m n : ℕ} (A : Finset (Fin m × Fin n)) : Prop :=
  IsLowerSet (A : Set (Fin m × Fin n))

/-- Definitional unfolding of `Combinatorics.Grid.IsGridOrderIdeal`. -/
lemma isGridOrderIdeal_def {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    IsGridOrderIdeal A ↔ IsLowerSet (A : Set (Fin m × Fin n)) := Iff.rfl

/-- Elementwise characterization of `Combinatorics.Grid.IsGridOrderIdeal`. -/
lemma isGridOrderIdeal_iff {m n : ℕ} (A : Finset (Fin m × Fin n)) :
    IsGridOrderIdeal A ↔ ∀ ⦃u v : Fin m × Fin n⦄, u ≤ v → v ∈ A → u ∈ A :=
  ⟨fun h _ _ huv hv ↦ h huv hv, fun h _ _ huv hv ↦ h huv hv⟩

/-- Downward-closure membership dot-helper for `Combinatorics.Grid.IsGridOrderIdeal`. -/
lemma IsGridOrderIdeal.mem_of_le {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (hA : IsGridOrderIdeal A) {u v : Fin m × Fin n} (huv : u ≤ v) (hv : v ∈ A) : u ∈ A :=
  hA huv hv

/-- The empty finset is a grid order ideal. -/
lemma isGridOrderIdeal_empty (m n : ℕ) : IsGridOrderIdeal (∅ : Finset (Fin m × Fin n)) := by
  rw [isGridOrderIdeal_iff]
  intro _ _ _ hv
  exact False.elim (Finset.notMem_empty _ hv)

/-- The full grid `Finset.univ` is a grid order ideal. -/
lemma isGridOrderIdeal_univ (m n : ℕ) :
    IsGridOrderIdeal (Finset.univ : Finset (Fin m × Fin n)) := by
  rw [isGridOrderIdeal_iff]
  intro u _ _ _
  exact Finset.mem_univ u

/-- The closed neighborhood of a grid order ideal in `Combinatorics.Grid.rectGridGraph` is again
a grid order ideal. -/
theorem isGridOrderIdeal_closedNeighborFinset {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (hA : IsGridOrderIdeal A) :
    IsGridOrderIdeal ((rectGridGraph m n).finsetClosedNeighborFinset A) := by
  rw [isGridOrderIdeal_iff]
  intro u v huv hv
  rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hv ⊢
  have ⟨h1, h2⟩ := huv
  have hu1 : (u.1 : ℕ) ≤ v.1 := h1
  have hu2 : (u.2 : ℕ) ≤ v.2 := h2
  rcases hv with hvA | ⟨w, hwA, hadj⟩
  · exact Or.inl (hA.mem_of_le huv hvA)
  · rw [rectGridGraph_adj_iff] at hadj
    rcases hadj with ⟨hw1, hw2 | hw2⟩ | ⟨hw2, hw1 | hw1⟩
    · have hw1' : (w.1 : ℕ) = v.1 := congrArg Fin.val hw1
      by_cases hle : (u.2 : ℕ) ≤ w.2
      · exact Or.inl (hA.mem_of_le (u := u) (v := w)
          ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr hle⟩ hwA)
      · refine Or.inr ⟨(u.1, w.2),
          hA.mem_of_le (u := (u.1, w.2)) (v := w)
            ⟨Fin.le_iff_val_le_val.mpr (by dsimp only; omega), le_rfl⟩ hwA,
          rectGridGraph_adj_iff.mpr (Or.inl ⟨rfl, Or.inl (by dsimp only; omega)⟩)⟩
    · have hw1' : (w.1 : ℕ) = v.1 := congrArg Fin.val hw1
      exact Or.inl (hA.mem_of_le (u := u) (v := w)
        ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩ hwA)
    · have hw2' : (w.2 : ℕ) = v.2 := congrArg Fin.val hw2
      by_cases hle : (u.1 : ℕ) ≤ w.1
      · exact Or.inl (hA.mem_of_le (u := u) (v := w)
          ⟨Fin.le_iff_val_le_val.mpr hle, Fin.le_iff_val_le_val.mpr (by omega)⟩ hwA)
      · refine Or.inr ⟨(w.1, u.2),
          hA.mem_of_le (u := (w.1, u.2)) (v := w)
            ⟨le_rfl, Fin.le_iff_val_le_val.mpr (by dsimp only; omega)⟩ hwA,
          rectGridGraph_adj_iff.mpr (Or.inr ⟨rfl, Or.inl (by dsimp only; omega)⟩)⟩
    · have hw2' : (w.2 : ℕ) = v.2 := congrArg Fin.val hw2
      exact Or.inl (hA.mem_of_le (u := u) (v := w)
        ⟨Fin.le_iff_val_le_val.mpr (by omega), Fin.le_iff_val_le_val.mpr (by omega)⟩ hwA)

private lemma card_le_card_finsetClosedNeighborFinset {m n : ℕ}
    (A : Finset (Fin m × Fin n)) :
    A.card ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card :=
  Finset.card_le_card fun _ hu ↦
    (SimpleGraph.mem_finsetClosedNeighborFinset (rectGridGraph m n) A _).mpr (Or.inl hu)

private lemma finsetClosedNeighborFinset_mono {m n : ℕ} {A B : Finset (Fin m × Fin n)}
    (hAB : A ⊆ B) :
    (rectGridGraph m n).finsetClosedNeighborFinset A ⊆
      (rectGridGraph m n).finsetClosedNeighborFinset B := by
  intro u hu
  rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu ⊢
  exact hu.elim (fun h ↦ Or.inl (hAB h)) fun ⟨v, hv, hadj⟩ ↦ Or.inr ⟨v, hAB hv, hadj⟩

private lemma exists_erase_isGridOrderIdeal {m n : ℕ} {A : Finset (Fin m × Fin n)}
    (hA : IsGridOrderIdeal A) (hne : A.Nonempty) :
    ∃ u ∈ A, IsGridOrderIdeal (A.erase u) ∧ (A.erase u).card + 1 = A.card := by
  obtain ⟨u, huA, humax⟩ := Finset.exists_max_image A (fun p ↦ (p.1 : ℕ) + p.2) hne
  refine ⟨u, huA, ?_, Finset.card_erase_add_one huA⟩
  rw [isGridOrderIdeal_iff]
  intro x y hxy hy
  rw [Finset.mem_erase] at hy ⊢
  refine ⟨?_, hA.mem_of_le hxy hy.2⟩
  intro hxu
  subst hxu
  have hle := humax y hy.2
  have h1' : (x.1 : ℕ) ≤ y.1 := hxy.1
  have h2' : (x.2 : ℕ) ≤ y.2 := hxy.2
  exact hy.1 (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma exists_subset_isGridOrderIdeal_card_sub {m n : ℕ} :
    ∀ k (A : Finset (Fin m × Fin n)), IsGridOrderIdeal A → k ≤ A.card →
      ∃ B ⊆ A, IsGridOrderIdeal B ∧ B.card = A.card - k
  | 0, A, hA, _ => ⟨A, Finset.Subset.rfl, hA, by simp⟩
  | k + 1, A, hA, hk => by
    obtain ⟨B, hBA, hB, hcard⟩ :=
      exists_subset_isGridOrderIdeal_card_sub k A hA (Nat.le_of_succ_le hk)
    obtain ⟨u, _, hBu, hcardu⟩ :=
      exists_erase_isGridOrderIdeal hB (Finset.card_pos.mp (by omega))
    exact ⟨B.erase u, (Finset.erase_subset u B).trans hBA, hBu, by omega⟩

/-- The minimum closed-neighborhood cardinality $\nu_{m, n}(s)$ over all grid order ideals
$A \subseteq \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ of cardinality $s$. Returns $0$ when
$s > m \cdot n$. -/
noncomputable def orderIdealShadowMin (m n s : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ A : Finset (Fin m × Fin n),
    IsGridOrderIdeal A ∧ A.card = s ∧
      ((rectGridGraph m n).finsetClosedNeighborFinset A).card = k}

/-- Definitional unfolding of `Combinatorics.Grid.orderIdealShadowMin`. -/
lemma orderIdealShadowMin_def (m n s : ℕ) :
    orderIdealShadowMin m n s =
      sInf {k : ℕ | ∃ A : Finset (Fin m × Fin n),
        IsGridOrderIdeal A ∧ A.card = s ∧
          ((rectGridGraph m n).finsetClosedNeighborFinset A).card = k} := (rfl)

/-- Any grid order ideal $A$ provides an upper bound on
`Combinatorics.Grid.orderIdealShadowMin` at `A.card`. -/
lemma orderIdealShadowMin_le {m n : ℕ} {A : Finset (Fin m × Fin n)} (hA : IsGridOrderIdeal A) :
    orderIdealShadowMin m n A.card ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card :=
  Nat.sInf_le ⟨A, hA, rfl, rfl⟩

/-- For every $s \le m \cdot n$, there exists a grid order ideal $A$ of cardinality $s$ attaining
`Combinatorics.Grid.orderIdealShadowMin` $m$ $n$ $s$. -/
theorem exists_orderIdealShadowMin_eq {m n s : ℕ} (hs : s ≤ m * n) :
    ∃ A : Finset (Fin m × Fin n), IsGridOrderIdeal A ∧ A.card = s ∧
      ((rectGridGraph m n).finsetClosedNeighborFinset A).card = orderIdealShadowMin m n s := by
  have huniv : (Finset.univ : Finset (Fin m × Fin n)).card = m * n := by simp
  obtain ⟨A₀, _, hA₀, hcard₀⟩ := exists_subset_isGridOrderIdeal_card_sub
    (m * n - s) (Finset.univ : Finset (Fin m × Fin n)) (isGridOrderIdeal_univ m n) (by omega)
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ A : Finset (Fin m × Fin n),
      IsGridOrderIdeal A ∧ A.card = s ∧
        ((rectGridGraph m n).finsetClosedNeighborFinset A).card = k})
    ⟨((rectGridGraph m n).finsetClosedNeighborFinset A₀).card, A₀, hA₀, by omega, rfl⟩

/-- Lower bound criterion for `Combinatorics.Grid.orderIdealShadowMin` $m$ $n$ $s$ when
$s \le m \cdot n$. -/
lemma le_orderIdealShadowMin {m n s k : ℕ} (hs : s ≤ m * n)
    (h : ∀ A : Finset (Fin m × Fin n), IsGridOrderIdeal A → A.card = s →
      k ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card) :
    k ≤ orderIdealShadowMin m n s := by
  obtain ⟨A, hA, hcard, heq⟩ := exists_orderIdealShadowMin_eq hs
  exact heq ▸ h A hA hcard

/-- The minimum order-ideal shadow at size $0$ is $0$. -/
lemma orderIdealShadowMin_zero (m n : ℕ) : orderIdealShadowMin m n 0 = 0 := by
  have h := orderIdealShadowMin_le (isGridOrderIdeal_empty m n)
  simp only [Finset.card_empty, SimpleGraph.finsetClosedNeighborFinset_empty] at h
  exact Nat.eq_zero_of_le_zero h

/-- The minimum order-ideal shadow at full size $m \cdot n$ is $m \cdot n$. -/
lemma orderIdealShadowMin_mul (m n : ℕ) : orderIdealShadowMin m n (m * n) = m * n := by
  apply le_antisymm
  · have h := orderIdealShadowMin_le (isGridOrderIdeal_univ m n)
    have hcard : (Finset.univ : Finset (Fin m × Fin n)).card = m * n := by simp
    have hle : ((rectGridGraph m n).finsetClosedNeighborFinset Finset.univ).card ≤ m * n := by
      simpa [hcard] using Finset.card_le_univ
        ((rectGridGraph m n).finsetClosedNeighborFinset (Finset.univ : Finset (Fin m × Fin n)))
    exact (hcard ▸ h).trans hle
  · exact le_orderIdealShadowMin le_rfl fun A _ hcard ↦
      hcard ▸ card_le_card_finsetClosedNeighborFinset A

/-- Every minimum order-ideal shadow is bounded above by $m \cdot n$. -/
lemma orderIdealShadowMin_le_mul (m n s : ℕ) : orderIdealShadowMin m n s ≤ m * n := by
  by_cases hs : s ≤ m * n
  · obtain ⟨A, _, _, heq⟩ := exists_orderIdealShadowMin_eq hs
    simpa [heq] using Finset.card_le_univ ((rectGridGraph m n).finsetClosedNeighborFinset A)
  · have hemp : {k : ℕ | ∃ A : Finset (Fin m × Fin n),
        IsGridOrderIdeal A ∧ A.card = s ∧
          ((rectGridGraph m n).finsetClosedNeighborFinset A).card = k} = ∅ := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro A ⟨_, hcard, _⟩
      have hle : A.card ≤ m * n := by simpa using Finset.card_le_univ A
      omega
    rw [orderIdealShadowMin_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- For $s \le m \cdot n$, the shadow size is at least $s$. -/
lemma self_le_orderIdealShadowMin {m n s : ℕ} (hs : s ≤ m * n) :
    s ≤ orderIdealShadowMin m n s :=
  le_orderIdealShadowMin hs fun A _ hcard ↦ hcard ▸ card_le_card_finsetClosedNeighborFinset A

/-- Monotonicity of `Combinatorics.Grid.orderIdealShadowMin` in the size parameter on
$[0, m \cdot n]$. -/
theorem orderIdealShadowMin_mono {m n s₁ s₂ : ℕ} (h₁₂ : s₁ ≤ s₂) (h₂ : s₂ ≤ m * n) :
    orderIdealShadowMin m n s₁ ≤ orderIdealShadowMin m n s₂ := by
  obtain ⟨A, hA, hcardA, heqA⟩ := exists_orderIdealShadowMin_eq h₂
  obtain ⟨B, hBA, hB, hcardB⟩ :=
    exists_subset_isGridOrderIdeal_card_sub (s₂ - s₁) A hA (by omega)
  have hBcard : B.card = s₁ := by omega
  calc
    orderIdealShadowMin m n s₁
        ≤ ((rectGridGraph m n).finsetClosedNeighborFinset B).card :=
      hBcard ▸ orderIdealShadowMin_le hB
    _ ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card :=
      Finset.card_le_card (finsetClosedNeighborFinset_mono hBA)
    _ = orderIdealShadowMin m n s₂ := heqA

end GridOrderIdeals

section SimplicialOrder

/-- Strict simplicial total order on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$: cells are ordered
first by increasing antidiagonal level $u_1 + u_2$, and within equal level by increasing first
coordinate $u_1$. -/
def simplicialLT {m n : ℕ} (u v : Fin m × Fin n) : Prop :=
  (u.1 : ℕ) + u.2 < (v.1 : ℕ) + v.2 ∨
    ((u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 ∧ (u.1 : ℕ) < v.1)

/-- Definitional unfolding of `Combinatorics.Grid.simplicialLT`. -/
lemma simplicialLT_def {m n : ℕ} (u v : Fin m × Fin n) :
    simplicialLT u v ↔
      (u.1 : ℕ) + u.2 < (v.1 : ℕ) + v.2 ∨
        ((u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 ∧ (u.1 : ℕ) < v.1) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.simplicialLT`. -/
lemma simplicialLT_iff {m n : ℕ} {u v : Fin m × Fin n} :
    simplicialLT u v ↔
      (u.1 : ℕ) + u.2 < (v.1 : ℕ) + v.2 ∨
        ((u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 ∧ (u.1 : ℕ) < v.1) := Iff.rfl

/-- Decidability of `Combinatorics.Grid.simplicialLT`. -/
instance instDecidableRelSimplicialLT (m n : ℕ) :
    DecidableRel (simplicialLT (m := m) (n := n)) :=
  fun u v ↦ inferInstanceAs (Decidable
    ((u.1 : ℕ) + u.2 < (v.1 : ℕ) + v.2 ∨
      ((u.1 : ℕ) + u.2 = (v.1 : ℕ) + v.2 ∧ (u.1 : ℕ) < v.1)))

/-- `Combinatorics.Grid.simplicialLT` is irreflexive. -/
lemma simplicialLT_irrefl {m n : ℕ} (u : Fin m × Fin n) : ¬ simplicialLT u u := by
  rw [simplicialLT_def]; omega

/-- `Combinatorics.Grid.simplicialLT` is transitive. -/
lemma simplicialLT_trans {m n : ℕ} {u v w : Fin m × Fin n}
    (huv : simplicialLT u v) (hvw : simplicialLT v w) : simplicialLT u w := by
  rw [simplicialLT_def] at huv hvw ⊢; omega

/-- `Combinatorics.Grid.simplicialLT` is asymmetric. -/
lemma simplicialLT_asymm {m n : ℕ} {u v : Fin m × Fin n}
    (huv : simplicialLT u v) : ¬ simplicialLT v u :=
  fun hvu ↦ simplicialLT_irrefl u (simplicialLT_trans huv hvu)

/-- `Combinatorics.Grid.simplicialLT` is trichotomous. -/
lemma simplicialLT_trichotomous {m n : ℕ} (u v : Fin m × Fin n) :
    simplicialLT u v ∨ u = v ∨ simplicialLT v u := by
  rw [simplicialLT_def, simplicialLT_def, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]; omega

/-- `Combinatorics.Grid.simplicialLT` refines the strict product order on
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma simplicialLT_of_lt {m n : ℕ} {u v : Fin m × Fin n} (huv : u < v) :
    simplicialLT u v := by
  rw [simplicialLT_def]
  rcases lt_iff_le_and_ne.mp huv with ⟨⟨h1, h2⟩, hne⟩
  have h1' : (u.1 : ℕ) ≤ v.1 := h1
  have h2' : (u.2 : ℕ) ≤ v.2 := h2
  have hne' : (u.1 : ℕ) ≠ v.1 ∨ (u.2 : ℕ) ≠ v.2 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext (Fin.ext hcon.1) (Fin.ext hcon.2))
  omega

/-- Zero-based simplicial rank of $u \in \mathrm{Fin}\,m \times \mathrm{Fin}\,n$, counting the
cells strictly preceding $u$ under `Combinatorics.Grid.simplicialLT`. -/
def simplicialRank (m n : ℕ) (u : Fin m × Fin n) : ℕ :=
  (Finset.univ.filter fun v ↦ simplicialLT v u).card

/-- Definitional unfolding of `Combinatorics.Grid.simplicialRank`. -/
lemma simplicialRank_def (m n : ℕ) (u : Fin m × Fin n) :
    simplicialRank m n u = (Finset.univ.filter fun v ↦ simplicialLT v u).card := (rfl)

/-- `Combinatorics.Grid.simplicialRank` is an order embedding into $\mathbb{N}$. -/
theorem simplicialRank_lt_iff {m n : ℕ} {u v : Fin m × Fin n} :
    simplicialRank m n u < simplicialRank m n v ↔ simplicialLT u v := by
  constructor
  · intro hlt
    by_contra hnot
    rcases simplicialLT_trichotomous u v with huv | rfl | hvu
    · exact hnot huv
    · exact lt_irrefl _ hlt
    · have hsub : (Finset.univ.filter fun w ↦ simplicialLT w v) ⊆
          (Finset.univ.filter fun w ↦ simplicialLT w u) := fun w hw ↦ by
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨Finset.mem_univ w, simplicialLT_trans hw.2 hvu⟩
      exact absurd hlt (not_lt_of_ge (Finset.card_le_card hsub))
  · intro huv
    rw [simplicialRank_def, simplicialRank_def]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      exact ⟨Finset.mem_univ w, simplicialLT_trans hw.2 huv⟩
    · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact simplicialLT_irrefl u

/-- Non-strict order equivalence for `Combinatorics.Grid.simplicialRank`. -/
lemma simplicialRank_le_iff {m n : ℕ} {u v : Fin m × Fin n} :
    simplicialRank m n u ≤ simplicialRank m n v ↔ u = v ∨ simplicialLT u v := by
  rw [le_iff_eq_or_lt, simplicialRank_lt_iff]
  refine ⟨?_, ?_⟩
  · rintro (heq | hlt)
    · rcases simplicialLT_trichotomous u v with huv | rfl | hvu
      · exact Or.inr huv
      · exact Or.inl rfl
      · exact absurd (simplicialRank_lt_iff.mpr hvu) (by omega)
    · exact Or.inr hlt
  · exact Or.imp_left (fun h ↦ h ▸ rfl)

/-- `Combinatorics.Grid.simplicialRank` is injective on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
theorem simplicialRank_inj (m n : ℕ) : Function.Injective (simplicialRank m n) := by
  intro u v heq
  rcases simplicialLT_trichotomous u v with huv | rfl | hvu
  · have h := simplicialRank_lt_iff.mpr huv; omega
  · rfl
  · have h := simplicialRank_lt_iff.mpr hvu; omega

/-- Every cell of $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$ has simplicial rank strictly below
$m \cdot n$. -/
lemma simplicialRank_lt_mul (m n : ℕ) (u : Fin m × Fin n) :
    simplicialRank m n u < m * n := by
  rw [simplicialRank_def]
  have hsub : (Finset.univ.filter fun v ↦ simplicialLT v u) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    refine ⟨u, Finset.mem_univ u, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact simplicialLT_irrefl u
  calc
    (Finset.univ.filter fun v ↦ simplicialLT v u).card
        < (Finset.univ : Finset (Fin m × Fin n)).card := Finset.card_lt_card hsub
    _ = m * n := by simp

/-- Every rank $k < m \cdot n$ is realized by a unique cell in
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$. -/
lemma exists_simplicialRank_eq {m n k : ℕ} (hk : k < m * n) :
    ∃ u : Fin m × Fin n, simplicialRank m n u = k := by
  have himg : (Finset.univ : Finset (Fin m × Fin n)).image (simplicialRank m n) =
      Finset.range (m * n) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · rintro r hr
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (simplicialRank_lt_mul m n u)
    · rw [Finset.card_range, Finset.card_image_of_injective _ (simplicialRank_inj m n)]; simp
  have hk' : k ∈ (Finset.univ : Finset (Fin m × Fin n)).image (simplicialRank m n) :=
    himg ▸ Finset.mem_range.mpr hk
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hk'
  exact ⟨u, hu⟩

/-- The simplicial initial segment of size $\min(s, m \cdot n)$ in
$\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, consisting of all cells with
`Combinatorics.Grid.simplicialRank` strictly less than $s$. -/
def simplicialInitialSegment (m n s : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.filter fun u ↦ simplicialRank m n u < s

/-- Definitional unfolding of `Combinatorics.Grid.simplicialInitialSegment`. -/
lemma simplicialInitialSegment_def (m n s : ℕ) :
    simplicialInitialSegment m n s =
      Finset.univ.filter fun u ↦ simplicialRank m n u < s := (rfl)

/-- Membership characterization for `Combinatorics.Grid.simplicialInitialSegment`. -/
@[simp, grind =] lemma mem_simplicialInitialSegment_iff {m n s : ℕ} {u : Fin m × Fin n} :
    u ∈ simplicialInitialSegment m n s ↔ simplicialRank m n u < s := by
  simp [simplicialInitialSegment_def]

/-- Cardinality of `Combinatorics.Grid.simplicialInitialSegment`. -/
theorem card_simplicialInitialSegment (m n s : ℕ) :
    (simplicialInitialSegment m n s).card = min s (m * n) := by
  have himg : (simplicialInitialSegment m n s).image (simplicialRank m n) =
      Finset.range (min s (m * n)) := by
    ext k
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact lt_min (mem_simplicialInitialSegment_iff.mp hu) (simplicialRank_lt_mul m n u)
    · intro hk
      obtain ⟨u, hu⟩ := exists_simplicialRank_eq (lt_min_iff.mp hk).2
      exact ⟨u, mem_simplicialInitialSegment_iff.mpr (hu ▸ (lt_min_iff.mp hk).1), hu⟩
  rw [← Finset.card_image_of_injective (simplicialInitialSegment m n s) (simplicialRank_inj m n),
    himg, Finset.card_range]

/-- Every simplicial initial segment is a grid order ideal. -/
theorem isGridOrderIdeal_simplicialInitialSegment (m n s : ℕ) :
    IsGridOrderIdeal (simplicialInitialSegment m n s) := by
  rw [isGridOrderIdeal_iff]
  intro u v huv hv
  rw [mem_simplicialInitialSegment_iff] at hv ⊢
  rcases eq_or_lt_of_le huv with rfl | hlt
  · exact hv
  · exact lt_trans (simplicialRank_lt_iff.mpr (simplicialLT_of_lt hlt)) hv

/-- The simplicial initial segment of size $0$ is empty. -/
lemma simplicialInitialSegment_zero (m n : ℕ) : simplicialInitialSegment m n 0 = ∅ := by
  ext; simp

/-- The simplicial initial segment of size $m \cdot n$ is `Finset.univ`. -/
lemma simplicialInitialSegment_mul (m n : ℕ) :
    simplicialInitialSegment m n (m * n) = Finset.univ := by
  ext u; simp [simplicialRank_lt_mul]

/-- Inclusion monotonicity of `Combinatorics.Grid.simplicialInitialSegment` in $s$. -/
lemma simplicialInitialSegment_mono {m n s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    simplicialInitialSegment m n s₁ ⊆ simplicialInitialSegment m n s₂ := fun _ hu ↦
  mem_simplicialInitialSegment_iff.mpr
    (lt_of_lt_of_le (mem_simplicialInitialSegment_iff.mp hu) h)

end SimplicialOrder

section NuChains

/-- A monotone sequence $c : \mathbb{Z} \to \mathbb{N}$ bounded in $[0, m \cdot n]$ is a
*$\nu$-chain* on the $m \times n$ grid if it vanishes for all sufficiently small indices,
stabilizes at $m \cdot n$ for all sufficiently large indices, and satisfies the shadow growth
inequality $\nu_{m, n}(c(\ell)) \le c(\ell + 1)$ for all $\ell \in \mathbb{Z}$. -/
def IsNuChain (m n : ℕ) (c : ℤ → ℕ) : Prop :=
  Monotone c ∧ (∀ ℓ, c ℓ ≤ m * n) ∧ (∃ ℓ₀ : ℤ, ∀ ℓ ≤ ℓ₀, c ℓ = 0) ∧
    (∃ ℓ₁ : ℤ, ∀ ℓ ≥ ℓ₁, c ℓ = m * n) ∧
    (∀ ℓ : ℤ, orderIdealShadowMin m n (c ℓ) ≤ c (ℓ + 1))

/-- Definitional unfolding of `Combinatorics.Grid.IsNuChain`. -/
lemma isNuChain_def (m n : ℕ) (c : ℤ → ℕ) :
    IsNuChain m n c ↔
      Monotone c ∧ (∀ ℓ, c ℓ ≤ m * n) ∧ (∃ ℓ₀ : ℤ, ∀ ℓ ≤ ℓ₀, c ℓ = 0) ∧
        (∃ ℓ₁ : ℤ, ∀ ℓ ≥ ℓ₁, c ℓ = m * n) ∧
        (∀ ℓ : ℤ, orderIdealShadowMin m n (c ℓ) ≤ c (ℓ + 1)) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.IsNuChain`. -/
lemma isNuChain_iff {m n : ℕ} {c : ℤ → ℕ} :
    IsNuChain m n c ↔
      Monotone c ∧ (∀ ℓ, c ℓ ≤ m * n) ∧ (∃ ℓ₀ : ℤ, ∀ ℓ ≤ ℓ₀, c ℓ = 0) ∧
        (∃ ℓ₁ : ℤ, ∀ ℓ ≥ ℓ₁, c ℓ = m * n) ∧
        (∀ ℓ : ℤ, orderIdealShadowMin m n (c ℓ) ≤ c (ℓ + 1)) := Iff.rfl

/-- A $\nu$-chain is monotone. -/
lemma IsNuChain.monotone {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) : Monotone c := hc.1

/-- Every value of a $\nu$-chain on $m \times n$ is at most $m \cdot n$. -/
lemma IsNuChain.le_mul {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) (ℓ : ℤ) :
    c ℓ ≤ m * n := hc.2.1 ℓ

/-- A $\nu$-chain vanishes identically for all sufficiently negative indices. -/
lemma IsNuChain.exists_zero {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) :
    ∃ ℓ₀ : ℤ, ∀ ℓ ≤ ℓ₀, c ℓ = 0 := hc.2.2.1

/-- A $\nu$-chain stabilizes at $m \cdot n$ for all sufficiently large indices. -/
lemma IsNuChain.exists_mul {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) :
    ∃ ℓ₁ : ℤ, ∀ ℓ ≥ ℓ₁, c ℓ = m * n := hc.2.2.2.1

/-- Step growth inequality $\nu_{m, n}(c(\ell)) \le c(\ell + 1)$ of a $\nu$-chain. -/
lemma IsNuChain.shadow_le {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) (ℓ : ℤ) :
    orderIdealShadowMin m n (c ℓ) ≤ c (ℓ + 1) := hc.2.2.2.2 ℓ

/-- The dispersion $\sum_{\ell \in \mathbb{Z}} \min(c(\ell), N - c(\ell))$ of a chain
$c : \mathbb{Z} \to \mathbb{N}$ relative to total capacity $N$. -/
noncomputable def chainDisp (N : ℕ) (c : ℤ → ℕ) : ℕ :=
  ∑' ℓ : ℤ, min (c ℓ) (N - c ℓ)

/-- Definitional unfolding of `Combinatorics.Grid.chainDisp`. -/
lemma chainDisp_def (N : ℕ) (c : ℤ → ℕ) :
    chainDisp N c = ∑' ℓ : ℤ, min (c ℓ) (N - c ℓ) := (rfl)

/-- Pointwise extensionality for `Combinatorics.Grid.chainDisp`. -/
lemma chainDisp_congr {N : ℕ} {c₁ c₂ : ℤ → ℕ} (h : ∀ ℓ, c₁ ℓ = c₂ ℓ) :
    chainDisp N c₁ = chainDisp N c₂ := by simp only [chainDisp_def, h]

/-- Chain dispersion with capacity $0$ is identically $0$. -/
lemma chainDisp_zero_left (c : ℤ → ℕ) : chainDisp 0 c = 0 := by simp [chainDisp_def]

/-- Integer index shifts preserve `Combinatorics.Grid.chainDisp`. -/
lemma chainDisp_shift (N : ℕ) (c : ℤ → ℕ) (k : ℤ) :
    chainDisp N (fun ℓ ↦ c (ℓ + k)) = chainDisp N c := by
  rw [chainDisp_def, chainDisp_def]
  exact Equiv.tsum_eq (Equiv.addRight k) fun ℓ ↦ min (c ℓ) (N - c ℓ)

/-- Any $\nu$-chain has finite dispersion support and is therefore summable. -/
lemma IsNuChain.summable_min {m n : ℕ} {c : ℤ → ℕ} (hc : IsNuChain m n c) :
    Summable fun ℓ : ℤ ↦ min (c ℓ) (m * n - c ℓ) := by
  obtain ⟨ℓ₀, h₀⟩ := hc.exists_zero
  obtain ⟨ℓ₁, h₁⟩ := hc.exists_mul
  refine summable_of_ne_finset_zero (s := Finset.Icc ℓ₀ ℓ₁) fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hℓ
  rcases hℓ with hlt | hgt
  · simp [h₀ ℓ hlt.le]
  · simp [h₁ ℓ hgt.le]

/-- Expresses `Combinatorics.Grid.chainDisp` as a finite sum over any interval `Finset.Icc a b`
outside which $c$ equals $0$ or $N$. -/
theorem chainDisp_eq_sum_Icc {N : ℕ} {c : ℤ → ℕ}
    {a b : ℤ} (ha : ∀ ℓ < a, c ℓ = 0) (hb : ∀ ℓ > b, c ℓ = N) :
    chainDisp N c = ∑ ℓ ∈ Finset.Icc a b, min (c ℓ) (N - c ℓ) := by
  rw [chainDisp_def]
  refine tsum_eq_sum fun ℓ hℓ ↦ ?_
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hℓ
  rcases hℓ with hlt | hgt
  · simp [ha ℓ hlt]
  · simp [hb ℓ hgt]

/-- Expresses `Combinatorics.Grid.chainDisp` of a $\nu$-chain as a finite sum over any interval
`Finset.Icc a b` outside which $c$ equals $0$ or $m \cdot n$. -/
theorem IsNuChain.chainDisp_eq_sum_Icc {m n : ℕ} {c : ℤ → ℕ} (_ : IsNuChain m n c)
    {a b : ℤ} (ha : ∀ ℓ < a, c ℓ = 0) (hb : ∀ ℓ > b, c ℓ = m * n) :
    chainDisp (m * n) c = ∑ ℓ ∈ Finset.Icc a b, min (c ℓ) (m * n - c ℓ) :=
  Combinatorics.Grid.chainDisp_eq_sum_Icc ha hb

/-- The *antidiagonal chain* on $\mathrm{Fin}\,m \times \mathrm{Fin}\,n$, counting cells
$(i, j)$ with $i + j \le \ell$. -/
def antidiagonalChain (m n : ℕ) (ℓ : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ).card

/-- Function-level definitional unfolding of `Combinatorics.Grid.antidiagonalChain`. -/
lemma antidiagonalChain_def (m n : ℕ) :
    antidiagonalChain m n =
      fun ℓ ↦ (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ).card := (rfl)

/-- Pointwise evaluation of `Combinatorics.Grid.antidiagonalChain`. -/
lemma antidiagonalChain_apply (m n : ℕ) (ℓ : ℤ) :
    antidiagonalChain m n ℓ =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ).card := (rfl)

/-- `Combinatorics.Grid.antidiagonalChain` is monotone in $\ell$. -/
lemma antidiagonalChain_monotone (m n : ℕ) : Monotone (antidiagonalChain m n) := by
  intro a b hab
  simp only [antidiagonalChain_apply]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.trans hab⟩

/-- `Combinatorics.Grid.antidiagonalChain` vanishes for negative indices $\ell < 0$. -/
lemma antidiagonalChain_of_neg {m n : ℕ} {ℓ : ℤ} (hℓ : ℓ < 0) :
    antidiagonalChain m n ℓ = 0 := by
  rw [antidiagonalChain_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _; omega

/-- `Combinatorics.Grid.antidiagonalChain` equals $m \cdot n$ whenever $\ell \ge m + n - 2$. -/
lemma antidiagonalChain_of_ge {m n : ℕ} {ℓ : ℤ} (hℓ : (m : ℤ) + n - 2 ≤ ℓ) :
    antidiagonalChain m n ℓ = m * n := by
  rw [antidiagonalChain_apply]
  have hfilt : (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ) =
      Finset.univ := by
    rw [Finset.filter_eq_self]
    intro p _
    have hp1 : (p.1 : ℕ) < m := p.1.isLt
    have hp2 : (p.2 : ℕ) < n := p.2.isLt
    omega
  rw [hfilt]; simp

/-- For all $m, n \in \mathbb{N}$, the antidiagonal chain is a $\nu$-chain on $m \times n$. -/
theorem isNuChain_antidiagonalChain (m n : ℕ) : IsNuChain m n (antidiagonalChain m n) := by
  refine ⟨antidiagonalChain_monotone m n, ?_,
    ⟨-1, fun ℓ hℓ ↦ antidiagonalChain_of_neg (by omega)⟩,
    ⟨(m : ℤ) + n - 2, fun ℓ hℓ ↦ antidiagonalChain_of_ge hℓ⟩, fun ℓ ↦ ?_⟩
  · intro ℓ
    simpa [antidiagonalChain_apply] using Finset.card_filter_le
      (Finset.univ : Finset (Fin m × Fin n)) fun p ↦ (p.1 : ℤ) + p.2 ≤ ℓ
  · let A : Finset (Fin m × Fin n) :=
      Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ
    have hA : IsGridOrderIdeal A := by
      rw [isGridOrderIdeal_iff]
      intro u v huv hv
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1' : (u.1 : ℕ) ≤ v.1 := huv.1
      have h2' : (u.2 : ℕ) ≤ v.2 := huv.2
      omega
    have hsub : (rectGridGraph m n).finsetClosedNeighborFinset A ⊆
        Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ + 1 := by
      intro u hu
      rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, ?_⟩
      rcases hu with huA | ⟨v, hvA, hadj⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at huA; omega
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
        rw [rectGridGraph_adj, rectGridDist_def] at hadj; omega
    calc
      orderIdealShadowMin m n (antidiagonalChain m n ℓ)
          = orderIdealShadowMin m n A.card := by rw [antidiagonalChain_apply]
      _ ≤ ((rectGridGraph m n).finsetClosedNeighborFinset A).card := orderIdealShadowMin_le hA
      _ ≤ (Finset.univ.filter fun p : Fin m × Fin n ↦ (p.1 : ℤ) + p.2 ≤ ℓ + 1).card :=
        Finset.card_le_card hsub
      _ = antidiagonalChain m n (ℓ + 1) := by rw [antidiagonalChain_apply]

/-- The Slowest-Chain Conjecture at fixed dimensions $(m, n)$: among all $\nu$-chains on the
$m \times n$ grid, `Combinatorics.Grid.antidiagonalChain` $m$ $n$ maximizes
`Combinatorics.Grid.chainDisp`. -/
def SlowestChainConjectureFor (m n : ℕ) : Prop :=
  ∀ c : ℤ → ℕ, IsNuChain m n c →
    chainDisp (m * n) c ≤ chainDisp (m * n) (antidiagonalChain m n)

/-- Definitional unfolding of `Combinatorics.Grid.SlowestChainConjectureFor`. -/
lemma slowestChainConjectureFor_def (m n : ℕ) :
    SlowestChainConjectureFor m n ↔
      ∀ c : ℤ → ℕ, IsNuChain m n c →
        chainDisp (m * n) c ≤ chainDisp (m * n) (antidiagonalChain m n) := Iff.rfl

/-- Characterization of `Combinatorics.Grid.SlowestChainConjectureFor`. -/
lemma slowestChainConjectureFor_iff (m n : ℕ) :
    SlowestChainConjectureFor m n ↔
      ∀ c : ℤ → ℕ, IsNuChain m n c →
        chainDisp (m * n) c ≤ chainDisp (m * n) (antidiagonalChain m n) := Iff.rfl

/-- The global Slowest-Chain Conjecture for all tall grid dimensions $1 \le n \le m$: the
antidiagonal chain maximizes `Combinatorics.Grid.chainDisp` among all $\nu$-chains on
$m \times n$. -/
def SlowestChainConjecture : Prop :=
  ∀ m n : ℕ, 1 ≤ n → n ≤ m → SlowestChainConjectureFor m n

/-- Definitional unfolding of `Combinatorics.Grid.SlowestChainConjecture`. -/
lemma slowestChainConjecture_def :
    SlowestChainConjecture ↔
      ∀ m n : ℕ, 1 ≤ n → n ≤ m → SlowestChainConjectureFor m n := Iff.rfl

/-- Characterization of `Combinatorics.Grid.SlowestChainConjecture`. -/
lemma slowestChainConjecture_iff :
    SlowestChainConjecture ↔
      ∀ m n : ℕ, 1 ≤ n → n ≤ m → SlowestChainConjectureFor m n := Iff.rfl

end NuChains

section BaseCasesAndCounterexample

private lemma card_filter_fst_lt {m s : ℕ} (hs : s ≤ m) :
    (Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < s).card = s := by
  refine Finset.card_eq_of_bijective
    (fun i hi ↦ (⟨i, lt_of_lt_of_le hi hs⟩, (0 : Fin 1))) ?_ (fun i hi ↦ by simp [hi]) ?_
  · rintro ⟨i, j⟩ hq
    rw [Finset.mem_filter] at hq
    exact ⟨i.val, hq.2, Prod.ext rfl (Fin.ext (by omega))⟩
  · intro i j _ _ hij
    exact congrArg (fun p : Fin m × Fin 1 ↦ (p.1 : ℕ)) hij

/-- Exact order-ideal shadow profile for the $m \times 1$ path grid at positive sizes
$0 < s \le m$: $\nu_{m, 1}(s) = \min(s + 1, m)$. -/
theorem orderIdealShadowMin_one_right {m s : ℕ} (hspos : 0 < s) (hsm : s ≤ m) :
    orderIdealShadowMin m 1 s = min (s + 1) m := by
  apply le_antisymm
  · let A₀ : Finset (Fin m × Fin 1) :=
      Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < s
    have hA₀ : IsGridOrderIdeal A₀ := by
      rw [isGridOrderIdeal_iff]
      intro u v huv hv
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have h1 : (u.1 : ℕ) ≤ v.1 := huv.1
      omega
    have hcard : A₀.card = s := card_filter_fst_lt hsm
    have hsub : (rectGridGraph m 1).finsetClosedNeighborFinset A₀ ⊆
        Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < min (s + 1) m := by
      intro u hu
      rw [SimpleGraph.mem_finsetClosedNeighborFinset] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ u, lt_min ?_ u.1.isLt⟩
      rcases hu with huA | ⟨v, hvA, hadj⟩
      · simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at huA; omega
      · simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
        rw [rectGridGraph_adj, rectGridDist_def] at hadj; omega
    calc
      orderIdealShadowMin m 1 s
          = orderIdealShadowMin m 1 A₀.card := by rw [hcard]
      _ ≤ ((rectGridGraph m 1).finsetClosedNeighborFinset A₀).card := orderIdealShadowMin_le hA₀
      _ ≤ (Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < min (s + 1) m).card :=
        Finset.card_le_card hsub
      _ = min (s + 1) m := card_filter_fst_lt (min_le_right _ _)
  · refine le_orderIdealShadowMin (by simpa using hsm) fun A hA hcard ↦ ?_
    by_cases heq : s = m
    · rw [heq, min_eq_right (Nat.le_succ m)]
      calc m = A.card := by omega
        _ ≤ ((rectGridGraph m 1).finsetClosedNeighborFinset A).card :=
          card_le_card_finsetClosedNeighborFinset A
    · have hlt : s < m := lt_of_le_of_ne hsm heq
      have hall : ∀ p ∈ A, (p.1 : ℕ) < s := by
        intro p hp
        by_contra hge
        push Not at hge
        have hsub : (Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < (p.1 : ℕ) + 1) ⊆
            A := by
          intro q hq
          rw [Finset.mem_filter] at hq
          exact hA.mem_of_le ⟨Fin.le_iff_val_le_val.mpr (by omega),
            Fin.le_iff_val_le_val.mpr (by omega)⟩ hp
        have hbig := Finset.card_le_card hsub
        rw [card_filter_fst_lt (Nat.succ_le_of_lt p.1.isLt)] at hbig
        omega
      have hAeq : A = Finset.univ.filter fun q : Fin m × Fin 1 ↦ (q.1 : ℕ) < s :=
        Finset.eq_of_subset_of_card_le
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ p, hall p hp⟩)
          (by rw [hcard, card_filter_fst_lt hsm])
      let u₀ : Fin m × Fin 1 := (⟨s - 1, by omega⟩, 0)
      let u₁ : Fin m × Fin 1 := (⟨s, hlt⟩, 0)
      have hu₀ : u₀ ∈ A := by
        rw [hAeq, Finset.mem_filter]
        exact ⟨Finset.mem_univ u₀, by dsimp [u₀]; omega⟩
      have hu₁not : u₁ ∉ A := by
        rw [hAeq, Finset.mem_filter]
        intro h; dsimp [u₁] at h; omega
      have hadj : (rectGridGraph m 1).Adj u₀ u₁ := by
        rw [rectGridGraph_adj, rectGridDist_def]; dsimp [u₀, u₁]; omega
      have hsub : insert u₁ A ⊆ (rectGridGraph m 1).finsetClosedNeighborFinset A := by
        intro q hq
        rw [Finset.mem_insert] at hq
        rw [SimpleGraph.mem_finsetClosedNeighborFinset]
        exact hq.elim (fun h ↦ h ▸ Or.inr ⟨u₀, hu₀, hadj⟩) Or.inl
      rw [min_eq_left (Nat.succ_le_of_lt hlt), ← hcard, Nat.succ_eq_add_one,
        ← Finset.card_insert_of_notMem hu₁not]
      exact Finset.card_le_card hsub

/-- Unconditional Slowest-Chain Theorem for $n = 1$ (all $m \ge 1$). -/
theorem slowestChainConjectureFor_one_right (m : ℕ) (_ : 1 ≤ m) :
    SlowestChainConjectureFor m 1 := by
  intro c hc
  obtain ⟨ℓ₀, h₀⟩ := hc.exists_zero
  obtain ⟨ℓ₁, h₁⟩ := hc.exists_mul
  simp only [mul_one] at h₁ hc
  let S : Finset ℤ := (Finset.Icc ℓ₀ ℓ₁).filter fun ℓ ↦ 0 < c ℓ ∧ c ℓ < m
  have hdisp_c : chainDisp (m * 1) c = ∑ ℓ ∈ S, min (c ℓ) (m - c ℓ) := by
    rw [mul_one, chainDisp_def]
    refine tsum_eq_sum fun ℓ hℓ ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Icc, not_and] at hℓ
    by_cases hlow : ℓ ≤ ℓ₀
    · simp [h₀ ℓ hlow]
    · by_cases hhigh : ℓ₁ ≤ ℓ
      · simp [h₁ ℓ hhigh]
      · have hnot := hℓ ⟨by omega, by omega⟩
        have hle := hc.le_mul ℓ
        simp only [mul_one] at hle
        rcases (show c ℓ = 0 ∨ c ℓ = m by omega) with hz | hm'
        · simp [hz]
        · simp [hm']
  have hinj : Set.InjOn c (S : Set ℤ) := by
    intro a ha b hb heq
    simp only [S, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc] at ha hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hnu := hc.shadow_le a
      rw [orderIdealShadowMin_one_right ha.2.1 ha.2.2.le,
        min_eq_left (Nat.succ_le_of_lt ha.2.2)] at hnu
      have hmono := hc.monotone (show a + 1 ≤ b by omega)
      omega
    · rfl
    · have hnu := hc.shadow_le b
      rw [orderIdealShadowMin_one_right hb.2.1 hb.2.2.le,
        min_eq_left (Nat.succ_le_of_lt hb.2.2)] at hnu
      have hmono := hc.monotone (show b + 1 ≤ a by omega)
      omega
  have himg_sub : S.image c ⊆ Finset.Ico 1 m := by
    intro v hv
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hv
    simp only [S, Finset.mem_filter] at hℓ
    exact Finset.mem_Ico.mpr ⟨hℓ.2.1, hℓ.2.2⟩
  have hanti_disp : chainDisp (m * 1) (antidiagonalChain m 1) =
      ∑ v ∈ Finset.Ico 1 m, min v (m - v) := by
    have hnu := isNuChain_antidiagonalChain m 1
    rw [hnu.chainDisp_eq_sum_Icc (a := 0) (b := (m : ℤ) - 2)
      (fun ℓ hℓ ↦ antidiagonalChain_of_neg hℓ)
      (fun ℓ hℓ ↦ antidiagonalChain_of_ge (by omega)), mul_one]
    refine Finset.sum_bij (fun ℓ _ ↦ ℓ.toNat + 1) ?_ ?_ ?_ ?_
    · intro ℓ hℓ; rw [Finset.mem_Icc] at hℓ; rw [Finset.mem_Ico]; omega
    · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
    · intro v hv; rw [Finset.mem_Ico] at hv
      exact ⟨(v : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro ℓ hℓ
      rw [Finset.mem_Icc] at hℓ
      have heval : antidiagonalChain m 1 ℓ = ℓ.toNat + 1 := by
        rw [antidiagonalChain_apply]
        have hfilt : (Finset.univ.filter fun p : Fin m × Fin 1 ↦ (p.1 : ℤ) + p.2 ≤ ℓ) =
            Finset.univ.filter fun p : Fin m × Fin 1 ↦ (p.1 : ℕ) < ℓ.toNat + 1 := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hp2 : (p.2 : ℕ) = 0 := by omega
          omega
        rw [hfilt]; exact card_filter_fst_lt (by omega)
      rw [heval]
  calc
    chainDisp (m * 1) c
        = ∑ ℓ ∈ S, min (c ℓ) (m - c ℓ) := hdisp_c
    _ = ∑ v ∈ S.image c, min v (m - v) :=
      (Finset.sum_image (f := fun v ↦ min v (m - v)) fun x hx y hy ↦ hinj hx hy).symm
    _ ≤ ∑ v ∈ Finset.Ico 1 m, min v (m - v) := Finset.sum_le_sum_of_subset himg_sub
    _ = chainDisp (m * 1) (antidiagonalChain m 1) := hanti_disp.symm

/-- On the $2 \times 2$ grid, `Combinatorics.Grid.orderIdealShadowMin` $2$ $2$ $1 = 3$. -/
theorem orderIdealShadowMin_two_two_one : orderIdealShadowMin 2 2 1 = 3 := by
  apply le_antisymm
  · let A₀ : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (0 : Fin 2))}
    have hA₀ : IsGridOrderIdeal A₀ := by rw [isGridOrderIdeal_iff]; decide
    have hclosed : (rectGridGraph 2 2).finsetClosedNeighborFinset A₀ =
        {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
          ((1 : Fin 2), (0 : Fin 2))} := by
      ext u; simp only [SimpleGraph.mem_finsetClosedNeighborFinset, rectGridGraph_adj]
      fin_cases u <;> decide
    have hle := orderIdealShadowMin_le hA₀
    rw [show A₀.card = 1 by decide, hclosed] at hle
    exact hle.trans (by decide)
  · refine le_orderIdealShadowMin (by decide) fun A hA hcard ↦ ?_
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ A :=
      hA.mem_of_le ⟨Fin.zero_le v.1, Fin.zero_le v.2⟩ hv
    have hsub : ({((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2)),
        ((1 : Fin 2), (0 : Fin 2))} : Finset (Fin 2 × Fin 2)) ⊆
        (rectGridGraph 2 2).finsetClosedNeighborFinset A := by
      intro u hu
      rw [SimpleGraph.mem_finsetClosedNeighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl h00
      · exact Or.inr ⟨((0 : Fin 2), (0 : Fin 2)), h00, by rw [rectGridGraph_adj]; decide⟩
      · exact Or.inr ⟨((0 : Fin 2), (0 : Fin 2)), h00, by rw [rectGridGraph_adj]; decide⟩
    exact le_trans (by decide) (Finset.card_le_card hsub)

/-- On the $2 \times 2$ grid, `Combinatorics.Grid.orderIdealShadowMin` $2$ $2$ $2 = 4$. -/
theorem orderIdealShadowMin_two_two_two : orderIdealShadowMin 2 2 2 = 4 := by
  apply le_antisymm (orderIdealShadowMin_le_mul 2 2 2)
  refine le_orderIdealShadowMin (by decide) fun A hA hcard ↦ ?_
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ A :=
    hA.mem_of_le ⟨Fin.zero_le v.1, Fin.zero_le v.2⟩ hv
  obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) ((0 : Fin 2), (0 : Fin 2))
  have h01_or_10 : ((0 : Fin 2), (1 : Fin 2)) ∈ A ∨ ((1 : Fin 2), (0 : Fin 2)) ∈ A := by
    fin_cases w
    · exact absurd rfl hwne
    · exact Or.inl hw
    · exact Or.inr hw
    · exact Or.inl (hA.mem_of_le (show ((0 : Fin 2), (1 : Fin 2)) ≤ ((1 : Fin 2), (1 : Fin 2))
        from ⟨Fin.zero_le (1 : Fin 2), le_rfl⟩) hw)
  have huniv_sub : (Finset.univ : Finset (Fin 2 × Fin 2)) ⊆
      (rectGridGraph 2 2).finsetClosedNeighborFinset A := by
    intro u _
    rw [SimpleGraph.mem_finsetClosedNeighborFinset]
    fin_cases u
    · exact Or.inl h00
    · exact Or.inr ⟨((0 : Fin 2), (0 : Fin 2)), h00, by rw [rectGridGraph_adj]; decide⟩
    · exact Or.inr ⟨((0 : Fin 2), (0 : Fin 2)), h00, by rw [rectGridGraph_adj]; decide⟩
    · exact h01_or_10.elim
        (fun h01 ↦ Or.inr ⟨((0 : Fin 2), (1 : Fin 2)), h01, by rw [rectGridGraph_adj]; decide⟩)
        (fun h10 ↦ Or.inr ⟨((1 : Fin 2), (0 : Fin 2)), h10, by rw [rectGridGraph_adj]; decide⟩)
  simpa using Finset.card_le_card huniv_sub

/-- On the $2 \times 2$ grid, `Combinatorics.Grid.orderIdealShadowMin` $2$ $2$ $3 = 4$. -/
theorem orderIdealShadowMin_two_two_three : orderIdealShadowMin 2 2 3 = 4 :=
  le_antisymm (orderIdealShadowMin_le_mul 2 2 3)
    (orderIdealShadowMin_two_two_two ▸ orderIdealShadowMin_mono (by decide) (by decide))

/-- Unconditional Slowest-Chain Theorem for the $2 \times 2$ grid. -/
theorem slowestChainConjectureFor_two_two : SlowestChainConjectureFor 2 2 := by
  have hanti : chainDisp (2 * 2) (antidiagonalChain 2 2) = 2 := by
    have hnu := isNuChain_antidiagonalChain 2 2
    rw [hnu.chainDisp_eq_sum_Icc (a := 0) (b := 1)
      (fun ℓ hℓ ↦ antidiagonalChain_of_neg hℓ)
      (fun ℓ hℓ ↦ antidiagonalChain_of_ge (by omega))]
    have hev : antidiagonalChain 2 2 0 = 1 ∧ antidiagonalChain 2 2 1 = 3 := by
      rw [antidiagonalChain_apply, antidiagonalChain_apply]; decide
    rw [show (Finset.Icc (0 : ℤ) 1) = {0, 1} by decide, Finset.sum_pair (by omega),
      hev.1, hev.2]; decide
  rw [slowestChainConjectureFor_iff]
  intro c hc
  rw [hanti]
  obtain ⟨ℓ₀, h₀⟩ := hc.exists_zero
  obtain ⟨ℓ₁, h₁⟩ := hc.exists_mul
  let T : Finset ℤ := (Finset.Icc ℓ₀ ℓ₁).filter fun ℓ ↦ 0 < c ℓ
  have h01 : ℓ₀ ≤ ℓ₁ := by
    by_contra hlt
    have hc1 := h₀ ℓ₁ (by omega)
    have hc2 := h₁ ℓ₁ le_rfl
    omega
  have hTne : T.Nonempty := ⟨ℓ₁, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h01, le_rfl⟩, by
    rw [h₁ ℓ₁ le_rfl]; decide⟩⟩
  let a : ℤ := T.min' hTne
  have ha_mem : a ∈ T := Finset.min'_mem T hTne
  have ha_icc : ℓ₀ ≤ a ∧ a ≤ ℓ₁ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1
  have ha_pos : 0 < c a := (Finset.mem_filter.mp ha_mem).2
  have ha_le : c a ≤ 4 := hc.le_mul a
  have hbefore : ∀ ℓ < a, c ℓ = 0 := by
    intro ℓ hℓ
    by_cases hlow : ℓ ≤ ℓ₀
    · exact h₀ ℓ hlow
    · have hnotT : ℓ ∉ T := fun h ↦ absurd (Finset.min'_le T ℓ h) (not_le_of_gt hℓ)
      have hicc : ℓ ∈ Finset.Icc ℓ₀ ℓ₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      simp only [T, Finset.mem_filter, hicc, true_and, not_lt, Nat.le_zero] at hnotT
      exact hnotT
  by_cases ha1 : c a = 1
  · have h3 : 3 ≤ c (a + 1) := by
      have hnu := hc.shadow_le a
      rwa [ha1, orderIdealShadowMin_two_two_one] at hnu
    have h4 : c (a + 2) = 4 := by
      have hnu := hc.shadow_le (a + 1)
      have hle1 : c (a + 1) ≤ 4 := hc.le_mul (a + 1)
      have hmono : 4 ≤ orderIdealShadowMin 2 2 (c (a + 1)) :=
        orderIdealShadowMin_two_two_three ▸ orderIdealShadowMin_mono h3 hle1
      have hle2 : c (a + 2) ≤ 4 := hc.le_mul (a + 2)
      rw [show (a + 1) + 1 = a + 2 by omega] at hnu
      omega
    have hafter : ∀ ℓ > a + 1, c ℓ = 4 := fun ℓ hℓ ↦ by
      have hmono := hc.monotone (show a + 2 ≤ ℓ by omega)
      have hle := hc.le_mul ℓ
      omega
    rw [hc.chainDisp_eq_sum_Icc hbefore hafter, show (Finset.Icc a (a + 1)) = {a, a + 1} by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega]
    rw [Finset.sum_pair (by omega)]
    have hle1 : c (a + 1) ≤ 4 := hc.le_mul (a + 1)
    omega
  · have ha2 : 2 ≤ c a := by omega
    have h4 : c (a + 1) = 4 := by
      have hnu := hc.shadow_le a
      have hmono : 4 ≤ orderIdealShadowMin 2 2 (c a) :=
        orderIdealShadowMin_two_two_two ▸ orderIdealShadowMin_mono ha2 ha_le
      have hle1 : c (a + 1) ≤ 4 := hc.le_mul (a + 1)
      omega
    have hafter : ∀ ℓ > a, c ℓ = 4 := fun ℓ hℓ ↦ by
      have hmono := hc.monotone (show a + 1 ≤ ℓ by omega)
      have hle := hc.le_mul ℓ
      omega
    rw [hc.chainDisp_eq_sum_Icc hbefore hafter, Finset.Icc_self, Finset.sum_singleton]
    omega

/-- Wide-orientation failure of simplicial initial-segment optimality on $G_{3,4}$ at size $4$:
`Combinatorics.Grid.simplicialInitialSegment` $3$ $4$ $4$ has closed neighborhood cardinality $8$,
whereas the full-column ideal $\{(0,0),(1,0),(2,0),(0,1)\}$ has closed neighborhood cardinality
$7 < 8$. -/
theorem exists_orderIdeal_shadow_lt_simplicialInitialSegment_three_four :
    ∃ A : Finset (Fin 3 × Fin 4), IsGridOrderIdeal A ∧ A.card = 4 ∧
      ((rectGridGraph 3 4).finsetClosedNeighborFinset A).card <
        ((rectGridGraph 3 4).finsetClosedNeighborFinset
          (simplicialInitialSegment 3 4 4)).card := by
  let A : Finset (Fin 3 × Fin 4) :=
    {((0 : Fin 3), (0 : Fin 4)), ((1 : Fin 3), (0 : Fin 4)),
      ((2 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4))}
  let NA : Finset (Fin 3 × Fin 4) :=
    {((0 : Fin 3), (0 : Fin 4)), ((1 : Fin 3), (0 : Fin 4)),
      ((2 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
      ((1 : Fin 3), (1 : Fin 4)), ((2 : Fin 3), (1 : Fin 4)),
      ((0 : Fin 3), (2 : Fin 4))}
  let I : Finset (Fin 3 × Fin 4) :=
    {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
      ((1 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (2 : Fin 4))}
  let NI : Finset (Fin 3 × Fin 4) :=
    {((0 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (1 : Fin 4)),
      ((1 : Fin 3), (0 : Fin 4)), ((0 : Fin 3), (2 : Fin 4)),
      ((0 : Fin 3), (3 : Fin 4)), ((1 : Fin 3), (1 : Fin 4)),
      ((1 : Fin 3), (2 : Fin 4)), ((2 : Fin 3), (0 : Fin 4))}
  have hA : IsGridOrderIdeal A := by rw [isGridOrderIdeal_iff]; decide
  have hNA : (rectGridGraph 3 4).finsetClosedNeighborFinset A = NA := by
    ext u; simp only [SimpleGraph.mem_finsetClosedNeighborFinset, rectGridGraph_adj]
    fin_cases u <;> decide
  have hI : simplicialInitialSegment 3 4 4 = I := by ext u; fin_cases u <;> decide
  have hNI : (rectGridGraph 3 4).finsetClosedNeighborFinset (simplicialInitialSegment 3 4 4) =
      NI := by
    rw [hI]; ext u
    simp only [SimpleGraph.mem_finsetClosedNeighborFinset, rectGridGraph_adj]
    fin_cases u <;> decide
  refine ⟨A, hA, by decide, ?_⟩
  rw [hNA, hNI]; decide

/-- Strictly suboptimal shadow of `Combinatorics.Grid.simplicialInitialSegment` $3$ $4$ $4$
compared against `Combinatorics.Grid.orderIdealShadowMin` $3$ $4$ $4$. -/
theorem orderIdealShadowMin_lt_simplicialInitialSegment_three_four :
    orderIdealShadowMin 3 4 4 <
      ((rectGridGraph 3 4).finsetClosedNeighborFinset
        (simplicialInitialSegment 3 4 4)).card := by
  obtain ⟨A, hA, hcard, hlt⟩ := exists_orderIdeal_shadow_lt_simplicialInitialSegment_three_four
  calc
    orderIdealShadowMin 3 4 4
        = orderIdealShadowMin 3 4 A.card := by rw [hcard]
    _ ≤ ((rectGridGraph 3 4).finsetClosedNeighborFinset A).card := orderIdealShadowMin_le hA
    _ < ((rectGridGraph 3 4).finsetClosedNeighborFinset
        (simplicialInitialSegment 3 4 4)).card := hlt

end BaseCasesAndCounterexample

end Combinatorics.Grid
