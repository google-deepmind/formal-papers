module

public import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Compression

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Central

/-!
# Exact Hypercube Bandwidth via Harper's Theorem

This module derives the Wang--Wu--Dumitrescu exact formula for the bandwidth of the
`n`-dimensional Boolean hypercube `SimpleGraph.hypercubeGraph n` and its subset realizations
`PaperLib.SimpleGraph.subsetHypercubeGraph (Fin n)` and
`PaperLib.SimpleGraph.subsetHypercubeGraph (Finset.Icc 1 n)`:
$$\mathrm{bw}(Q_n) = \sum_{j = 0}^{n - 1} \binom{j}{\lfloor j / 2 \rfloor}.$$

Combining Harper's vertex-isoperimetric theorem
(`PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Compression`) with a coordinate-0 slice
decomposition of initial simplicial segments shows both that the simplicial numbering
`PaperLib.SimpleGraph.simplicialNumbering n` achieves bandwidth at most
`∑ j ∈ range n, j.choose (j / 2)` and that the recursive initial-segment size
`PaperLib.SimpleGraph.harperPeakSize n` attains exterior vertex boundary equal to this sum.

## Main definitions

* `PaperLib.SimpleGraph.harperPeakSize`: recursive initial-segment size attaining the maximum
  exterior vertex boundary `∑ j ∈ range n, j.choose (j / 2)`.

## Main results

* `PaperLib.SimpleGraph.card_setVertexBoundaryFinset_simplicialSegment_le_sum`,
  `PaperLib.SimpleGraph.numberingBandwidth_simplicialNumbering_le`: upper bound on initial-segment
  boundaries and simplicial numbering bandwidth.
* `PaperLib.SimpleGraph.exists_simplicialSegment_setVertexBoundaryFinset_eq`: explicit initial
  segments attaining the boundary maximum `∑ j ∈ range n, j.choose (j / 2)`.
* `PaperLib.SimpleGraph.bandwidth_hypercubeGraph`,
  `PaperLib.SimpleGraph.bandwidth_subsetHypercubeGraph`,
  `PaperLib.SimpleGraph.bandwidth_subsetHypercubeGraph_Icc`: exact bandwidth of `hypercubeGraph n`
  and its subset realizations.
* `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_three`,
  `PaperLib.SimpleGraph.bandwidth_hypercubeGraph_four`: concrete non-vacuity evaluations in
  dimensions `3` and `4`.

## References

* L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1(3)
  (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
* L. H. Harper, *Global Methods for Combinatorial Isoperimetric Problems*, Cambridge University
  Press, 2004. DOI: `10.1017/cbo9780511616679`.
* X. Wang, X. Wu, and S. Dumitrescu, *On explicit formulas for bandwidth and antibandwidth of
  hypercubes*, Discrete Appl. Math. 157(8) (2009), 1947–1952. DOI: `10.1016/j.dam.2008.12.011`.
* Simone Costa, Stefano Della Fiore, *A bandwidth refinement of the Erdős distinct subset sums
  bound*, arXiv:2609.27941 (2026) (source licensed under CC BY 4.0).
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

section BandwidthExact

@[simp]
private theorem cubeWeight_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    cubeWeight (Fin.cons b x) = cubeWeight x + b.toNat := by
  rw [← Fin.insertNth_zero']
  exact cubeWeight_insertNth 0 b x

private theorem simplicialLe_cons_iff {n : ℕ} (b : Bool) {x y : Fin n → Bool} :
    simplicialLe (Fin.cons b x) (Fin.cons b y) ↔ simplicialLe x y := by
  rw [← Fin.insertNth_zero', ← Fin.insertNth_zero', simplicialLe_insertNth_iff]

private theorem cons_bool_inj {n : ℕ} (b : Bool) :
    Function.Injective (Fin.cons (n := n) (α := fun _ ↦ Bool) b) :=
  fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.succ

private theorem setVertexBoundaryFinset_simplicialSegment_slice_bound {m k : ℕ}
    (hk : k ≤ 2 ^ (m + 1)) :
    let I := simplicialSegment (m + 1) k
    let k₀ := (sliceFinset 0 false I).card
    let k₁ := (sliceFinset 0 true I).card
    k₁ ≤ k₀ ∧ k₀ - k₁ ≤ m.choose (m / 2) ∧
      ((#(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₀)) ≤
          m.choose (m / 2)) ∨
       (#(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₁)) ≤
          m.choose (m / 2))) := by
  intro I k₀ k₁
  have h01 : sliceFinset 0 true I ⊆ sliceFinset 0 false I := by
    intro x hx
    rw [mem_sliceFinset] at hx ⊢
    have hlt : simplicialLt (Fin.insertNth 0 false x) (Fin.insertNth 0 true x) := by
      rw [simplicialLt_def]
      left
      simp
    exact isDownwardClosed_simplicialSegment hx (Or.inr hlt)
  have hk1_le_k0 : k₁ ≤ k₀ := Finset.card_le_card h01
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hI0 : I = ∅ := simplicialSegment_zero (m + 1)
    have hk₀ : k₀ = 0 := by simp [k₀, hI0, sliceFinset_def]
    have hk₁ : k₁ = 0 := by simp [k₁, hI0, sliceFinset_def]
    refine ⟨hk1_le_k0, by simp [hk₀, hk₁], Or.inl ?_⟩
    simp [hk₀]
  · rcases eq_or_lt_of_le hk with rfl | hk_lt
    · have hI_univ : I = Finset.univ := simplicialSegment_two_pow (m + 1)
      have hk₀ : k₀ = 2 ^ m := by
        have : sliceFinset 0 false I = Finset.univ := by ext x; simp [hI_univ]
        simp [k₀, this]
      have hk₁ : k₁ = 2 ^ m := by
        have : sliceFinset 0 true I = Finset.univ := by ext x; simp [hI_univ]
        simp [k₁, this]
      refine ⟨hk1_le_k0, by simp [hk₀, hk₁], Or.inl ?_⟩
      simp [hk₀]
    · have hkm1_lt : k - 1 < Fintype.card (Fin (m + 1) → Bool) := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        omega
      let z : Fin (m + 1) → Bool := (simplicialNumbering (m + 1)).symm ⟨k - 1, hkm1_lt⟩
      have hz_idx : simplicialIndex z = k - 1 := by
        rw [← simplicialNumbering_apply_val (m + 1) z]
        simp [z]
      have hmem_I_iff : ∀ y : Fin (m + 1) → Bool, y ∈ I ↔ simplicialLe y z := fun y ↦ by
        rw [mem_simplicialSegment, ← simplicialIndex_le_iff, hz_idx]
        omega
      let w : ℕ := cubeWeight z
      cases hz0 : z 0
      · have hs1 : sliceFinset 0 true I =
            Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w := by
          ext x
          rw [mem_sliceFinset, Finset.mem_filter, hmem_I_iff]
          constructor
          · intro hle
            refine ⟨Finset.mem_univ _, ?_⟩
            have hwt_le := cubeWeight_le_of_simplicialLe hle
            simp only [cubeWeight_insertNth, Bool.toNat_true] at hwt_le
            exact Nat.lt_of_add_one_le hwt_le
          · rintro ⟨_, hwx⟩
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hwx) with hlt | heq
            · exact Or.inr (Or.inl (by simpa using hlt))
            · right
              right
              refine ⟨by simpa using heq, 0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
                by simp, hz0⟩
        have hk₁_eq : k₁ = levelSum m w := by
          rw [← simplicialSegment_levelSum m w] at hs1
          have := congrArg Finset.card hs1
          rw [card_simplicialSegment (levelSum_le_two_pow m w)] at this
          exact this
        have hs0_sub : sliceFinset 0 false I ⊆
            Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w + 1 := by
          intro x hx
          rw [mem_sliceFinset, hmem_I_iff] at hx
          have hwt_le := cubeWeight_le_of_simplicialLe hx
          simp only [cubeWeight_insertNth, Bool.toNat_false, add_zero] at hwt_le
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le hwt_le⟩
        have hs0_sup : Finset.univ.filter (fun x : Fin m → Bool ↦ cubeWeight x < w) ⊆
            sliceFinset 0 false I := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [mem_sliceFinset, hmem_I_iff]
          exact Or.inr (Or.inl (by simpa using hx.2))
        have hk₀_le : k₀ ≤ levelSum m (w + 1) := by
          calc
            k₀ ≤ (Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w + 1).card :=
              Finset.card_le_card hs0_sub
            _ = (simplicialSegment m (levelSum m (w + 1))).card := by
              rw [simplicialSegment_levelSum]
            _ = levelSum m (w + 1) := card_simplicialSegment (levelSum_le_two_pow m (w + 1))
        have : levelSum m w ≤ k₀ := by
          calc
            levelSum m w = (simplicialSegment m (levelSum m w)).card :=
              (card_simplicialSegment (levelSum_le_two_pow m w)).symm
            _ = (Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w).card := by
              rw [simplicialSegment_levelSum]
            _ ≤ k₀ := Finset.card_le_card hs0_sup
        have hdiff_le : k₀ - k₁ ≤ m.choose (m / 2) := by
          have h1 : levelSum m (w + 1) - levelSum m w = m.choose w := by
            rw [levelSum_succ]; omega
          have h2 : m.choose w ≤ m.choose (m / 2) := Nat.choose_le_middle w m
          omega
        refine ⟨hk1_le_k0, hdiff_le, Or.inr ?_⟩
        rw [hk₁_eq]
        exact (setVertexBoundaryFinset_simplicialSegment_levelSum_le m w).trans
          (Nat.choose_le_middle w m)
      · have hw1 : 1 ≤ w := cubeWeight_pos_iff.mpr ⟨0, hz0⟩
        have hs0 : sliceFinset 0 false I =
            Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w := by
          ext x
          rw [mem_sliceFinset, Finset.mem_filter, hmem_I_iff]
          constructor
          · intro hle
            refine ⟨Finset.mem_univ _, ?_⟩
            have hwt_le := cubeWeight_le_of_simplicialLe hle
            simp only [cubeWeight_insertNth, Bool.toNat_false, add_zero] at hwt_le
            rcases lt_or_eq_of_le hwt_le with hlt | heq
            · exact hlt
            · exfalso
              have hgt : simplicialLt z (Fin.insertNth 0 false x) := by
                right
                refine ⟨by simpa using heq.symm, 0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
                  hz0, by simp⟩
              exact simplicialLt_iff_not_simplicialLe.mp hgt hle
          · rintro ⟨_, hwx⟩
            exact Or.inr (Or.inl (by simpa using hwx))
        have hk₀_eq : k₀ = levelSum m w := by
          rw [← simplicialSegment_levelSum m w] at hs0
          have := congrArg Finset.card hs0
          rw [card_simplicialSegment (levelSum_le_two_pow m w)] at this
          exact this
        have hs1_sup : Finset.univ.filter (fun x : Fin m → Bool ↦ cubeWeight x < w - 1) ⊆
            sliceFinset 0 true I := by
          intro x hx
          rw [Finset.mem_filter] at hx
          rw [mem_sliceFinset, hmem_I_iff]
          exact Or.inr (Or.inl (by simp; omega))
        have hk₁_ge : levelSum m (w - 1) ≤ k₁ := by
          calc
            levelSum m (w - 1) = (simplicialSegment m (levelSum m (w - 1))).card :=
              (card_simplicialSegment (levelSum_le_two_pow m (w - 1))).symm
            _ = (Finset.univ.filter fun x : Fin m → Bool ↦ cubeWeight x < w - 1).card := by
              rw [simplicialSegment_levelSum]
            _ ≤ k₁ := Finset.card_le_card hs1_sup
        have hdiff_le : k₀ - k₁ ≤ m.choose (m / 2) := by
          obtain ⟨w', hw'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
          have h1 : levelSum m w - levelSum m (w - 1) = m.choose (w - 1) := by
            rw [hw', Nat.succ_sub_one, levelSum_succ]
            omega
          have h2 : m.choose (w - 1) ≤ m.choose (m / 2) := Nat.choose_le_middle (w - 1) m
          omega
        refine ⟨hk1_le_k0, hdiff_le, Or.inl ?_⟩
        rw [hk₀_eq]
        exact (setVertexBoundaryFinset_simplicialSegment_levelSum_le m w).trans
          (Nat.choose_le_middle w m)

private theorem card_setVertexBoundaryFinset_slice_decompose {m k : ℕ} :
    let I := simplicialSegment (m + 1) k
    let k₀ := (sliceFinset 0 false I).card
    let k₁ := (sliceFinset 0 true I).card
    k₁ ≤ k₀ →
      #(setVertexBoundaryFinset (hypercubeGraph (m + 1)) I) =
        #(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₀)) +
          max (#(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₁)))
            (k₀ - k₁) := by
  intro I k₀ k₁ hk10
  have hslice_eq : ∀ b : Bool,
      sliceFinset 0 b I = simplicialSegment m (sliceFinset 0 b I).card := by
    intro b
    refine simplicialSegment_eq_of_downwardClosed fun x y hx hyx ↦ ?_
    rw [mem_sliceFinset] at hx ⊢
    exact isDownwardClosed_simplicialSegment hx ((simplicialLe_insertNth_iff 0 b).mpr hyx)
  have hI0 : sliceFinset 0 false I = simplicialSegment m k₀ := hslice_eq false
  have hI1 : sliceFinset 0 true I = simplicialSegment m k₁ := hslice_eq true
  have hk₀_le : k₀ ≤ 2 ^ m := by
    calc
      k₀ ≤ (Finset.univ : Finset (Fin m → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ m := by simp
  have hk₁_le : k₁ ≤ 2 ^ m := hk10.trans hk₀_le
  have hN0_eq :
      sliceFinset 0 false (setClosedNeighborFinset (hypercubeGraph (m + 1)) I) =
        setClosedNeighborFinset (hypercubeGraph m) (simplicialSegment m k₀) := by
    rw [sliceFinset_setClosedNeighborFinset]
    simp only [Bool.not_false]
    rw [hI0, hI1]
    exact Finset.union_eq_left.mpr ((simplicialSegment_mono hk10).trans
      (subset_setClosedNeighborFinset (hypercubeGraph m) _))
  have hN1_eq :
      sliceFinset 0 true (setClosedNeighborFinset (hypercubeGraph (m + 1)) I) =
        setClosedNeighborFinset (hypercubeGraph m) (simplicialSegment m k₁) ∪
          simplicialSegment m k₀ := by
    rw [sliceFinset_setClosedNeighborFinset]
    simp only [Bool.not_true]
    rw [hI0, hI1]
  let N1 := setClosedNeighborFinset (hypercubeGraph m) (simplicialSegment m k₁)
  have hN1_seg : N1 = simplicialSegment m N1.card :=
    setClosedNeighborFinset_simplicialSegment m k₁
  have hN1_card : (N1 ∪ simplicialSegment m k₀).card = max N1.card k₀ := by
    rcases le_total N1.card k₀ with hle | hle
    · have hsub : N1 ⊆ simplicialSegment m k₀ := by
        rw [hN1_seg]
        exact simplicialSegment_mono hle
      rw [Finset.union_eq_right.mpr hsub, card_simplicialSegment hk₀_le, max_eq_right hle]
    · have hsub : simplicialSegment m k₀ ⊆ N1 := by
        rw [hN1_seg]
        exact simplicialSegment_mono hle
      rw [Finset.union_eq_left.mpr hsub, max_eq_left hle]
  have hN_sum :
      #(setClosedNeighborFinset (hypercubeGraph (m + 1)) I) =
        #(setClosedNeighborFinset (hypercubeGraph m) (simplicialSegment m k₀)) +
          max N1.card k₀ := by
    rw [← card_sliceFinset_false_add_true 0 (setClosedNeighborFinset (hypercubeGraph (m + 1)) I),
      hN0_eq, hN1_eq]
    exact congrArg (_ + ·) hN1_card
  have hbd_all :=
    card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset (hypercubeGraph (m + 1)) I
  have hbd0 :=
    card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset
      (hypercubeGraph m) (simplicialSegment m k₀)
  have hbd1 :=
    card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset
      (hypercubeGraph m) (simplicialSegment m k₁)
  have hI_card : I.card = k₀ + k₁ := (card_sliceFinset_false_add_true 0 I).symm
  rw [card_simplicialSegment hk₀_le] at hbd0
  rw [card_simplicialSegment hk₁_le] at hbd1
  dsimp only [N1] at hN_sum
  omega

/-- Every initial segment `simplicialSegment n k` has exterior vertex boundary at most
`∑ j ∈ range n, j.choose (j / 2)`. -/
theorem card_setVertexBoundaryFinset_simplicialSegment_le_sum :
    ∀ (n k : ℕ),
      #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n k)) ≤
        ∑ j ∈ Finset.range n, j.choose (j / 2)
  | 0, k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [simplicialSegment_of_two_pow_le (by simp; omega), setVertexBoundaryFinset_univ]
      simp
  | m + 1, k => by
    by_cases hk : k ≤ 2 ^ (m + 1)
    · have hbound := setVertexBoundaryFinset_simplicialSegment_slice_bound hk
      dsimp only at hbound
      rcases hbound with ⟨hk10, hdiff, hchoose⟩
      have hdecomp := card_setVertexBoundaryFinset_slice_decompose (m := m) (k := k) hk10
      rw [hdecomp, Finset.sum_range_succ]
      let k₀ := (sliceFinset 0 false (simplicialSegment (m + 1) k)).card
      let k₁ := (sliceFinset 0 true (simplicialSegment (m + 1) k)).card
      have ih0 := card_setVertexBoundaryFinset_simplicialSegment_le_sum m k₀
      have ih1 := card_setVertexBoundaryFinset_simplicialSegment_le_sum m k₁
      have hmax : max (#(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₁)))
          (k₀ - k₁) ≤
          max (#(setVertexBoundaryFinset (hypercubeGraph m) (simplicialSegment m k₁)))
            (m.choose (m / 2)) :=
        max_le_max_left _ hdiff
      dsimp only [k₀, k₁] at ih0 ih1 hmax
      rcases hchoose with h0 | h1 <;> omega
    · have hk_ge : 2 ^ (m + 1) ≤ k := Nat.le_of_not_le hk
      rw [simplicialSegment_of_two_pow_le hk_ge, setVertexBoundaryFinset_univ]
      simp

/-- The simplicial numbering `simplicialNumbering n` achieves bandwidth at most
`∑ j ∈ range n, j.choose (j / 2)`. -/
theorem numberingBandwidth_simplicialNumbering_le (n : ℕ) :
    numberingBandwidth (hypercubeGraph n) (simplicialNumbering n) ≤
      ∑ j ∈ Finset.range n, j.choose (j / 2) := by
  rw [numberingBandwidth_le_iff]
  intro u v huv
  have hcase : ∀ a b : Fin n → Bool, (hypercubeGraph n).Adj a b →
      simplicialIndex a < simplicialIndex b →
        simplicialIndex b - simplicialIndex a ≤ ∑ j ∈ Finset.range n, j.choose (j / 2) := by
    intro a b hab hlt
    let k := simplicialIndex a + 1
    have hk_le : k ≤ 2 ^ n := simplicialIndex_lt a
    have ha_mem : a ∈ simplicialSegment n k := mem_simplicialSegment.mpr (by omega)
    have hb_nb : b ∈ setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k) :=
      (mem_setClosedNeighborFinset (hypercubeGraph n)).mpr (Or.inr ⟨a, ha_mem, hab⟩)
    rw [setClosedNeighborFinset_simplicialSegment] at hb_nb
    have hb_idx : simplicialIndex b <
        #(setClosedNeighborFinset (hypercubeGraph n) (simplicialSegment n k)) :=
      mem_simplicialSegment.mp hb_nb
    have hcard_nb :=
      card_setClosedNeighborFinset_eq_add_card_setVertexBoundaryFinset
        (hypercubeGraph n) (simplicialSegment n k)
    rw [card_simplicialSegment hk_le] at hcard_nb
    have hbd := card_setVertexBoundaryFinset_simplicialSegment_le_sum n k
    omega
  rcases simplicialLt_trichotomous u v with hlt | rfl | hlt
  · have hidx := simplicialIndex_lt_iff.mpr hlt
    have hle := hcase u v huv hidx
    simp only [simplicialNumbering_apply_val, Nat.dist_eq_max_sub_min]
    omega
  · exact absurd rfl ((hypercubeGraph n).ne_of_adj huv)
  · have hidx := simplicialIndex_lt_iff.mpr hlt
    have hle := hcase v u huv.symm hidx
    simp only [simplicialNumbering_apply_val, Nat.dist_eq_max_sub_min]
    omega

/-- Peak segment size `harperPeakSize n` attaining the maximum hypercube vertex boundary
`∑ j ∈ range n, j.choose (j / 2)`. -/
def harperPeakSize : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => levelSum (m + 1) ((m + 2) / 2) + harperPeakSize (m + 1)

@[simp]
theorem harperPeakSize_zero : harperPeakSize 0 = 0 := by rfl

@[simp]
theorem harperPeakSize_one : harperPeakSize 1 = 1 := by rfl

theorem harperPeakSize_succ_succ (m : ℕ) :
    harperPeakSize (m + 2) = levelSum (m + 1) ((m + 2) / 2) + harperPeakSize (m + 1) := by rfl

private theorem harperPeakSize_bounds :
    ∀ n : ℕ, 1 ≤ n →
      levelSum n (n / 2) ≤ harperPeakSize n ∧ harperPeakSize n ≤ levelSum n (n / 2 + 1)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp [levelSum_succ]
  | m + 2, _ => by
    have ih := harperPeakSize_bounds (m + 1) (by omega)
    rw [harperPeakSize_succ_succ]
    rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hdiv1 : (m + 1) / 2 = r := by omega
      have hdiv2 : (m + 2) / 2 = r := by omega
      rw [hdiv1] at ih
      rw [hdiv2]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      have hlo : levelSum (m + 2) (r' + 1) ≤
          levelSum (m + 1) (r' + 1) + harperPeakSize (m + 1) := by
        calc
          levelSum (m + 2) (r' + 1) = levelSum (m + 1) (r' + 1) + levelSum (m + 1) r' :=
            levelSum_succ_succ (m + 1) r'
          _ ≤ levelSum (m + 1) (r' + 1) + levelSum (m + 1) (r' + 1) :=
            Nat.add_le_add_left (levelSum_mono (m + 1) (by omega)) _
          _ ≤ levelSum (m + 1) (r' + 1) + harperPeakSize (m + 1) :=
            Nat.add_le_add_left ih.1 _
      have hhi : levelSum (m + 1) (r' + 1) + harperPeakSize (m + 1) ≤
          levelSum (m + 2) (r' + 2) := by
        calc
          levelSum (m + 1) (r' + 1) + harperPeakSize (m + 1)
              ≤ levelSum (m + 1) (r' + 1) + levelSum (m + 1) (r' + 2) :=
            Nat.add_le_add_left ih.2 _
          _ = levelSum (m + 2) (r' + 2) := by
            rw [Nat.add_comm, levelSum_succ_succ (m + 1) (r' + 1)]
      exact ⟨hlo, hhi⟩
    · have hdiv1 : (m + 1) / 2 = r := by omega
      have hdiv2 : (m + 2) / 2 = r + 1 := by omega
      rw [hdiv1] at ih
      rw [hdiv2]
      have hlo : levelSum (m + 2) (r + 1) ≤
          levelSum (m + 1) (r + 1) + harperPeakSize (m + 1) := by
        calc
          levelSum (m + 2) (r + 1) = levelSum (m + 1) (r + 1) + levelSum (m + 1) r :=
            levelSum_succ_succ (m + 1) r
          _ ≤ levelSum (m + 1) (r + 1) + harperPeakSize (m + 1) :=
            Nat.add_le_add_left ih.1 _
      have hhi : levelSum (m + 1) (r + 1) + harperPeakSize (m + 1) ≤
          levelSum (m + 2) (r + 2) := by
        calc
          levelSum (m + 1) (r + 1) + harperPeakSize (m + 1)
              ≤ levelSum (m + 1) (r + 1) + levelSum (m + 1) (r + 1) :=
            Nat.add_le_add_left ih.2 _
          _ ≤ levelSum (m + 1) (r + 1) + levelSum (m + 1) (r + 2) :=
            Nat.add_le_add_left (levelSum_mono (m + 1) (by omega)) _
          _ = levelSum (m + 2) (r + 2) := by
            rw [Nat.add_comm, levelSum_succ_succ (m + 1) (r + 1)]
      exact ⟨hlo, hhi⟩

private theorem harperPeakSize_le_two_pow (n : ℕ) : harperPeakSize n ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (harperPeakSize_bounds n hn).2.trans (levelSum_le_two_pow n _)

private theorem harperPeakSegment_downwardClosed {m : ℕ}
    (hbd : levelSum (m + 1) ((m + 1) / 2) ≤ harperPeakSize (m + 1) ∧
      harperPeakSize (m + 1) ≤ levelSum (m + 1) ((m + 1) / 2 + 1)) :
    let w := (m + 2) / 2
    let k₀ := if Even (m + 1) then harperPeakSize (m + 1) else levelSum (m + 1) w
    let k₁ := if Even (m + 1) then levelSum (m + 1) w else harperPeakSize (m + 1)
    let A : Finset (Fin (m + 2) → Bool) :=
      (simplicialSegment (m + 1) k₀).image (Fin.cons (α := fun _ ↦ Bool) false) ∪
        (simplicialSegment (m + 1) k₁).image (Fin.cons (α := fun _ ↦ Bool) true)
    ∀ ⦃x y : Fin (m + 2) → Bool⦄, x ∈ A → simplicialLe y x → y ∈ A := by
  intro w k₀ k₁ A x y hxA hyx
  have hwt_yx : cubeWeight y ≤ cubeWeight x := cubeWeight_le_of_simplicialLe hyx
  have hx_eq : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
  have hy_eq : Fin.cons (y 0) (Fin.tail y) = y := Fin.cons_self_tail y
  have hmem_false : ∀ z : Fin (m + 1) → Bool,
      Fin.cons false z ∈ A ↔ z ∈ simplicialSegment (m + 1) k₀ := fun z ↦ by
    simp only [A, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨z', hz', heq⟩ | ⟨z', _, heq⟩)
      · exact (cons_bool_inj false heq) ▸ hz'
      · have h0 := congrFun heq 0; simp at h0
    · intro hz
      exact Or.inl ⟨z, hz, rfl⟩
  have hmem_true : ∀ z : Fin (m + 1) → Bool,
      Fin.cons true z ∈ A ↔ z ∈ simplicialSegment (m + 1) k₁ := fun z ↦ by
    simp only [A, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨z', _, heq⟩ | ⟨z', hz', heq⟩)
      · have h0 := congrFun heq 0; simp at h0
      · exact (cons_bool_inj true heq) ▸ hz'
    · intro hz
      exact Or.inr ⟨z, hz, rfl⟩
  cases hx0 : x 0 <;> cases hy0 : y 0
  · have hx' : Fin.cons false (Fin.tail x) = x := hx0 ▸ hx_eq
    have hy' : Fin.cons false (Fin.tail y) = y := hy0 ▸ hy_eq
    have hle_rem : simplicialLe (Fin.tail y) (Fin.tail x) := by
      rw [← simplicialLe_cons_iff false, hx', hy']
      exact hyx
    have hx_mem : Fin.tail x ∈ simplicialSegment (m + 1) k₀ :=
      (hmem_false _).mp (hx' ▸ hxA)
    rw [← hy']
    exact (hmem_false _).mpr (isDownwardClosed_simplicialSegment hx_mem hle_rem)
  · have hx' : Fin.cons false (Fin.tail x) = x := hx0 ▸ hx_eq
    have hy' : Fin.cons true (Fin.tail y) = y := hy0 ▸ hy_eq
    have hx_mem : Fin.tail x ∈ simplicialSegment (m + 1) k₀ :=
      (hmem_false _).mp (hx' ▸ hxA)
    have hwt_y : cubeWeight (Fin.tail y) + 1 = cubeWeight y := by
      conv_rhs => rw [← hy']
      simp
    have hwt_x : cubeWeight (Fin.tail x) = cubeWeight x := by
      conv_rhs => rw [← hx']
      simp
    rw [← hy', hmem_true]
    by_cases he : Even (m + 1)
    · simp only [k₁, he, ↓reduceIte]
      have hle_k₀ : k₀ ≤ levelSum (m + 1) (w + 1) := by
        simp only [k₀, he, ↓reduceIte]
        obtain ⟨r, hr⟩ := he
        have hdiv : (m + 1) / 2 = r := by omega
        have hwr : w = r := by omega
        rw [hwr, ← hdiv]
        exact hbd.2
      have hx_seg : Fin.tail x ∈ simplicialSegment (m + 1) (levelSum (m + 1) (w + 1)) :=
        simplicialSegment_mono hle_k₀ hx_mem
      rw [simplicialSegment_levelSum, Finset.mem_filter] at hx_seg
      rw [simplicialSegment_levelSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by omega⟩
    · have hx_seg : Fin.tail x ∈ simplicialSegment (m + 1) (levelSum (m + 1) w) := by
        simpa [k₀, he] using hx_mem
      rw [simplicialSegment_levelSum, Finset.mem_filter] at hx_seg
      simp only [k₁, he, ↓reduceIte]
      have hle_k₁ : levelSum (m + 1) (w - 1) ≤ harperPeakSize (m + 1) := by
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
        have hdiv : (m + 1) / 2 = r := by omega
        have hwr1 : w - 1 = r := by omega
        rw [hwr1, ← hdiv]
        exact hbd.1
      refine simplicialSegment_mono hle_k₁ ?_
      rw [simplicialSegment_levelSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by omega⟩
  · have hx' : Fin.cons true (Fin.tail x) = x := hx0 ▸ hx_eq
    have hy' : Fin.cons false (Fin.tail y) = y := hy0 ▸ hy_eq
    have hx_mem : Fin.tail x ∈ simplicialSegment (m + 1) k₁ :=
      (hmem_true _).mp (hx' ▸ hxA)
    have hwt_x : cubeWeight (Fin.tail x) + 1 = cubeWeight x := by
      conv_rhs => rw [← hx']
      simp
    have hwt_y : cubeWeight (Fin.tail y) = cubeWeight y := by
      conv_rhs => rw [← hy']
      simp
    have hlt_wt : cubeWeight y < cubeWeight x := by
      rcases lt_or_eq_of_le hwt_yx with hlt | heq
      · exact hlt
      · exfalso
        have hgt : simplicialLt x y := by
          right
          refine ⟨heq.symm, 0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), hx0, hy0⟩
        exact simplicialLt_iff_not_simplicialLe.mp hgt hyx
    have hwt_y_lt : cubeWeight (Fin.tail y) < w := by
      have hx_seg : Fin.tail x ∈ simplicialSegment (m + 1) (levelSum (m + 1) w) := by
        by_cases he : Even (m + 1)
        · simpa [k₁, he] using hx_mem
        · refine simplicialSegment_mono ?_ hx_mem
          simp only [k₁, he, ↓reduceIte]
          obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
          have hdiv : (m + 1) / 2 = r := by omega
          have hwr : w = r + 1 := by omega
          rw [hwr, ← hdiv]
          exact hbd.2
      rw [simplicialSegment_levelSum, Finset.mem_filter] at hx_seg
      omega
    rw [← hy', hmem_false]
    by_cases he : Even (m + 1)
    · simp only [k₀, he, ↓reduceIte]
      have hle_k₀ : levelSum (m + 1) w ≤ harperPeakSize (m + 1) := by
        obtain ⟨r, hr⟩ := he
        have hdiv : (m + 1) / 2 = r := by omega
        have hwr : w = r := by omega
        rw [hwr, ← hdiv]
        exact hbd.1
      refine simplicialSegment_mono hle_k₀ ?_
      rw [simplicialSegment_levelSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwt_y_lt⟩
    · simp only [k₀, he, ↓reduceIte]
      rw [simplicialSegment_levelSum, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwt_y_lt⟩
  · have hx' : Fin.cons true (Fin.tail x) = x := hx0 ▸ hx_eq
    have hy' : Fin.cons true (Fin.tail y) = y := hy0 ▸ hy_eq
    have hle_rem : simplicialLe (Fin.tail y) (Fin.tail x) := by
      rw [← simplicialLe_cons_iff true, hx', hy']
      exact hyx
    have hx_mem : Fin.tail x ∈ simplicialSegment (m + 1) k₁ :=
      (hmem_true _).mp (hx' ▸ hxA)
    rw [← hy']
    exact (hmem_true _).mpr (isDownwardClosed_simplicialSegment hx_mem hle_rem)

private theorem setVertexBoundaryFinset_simplicialSegment_harperPeakSize :
    ∀ n : ℕ,
      ∑ j ∈ Finset.range n, j.choose (j / 2) ≤
        #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n (harperPeakSize n)))
  | 0 => by simp
  | 1 => by
    simp only [Finset.range_one, Finset.sum_singleton, harperPeakSize_one]
    have hls : levelSum 1 1 = 1 := by simp [levelSum_succ]
    have hbd := setVertexBoundaryFinset_simplicialSegment_levelSum (n := 1) (w := 1) le_rfl
    rw [hls] at hbd
    simp [hbd]
  | m + 2 => by
    have ih := setVertexBoundaryFinset_simplicialSegment_harperPeakSize (m + 1)
    have hbd := harperPeakSize_bounds (m + 1) (by omega)
    let w : ℕ := (m + 2) / 2
    let k₀ : ℕ := if Even (m + 1) then harperPeakSize (m + 1) else levelSum (m + 1) w
    let k₁ : ℕ := if Even (m + 1) then levelSum (m + 1) w else harperPeakSize (m + 1)
    have hw_pos : 1 ≤ w := by omega
    have hk1_le_k0 : k₁ ≤ k₀ := by
      by_cases he : Even (m + 1)
      · simp only [k₀, k₁, he, ↓reduceIte]
        obtain ⟨r, hr⟩ := he
        have hdiv1 : (m + 1) / 2 = r := by omega
        have hdiv2 : w = r := by omega
        rw [hdiv2, ← hdiv1]
        exact hbd.1
      · simp only [k₀, k₁, he, ↓reduceIte]
        obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
        have hdiv1 : (m + 1) / 2 = r := by omega
        have hdiv2 : w = r + 1 := by omega
        rw [hdiv2, ← hdiv1]
        exact hbd.2
    have hk0_le : k₀ ≤ 2 ^ (m + 1) := by
      by_cases he : Even (m + 1)
      · simp only [k₀, he, ↓reduceIte]
        exact harperPeakSize_le_two_pow (m + 1)
      · simp only [k₀, he, ↓reduceIte]
        exact levelSum_le_two_pow (m + 1) w
    have hk1_le : k₁ ≤ 2 ^ (m + 1) := hk1_le_k0.trans hk0_le
    let A : Finset (Fin (m + 2) → Bool) :=
      (simplicialSegment (m + 1) k₀).image (Fin.cons (α := fun _ ↦ Bool) false) ∪
        (simplicialSegment (m + 1) k₁).image (Fin.cons (α := fun _ ↦ Bool) true)
    have hdisj : Disjoint
        ((simplicialSegment (m + 1) k₀).image (Fin.cons (α := fun _ ↦ Bool) false))
        ((simplicialSegment (m + 1) k₁).image (Fin.cons (α := fun _ ↦ Bool) true)) := by
      rw [Finset.disjoint_left]
      rintro y hy0 hy1
      rw [Finset.mem_image] at hy0 hy1
      rcases hy0 with ⟨x₀, _, rfl⟩
      rcases hy1 with ⟨x₁, _, heq⟩
      have h0 := congrFun heq 0
      simp at h0
    have hA_card : A.card = harperPeakSize (m + 2) := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (cons_bool_inj false),
        Finset.card_image_of_injective _ (cons_bool_inj true),
        card_simplicialSegment hk0_le, card_simplicialSegment hk1_le, harperPeakSize_succ_succ]
      by_cases he : Even (m + 1)
      · simp [k₀, k₁, w, he, Nat.add_comm]
      · simp [k₀, k₁, w, he]
    have hA_eq : A = simplicialSegment (m + 2) (harperPeakSize (m + 2)) :=
      hA_card ▸ simplicialSegment_eq_of_downwardClosed (harperPeakSegment_downwardClosed hbd)
    have hs0 : sliceFinset 0 false (simplicialSegment (m + 2) (harperPeakSize (m + 2))) =
        simplicialSegment (m + 1) k₀ := by
      rw [← hA_eq]
      ext x
      rw [mem_sliceFinset, Fin.insertNth_zero']
      simp only [A, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨x', hx', heq⟩ | ⟨x', _, heq⟩)
        · exact (cons_bool_inj false heq) ▸ hx'
        · have h0 := congrFun heq 0; simp at h0
      · intro hx
        exact Or.inl ⟨x, hx, rfl⟩
    have hs1 : sliceFinset 0 true (simplicialSegment (m + 2) (harperPeakSize (m + 2))) =
        simplicialSegment (m + 1) k₁ := by
      rw [← hA_eq]
      ext x
      rw [mem_sliceFinset, Fin.insertNth_zero']
      simp only [A, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (⟨x', _, heq⟩ | ⟨x', hx', heq⟩)
        · have h0 := congrFun heq 0; simp at h0
        · exact (cons_bool_inj true heq) ▸ hx'
      · intro hx
        exact Or.inr ⟨x, hx, rfl⟩
    have hk0_card :
        (sliceFinset 0 false (simplicialSegment (m + 2) (harperPeakSize (m + 2)))).card = k₀ := by
      rw [hs0, card_simplicialSegment hk0_le]
    have hk1_card :
        (sliceFinset 0 true (simplicialSegment (m + 2) (harperPeakSize (m + 2)))).card = k₁ := by
      rw [hs1, card_simplicialSegment hk1_le]
    have hdecomp := card_setVertexBoundaryFinset_slice_decompose (m := m + 1)
      (k := harperPeakSize (m + 2)) (by rw [hk0_card, hk1_card]; exact hk1_le_k0)
    rw [hk0_card, hk1_card] at hdecomp
    rw [hdecomp, Finset.sum_range_succ]
    have hchoose_w : (m + 1).choose w = (m + 1).choose ((m + 1) / 2) := by
      by_cases he : Even (m + 1)
      · obtain ⟨r, hr⟩ := he
        have hw_eq : w = (m + 1) / 2 := by omega
        rw [hw_eq]
      · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
        have h1 : w = m + 1 - (m + 1) / 2 := by omega
        rw [h1, Nat.choose_symm (by omega)]
    have hw_bd := setVertexBoundaryFinset_simplicialSegment_levelSum (n := m + 1) (w := w) hw_pos
    by_cases he : Even (m + 1)
    · simp only [k₀, k₁, he, ↓reduceIte]
      have hge1 : #(setVertexBoundaryFinset (hypercubeGraph (m + 1))
          (simplicialSegment (m + 1) (levelSum (m + 1) w))) ≤
          max (#(setVertexBoundaryFinset (hypercubeGraph (m + 1))
            (simplicialSegment (m + 1) (levelSum (m + 1) w))))
            (harperPeakSize (m + 1) - levelSum (m + 1) w) := le_max_left _ _
      omega
    · simp only [k₀, k₁, he, ↓reduceIte]
      have hge1 : #(setVertexBoundaryFinset (hypercubeGraph (m + 1))
          (simplicialSegment (m + 1) (harperPeakSize (m + 1)))) ≤
          max (#(setVertexBoundaryFinset (hypercubeGraph (m + 1))
            (simplicialSegment (m + 1) (harperPeakSize (m + 1)))))
            (levelSum (m + 1) w - harperPeakSize (m + 1)) := le_max_left _ _
      omega

/-- Explicit existence of an initial segment attaining the hypercube bandwidth sum. -/
theorem exists_simplicialSegment_setVertexBoundaryFinset_eq (n : ℕ) :
    ∃ k ≤ 2 ^ n,
      #(setVertexBoundaryFinset (hypercubeGraph n) (simplicialSegment n k)) =
        ∑ j ∈ Finset.range n, j.choose (j / 2) := by
  refine ⟨harperPeakSize n, harperPeakSize_le_two_pow n, le_antisymm ?_ ?_⟩
  · exact card_setVertexBoundaryFinset_simplicialSegment_le_sum n (harperPeakSize n)
  · exact setVertexBoundaryFinset_simplicialSegment_harperPeakSize n

/-- **Harper--Wang--Wu--Dumitrescu exact hypercube bandwidth theorem**:
for every `n : ℕ`, `bw(Q_n) = ∑ j ∈ range n, j.choose (j / 2)`. -/
theorem bandwidth_hypercubeGraph (n : ℕ) :
    (hypercubeGraph n).bandwidth = ∑ j ∈ Finset.range n, j.choose (j / 2) := by
  apply le_antisymm
  · exact (bandwidth_le_numberingBandwidth (hypercubeGraph n) (simplicialNumbering n)).trans
      (numberingBandwidth_simplicialNumbering_le n)
  · obtain ⟨k, hk, hbd_eq⟩ := exists_simplicialSegment_setVertexBoundaryFinset_eq n
    refine card_setVertexBoundaryFinset_le_bandwidth (hypercubeGraph n) (k := k)
      (by simpa using hk) fun S hScard ↦ ?_
    rw [← hbd_eq]
    exact card_setVertexBoundaryFinset_simplicialSegment_le hk hScard

/-- Exact bandwidth of the `Fin n`-subset hypercube `subsetHypercubeGraph (Fin n)`. -/
theorem bandwidth_subsetHypercubeGraph (n : ℕ) :
    (subsetHypercubeGraph (Fin n)).bandwidth = ∑ j ∈ Finset.range n, j.choose (j / 2) := by
  rw [← bandwidth_hypercubeGraph_eq_subsetHypercubeGraph, bandwidth_hypercubeGraph]

/-- Exact bandwidth of the `1`-based subset hypercube `subsetHypercubeGraph (Finset.Icc 1 n)`. -/
theorem bandwidth_subsetHypercubeGraph_Icc (n : ℕ) :
    (subsetHypercubeGraph (Finset.Icc 1 n)).bandwidth =
      ∑ j ∈ Finset.range n, j.choose (j / 2) := by
  rw [← bandwidth_hypercubeGraph_eq_subsetHypercubeGraph_Icc, bandwidth_hypercubeGraph]

/-- Concrete witness: `bw(Q_3) = 4`. -/
@[simp]
theorem bandwidth_hypercubeGraph_three : (hypercubeGraph 3).bandwidth = 4 := by
  rw [bandwidth_hypercubeGraph]
  decide

/-- Concrete witness: `bw(Q_4) = 7`. -/
@[simp]
theorem bandwidth_hypercubeGraph_four : (hypercubeGraph 4).bandwidth = 7 := by
  rw [bandwidth_hypercubeGraph]
  decide

end BandwidthExact

end PaperLib.SimpleGraph
