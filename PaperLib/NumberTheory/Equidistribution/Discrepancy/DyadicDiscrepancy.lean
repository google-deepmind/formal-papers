module

public import PaperLib.NumberTheory.Discrepancy.MeasureDiscrepancy
public import PaperLib.Combinatorics.Discrepancy.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real

/-!
# Dyadic Prefix Decompositions, Quantile Approximation, and Halving Transference

Unconditional combinatorial and measure-theoretic tools connecting finite-set discrepancy with
measure-theoretic star discrepancy on $[0, 1]^d$, developed under standard Lean axioms:

* **Canonical dyadic intervals and binary prefix decomposition**: the finite type
  `DyadicInterval L` of canonical dyadic intervals at scale $L$ covering $\{0, \dots, 2^L - 1\}$,
  the exact depth count $L + 1$ at every point $x < 2^L$, and the recursive decomposition
  `dyadicPrefixDecomp L R` of $[0, R)$ ($R \le 2^L$) into at most $L + 1$ pairwise disjoint
  canonical dyadic intervals.
* **Tie-safe rank-space reduction**: coordinate ranks `coordRank` and thresholds `rankThreshold`
  for finite point sets in $\mathbb{R}^d$, preserving coordinatewise comparisons even in the
  presence of ties.
* **Deterministic quantile-grid approximation**: approximating any Borel probability measure $\mu$
  supported on $[0, 1]^d$ (including measures with arbitrary atoms) within $\varepsilon > 0$ in
  star discrepancy by an $(N \cdot 2^R)$-point empirical measure.
* **Balanced halving and iterated halving transference**: balancing a low-discrepancy $\pm 1$
  coloring of a $2k$-point set to halve its cardinality with star discrepancy at most $B / k$,
  and iterating along a geometric series to transfer combinatorial Tusnády bounds
  $K (\log m)^{d - 1/2}$ into measure star discrepancy bounds
  $C (\log N)^{d - 1/2} / N$ for every Borel probability measure supported on $[0, 1]^d$.

## Main definitions

* `PaperLib.NumberTheory.Discrepancy.DyadicInterval`,
  `PaperLib.NumberTheory.Discrepancy.memDyadicInterval`,
  `PaperLib.NumberTheory.Discrepancy.dyadicPrefixDecomp`: canonical dyadic intervals and binary
  prefix decompositions.
* `PaperLib.NumberTheory.Discrepancy.coordRank`,
  `PaperLib.NumberTheory.Discrepancy.rankThreshold`: tie-safe coordinate ranks and rank thresholds.

## Main results

* `PaperLib.NumberTheory.Discrepancy.card_filter_memDyadicInterval`,
  `PaperLib.NumberTheory.Discrepancy.card_dyadicPrefixDecomp_lt_le`,
  `PaperLib.NumberTheory.Discrepancy.card_dyadicPrefixDecomp_le`,
  `PaperLib.NumberTheory.Discrepancy.pairwiseDisjoint_dyadicPrefixDecomp`,
  `PaperLib.NumberTheory.Discrepancy.mem_dyadicPrefixDecomp_iff`: exact dyadic depth and prefix
  decomposition properties.
* `PaperLib.NumberTheory.Discrepancy.coordRank_lt`,
  `PaperLib.NumberTheory.Discrepancy.rankThreshold_le`,
  `PaperLib.NumberTheory.Discrepancy.le_iff_coordRank_lt_rankThreshold`: order-preserving rank
  reduction.
* `PaperLib.NumberTheory.Discrepancy.exists_empiricalPointMeasure_dyadic_approx`: deterministic
  quantile-grid finite-sample approximation with dyadic sample size $N \cdot 2^R$.
* `PaperLib.NumberTheory.Discrepancy.exists_balanced_signVector_of_box_bound`,
  `PaperLib.NumberTheory.Discrepancy.exists_iterated_halving_measureStarDiscrepancy_le`,
  `PaperLib.NumberTheory.Discrepancy.exists_measureStarDiscrepancy_le_of_tusnady_bound`: balanced
  halving and the Aistleitner–Bilyk–Nikolov transference principle.

## References

* C. Aistleitner, D. Bilyk, and A. Nikolov, *Tusnády's problem, the transference principle, and
  non-uniform QMC sampling*, in *Monte Carlo and Quasi-Monte Carlo Methods (MCQMC 2016)*,
  Springer Proceedings in Mathematics & Statistics, vol. 241 (2018), pp. 169–180.
* Balázs Maga, *On the approximation of permutons*, arXiv:2605.02298 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal Topology

namespace PaperLib.NumberTheory.Discrepancy

/-! ### 1. Canonical 1D Dyadic Intervals and Binary Prefix Decomposition -/

/-- A canonical 1D dyadic interval at scale `L`, specified by a level `s ∈ {0, ..., L}` and an
index `a ∈ {0, ..., 2 ^ (L - s) - 1}`, representing the half-open integer interval
`[a * 2 ^ s, (a + 1) * 2 ^ s) ⊆ {0, ..., 2 ^ L - 1}`. -/
@[ext]
structure DyadicInterval (L : ℕ) where
  /-- Dyadic level `s` with `0 ≤ s ≤ L`. -/
  level : Fin (L + 1)
  /-- Interval index `a` at level `s`, satisfying `0 ≤ a < 2 ^ (L - s)`. -/
  index : Fin (2 ^ (L - level.val))
  deriving DecidableEq

/-- Canonical `Fintype` instance on `DyadicInterval L`. -/
instance instFintypeDyadicInterval (L : ℕ) : Fintype (DyadicInterval L) :=
  Fintype.ofEquiv (Σ s : Fin (L + 1), Fin (2 ^ (L - s.val)))
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun I ↦ ⟨I.level, I.index⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Membership of a natural number `x` in a canonical dyadic interval `I`, holding iff
`I.index * 2 ^ I.level ≤ x < (I.index + 1) * 2 ^ I.level`. -/
@[expose] def memDyadicInterval {L : ℕ} (I : DyadicInterval L) (x : ℕ) : Prop :=
  I.index.val * 2 ^ I.level.val ≤ x ∧ x < (I.index.val + 1) * 2 ^ I.level.val

/-- Characterization of `memDyadicInterval`. -/
@[grind =]
theorem memDyadicInterval_iff {L : ℕ} (I : DyadicInterval L) (x : ℕ) :
    memDyadicInterval I x ↔
      I.index.val * 2 ^ I.level.val ≤ x ∧ x < (I.index.val + 1) * 2 ^ I.level.val := Iff.rfl

/-- Decidability of `memDyadicInterval`. -/
instance instDecidableMemDyadicInterval {L : ℕ} (I : DyadicInterval L) (x : ℕ) :
    Decidable (memDyadicInterval I x) :=
  decidable_of_iff _ (memDyadicInterval_iff I x).symm

/-- Every `x < 2 ^ L` belongs to exactly `L + 1` canonical dyadic intervals at scale `L`, namely
one interval at each level `s ∈ {0, ..., L}`. -/
theorem card_filter_memDyadicInterval {L x : ℕ} (hx : x < 2 ^ L) :
    (Finset.univ.filter fun I : DyadicInterval L ↦ memDyadicInterval I x).card = L + 1 := by
  have hdiv_lt (s : Fin (L + 1)) : x / 2 ^ s.val < 2 ^ (L - s.val) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s.val), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact hx
  let f : Fin (L + 1) → DyadicInterval L := fun s ↦ ⟨s, ⟨x / 2 ^ s.val, hdiv_lt s⟩⟩
  have hf_mem (s : Fin (L + 1)) : memDyadicInterval (f s) x := by
    rw [memDyadicInterval_iff]
    refine ⟨Nat.div_mul_le_self x (2 ^ s.val), ?_⟩
    have hpos : 0 < 2 ^ s.val := Nat.two_pow_pos s.val
    have hmod := Nat.div_add_mod x (2 ^ s.val)
    have hlt := Nat.mod_lt x hpos
    dsimp only [f]
    nlinarith
  have hcard : (Finset.univ : Finset (Fin (L + 1))).card =
      (Finset.univ.filter fun I : DyadicInterval L ↦ memDyadicInterval I x).card := by
    refine Finset.card_bij (fun s _ ↦ f s)
      (fun s _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_mem s⟩)
      (fun s₁ _ s₂ _ h ↦ congrArg DyadicInterval.level h) ?_
    intro I hI
    have hIx : memDyadicInterval I x := (Finset.mem_filter.mp hI).2
    rw [memDyadicInterval_iff] at hIx
    refine ⟨I.level, Finset.mem_univ _, ?_⟩
    have hpos : 0 < 2 ^ I.level.val := Nat.two_pow_pos I.level.val
    have hq_ge : I.index.val ≤ x / 2 ^ I.level.val := (Nat.le_div_iff_mul_le hpos).mpr hIx.1
    have hq_lt : x / 2 ^ I.level.val < I.index.val + 1 := (Nat.div_lt_iff_lt_mul hpos).mpr hIx.2
    have hq_eq : x / 2 ^ I.level.val = I.index.val := by omega
    cases I with
    | mk level index =>
      simp only [f]
      congr 1
      exact Fin.ext hq_eq
  simpa using hcard.symm

private def topDyadicInterval (L : ℕ) : DyadicInterval L :=
  ⟨⟨L, Nat.lt_succ_self L⟩, ⟨0, by simp⟩⟩

private theorem mem_topDyadicInterval_iff {L x : ℕ} :
    memDyadicInterval (topDyadicInterval L) x ↔ x < 2 ^ L := by
  simp [topDyadicInterval, memDyadicInterval_iff]

private def leftLift {L : ℕ} (I : DyadicInterval L) : DyadicInterval (L + 1) :=
  ⟨I.level.castSucc,
    ⟨I.index.val, lt_of_lt_of_le I.index.isLt
      (Nat.pow_le_pow_right (by omega) (by simp only [Fin.val_castSucc]; omega))⟩⟩

private theorem mem_leftLift_iff {L : ℕ} (I : DyadicInterval L) (x : ℕ) :
    memDyadicInterval (leftLift I) x ↔ memDyadicInterval I x := by
  simp [leftLift, memDyadicInterval_iff]

private def rightLift {L : ℕ} (I : DyadicInterval L) : DyadicInterval (L + 1) :=
  ⟨I.level.castSucc,
    ⟨I.index.val + 2 ^ (L - I.level.val), by
      have hsub : L + 1 - I.level.val = (L - I.level.val) + 1 := by omega
      change I.index.val + 2 ^ (L - I.level.val) < 2 ^ (L + 1 - I.level.val)
      rw [hsub, Nat.pow_succ]
      omega⟩⟩

private theorem mem_rightLift_iff {L : ℕ} (I : DyadicInterval L) (x : ℕ) :
    memDyadicInterval (rightLift I) x ↔ 2 ^ L ≤ x ∧ memDyadicInterval I (x - 2 ^ L) := by
  have hmul : 2 ^ (L - I.level.val) * 2 ^ I.level.val = 2 ^ L := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  simp only [rightLift, memDyadicInterval_iff, Fin.val_castSucc]
  have hlo : (I.index.val + 2 ^ (L - I.level.val)) * 2 ^ I.level.val =
      I.index.val * 2 ^ I.level.val + 2 ^ L := by
    rw [Nat.add_mul, hmul]
  have hhi : (I.index.val + 2 ^ (L - I.level.val) + 1) * 2 ^ I.level.val =
      (I.index.val + 1) * 2 ^ I.level.val + 2 ^ L := by
    calc
      (I.index.val + 2 ^ (L - I.level.val) + 1) * 2 ^ I.level.val
          = (I.index.val + 1 + 2 ^ (L - I.level.val)) * 2 ^ I.level.val := by ring
      _ = (I.index.val + 1) * 2 ^ I.level.val + 2 ^ (L - I.level.val) * 2 ^ I.level.val :=
          Nat.add_mul _ _ _
      _ = (I.index.val + 1) * 2 ^ I.level.val + 2 ^ L := by rw [hmul]
  rw [hlo, hhi]
  omega

/-- Canonical binary prefix decomposition of `[0, R)` (`R ≤ 2 ^ L`) into pairwise disjoint
canonical dyadic intervals at scale `L`. -/
def dyadicPrefixDecomp : (L : ℕ) → ℕ → Finset (DyadicInterval L)
  | 0, R => if R = 0 then ∅ else {topDyadicInterval 0}
  | L + 1, R =>
      if 2 ^ (L + 1) ≤ R then {topDyadicInterval (L + 1)}
      else if R < 2 ^ L then (dyadicPrefixDecomp L R).image leftLift
      else insert (leftLift (topDyadicInterval L))
        ((dyadicPrefixDecomp L (R - 2 ^ L)).image rightLift)

/-- When `R < 2 ^ L`, the canonical prefix decomposition `dyadicPrefixDecomp L R` uses at most `L`
dyadic intervals. -/
theorem card_dyadicPrefixDecomp_lt_le :
    ∀ (L R : ℕ), R < 2 ^ L → (dyadicPrefixDecomp L R).card ≤ L
  | 0, R, hR => by
    have h0 : R = 0 := by simpa using hR
    simp [dyadicPrefixDecomp, h0]
  | L + 1, R, hR => by
    have hnot : ¬ 2 ^ (L + 1) ≤ R := not_le.mpr hR
    simp only [dyadicPrefixDecomp, hnot, ↓reduceIte]
    split_ifs with hlt
    · exact (Finset.card_image_le).trans ((card_dyadicPrefixDecomp_lt_le L R hlt).trans (by omega))
    · have hsub : R - 2 ^ L < 2 ^ L := by
        rw [Nat.pow_succ] at hR
        omega
      have ih := card_dyadicPrefixDecomp_lt_le L (R - 2 ^ L) hsub
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_image_le (s := dyadicPrefixDecomp L (R - 2 ^ L)) (f := rightLift)
        omega)

/-- The canonical prefix decomposition `dyadicPrefixDecomp L R` uses at most `L + 1` dyadic
intervals. -/
theorem card_dyadicPrefixDecomp_le (L R : ℕ) :
    (dyadicPrefixDecomp L R).card ≤ L + 1 := by
  by_cases hlt : R < 2 ^ L
  · exact (card_dyadicPrefixDecomp_lt_le L R hlt).trans (Nat.le_succ L)
  · cases L with
    | zero =>
      have hne : R ≠ 0 := by simp at hlt; omega
      simp [dyadicPrefixDecomp, hne]
    | succ L =>
      have hge : 2 ^ (L + 1) ≤ R := not_lt.mp hlt
      simp [dyadicPrefixDecomp, hge]

/-- The intervals in `dyadicPrefixDecomp L R` (`R ≤ 2 ^ L`) are pairwise disjoint on `ℕ`. -/
theorem pairwiseDisjoint_dyadicPrefixDecomp :
    ∀ {L R : ℕ}, R ≤ 2 ^ L →
      ∀ I ∈ dyadicPrefixDecomp L R, ∀ J ∈ dyadicPrefixDecomp L R, I ≠ J →
        ∀ x : ℕ, ¬ (memDyadicInterval I x ∧ memDyadicInterval J x)
  | 0, R, _, I, hI, J, hJ, hne, x => by
    simp only [dyadicPrefixDecomp] at hI hJ
    split_ifs at hI hJ
    · simp at hI
    · simp only [Finset.mem_singleton] at hI hJ
      exact absurd (hI.trans hJ.symm) hne
  | L + 1, R, hR, I, hI, J, hJ, hne, x => by
    simp only [dyadicPrefixDecomp] at hI hJ
    split_ifs at hI hJ with hge hlt
    · simp only [Finset.mem_singleton] at hI hJ
      exact absurd (hI.trans hJ.symm) hne
    · rcases Finset.mem_image.mp hI with ⟨I₀, hI₀, rfl⟩
      rcases Finset.mem_image.mp hJ with ⟨J₀, hJ₀, rfl⟩
      have hne₀ : I₀ ≠ J₀ := fun h ↦ hne (congrArg leftLift h)
      rw [mem_leftLift_iff, mem_leftLift_iff]
      exact pairwiseDisjoint_dyadicPrefixDecomp (le_of_lt hlt) I₀ hI₀ J₀ hJ₀ hne₀ x
    · have hsub : R - 2 ^ L ≤ 2 ^ L := by
        rw [Nat.pow_succ] at hR
        omega
      rcases Finset.mem_insert.mp hI with rfl | hI'
      · rcases Finset.mem_insert.mp hJ with hEq | hJ'
        · exact absurd hEq.symm hne
        · rcases Finset.mem_image.mp hJ' with ⟨J₀, _, rfl⟩
          rw [mem_leftLift_iff, mem_topDyadicInterval_iff, mem_rightLift_iff]
          omega
      · rcases Finset.mem_image.mp hI' with ⟨I₀, hI₀, rfl⟩
        rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · rw [mem_leftLift_iff, mem_topDyadicInterval_iff, mem_rightLift_iff]
          omega
        · rcases Finset.mem_image.mp hJ' with ⟨J₀, hJ₀, rfl⟩
          have hne₀ : I₀ ≠ J₀ := fun h ↦ hne (congrArg rightLift h)
          rw [mem_rightLift_iff, mem_rightLift_iff]
          rintro ⟨⟨_, hxI⟩, ⟨_, hxJ⟩⟩
          exact pairwiseDisjoint_dyadicPrefixDecomp hsub I₀ hI₀ J₀ hJ₀ hne₀ (x - 2 ^ L) ⟨hxI, hxJ⟩

/-- For `R ≤ 2 ^ L`, the canonical dyadic intervals in `dyadicPrefixDecomp L R` cover precisely
the prefix `{x : ℕ | x < R}`. -/
theorem mem_dyadicPrefixDecomp_iff :
    ∀ {L R : ℕ}, R ≤ 2 ^ L → ∀ {x : ℕ},
      (∃ I ∈ dyadicPrefixDecomp L R, memDyadicInterval I x) ↔ x < R
  | 0, R, hR, x => by
    simp only [dyadicPrefixDecomp]
    split_ifs with h0
    · subst h0; simp
    · have hR1 : R = 1 := by simp at hR; omega
      subst hR1
      simp only [Finset.mem_singleton, exists_eq_left]
      exact mem_topDyadicInterval_iff
  | L + 1, R, hR, x => by
    simp only [dyadicPrefixDecomp]
    split_ifs with hge hlt
    · have hEq : R = 2 ^ (L + 1) := le_antisymm hR hge
      subst hEq
      simp only [Finset.mem_singleton, exists_eq_left]
      exact mem_topDyadicInterval_iff
    · constructor
      · rintro ⟨I, hI, hxI⟩
        rcases Finset.mem_image.mp hI with ⟨I₀, hI₀, rfl⟩
        rw [mem_leftLift_iff] at hxI
        exact (mem_dyadicPrefixDecomp_iff (le_of_lt hlt)).mp ⟨I₀, hI₀, hxI⟩
      · intro hx
        rcases (mem_dyadicPrefixDecomp_iff (le_of_lt hlt)).mpr hx with ⟨I₀, hI₀, hxI₀⟩
        exact ⟨leftLift I₀, Finset.mem_image.mpr ⟨I₀, hI₀, rfl⟩,
          (mem_leftLift_iff I₀ x).mpr hxI₀⟩
    · have hgeL : 2 ^ L ≤ R := not_lt.mp hlt
      have hsub : R - 2 ^ L ≤ 2 ^ L := by
        rw [Nat.pow_succ] at hR
        omega
      constructor
      · rintro ⟨I, hI, hxI⟩
        rcases Finset.mem_insert.mp hI with rfl | hI'
        · rw [mem_leftLift_iff, mem_topDyadicInterval_iff] at hxI
          omega
        · rcases Finset.mem_image.mp hI' with ⟨I₀, hI₀, rfl⟩
          rw [mem_rightLift_iff] at hxI
          have hlt' := (mem_dyadicPrefixDecomp_iff hsub).mp ⟨I₀, hI₀, hxI.2⟩
          omega
      · intro hx
        by_cases hxL : x < 2 ^ L
        · exact ⟨leftLift (topDyadicInterval L), Finset.mem_insert_self _ _,
            (mem_leftLift_iff _ _).mpr (mem_topDyadicInterval_iff.mpr hxL)⟩
        · have hge_x : 2 ^ L ≤ x := not_lt.mp hxL
          have hlt' : x - 2 ^ L < R - 2 ^ L := by omega
          rcases (mem_dyadicPrefixDecomp_iff hsub).mpr hlt' with ⟨I₀, hI₀, hxI₀⟩
          refine ⟨rightLift I₀, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨I₀, hI₀, rfl⟩), ?_⟩
          exact (mem_rightLift_iff I₀ x).mpr ⟨hge_x, hxI₀⟩

/-! ### 2. Tie-Safe Rank-Space Reduction -/

/-- The tie-safe rank of point `j` in coordinate `i`: the number of distinct coordinate values
among `{P k i | k : Fin m}` that are strictly smaller than `P j i`. -/
@[expose] noncomputable def coordRank {m d : ℕ} (P : Fin m → Fin d → ℝ)
    (i : Fin d) (j : Fin m) : ℕ := by
  classical exact ((Finset.univ.image fun k : Fin m ↦ P k i).filter fun x ↦ x < P j i).card

/-- Evaluation of `coordRank` with arbitrary decidability instances. -/
@[grind =]
theorem coordRank_eq_card_filter {m d : ℕ} (P : Fin m → Fin d → ℝ) (i : Fin d) (j : Fin m)
    [DecidableEq ℝ] [DecidablePred fun x : ℝ ↦ x < P j i] :
    coordRank P i j =
      ((Finset.univ.image fun k : Fin m ↦ P k i).filter fun x ↦ x < P j i).card := by
  dsimp only [coordRank]; congr 1; ext x; simp

/-- The tie-safe rank threshold corresponding to a real cutoff `t` in coordinate `i`: the number of
distinct coordinate values among `{P k i | k : Fin m}` that are at most `t`. -/
@[expose] noncomputable def rankThreshold {m d : ℕ} (P : Fin m → Fin d → ℝ)
    (i : Fin d) (t : ℝ) : ℕ := by
  classical exact ((Finset.univ.image fun k : Fin m ↦ P k i).filter fun x ↦ x ≤ t).card

/-- Evaluation of `rankThreshold` with arbitrary decidability instances. -/
@[grind =]
theorem rankThreshold_eq_card_filter {m d : ℕ} (P : Fin m → Fin d → ℝ) (i : Fin d) (t : ℝ)
    [DecidableEq ℝ] [DecidablePred fun x : ℝ ↦ x ≤ t] :
    rankThreshold P i t =
      ((Finset.univ.image fun k : Fin m ↦ P k i).filter fun x ↦ x ≤ t).card := by
  dsimp only [rankThreshold]; congr 1; ext x; simp

/-- Every coordinate rank `coordRank P i j` is strictly less than the number of points `m`. -/
theorem coordRank_lt {m d : ℕ} (P : Fin m → Fin d → ℝ) (i : Fin d) (j : Fin m) :
    coordRank P i j < m := by
  classical
  rw [coordRank_eq_card_filter]
  let S : Finset ℝ := Finset.univ.image fun k : Fin m ↦ P k i
  have hssub : S.filter (fun x ↦ x < P j i) ⊂ S := by
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)]
    exact ⟨P j i, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, by simp⟩
  have h1 : (S.filter fun x ↦ x < P j i).card < S.card := Finset.card_lt_card hssub
  have h2 : S.card ≤ m := by
    simpa [S] using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
      (f := fun k : Fin m ↦ P k i)
  exact lt_of_lt_of_le h1 h2

/-- Every rank threshold `rankThreshold P i t` is at most `m`. -/
theorem rankThreshold_le {m d : ℕ} (P : Fin m → Fin d → ℝ) (i : Fin d) (t : ℝ) :
    rankThreshold P i t ≤ m := by
  classical
  rw [rankThreshold_eq_card_filter]
  let S : Finset ℝ := Finset.univ.image fun k : Fin m ↦ P k i
  have h1 : (S.filter fun x ↦ x ≤ t).card ≤ S.card := Finset.card_filter_le S _
  have h2 : S.card ≤ m := by
    simpa [S] using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
      (f := fun k : Fin m ↦ P k i)
  exact h1.trans h2

/-- Coordinatewise inequality `P j i ≤ t` holds if and only if the tie-safe coordinate rank
`coordRank P i j` is strictly less than `rankThreshold P i t`. -/
theorem le_iff_coordRank_lt_rankThreshold {m d : ℕ} (P : Fin m → Fin d → ℝ) (i : Fin d)
    (j : Fin m) (t : ℝ) :
    P j i ≤ t ↔ coordRank P i j < rankThreshold P i t := by
  classical
  rw [coordRank_eq_card_filter, rankThreshold_eq_card_filter]
  let S : Finset ℝ := Finset.univ.image fun k : Fin m ↦ P k i
  constructor
  · intro hle
    have hsub : S.filter (fun x ↦ x < P j i) ⊆ S.filter (fun x ↦ x ≤ t) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxlt⟩
      exact Finset.mem_filter.mpr ⟨hxS, le_trans hxlt.le hle⟩
    have hssub : S.filter (fun x ↦ x < P j i) ⊂ S.filter (fun x ↦ x ≤ t) := by
      rw [Finset.ssubset_iff_of_subset hsub]
      refine ⟨P j i, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩, hle⟩, by simp⟩
    exact Finset.card_lt_card hssub
  · intro hlt
    change (S.filter fun x ↦ x < P j i).card < (S.filter fun x ↦ x ≤ t).card at hlt
    by_contra hnot
    have hgt : t < P j i := lt_of_not_ge hnot
    have hsub : S.filter (fun x ↦ x ≤ t) ⊆ S.filter (fun x ↦ x < P j i) := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxle⟩
      exact Finset.mem_filter.mpr ⟨hxS, lt_of_le_of_lt hxle hgt⟩
    have hle : (S.filter fun x ↦ x ≤ t).card ≤ (S.filter fun x ↦ x < P j i).card :=
      Finset.card_le_card hsub
    omega

/-! ### 3. Deterministic Quantile-Grid Finite-Sample Approximation -/

private theorem measureReal_Icc_unitCube {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0) :
    μ.real (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by
  have hadd := measure_add_measure_compl (μ := μ) (s := Set.Icc (0 : Fin d → ℝ) 1)
    isClosed_Icc.measurableSet
  rw [hμ, add_zero, measure_univ] at hadd
  simp [measureReal_def, hadd]

private theorem exists_coord_partition {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (hμ : μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0)
    {K : ℕ} (hK : 1 ≤ K) (i : Fin d) :
    ∃ cell1D : Fin (2 * (K + 1) + 1) → Set ℝ,
      (∀ idx, MeasurableSet (cell1D idx)) ∧
      (∀ idx, cell1D idx ⊆ Set.Icc (0 : ℝ) 1) ∧
      Pairwise (Function.onFun Disjoint cell1D) ∧
      (⋃ idx, cell1D idx) = Set.Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ idx,
        (∃ u ∈ cell1D idx, u ≤ t) → (∃ v ∈ cell1D idx, t < v) →
        t ∈ cell1D idx ∧
          μ.real {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ cell1D idx} ≤
            1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  let slab (u : ℝ) : Set (Fin d → ℝ) :=
    Set.Icc (0 : Fin d → ℝ) 1 ∩ ((fun x : Fin d → ℝ ↦ x i) ⁻¹' Set.Iic u)
  have hslab_meas (u : ℝ) : MeasurableSet (slab u) :=
    isClosed_Icc.measurableSet.inter (isClosed_Iic.measurableSet.preimage (measurable_pi_apply i))
  let F (u : ℝ) : ℝ := μ.real (slab u)
  have hF_mono : Monotone F := fun u₁ u₂ hu ↦
    measureReal_mono fun x hx ↦ ⟨hx.1, le_trans hx.2 hu⟩
  have hF_one : F 1 = 1 := by
    have hEq : slab 1 = Set.Icc (0 : Fin d → ℝ) 1 := by
      ext x
      exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hx.2 i⟩⟩
    rw [show F 1 = μ.real (slab 1) from rfl, hEq, measureReal_Icc_unitCube μ hμ]
  have hF_right (u : ℝ) :
      Tendsto (fun m : ℕ ↦ F (u + 1 / ((m : ℝ) + 1))) atTop (𝓝 (F u)) := by
    let A (m : ℕ) : Set (Fin d → ℝ) := slab (u + 1 / ((m : ℝ) + 1))
    have hA_anti : Antitone A := fun m₁ m₂ hm x hx ↦ by
      refine ⟨hx.1, ?_⟩
      have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      change x i ≤ u + 1 / ((m₁ : ℝ) + 1)
      have hxi : x i ≤ u + 1 / ((m₂ : ℝ) + 1) := hx.2
      linarith
    have hA_inter : (⋂ m : ℕ, A m) = slab u := by
      ext x
      rw [Set.mem_iInter]
      refine ⟨fun hx ↦ ⟨(hx 0).1, ?_⟩, fun hx m ↦ ⟨hx.1, ?_⟩⟩
      · refine le_of_not_gt fun (hlt : u < x i) ↦ ?_
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (x i - u))
        have hdiff : 0 < x i - u := sub_pos.mpr hlt
        have hm1 : 1 / ((m : ℝ) + 1) < x i - u := by
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff]; linarith
        have hxm : x i ≤ u + 1 / ((m : ℝ) + 1) := (hx m).2
        linarith
      · change x i ≤ u + 1 / ((m : ℝ) + 1)
        have h1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        have hxi : x i ≤ u := hx.2
        linarith
    have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
      (fun m ↦ (hslab_meas _).nullMeasurableSet) hA_anti ⟨0, measure_ne_top μ _⟩
    have hfin : μ (⋂ m : ℕ, A m) ≠ ⊤ := measure_ne_top μ _
    simpa only [F, ← hA_inter, measureReal_def, Function.comp_def] using
      (ENNReal.continuousAt_toReal hfin).tendsto.comp ht
  let S (j : Fin (K + 1)) : Set ℝ :=
    {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ (j.val : ℝ) / (K : ℝ) ≤ F u}
  let q (j : Fin (K + 1)) : ℝ := sInf (S j)
  have hS_one (j : Fin (K + 1)) : (1 : ℝ) ∈ S j := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [hF_one, div_le_one hKpos]
    exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hS_bdd (j : Fin (K + 1)) : BddBelow (S j) := ⟨0, fun _ hu ↦ hu.1.1⟩
  have hq_mem (j : Fin (K + 1)) : q j ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csInf ⟨1, hS_one j⟩ fun _ hu ↦ hu.1.1, csInf_le (hS_bdd j) (hS_one j)⟩
  have hq_ge (j : Fin (K + 1)) : (j.val : ℝ) / (K : ℝ) ≤ F (q j) := by
    refine ge_of_tendsto (hF_right (q j)) (Filter.Eventually.of_forall fun m ↦ ?_)
    have hlt : q j < q j + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    obtain ⟨u, huS, hu_lt⟩ := exists_lt_of_csInf_lt ⟨1, hS_one j⟩ hlt
    exact huS.2.trans (hF_mono hu_lt.le)
  have hgalois (j : Fin (K + 1)) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      q j ≤ u ↔ (j.val : ℝ) / (K : ℝ) ≤ F u :=
    ⟨fun hqu ↦ (hq_ge j).trans (hF_mono hqu), fun hju ↦ csInf_le (hS_bdd j) ⟨hu, hju⟩⟩
  have hq_zero : q 0 = 0 :=
    le_antisymm (csInf_le (hS_bdd 0) ⟨⟨le_rfl, zero_le_one⟩, by simp [F, measureReal_nonneg]⟩)
      (hq_mem 0).1
  have hq_mono : Monotone q := fun j₁ j₂ hj ↦
    csInf_le_csInf (hS_bdd j₁) ⟨1, hS_one j₂⟩ fun _ hu ↦
      ⟨hu.1, le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hj) hKpos.le) hu.2⟩
  let p : Fin (K + 2) → ℝ := Fin.snoc q 1
  have hp_zero : p 0 = 0 := by simpa [p] using hq_zero
  have hp_last : p (Fin.last (K + 1)) = 1 := by simp [p]
  have hp_cast (k : Fin (K + 1)) : p k.castSucc = q k := by simp [p]
  have hp_mem (j : Fin (K + 2)) : p j ∈ Set.Icc (0 : ℝ) 1 := by
    refine Fin.lastCases (by simp [p]) (fun k ↦ by simpa [p] using hq_mem k) j
  have hp_mono : Monotone p := by
    intro j₁ j₂ hj
    revert hj
    refine Fin.lastCases (fun _ ↦ (hp_mem j₁).2.trans_eq hp_last.symm) (fun k₂ hj ↦ ?_) j₂
    have hk1_lt : j₁.val < K + 1 := lt_of_le_of_lt hj k₂.isLt
    have hj1_eq : j₁ = Fin.castSucc ⟨j₁.val, hk1_lt⟩ := Fin.ext rfl
    rw [hj1_eq, hp_cast, hp_cast]
    exact hq_mono (show (⟨j₁.val, hk1_lt⟩ : Fin (K + 1)) ≤ k₂ from hj)
  have hIoo_bound (j : Fin (K + 1)) :
      μ.real {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧
        x i ∈ Set.Ioo (p j.castSucc) (p j.succ)} ≤ 1 / (K : ℝ) := by
    let target : Set (Fin d → ℝ) :=
      {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ Set.Ioo (p j.castSucc) (p j.succ)}
    let B (m : ℕ) : Set (Fin d → ℝ) :=
      {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧
        p j.castSucc < x i ∧ x i ≤ p j.succ - 1 / ((m : ℝ) + 1)}
    have hB_mono : Monotone B := fun m₁ m₂ hm x hx ↦ by
      refine ⟨hx.1, hx.2.1, ?_⟩
      have hdiv : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      linarith [hx.2.2]
    have hB_union : (⋃ m : ℕ, B m) = target := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨m, hx1, hlo, hhi⟩
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        exact ⟨hx1, hlo, by linarith⟩
      · rintro ⟨hx1, hlo, hhi⟩
        obtain ⟨m, hm⟩ := exists_nat_gt (1 / (p j.succ - x i))
        have hdiff : 0 < p j.succ - x i := sub_pos.mpr hhi
        have hm1 : 1 / ((m : ℝ) + 1) < p j.succ - x i := by
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hdiff]; linarith
        exact ⟨m, hx1, hlo, by linarith⟩
    have htend : Tendsto (fun m : ℕ ↦ μ.real (B m)) atTop (𝓝 (μ.real target)) := by
      rw [← hB_union]
      have ht := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hB_mono
      have hfin : μ (⋃ m : ℕ, B m) ≠ ⊤ := measure_ne_top μ _
      simpa only [measureReal_def, Function.comp_def] using
        (ENNReal.continuousAt_toReal hfin).tendsto.comp ht
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun m ↦ ?_)
    let b : ℝ := p j.succ - 1 / ((m : ℝ) + 1)
    by_cases hle : p j.castSucc ≤ b
    · have hBm_eq : B m = slab b \ slab (p j.castSucc) := by
        ext x
        simp only [B, slab, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Set.mem_ofPred_eq, not_and, not_le, b]
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, fun _ ↦ h2⟩,
          fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2 h1, h3⟩⟩
      have hsub : slab (p j.castSucc) ⊆ slab b := fun x hx ↦ ⟨hx.1, le_trans hx.2 hle⟩
      rw [hBm_eq, measureReal_sdiff hsub (hslab_meas _)]
      change F b - F (p j.castSucc) ≤ 1 / (K : ℝ)
      have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨(hp_mem j.castSucc).1.trans hle, ?_⟩
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith [(hp_mem j.succ).2]
      by_cases hjK : j.val < K
      · let j0 : Fin (K + 1) := ⟨j.val, Nat.lt_succ_of_lt hjK⟩
        let j1 : Fin (K + 1) := ⟨j.val + 1, Nat.succ_lt_succ hjK⟩
        have hp0 : p j.castSucc = q j0 := hp_cast j
        have hp1 : p j.succ = q j1 := by
          have hj_eq : j.succ = j1.castSucc := Fin.ext rfl
          rw [hj_eq, hp_cast]
        have hF0 : (j.val : ℝ) / (K : ℝ) ≤ F (p j.castSucc) := by
          rw [hp0]; simpa [j0] using hq_ge j0
        have hb_lt : b < q j1 := by
          have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          rw [← hp1]; dsimp [b]; linarith
        have hF1 : F b < ((j.val : ℝ) + 1) / (K : ℝ) := by
          by_contra hnot
          have hge : (j1.val : ℝ) / (K : ℝ) ≤ F b := by
            have : (j1.val : ℝ) = (j.val : ℝ) + 1 := by simp [j1]
            rw [this]; exact not_lt.mp hnot
          exact (not_le_of_gt hb_lt) ((hgalois j1 hb_mem).mpr hge)
        have hdiff : ((j.val : ℝ) + 1) / (K : ℝ) - (j.val : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          rw [← sub_div]; ring
        linarith
      · have hjEq : j.val = K := by omega
        have hp0 : p j.castSucc = q (Fin.last K) := by
          have : j = Fin.last K := Fin.ext hjEq
          subst this; exact hp_cast (Fin.last K)
        have hF0 : 1 ≤ F (p j.castSucc) := by
          rw [hp0]
          simpa [div_self hKpos.ne'] using hq_ge (Fin.last K)
        have hF1 : F b ≤ 1 := (hF_mono hb_mem.2).trans_eq hF_one
        have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
        linarith
    · have hBm_empty : B m = ∅ := by
        ext x
        simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, hlo, hhi⟩
        exact hle (le_trans hlo.le hhi)
      rw [hBm_empty, measureReal_empty]
      positivity
  let cell1D : Fin (2 * (K + 1) + 1) → Set ℝ := fun idx ↦
    if h0 : idx.val = 0 then {p 0}
    else if hodd : idx.val % 2 = 1 then
      let j : Fin (K + 1) := ⟨idx.val / 2, by omega⟩
      Set.Ioo (p j.castSucc) (p j.succ)
    else
      let j : Fin (K + 1) := ⟨idx.val / 2 - 1, by omega⟩
      if p j.castSucc < p j.succ then {p j.succ} else ∅
  refine ⟨cell1D, ?_, ?_, ?_, ?_, ?_⟩
  · intro idx
    dsimp only [cell1D]
    split_ifs
    · exact measurableSet_singleton _
    · exact measurableSet_Ioo
    · exact measurableSet_singleton _
    · exact MeasurableSet.empty
  · intro idx u hu
    dsimp only [cell1D] at hu
    split_ifs at hu
    · rw [Set.mem_singleton_iff] at hu; subst hu; exact hp_mem 0
    · exact ⟨(hp_mem _).1.trans hu.1.le, hu.2.le.trans (hp_mem _).2⟩
    · rw [Set.mem_singleton_iff] at hu; subst hu; exact hp_mem _
    · simp at hu
  · intro idx₁ idx₂ hne
    change Disjoint (cell1D idx₁) (cell1D idx₂)
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    have hloc : ∀ idx, u ∈ cell1D idx →
        (idx.val = 0 ∧ u = p 0) ∨
        (∃ j : Fin (K + 1), idx.val = 2 * j.val + 1 ∧ p j.castSucc < u ∧ u < p j.succ) ∨
        (∃ j : Fin (K + 1), idx.val = 2 * j.val + 2 ∧ p j.castSucc < u ∧ u = p j.succ) := by
      intro idx hu
      dsimp only [cell1D] at hu
      split_ifs at hu with h0 hodd hlt
      · exact Or.inl ⟨h0, by simpa using hu⟩
      · exact Or.inr (Or.inl ⟨⟨idx.val / 2, by omega⟩, by dsimp; omega, hu.1, hu.2⟩)
      · rw [Set.mem_singleton_iff] at hu
        exact Or.inr (Or.inr ⟨⟨idx.val / 2 - 1, by omega⟩, by dsimp; omega, by rwa [hu], hu⟩)
      · simp at hu
    have huniq_interval (j₁ j₂ : Fin (K + 1)) (h₁ : p j₁.castSucc < u ∧ u ≤ p j₁.succ)
        (h₂ : p j₂.castSucc < u ∧ u ≤ p j₂.succ) : j₁ = j₂ := by
      by_contra hne_j
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_j) with hlt | hlt
      · have := hp_mono (show j₁.succ ≤ j₂.castSucc by change j₁.val + 1 ≤ j₂.val; omega); linarith
      · have := hp_mono (show j₂.succ ≤ j₁.castSucc by change j₂.val + 1 ≤ j₁.val; omega); linarith
    rcases hloc idx₁ hu₁ with ⟨h0₁, _⟩ | ⟨j₁, heq₁, hlo₁, hhi₁⟩ | ⟨j₁, heq₁, hlo₁, hhi₁⟩
    · rcases hloc idx₂ hu₂ with ⟨h0₂, _⟩ | ⟨j₂, _, hlo₂, _⟩ | ⟨j₂, _, hlo₂, _⟩
      · exact hne (Fin.ext (by omega))
      · have := hp_mono (Fin.zero_le j₂.castSucc); linarith
      · have := hp_mono (Fin.zero_le j₂.castSucc); linarith
    · rcases hloc idx₂ hu₂ with ⟨_, _⟩ | ⟨j₂, heq₂, hlo₂, hhi₂⟩ | ⟨j₂, _, hlo₂, hhi₂⟩
      · have := hp_mono (Fin.zero_le j₁.castSucc); linarith
      · have hj := huniq_interval j₁ j₂ ⟨hlo₁, hhi₁.le⟩ ⟨hlo₂, hhi₂.le⟩
        subst hj; exact hne (Fin.ext (by omega))
      · have hj := huniq_interval j₁ j₂ ⟨hlo₁, hhi₁.le⟩ ⟨hlo₂, hhi₂.le⟩
        subst hj; linarith
    · rcases hloc idx₂ hu₂ with ⟨_, _⟩ | ⟨j₂, _, hlo₂, hhi₂⟩ | ⟨j₂, heq₂, hlo₂, hhi₂⟩
      · have := hp_mono (Fin.zero_le j₁.castSucc); linarith
      · have hj := huniq_interval j₁ j₂ ⟨hlo₁, hhi₁.le⟩ ⟨hlo₂, hhi₂.le⟩
        subst hj; linarith
      · have hj := huniq_interval j₁ j₂ ⟨hlo₁, hhi₁.le⟩ ⟨hlo₂, hhi₂.le⟩
        subst hj; exact hne (Fin.ext (by omega))
  · ext u
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨idx, hu⟩
      dsimp only [cell1D] at hu
      split_ifs at hu
      · rw [Set.mem_singleton_iff] at hu; subst hu; exact hp_mem 0
      · exact ⟨(hp_mem _).1.trans hu.1.le, hu.2.le.trans (hp_mem _).2⟩
      · rw [Set.mem_singleton_iff] at hu; subst hu; exact hp_mem _
      · simp at hu
    · intro hu
      by_cases hu0 : u = 0
      · exact ⟨⟨0, by omega⟩, by simp [cell1D, hp_zero, hu0]⟩
      · have hu_pos : p 0 < u := by rw [hp_zero]; exact lt_of_le_of_ne hu.1 (Ne.symm hu0)
        have hex : ∃ k : ℕ, ∃ hk : k < K + 2, u ≤ p ⟨k, hk⟩ :=
          ⟨K + 1, by omega, by change u ≤ p (Fin.last (K + 1)); rw [hp_last]; exact hu.2⟩
        classical
        let k0 : ℕ := Nat.find hex
        obtain ⟨hk0_lt, hk0_le⟩ := Nat.find_spec hex
        have hk0_pos : 0 < k0 := by
          by_contra h0
          have hk0_eq : k0 = 0 := by omega
          have hfin0 : (⟨k0, hk0_lt⟩ : Fin (K + 2)) = 0 := Fin.ext hk0_eq
          have : u ≤ p 0 := hfin0 ▸ hk0_le
          linarith
        let j : Fin (K + 1) := ⟨k0 - 1, by omega⟩
        have hj_succ : j.succ = ⟨k0, hk0_lt⟩ := Fin.ext (by simp [j]; omega)
        have hj_lo : p j.castSucc < u := by
          by_contra hnot
          have hle : u ≤ p j.castSucc := not_lt.mp hnot
          exact Nat.find_min hex (show k0 - 1 < k0 by omega) ⟨by omega, hle⟩
        have hj_hi : u ≤ p j.succ := by rwa [hj_succ]
        rcases lt_or_eq_of_le hj_hi with hlt | heq
        · refine ⟨⟨2 * j.val + 1, by omega⟩, ?_⟩
          have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
          have hmod : (2 * j.val + 1) % 2 = 1 := by omega
          have hne0 : 2 * j.val + 1 ≠ 0 := by omega
          simp only [cell1D, hne0, ↓reduceDIte, hmod]
          have hfin : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin (K + 1)) = j := Fin.ext hdiv
          rw [hfin]; exact ⟨hj_lo, hlt⟩
        · refine ⟨⟨2 * j.val + 2, by omega⟩, ?_⟩
          have hdiv : (2 * j.val + 2) / 2 - 1 = j.val := by omega
          have hmod : ¬ (2 * j.val + 2) % 2 = 1 := by omega
          have hne0 : 2 * j.val + 2 ≠ 0 := by omega
          simp only [cell1D, hne0, ↓reduceDIte, hmod]
          have hfin : (⟨(2 * j.val + 2) / 2 - 1, by omega⟩ : Fin (K + 1)) = j := Fin.ext hdiv
          rw [hfin, ite_eq_left_iff.mpr fun h ↦ absurd (heq ▸ hj_lo) h]
          exact Set.mem_singleton_iff.mpr heq
  · intro t _ idx ⟨u, hu, hut⟩ ⟨v, hv, htv⟩
    dsimp only [cell1D] at hu hv ⊢
    split_ifs at hu hv ⊢ with h0 hodd hlt
    · rw [Set.mem_singleton_iff] at hu hv; linarith
    · refine ⟨⟨lt_of_lt_of_le hu.1 hut, lt_trans htv hv.2⟩, hIoo_bound _⟩
    · rw [Set.mem_singleton_iff] at hu hv; linarith
    · simp at hu

private theorem exists_rounded_counts {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw_nonneg : ∀ c, 0 ≤ w c) (hw_sum : ∑ c, w c = 1) (M : ℕ) :
    ∃ cnt : ι → ℕ, (∑ c, cnt c = M) ∧ ∀ c, |(cnt c : ℝ) - (M : ℝ) * w c| ≤ 1 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let base : ι → ℕ := fun c ↦ ⌊(M : ℝ) * w c⌋₊
  have hbase_le (c : ι) : (base c : ℝ) ≤ (M : ℝ) * w c :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg M) (hw_nonneg c))
  have hbase_lt (c : ι) : (M : ℝ) * w c < (base c : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsum_le : ∑ c, base c ≤ M := by
    have hreal : ((∑ c, base c : ℕ) : ℝ) ≤ (M : ℝ) := calc
      ((∑ c, base c : ℕ) : ℝ) = ∑ c, (base c : ℝ) := by push_cast; rfl
      _ ≤ ∑ c, (M : ℝ) * w c := Finset.sum_le_sum fun c _ ↦ hbase_le c
      _ = (M : ℝ) := by rw [← Finset.mul_sum, hw_sum, mul_one]
    exact_mod_cast hreal
  let rem : ℕ := M - ∑ c, base c
  have hrem_le : rem ≤ Fintype.card ι := by
    have hreal : (M : ℝ) ≤ ((∑ c, base c : ℕ) : ℝ) + (Fintype.card ι : ℝ) := calc
      (M : ℝ) = ∑ c, (M : ℝ) * w c := by rw [← Finset.mul_sum, hw_sum, mul_one]
      _ ≤ ∑ c, ((base c : ℝ) + 1) := Finset.sum_le_sum fun c _ ↦ (hbase_lt c).le
      _ = ((∑ c, base c : ℕ) : ℝ) + (Fintype.card ι : ℝ) := by rw [Finset.sum_add_distrib]; simp
    have hnat : M ≤ (∑ c, base c) + Fintype.card ι := by exact_mod_cast hreal
    omega
  refine ⟨fun c ↦ base c + if (e c).val < rem then 1 else 0, ?_, fun c ↦ ?_⟩
  · have hfilter_card : (Finset.univ.filter fun c : ι ↦ (e c).val < rem).card = rem := by
      have hbij : (Finset.univ.filter fun c : ι ↦ (e c).val < rem).card = (Finset.range rem).card :=
        Finset.card_bij (fun c _ ↦ (e c).val)
          (fun c hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
          (fun _ _ _ _ h ↦ e.injective (Fin.ext h))
          (fun k hk ↦ ⟨e.symm ⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrem_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using Finset.mem_range.mp hk⟩,
            by simp⟩)
      simpa using hbij
    rw [Finset.sum_add_distrib, ← Finset.card_filter, hfilter_card]; omega
  · dsimp only
    split_ifs <;> (push_cast; exact abs_le.mpr ⟨by linarith [hbase_lt c], by linarith [hbase_le c]⟩)

/-- **Deterministic quantile-grid finite-sample approximation**: for every Borel probability
measure `μ` supported on `[0, 1]^d`, every `N ≥ 1`, and every `ε > 0`, there exist `R : ℕ` and
an `(N * 2 ^ R)`-point configuration `P` in `[0, 1]^d` whose empirical measure satisfies
`measureStarDiscrepancy (empiricalPointMeasure P) μ ≤ ε`. -/
theorem exists_empiricalPointMeasure_dyadic_approx {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℕ) (P : Fin (N * 2 ^ R) → Fin d → ℝ),
      (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
      measureStarDiscrepancy (empiricalPointMeasure P) μ ≤ ε := by
  classical
  -- Step 1: Choose grid resolution `K ≥ 1` with `d / K ≤ ε / 2`.
  obtain ⟨K, hKgt⟩ := exists_nat_gt (2 * (d : ℝ) / ε)
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hKgt
  have hK : 1 ≤ K := by
    have : 0 < K := by exact_mod_cast hKpos
    omega
  have hdK : (d : ℝ) / (K : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hε).mp hKgt.le
    linarith
  -- Step 2: Obtain 1D quantile partitions for every coordinate `i : Fin d`.
  have hpart := fun i : Fin d ↦ exists_coord_partition μ hμ hK i
  choose cell1D hcell1D_meas hcell1D_sub hcell1D_disj hcell1D_union hcell1D_cut using hpart
  -- Step 3: Form the product partition `cell : ι → Set (Fin d → ℝ)` of `[0, 1]^d`.
  let ι := Fin d → Fin (2 * (K + 1) + 1)
  let cell : ι → Set (Fin d → ℝ) := fun c ↦ Set.univ.pi fun i ↦ cell1D i (c i)
  have hcell_meas (c : ι) : MeasurableSet (cell c) :=
    MeasurableSet.univ_pi fun i ↦ hcell1D_meas i (c i)
  have hcell_sub (c : ι) : cell c ⊆ Set.Icc (0 : Fin d → ℝ) 1 := by
    intro x hx
    exact ⟨fun i ↦ (hcell1D_sub i (c i) (hx i trivial)).1,
      fun i ↦ (hcell1D_sub i (c i) (hx i trivial)).2⟩
  have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
    intro c₁ c₂ hne
    change Disjoint (cell c₁) (cell c₂)
    have hcoord : ∃ i : Fin d, c₁ i ≠ c₂ i := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hcoord with ⟨i, hi⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hcell1D_disj i hi) (hx₁ i trivial) (hx₂ i trivial)
  have hcell_union : (⋃ c : ι, cell c) = Set.Icc (0 : Fin d → ℝ) 1 := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨c, hc⟩; exact hcell_sub c hc
    · intro hx
      have hcoord (i : Fin d) : ∃ idx, x i ∈ cell1D i idx := by
        have hmem : x i ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1 i, hx.2 i⟩
        rw [← hcell1D_union i, Set.mem_iUnion] at hmem
        exact hmem
      choose c hc using hcoord
      exact ⟨c, fun i _ ↦ hc i⟩
  let w : ι → ℝ := fun c ↦ μ.real (cell c)
  have hw_nonneg (c : ι) : 0 ≤ w c := measureReal_nonneg
  have hw_sum : ∑ c : ι, w c = 1 := by
    have hdisj_fin : Set.PairwiseDisjoint (Finset.univ : Finset ι) cell :=
      fun c₁ _ c₂ _ hne ↦ hcell_disj hne
    have hunion_fin : (⋃ c ∈ (Finset.univ : Finset ι), cell c) = Set.Icc (0 : Fin d → ℝ) 1 := by
      simpa using hcell_union
    rw [← measureReal_biUnion_finset hdisj_fin (fun c _ ↦ hcell_meas c), hunion_fin,
      measureReal_Icc_unitCube μ hμ]
  let rep : ι → Fin d → ℝ := fun c ↦ if h : (cell c).Nonempty then h.some else 0
  have hrep_mem_cube (c : ι) : rep c ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
    dsimp only [rep]
    split_ifs with h
    · exact hcell_sub c h.some_mem
    · exact ⟨le_rfl, fun _ ↦ zero_le_one⟩
  have hrep_mem_cell {c : ι} (h : (cell c).Nonempty) : rep c ∈ cell c := by
    simp only [rep, h, ↓reduceDIte]
    exact h.some_mem
  obtain ⟨R, hR⟩ := exists_nat_gt (2 * (Fintype.card ι : ℝ) / ε)
  let M : ℕ := N * 2 ^ R
  have hM : 1 ≤ M := Nat.mul_pos hN (Nat.two_pow_pos R)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hcard_div : (Fintype.card ι : ℝ) / (M : ℝ) ≤ ε / 2 := by
    have hR_le_pow : (R : ℝ) ≤ (2 ^ R : ℕ) := by exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
    have hR_le_M : (R : ℝ) ≤ (M : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hM_eq : (M : ℝ) = (N : ℝ) * ((2 ^ R : ℕ) : ℝ) := by push_cast [M]; rfl
      rw [hM_eq]; nlinarith
    have hge : 2 * (Fintype.card ι : ℝ) / ε ≤ (M : ℝ) := le_trans hR.le hR_le_M
    rw [div_le_iff₀ hMpos]
    have := (div_le_iff₀ hε).mp hge
    linarith
  obtain ⟨cnt, hcnt_sum, hcnt_bound⟩ := exists_rounded_counts hw_nonneg hw_sum M
  have hcard_sigma : Fintype.card (Σ c : ι, Fin (cnt c)) = M := by
    simp [Fintype.card_sigma, hcnt_sum]
  let e : Fin M ≃ Σ c : ι, Fin (cnt c) := (Fintype.equivFinOfCardEq hcard_sigma).symm
  let P : Fin M → Fin d → ℝ := fun k ↦ rep (e k).1
  refine ⟨R, P, fun k ↦ hrep_mem_cube (e k).1, ?_⟩
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|(empiricalPointMeasure P).real (Set.Icc 0 0) - μ.real (Set.Icc 0 0)|, 0,
    ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  let B : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) t
  have hB_meas : MeasurableSet B := isClosed_Icc.measurableSet
  have hB_sub : B ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun x hx ↦ ⟨hx.1, le_trans hx.2 ht.2⟩
  have hemp_card : (Finset.univ.filter fun k : Fin M ↦ P k ∈ B).card =
      ∑ c : ι with rep c ∈ B, cnt c := by
    have h1 : (Finset.univ.filter fun k : Fin M ↦ P k ∈ B).card =
        (Finset.univ.filter fun p : Σ c : ι, Fin (cnt c) ↦ rep p.1 ∈ B).card := by
      refine Finset.card_bij (fun k _ ↦ e k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [P] using (Finset.mem_filter.mp hp).2⟩, e.apply_symm_apply p⟩)
    rw [h1]
    have h2 : (Finset.univ.filter fun p : Σ c : ι, Fin (cnt c) ↦ rep p.1 ∈ B) =
        (Finset.univ.filter fun c : ι ↦ rep c ∈ B).sigma
          (fun c ↦ (Finset.univ : Finset (Fin (cnt c)))) := by
      ext p; simp
    rw [h2, Finset.card_sigma]; simp
  have hemp_real : (empiricalPointMeasure P).real B =
      (∑ c : ι with rep c ∈ B, (cnt c : ℝ)) / (M : ℝ) := by
    rw [empiricalPointMeasure_real_apply P hB_meas, hemp_card]; push_cast; rfl
  let Wrep : ℝ := ∑ c : ι with rep c ∈ B, w c
  have hpartA : |(empiricalPointMeasure P).real B - Wrep| ≤ ε / 2 := by
    have hdiff : (empiricalPointMeasure P).real B - Wrep =
        (∑ c : ι with rep c ∈ B, ((cnt c : ℝ) - (M : ℝ) * w c)) / (M : ℝ) := by
      rw [hemp_real]
      have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
      field_simp [hMne]
      simp only [Wrep, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hdiff, abs_div, abs_of_pos hMpos]
    calc
      |∑ c : ι with rep c ∈ B, ((cnt c : ℝ) - (M : ℝ) * w c)| / (M : ℝ)
          ≤ (∑ c : ι with rep c ∈ B, |(cnt c : ℝ) - (M : ℝ) * w c|) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hMpos.le
      _ ≤ (∑ c : ι with rep c ∈ B, (1 : ℝ)) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun c _ ↦ hcnt_bound c) hMpos.le
      _ ≤ (∑ _c : ι, (1 : ℝ)) / (M : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one) hMpos.le
      _ = (Fintype.card ι : ℝ) / (M : ℝ) := by simp
      _ ≤ ε / 2 := hcard_div
  have hμB_sum : μ.real B = ∑ c : ι, μ.real (cell c ∩ B) := by
    have hdisj_inter : Set.PairwiseDisjoint (Finset.univ : Finset ι) (fun c ↦ cell c ∩ B) :=
      fun c₁ _ c₂ _ hne ↦ (hcell_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hunion_inter : (⋃ c ∈ (Finset.univ : Finset ι), (cell c ∩ B)) = B := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_inter_iff]
      constructor
      · rintro ⟨_, _, hxB⟩; exact hxB
      · intro hxB
        have hx1 : x ∈ ⋃ c : ι, cell c := hcell_union.symm ▸ hB_sub hxB
        rcases Set.mem_iUnion.mp hx1 with ⟨c, hxc⟩
        exact ⟨c, hxc, hxB⟩
    conv_lhs => rw [← hunion_inter]
    exact measureReal_biUnion_finset hdisj_inter (fun c _ ↦ (hcell_meas c).inter hB_meas)
  let ind : ι → ℝ := fun c ↦ if rep c ∈ B then w c else 0
  have hWrep_eq : Wrep = ∑ c : ι, ind c := by simp [Wrep, ind, Finset.sum_filter]
  let cut : Finset ι := Finset.univ.filter fun c ↦ ¬ (cell c ⊆ B) ∧ ¬ Disjoint (cell c) B
  have hcell_err (c : ι) : |ind c - μ.real (cell c ∩ B)| ≤ if c ∈ cut then w c else 0 := by
    by_cases hsub : cell c ⊆ B
    · have hnot : c ∉ cut := by simp [cut, hsub]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, Set.inter_eq_left.mpr hsub]
      by_cases hne : (cell c).Nonempty
      · have hrepB : rep c ∈ B := hsub (hrep_mem_cell hne)
        simp [ind, hrepB, w]
      · have hempty : cell c = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        simp [ind, w, hempty]
    · by_cases hdisjB : Disjoint (cell c) B
      · have hnot : c ∉ cut := by simp [cut, hdisjB]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
          Set.disjoint_iff_inter_eq_empty.mp hdisjB, measureReal_empty]
        by_cases hne : (cell c).Nonempty
        · have hrepB : rep c ∉ B := Set.disjoint_left.mp hdisjB (hrep_mem_cell hne)
          simp [ind, hrepB]
        · have hempty : cell c = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
          simp [ind, w, hempty]
      · have hmem : c ∈ cut := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hsub, hdisjB⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        have h1 : 0 ≤ ind c := by dsimp only [ind]; split_ifs <;> [exact hw_nonneg c; exact le_rfl]
        have h2 : ind c ≤ w c := by
          dsimp only [ind]; split_ifs <;> [exact le_rfl; exact hw_nonneg c]
        have h3 : 0 ≤ μ.real (cell c ∩ B) := measureReal_nonneg
        have h4 : μ.real (cell c ∩ B) ≤ w c := measureReal_mono Set.inter_subset_left
        exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht_cell (i : Fin d) : ∃ idx, t i ∈ cell1D i idx := by
    have hti : t i ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1 i, ht.2 i⟩
    rw [← hcell1D_union i, Set.mem_iUnion] at hti
    exact hti
  choose idx_t hidx_t using ht_cell
  let badCoord : Finset (Fin d) :=
    Finset.univ.filter fun i ↦
      μ.real {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ cell1D i (idx_t i)} ≤
        1 / (K : ℝ)
  have hcut_sub :
      (⋃ c ∈ cut, cell c) ⊆
        ⋃ i ∈ badCoord,
          {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ cell1D i (idx_t i)} := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨c, hc, hzc⟩
    rcases (Finset.mem_filter.mp hc).2 with ⟨hnotSub, hnotDisj⟩
    obtain ⟨y, hyc, hyB⟩ := Set.not_subset.mp hnotSub
    obtain ⟨x, hxc, hxB⟩ := Set.not_disjoint_iff.mp hnotDisj
    have hy0 : (0 : Fin d → ℝ) ≤ y := (hcell_sub c hyc).1
    have hcoord_gt : ∃ i : Fin d, t i < y i := by
      by_contra hall
      push Not at hall
      exact hyB ⟨hy0, hall⟩
    rcases hcoord_gt with ⟨i, hti_lt⟩
    have hcut_i := hcell1D_cut i (t i) ⟨ht.1 i, ht.2 i⟩ (c i)
      ⟨x i, hxc i trivial, hxB.2 i⟩ ⟨y i, hyc i trivial, hti_lt⟩
    have hci_eq : c i = idx_t i := by
      by_contra hne
      exact Set.disjoint_left.mp (hcell1D_disj i hne) hcut_i.1 (hidx_t i)
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, ?_⟩
    · rw [← hci_eq]; exact hcut_i.2
    · exact ⟨hcell_sub c hzc, hci_eq ▸ hzc i trivial⟩
  have hcut_sum : ∑ c ∈ cut, w c ≤ ε / 2 := by
    have hdisj_cut : Set.PairwiseDisjoint (cut : Set ι) cell :=
      fun c₁ _ c₂ _ hne ↦ hcell_disj hne
    calc
      ∑ c ∈ cut, w c = μ.real (⋃ c ∈ cut, cell c) :=
        (measureReal_biUnion_finset hdisj_cut (fun c _ ↦ hcell_meas c)).symm
      _ ≤ μ.real (⋃ i ∈ badCoord,
            {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ cell1D i (idx_t i)}) :=
          measureReal_mono hcut_sub (measure_ne_top μ _)
      _ ≤ ∑ i ∈ badCoord,
            μ.real {x : Fin d → ℝ | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ x i ∈ cell1D i (idx_t i)} :=
          measureReal_biUnion_finset_le badCoord _
      _ ≤ ∑ _i ∈ badCoord, (1 / (K : ℝ)) :=
          Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ _i : Fin d, (1 / (K : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = (d : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ε / 2 := hdK
  have hpartB : |Wrep - μ.real B| ≤ ε / 2 := by
    rw [hWrep_eq, hμB_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ c : ι, (ind c - μ.real (cell c ∩ B))|
          ≤ ∑ c : ι, |ind c - μ.real (cell c ∩ B)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : ι, (if c ∈ cut then w c else 0) := Finset.sum_le_sum fun c _ ↦ hcell_err c
      _ = ∑ c ∈ cut, w c := by simp
      _ ≤ ε / 2 := hcut_sum
  have htri : |(empiricalPointMeasure P).real B - μ.real B| ≤
      |(empiricalPointMeasure P).real B - Wrep| + |Wrep - μ.real B| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le ((empiricalPointMeasure P).real B - Wrep) (Wrep - μ.real B)
  linarith

/-! ### 4. Balanced Halving and Aistleitner–Bilyk–Nikolov Transference Principle -/

/-- **Balanced halving step**: given a `2 * k`-point configuration `P` in `[0, 1]^d` (`k ≥ 1`) and
a sign vector `χ` whose signed box sums over all `[0, t]` (`t ∈ [0, 1]^d`) are bounded in
absolute value by `B`, flipping at most `B / 2` majority signs produces a balanced `k`-point
subconfiguration `Q` in `[0, 1]^d` with
`measureStarDiscrepancy (empiricalPointMeasure Q) (empiricalPointMeasure P) ≤ B / k`. -/
theorem exists_balanced_signVector_of_box_bound {d k : ℕ} (hk : 1 ≤ k)
    {P : Fin (2 * k) → Fin d → ℝ} (hP : ∀ j, P j ∈ Set.Icc (0 : Fin d → ℝ) 1)
    {B : ℝ} {χ : Fin (2 * k) → ℝ} (hχ : Discrepancy.IsSignVector χ)
    (hbound : ∀ t ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |∑ j ∈ @Finset.filter (Fin (2 * k)) (fun j ↦ P j ∈ Set.Icc (0 : Fin d → ℝ) t)
          (fun _ ↦ Classical.propDecidable _) Finset.univ, χ j| ≤ B) :
    ∃ Q : Fin k → Fin d → ℝ,
      (∀ r, Q r ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
      measureStarDiscrepancy (empiricalPointMeasure Q) (empiricalPointMeasure P) ≤
        B / (k : ℝ) := by
  classical
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hex_maj : ∃ σ : Fin (2 * k) → ℝ, Discrepancy.IsSignVector σ ∧
      (∀ t ∈ Set.Icc (0 : Fin d → ℝ) 1,
        |∑ j : Fin (2 * k) with P j ∈ Set.Icc (0 : Fin d → ℝ) t, σ j| ≤ B) ∧
      k ≤ (Finset.univ.filter fun j : Fin (2 * k) ↦ σ j = 1).card := by
    by_cases hpos : k ≤ (Finset.univ.filter fun j : Fin (2 * k) ↦ χ j = 1).card
    · exact ⟨χ, hχ, fun t ht ↦ by convert hbound t ht, hpos⟩
    · refine ⟨-χ, Discrepancy.isSignVector_neg_iff.mpr hχ, ?_, ?_⟩
      · intro t ht
        have hbt := hbound t ht
        have hneg : |∑ j : Fin (2 * k) with P j ∈ Set.Icc (0 : Fin d → ℝ) t, (-χ) j| =
            |∑ j ∈ @Finset.filter (Fin (2 * k)) (fun j ↦ P j ∈ Set.Icc (0 : Fin d → ℝ) t)
                (fun _ ↦ Classical.propDecidable _) Finset.univ, χ j| := by
          rw [← abs_neg]
          congr 1
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr (by ext j; simp) fun j _ ↦ by simp
        exact hneg.le.trans hbt
      · have hpart : (Finset.univ.filter fun j : Fin (2 * k) ↦ χ j = 1).card +
            (Finset.univ.filter fun j : Fin (2 * k) ↦ (-χ) j = 1).card = 2 * k := by
          let Sχ : Finset (Fin (2 * k)) := Finset.univ.filter fun j ↦ χ j = 1
          have hcomp : (Finset.univ.filter fun j : Fin (2 * k) ↦ (-χ) j = 1) = Sχᶜ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Sχ,
              Pi.neg_apply]
            rcases Discrepancy.isSignVector_iff.mp hχ j with h1 | h1 <;> norm_num [h1]
          rw [hcomp]
          have := Finset.card_add_card_compl Sχ
          simpa [Sχ] using this
        omega
  rcases hex_maj with ⟨σ, hσ, hσ_bound, hpos_ge⟩
  let Spos : Finset (Fin (2 * k)) := Finset.univ.filter fun j ↦ σ j = 1
  let m : ℕ := Spos.card - k
  have hm_le : m ≤ Spos.card := Nat.sub_le _ _
  have hsum_all : ∑ j : Fin (2 * k), σ j = 2 * (m : ℝ) := by
    have hsplit : ∑ j : Fin (2 * k), σ j = (∑ j ∈ Spos, σ j) + ∑ j ∈ Sposᶜ, σ j :=
      (Finset.sum_add_sum_compl Spos σ).symm
    have h1 : ∑ j ∈ Spos, σ j = (Spos.card : ℝ) := by
      rw [Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2]; simp [Spos]
    have h2 : ∑ j ∈ Sposᶜ, σ j = -((Sposᶜ.card : ℕ) : ℝ) := by
      have : ∀ j ∈ Sposᶜ, σ j = -1 := by
        intro j hj
        have hne : σ j ≠ 1 := fun h1 ↦
          (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
        rcases Discrepancy.isSignVector_iff.mp hσ j with h1 | h1
        · exact absurd h1 hne
        · exact h1
      rw [Finset.sum_congr rfl this]; simp
    have hcard_compl : Spos.card + Sposᶜ.card = 2 * k := by simp
    rw [hsplit, h1, h2]
    have hcast : (Spos.card : ℝ) = (k : ℝ) + (m : ℝ) := by
      have : Spos.card = k + m := by dsimp only [m, Spos]; omega
      exact_mod_cast this
    have hcompl_cast : (Sposᶜ.card : ℝ) = (k : ℝ) - (m : ℝ) := by
      have : (Spos.card : ℝ) + (Sposᶜ.card : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hcard_compl
      linarith
    linarith
  have h2m_le : 2 * (m : ℝ) ≤ B := by
    have h1_mem : (1 : Fin d → ℝ) ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun _ ↦ zero_le_one, le_rfl⟩
    have hfilt : (Finset.univ.filter fun j : Fin (2 * k) ↦ P j ∈ Set.Icc (0 : Fin d → ℝ) 1) =
        Finset.univ := Finset.filter_eq_self.mpr fun j _ ↦ hP j
    have hb1 := hσ_bound 1 h1_mem
    rw [hfilt, hsum_all, abs_of_nonneg (by positivity)] at hb1
    exact hb1
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hm_le
  let τ : Fin (2 * k) → ℝ := fun j ↦ if j ∈ F then -1 else σ j
  let Sbal : Finset (Fin (2 * k)) := Spos \ F
  have hSbal_card : Sbal.card = k := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hF_sub, hF_card]
    dsimp only [m, Spos]
    omega
  have hτ_val (j : Fin (2 * k)) : τ j = if j ∈ Sbal then 1 else -1 := by
    dsimp only [τ, Sbal]
    by_cases hjF : j ∈ F
    · have hnot : j ∉ Spos \ F := by simp [hjF]
      simp [hjF, hnot]
    · by_cases hjS : j ∈ Spos
      · have hmem : j ∈ Spos \ F := Finset.mem_sdiff.mpr ⟨hjS, hjF⟩
        have hσ1 : σ j = 1 := (Finset.mem_filter.mp hjS).2
        simp [hjF, hmem, hσ1]
      · have hnot : j ∉ Spos \ F := by simp [hjS]
        have hσn : σ j = -1 := by
          rcases Discrepancy.isSignVector_iff.mp hσ j with h1 | h1
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩) hjS
          · exact h1
        simp [hjF, hnot, hσn]
  have hcard_subtype : Fintype.card {j : Fin (2 * k) // j ∈ Sbal} = k := by
    simpa [Fintype.card_coe] using hSbal_card
  let e : Fin k ≃ {j : Fin (2 * k) // j ∈ Sbal} :=
    (Fintype.equivFinOfCardEq hcard_subtype).symm
  let Q : Fin k → Fin d → ℝ := fun r ↦ P (e r).val
  refine ⟨Q, fun r ↦ hP (e r).val, ?_⟩
  rw [measureStarDiscrepancy_def]
  refine csSup_le ⟨|(empiricalPointMeasure Q).real (Set.Icc 0 0) -
      (empiricalPointMeasure P).real (Set.Icc 0 0)|, 0, ⟨le_rfl, fun _ ↦ zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  dsimp only
  let Bt : Set (Fin d → ℝ) := Set.Icc (0 : Fin d → ℝ) t
  have hBt_meas : MeasurableSet Bt := isClosed_Icc.measurableSet
  let A : Finset (Fin (2 * k)) := Finset.univ.filter fun j ↦ P j ∈ Bt
  have hQ_card : (Finset.univ.filter fun r : Fin k ↦ Q r ∈ Bt).card =
      (A.filter fun j ↦ j ∈ Sbal).card := by
    refine Finset.card_bij (fun r _ ↦ (e r).val)
      (fun r hr ↦ by
        have hQr : P (e r).val ∈ Bt := (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQr⟩, (e r).property⟩)
      (fun r₁ _ r₂ _ h ↦ e.injective (Subtype.ext h))
      (fun j hj ↦ ?_)
    have hjA : P j ∈ Bt := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have hjS : j ∈ Sbal := (Finset.mem_filter.mp hj).2
    refine ⟨e.symm ⟨j, hjS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa [Q] using hjA
  have hsum_τ : ∑ j ∈ A, τ j =
      2 * ((A.filter fun j ↦ j ∈ Sbal).card : ℝ) - (A.card : ℝ) := by
    have hpt (j : Fin (2 * k)) : τ j = (if j ∈ Sbal then (2 : ℝ) else 0) - 1 := by
      rw [hτ_val j]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one, ← Finset.sum_filter]
    simp [mul_comm]
  have hτ_bound : |∑ j ∈ A, τ j| ≤ 2 * B := by
    have hdiff : ∑ j ∈ A, τ j = (∑ j ∈ A, σ j) - 2 * ((A.filter fun j ↦ j ∈ F).card : ℝ) := by
      have hpt (j : Fin (2 * k)) : τ j = σ j - if j ∈ F then (2 : ℝ) else 0 := by
        dsimp only [τ]
        split_ifs with hjF
        · have hσ1 : σ j = 1 := (Finset.mem_filter.mp (hF_sub hjF)).2; linarith
        · ring
      rw [Finset.sum_congr rfl fun j _ ↦ hpt j, Finset.sum_sub_distrib, ← Finset.sum_filter]
      simp [mul_comm]
    have hAF_le : (A.filter fun j ↦ j ∈ F).card ≤ m :=
      (Finset.card_le_card fun j hj ↦ (Finset.mem_filter.mp hj).2).trans_eq hF_card
    have hAF_real : ((A.filter fun j ↦ j ∈ F).card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hAF_le
    rw [hdiff]
    have htri := abs_sub (∑ j ∈ A, σ j) (2 * ((A.filter fun j ↦ j ∈ F).card : ℝ))
    have hσA : |∑ j ∈ A, σ j| ≤ B := hσ_bound t ht
    have h2AF : |2 * ((A.filter fun j ↦ j ∈ F).card : ℝ)| ≤ 2 * (m : ℝ) := by
      rw [abs_of_nonneg (by positivity)]; linarith
    linarith
  have hmeas_diff : (empiricalPointMeasure Q).real Bt - (empiricalPointMeasure P).real Bt =
      (∑ j ∈ A, τ j) / (2 * (k : ℝ)) := by
    rw [empiricalPointMeasure_real_apply Q hBt_meas, empiricalPointMeasure_real_apply P hBt_meas,
      hQ_card, hsum_τ]
    have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
    have hcast2k : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; rfl
    rw [hcast2k]
    field_simp [hkne]
    dsimp only [A]
  rw [hmeas_diff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k : ℝ))]
  calc
    |∑ j ∈ A, τ j| / (2 * (k : ℝ)) ≤ (2 * B) / (2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right hτ_bound (by positivity)
    _ = B / (k : ℝ) := by
      have hkne : (k : ℝ) ≠ 0 := hkpos.ne'
      field_simp [hkne]

private theorem summable_poly_div_two_pow (d : ℕ) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 2) ^ d / (2 : ℝ) ^ r := by
  have h1 : Summable fun n : ℕ ↦ (n : ℝ) ^ d * (1 / 2 : ℝ) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one d (by norm_num)
  have h2 : Summable fun r : ℕ ↦ ((r + 2 : ℕ) : ℝ) ^ d * (1 / 2 : ℝ) ^ (r + 2) :=
    (summable_nat_add_iff 2).mpr h1
  refine (h2.mul_left 4).congr fun r ↦ ?_
  push_cast
  rw [pow_add, one_div_pow, one_div_pow]
  norm_num
  ring

private theorem log_mul_two_pow_le {N R : ℕ} (hN : 2 ≤ N) :
    Real.log ((N * 2 ^ (R + 1) : ℕ) : ℝ) ≤ ((R : ℝ) + 2) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2 : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hcast : ((N * 2 ^ (R + 1) : ℕ) : ℝ) = (N : ℝ) * (2 : ℝ) ^ (R + 1) := by push_cast; rfl
  rw [hcast, Real.log_mul hNpos.ne' (by positivity), Real.log_pow]
  push_cast
  nlinarith

/-- **Iterated halving transference (fixed dyadic sample size)**: given a combinatorial Tusnády
discrepancy bound `K * (Real.log m) ^ (d - 1 / 2)` for `d ≥ 1`, there exists `C > 0` depending
only on `d` and `K` such that every `(N * 2 ^ R)`-point configuration `P` in `[0, 1]^d` (`N ≥ 2`)
can be halved `R` times to an `N`-point configuration `Q` in `[0, 1]^d` with
`measureStarDiscrepancy (empiricalPointMeasure Q) (empiricalPointMeasure P) ≤
  C * (Real.log N) ^ (d - 1 / 2) / N`. -/
theorem exists_iterated_halving_measureStarDiscrepancy_le (d : ℕ) (hd : 1 ≤ d)
    {K : ℝ} (hK : 0 < K)
    (htusnady : ∀ (m : ℕ), 2 ≤ m → ∀ P : Fin m → Fin d → ℝ,
      ∃ χ : Fin m → ℝ, Discrepancy.IsSignVector χ ∧
        ∀ t : Fin d → ℝ,
          |∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤
          K * (Real.log (m : ℝ)) ^ ((d : ℝ) - 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N R : ℕ), 2 ≤ N → ∀ P : Fin (N * 2 ^ R) → Fin d → ℝ,
      (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) →
      ∃ Q : Fin N → Fin d → ℝ,
        (∀ k, Q k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
        measureStarDiscrepancy (empiricalPointMeasure Q) (empiricalPointMeasure P) ≤
          C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  classical
  let f : ℕ → ℝ := fun r ↦ ((r : ℝ) + 2) ^ d / (2 : ℝ) ^ r
  have hf_nonneg (r : ℕ) : 0 ≤ f r := by dsimp only [f]; positivity
  have hf_sum : Summable f := summable_poly_div_two_pow d
  let S : ℝ := ∑' r : ℕ, f r
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by dsimp only [f]; positivity : (0 : ℝ) < f 0)
      (hf_sum.le_tsum 0 fun r _ ↦ hf_nonneg r)
  refine ⟨K * S, mul_pos hK hS_pos, ?_⟩
  intro N R hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hexp_pos : (0 : ℝ) < (d : ℝ) - 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpartial : ∀ (R : ℕ) (P : Fin (N * 2 ^ R) → Fin d → ℝ),
      (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) →
      ∃ Q : Fin N → Fin d → ℝ,
        (∀ k, Q k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
        measureStarDiscrepancy (empiricalPointMeasure Q) (empiricalPointMeasure P) ≤
          K * (∑ r ∈ Finset.range R, f r) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
    intro R
    induction R with
    | zero =>
      intro P hP
      let e : Fin N ≃ Fin (N * 2 ^ 0) := finCongr (by simp)
      refine ⟨P ∘ e, fun k ↦ hP (e k), ?_⟩
      rw [empiricalPointMeasure_comp_equiv, measureStarDiscrepancy_self]; simp
    | succ R ih =>
      intro P hP
      let k : ℕ := N * 2 ^ R
      have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (Nat.two_pow_pos R)
      have h2k_eq : 2 * k = N * 2 ^ (R + 1) := by dsimp only [k]; rw [Nat.pow_succ]; ring
      let e : Fin (2 * k) ≃ Fin (N * 2 ^ (R + 1)) := finCongr h2k_eq
      let P' : Fin (2 * k) → Fin d → ℝ := P ∘ e
      have hP' : ∀ j, P' j ∈ Set.Icc (0 : Fin d → ℝ) 1 := fun j ↦ hP (e j)
      obtain ⟨χ, hχ, hχ_bound⟩ := htusnady (2 * k) (by omega) P'
      have hlog2k_pos : 0 < Real.log ((2 * k : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < 2 * k by omega))
      let B : ℝ := K * (Real.log ((2 * k : ℕ) : ℝ)) ^ ((d : ℝ) - 1 / 2)
      have hbox : ∀ t ∈ Set.Icc (0 : Fin d → ℝ) 1,
          |∑ j ∈ @Finset.filter (Fin (2 * k)) (fun j ↦ P' j ∈ Set.Icc (0 : Fin d → ℝ) t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ j| ≤ B := by
        intro t _
        have hfilt : @Finset.filter (Fin (2 * k)) (fun j ↦ P' j ∈ Set.Icc (0 : Fin d → ℝ) t)
            (fun _ ↦ Classical.propDecidable _) Finset.univ =
            @Finset.filter (Fin (2 * k)) (fun j ↦ P' j ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Icc]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hP' j).1, h⟩⟩
        rw [hfilt]; exact hχ_bound t
      obtain ⟨P₁, hP₁, hstep⟩ := exists_balanced_signVector_of_box_bound hk1 hP' hχ hbox
      rw [empiricalPointMeasure_comp_equiv] at hstep
      have hstep_bound : B / (k : ℝ) ≤
          K * f R * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
        have hlog_le : Real.log ((2 * k : ℕ) : ℝ) ≤ ((R : ℝ) + 2) * Real.log (N : ℝ) := by
          rw [h2k_eq]; exact log_mul_two_pow_le hN
        have hrpow_le : (Real.log ((2 * k : ℕ) : ℝ)) ^ ((d : ℝ) - 1 / 2) ≤
            ((R : ℝ) + 2) ^ d * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) := by
          calc
            (Real.log ((2 * k : ℕ) : ℝ)) ^ ((d : ℝ) - 1 / 2)
                ≤ (((R : ℝ) + 2) * Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) :=
                  Real.rpow_le_rpow hlog2k_pos.le hlog_le hexp_pos.le
            _ = ((R : ℝ) + 2) ^ ((d : ℝ) - 1 / 2) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) :=
                  Real.mul_rpow (by positivity) hlogN_pos.le
            _ ≤ ((R : ℝ) + 2) ^ (d : ℝ) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogN_pos.le _)
                  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = ((R : ℝ) + 2) ^ d * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) := by
                  rw [Real.rpow_natCast]
        have hk_cast : (k : ℝ) = (N : ℝ) * (2 : ℝ) ^ R := by push_cast [k]; rfl
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        calc
          B / (k : ℝ)
              = K * (Real.log ((2 * k : ℕ) : ℝ)) ^ ((d : ℝ) - 1 / 2) / (k : ℝ) := rfl
          _ ≤ K * (((R : ℝ) + 2) ^ d * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2)) / (k : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hK.le) hkpos.le
          _ = K * f R * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
              rw [hk_cast]; dsimp only [f]
              have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
              have h2ne : (2 : ℝ) ^ R ≠ 0 := by positivity
              field_simp [hNne, h2ne]
      obtain ⟨Q, hQ, hih⟩ := ih P₁ hP₁
      refine ⟨Q, hQ, ?_⟩
      have htri := measureStarDiscrepancy_triangle
        (empiricalPointMeasure Q) (empiricalPointMeasure P₁) (empiricalPointMeasure P)
      have hsum_step :
          K * (∑ r ∈ Finset.range R, f r) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) +
          K * f R * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) =
          K * (∑ r ∈ Finset.range (R + 1), f r) *
            (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
        rw [Finset.sum_range_succ]; ring
      linarith
  intro P hP
  obtain ⟨Q, hQ, hbound⟩ := hpartial R P hP
  refine ⟨Q, hQ, hbound.trans ?_⟩
  have hsum_le : ∑ r ∈ Finset.range R, f r ≤ S :=
    hf_sum.sum_le_tsum (Finset.range R) fun r _ ↦ hf_nonneg r
  have hlog_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) :=
    Real.rpow_nonneg hlogN_pos.le _
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hlog_nonneg) hK.le

/-- **Aistleitner–Bilyk–Nikolov transference principle**: a combinatorial Tusnády discrepancy bound
`K * (Real.log m) ^ (d - 1 / 2)` for finite point sets in `ℝ^d` (`d ≥ 1`) implies a uniform
measure-theoretic star discrepancy bound `C * (Real.log N) ^ (d - 1 / 2) / N` for every Borel
probability measure `μ` supported on `[0, 1]^d` and every `N ≥ 2`. -/
theorem exists_measureStarDiscrepancy_le_of_tusnady_bound (d : ℕ) (hd : 1 ≤ d) {K : ℝ} (hK : 0 < K)
    (htusnady : ∀ (m : ℕ), 2 ≤ m → ∀ P : Fin m → Fin d → ℝ,
      ∃ χ : Fin m → ℝ, Discrepancy.IsSignVector χ ∧
        ∀ t : Fin d → ℝ,
          |∑ k ∈ @Finset.filter (Fin m) (fun k ↦ P k ≤ t)
              (fun _ ↦ Classical.propDecidable _) Finset.univ, χ k| ≤
          K * (Real.log (m : ℝ)) ^ ((d : ℝ) - 1 / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ],
      μ (Set.Icc (0 : Fin d → ℝ) 1)ᶜ = 0 →
      ∀ N : ℕ, 2 ≤ N →
        ∃ P : Fin N → Fin d → ℝ,
          (∀ k, P k ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          measureStarDiscrepancy (empiricalPointMeasure P) μ ≤
            C * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
  obtain ⟨C₀, hC₀_pos, hhalve⟩ :=
    exists_iterated_halving_measureStarDiscrepancy_le d hd hK htusnady
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro μ _ hμ N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let ε : ℝ := (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ)
  have hε : 0 < ε := div_pos (Real.rpow_pos_of_pos hlogN_pos _) hNpos
  obtain ⟨R, P₀, hP₀_mem, happrox⟩ :=
    exists_empiricalPointMeasure_dyadic_approx hd μ hμ (N := N) (by omega) hε
  obtain ⟨Q, hQ_mem, hQ_halve⟩ := hhalve N R hN P₀ hP₀_mem
  refine ⟨Q, hQ_mem, ?_⟩
  have htri := measureStarDiscrepancy_triangle
    (empiricalPointMeasure Q) (empiricalPointMeasure P₀) μ
  have hrhs : C₀ * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) + ε =
      (C₀ + 1) * (Real.log (N : ℝ)) ^ ((d : ℝ) - 1 / 2) / (N : ℝ) := by
    dsimp only [ε]; ring
  linarith

end PaperLib.NumberTheory.Discrepancy
