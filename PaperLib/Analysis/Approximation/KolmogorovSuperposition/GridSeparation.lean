module

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs

import PaperLib.LinearAlgebra.LinearIndependent.RealInterval
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Shifted Rational Grids and Kahane's Baire-Category Inner Separation Theorem

This module constructs the shifted rational grid cubes on the `d`-dimensional unit cube
`Fin d → I` (`I := unitInterval = Set.Icc (0 : ℝ) 1`), proves Kolmogorov's `(d + 1)`-fold
pigeonhole multiplicity covering theorem, and establishes Kahane's Baire-category existence
theorem for universal factored monotone continuous inner functions `μ p • ψ₀ q` (with `ψ₀ q`
taking values in `[0, 1]` and positive `ℚ`-linearly independent weights `μ` summing to at most `1`)
simultaneously separating all shifted grid cubes across all channels `q` under
`ContinuousMap.kolmogorovInnerSum`.

## Main declarations

* `ContinuousMap.kolmogorovGridLeft`, `ContinuousMap.kolmogorovGridRight`: left and right
  endpoints of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter `m`.
* `ContinuousMap.kolmogorovGridCube`: the `k`-indexed `d`-dimensional closed grid cube in
  `Fin d → I` for shift `q : Fin (2 * d + 1)`.
* `ContinuousMap.kolmogorovGridLeft_le_right`, `ContinuousMap.kolmogorovGridRight_lt_succ_left`:
  nonemptiness and strict separation of consecutive intervals in each shifted grid.
* `ContinuousMap.isCompact_kolmogorovGridCube`, `ContinuousMap.kolmogorovGridCube_dist_le`,
  `ContinuousMap.pairwise_disjoint_kolmogorovGridCube`: compactness, diameter bound `≤ 1 / m`,
  and pairwise disjointness of grid cubes for a fixed shift `q`.
* `ContinuousMap.exists_finset_kolmogorovGridCube_cover`: every point `x : Fin d → I` lies in
  a grid cube for at least `d + 1` shifts `q : Fin (2 * d + 1)`.
* `ContinuousMap.exists_factored_monotone_separating_kolmogorovInnerSum`: existence of universal
  monotone `[0, 1]`-valued inner profiles `ψ₀ : Fin (2 * d + 1) → C(I, ℝ)` and positive weights
  `μ : Fin d → ℝ` (`∑ p, μ p ≤ 1`) whose factored sums `kolmogorovInnerSum (fun q p ↦ μ p • ψ₀ q)`
  simultaneously separate all `(q, k)`-indexed grid cubes at arbitrarily fine scales `m ≥ m₀ + 1`.
* `ContinuousMap.exists_factored_separating_box_cover_kolmogorovInnerSum`: factored compact
  box-cover separation theorem of mesh `< δ` and multiplicity at least `d + 1` with global
  disjointness across all `(q, i)` channels and tiles.
* `ContinuousMap.exists_monotone_separating_kolmogorovInnerSum`: existence of universal
  monotone continuous inner functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` separating grid
  cubes at arbitrarily fine scales `m ≥ m₀ + 1` via the Baire category theorem.
* `ContinuousMap.exists_separating_box_cover_kolmogorovInnerSum`: existence of universal
  monotone continuous inner functions together with separating compact box covers of mesh `< δ`
  and multiplicity at least `d + 1` for every `δ > 0`.

## References

* Shao-Ting Chiu, Siu Wun Cheung, Ulisses Braga-Neto, Chak Shing Lee, Rui Peng Li,
  *Free-RBF-KAN: Kolmogorov-Arnold Networks with Adaptive Radial Basis Functions for Efficient
  Function Learning*, arXiv:2601.07760 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Metric Set Topology unitInterval

namespace ContinuousMap

/-! ### Section 1: Shifted Rational Grids and Cube Geometry -/

/-- Left endpoint of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter
`m` in dimension `d`. -/
def kolmogorovGridLeft (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) : ℝ :=
  ((((2 * d + 1) * k.val + q.val : ℕ) : ℝ) - (2 * d + 1 : ℝ)) / (((2 * d + 1) * m : ℕ) : ℝ)

/-- Right endpoint of the `k`-th interval in the `q`-th shifted rational grid of mesh parameter
`m` in dimension `d`. -/
def kolmogorovGridRight (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) : ℝ :=
  ((((2 * d + 1) * k.val + q.val : ℕ) : ℝ) - 1) / (((2 * d + 1) * m : ℕ) : ℝ)

/-- The `k`-indexed `d`-dimensional closed grid cube in `Fin d → I` for shift
`q : Fin (2 * d + 1)` and mesh parameter `m`. -/
def kolmogorovGridCube (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin d → Fin (m + 2)) :
    Set (Fin d → I) :=
  {x : Fin d → I | ∀ p : Fin d,
    (x p : ℝ) ∈ Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p))}

theorem kolmogorovGridLeft_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) :
    kolmogorovGridLeft d m q k =
      ((((2 * d + 1) * k.val + q.val : ℕ) : ℝ) - (2 * d + 1 : ℝ)) /
        (((2 * d + 1) * m : ℕ) : ℝ) := by
  rfl

theorem kolmogorovGridRight_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin (m + 2)) :
    kolmogorovGridRight d m q k =
      ((((2 * d + 1) * k.val + q.val : ℕ) : ℝ) - 1) / (((2 * d + 1) * m : ℕ) : ℝ) := by
  rfl

theorem kolmogorovGridCube_def (d m : ℕ) (q : Fin (2 * d + 1)) (k : Fin d → Fin (m + 2)) :
    kolmogorovGridCube d m q k =
      {x : Fin d → I | ∀ p : Fin d, (x p : ℝ) ∈
        Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p))} := by
  rfl

@[simp, grind =]
theorem mem_kolmogorovGridCube {d m : ℕ} {q : Fin (2 * d + 1)} {k : Fin d → Fin (m + 2)}
    {x : Fin d → I} :
    x ∈ kolmogorovGridCube d m q k ↔
      ∀ p : Fin d, (x p : ℝ) ∈
        Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p)) :=
  Iff.rfl

private lemma gridDenom_pos (d : ℕ) {m : ℕ} (hm : 0 < m) :
    (0 : ℝ) < (((2 * d + 1) * m : ℕ) : ℝ) := by
  exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hm

/-- Each shifted grid interval has left endpoint at most its right endpoint when `0 < m`. -/
theorem kolmogorovGridLeft_le_right {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (k : Fin (m + 2)) :
    kolmogorovGridLeft d m q k ≤ kolmogorovGridRight d m q k := by
  rw [kolmogorovGridLeft_def, kolmogorovGridRight_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  linarith [Nat.cast_nonneg (α := ℝ) d]

/-- Consecutive intervals in the same shifted grid are strictly separated when `0 < m`. -/
theorem kolmogorovGridRight_lt_succ_left {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (i : Fin (m + 1)) :
    kolmogorovGridRight d m q i.castSucc < kolmogorovGridLeft d m q i.succ := by
  rw [kolmogorovGridRight_def, kolmogorovGridLeft_def]
  refine div_lt_div_of_pos_right ?_ (gridDenom_pos d hm)
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  ring_nf
  linarith

private lemma kolmogorovGridLeft_mono {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Monotone (kolmogorovGridLeft d m q) := by
  intro k₁ k₂ hk
  rw [kolmogorovGridLeft_def, kolmogorovGridLeft_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  have hk' : k₁.val ≤ k₂.val := Fin.le_def.mp hk
  gcongr

private lemma kolmogorovGridRight_mono {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Monotone (kolmogorovGridRight d m q) := by
  intro k₁ k₂ hk
  rw [kolmogorovGridRight_def, kolmogorovGridRight_def]
  refine div_le_div_of_nonneg_right ?_ (gridDenom_pos d hm).le
  have hk' : k₁.val ≤ k₂.val := Fin.le_def.mp hk
  gcongr

/-- Every shifted rational grid cube is compact in `Fin d → I`. -/
theorem isCompact_kolmogorovGridCube (d m : ℕ) (q : Fin (2 * d + 1))
    (k : Fin d → Fin (m + 2)) :
    IsCompact (kolmogorovGridCube d m q k) := by
  refine IsClosed.isCompact ?_
  have hEq :
      kolmogorovGridCube d m q k =
        ⋂ p : Fin d, (fun x : Fin d → I ↦ (x p : ℝ)) ⁻¹'
          Set.Icc (kolmogorovGridLeft d m q (k p)) (kolmogorovGridRight d m q (k p)) := by
    ext x
    simp [mem_kolmogorovGridCube]
  rw [hEq]
  exact isClosed_iInter fun p ↦
    isClosed_Icc.preimage (continuous_subtypeVal.comp (continuous_apply p))

/-- Any two points in the same shifted grid cube have distance at most `1 / m`. -/
theorem kolmogorovGridCube_dist_le {d m : ℕ} (hm : 0 < m) {q : Fin (2 * d + 1)}
    {k : Fin d → Fin (m + 2)} {x y : Fin d → I}
    (hx : x ∈ kolmogorovGridCube d m q k) (hy : y ∈ kolmogorovGridCube d m q k) :
    dist x y ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [dist_pi_le_iff (by positivity)]
  intro p
  have hxp := mem_kolmogorovGridCube.mp hx p
  have hyp := mem_kolmogorovGridCube.mp hy p
  have hsub : kolmogorovGridRight d m q (k p) - kolmogorovGridLeft d m q (k p) ≤ 1 / (m : ℝ) := by
    have hQ_pos : (0 : ℝ) < 2 * (d : ℝ) + 1 := by positivity
    rw [kolmogorovGridRight_def, kolmogorovGridLeft_def, ← sub_div,
      show ((((2 * d + 1) * (k p).val + q.val : ℕ) : ℝ) - 1) -
          ((((2 * d + 1) * (k p).val + q.val : ℕ) : ℝ) - (2 * d + 1 : ℝ)) = 2 * (d : ℝ) by ring,
      Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      div_le_div_iff₀ (by positivity) hm_pos]
    nlinarith
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  constructor <;> linarith [hxp.1, hxp.2, hyp.1, hyp.2]

/-- Distinct `k`-tuples yield disjoint grid cubes for a fixed shift `q` when `0 < m`. -/
theorem pairwise_disjoint_kolmogorovGridCube {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    Pairwise (Disjoint on kolmogorovGridCube d m q) := by
  intro k₁ k₂ hne
  dsimp only [onFun]
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hcoord : ∃ p : Fin d, k₁ p ≠ k₂ p := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨p, hp⟩ := hcoord
  have h1 := mem_kolmogorovGridCube.mp hx₁ p
  have h2 := mem_kolmogorovGridCube.mp hx₂ p
  have hlt : ∀ {a b : Fin (m + 2)}, a < b →
      kolmogorovGridRight d m q a < kolmogorovGridLeft d m q b := by
    intro a b hab
    let i : Fin (m + 1) := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    have hi_eq : i.castSucc = a := Fin.ext rfl
    have hstep := kolmogorovGridRight_lt_succ_left hm q i
    rw [hi_eq] at hstep
    exact hstep.trans_le (kolmogorovGridLeft_mono hm q hab)
  rcases lt_or_gt_of_ne hp with hab | hba
  · linarith [h1.2, h2.1, hlt hab]
  · linarith [h1.1, h2.2, hlt hba]

/-! ### Section 2: Pigeonhole Covering Multiplicity -/

private lemma exists_grid_interval_of_ne {d m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ qBad : Fin (2 * d + 1), ∀ q : Fin (2 * d + 1), q ≠ qBad →
      ∃ k : Fin (m + 2),
        t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) := by
  let Q : ℕ := 2 * d + 1
  have hQ_pos : 0 < Q := Nat.succ_pos _
  let u : ℝ := ((Q * m : ℕ) : ℝ) * t
  have hu_le : u ≤ ((Q * m : ℕ) : ℝ) := mul_le_of_le_one_right (Nat.cast_nonneg _) ht1
  let n : ℕ := Nat.floor u
  have hn_le : (n : ℝ) ≤ u := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) ht0)
  have hu_lt : u < (n : ℝ) + 1 := Nat.lt_floor_add_one u
  have hn_le_nat : n ≤ Q * m := by rw [← @Nat.cast_le ℝ]; exact hn_le.trans hu_le
  let j₀ : ℕ := (n + 1) / Q
  let r₀ : ℕ := (n + 1) % Q
  have hdiv : n + 1 = Q * j₀ + r₀ := (Nat.div_add_mod (n + 1) Q).symm
  have hr₀_lt : r₀ < Q := Nat.mod_lt _ hQ_pos
  refine ⟨⟨r₀, hr₀_lt⟩, fun q hq ↦ ?_⟩
  have hne_val : q.val ≠ r₀ := fun h ↦ hq (Fin.ext h)
  have hdenom_pos : (0 : ℝ) < ((Q * m : ℕ) : ℝ) := gridDenom_pos d hm
  have hinterval : ∀ k : Fin (m + 2), Q * k.val + q.val ≤ n + Q → n + 2 ≤ Q * k.val + q.val →
      t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) := by
    intro k hkL hkR
    have hQ_eq : ((Q : ℕ) : ℝ) = (2 * d + 1 : ℝ) := by push_cast [Q]; rfl
    have hu_eq : t * (((2 * d + 1) * m : ℕ) : ℝ) = u := by dsimp [u, Q]; ring
    have hkL_r : ((Q * k.val + q.val : ℕ) : ℝ) ≤ (n : ℝ) + (Q : ℝ) := by exact_mod_cast hkL
    have hkR_r : (n : ℝ) + 2 ≤ ((Q * k.val + q.val : ℕ) : ℝ) := by exact_mod_cast hkR
    dsimp only [Q] at hkL_r hkR_r
    rw [hQ_eq] at hkL_r
    exact ⟨by rw [kolmogorovGridLeft_def, div_le_iff₀ hdenom_pos, hu_eq]; linarith,
      by rw [kolmogorovGridRight_def, le_div_iff₀ hdenom_pos, hu_eq]; linarith⟩
  rcases lt_or_gt_of_ne hne_val with hlt | hgt
  · have hj₀_le : j₀ ≤ m := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hQ_pos).mp
      (by nlinarith [show r₀ ≥ 1 by omega]))
    let k : Fin (m + 2) := ⟨j₀ + 1, by omega⟩
    have hmul : Q * k.val = Q * j₀ + Q := by change Q * (j₀ + 1) = Q * j₀ + Q; ring
    exact ⟨k, hinterval k (by omega) (by omega)⟩
  · have hj₀_le : j₀ ≤ m + 1 := Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_left hQ_pos).mp
      (by nlinarith))
    let k : Fin (m + 2) := ⟨j₀, by omega⟩
    have hmul : Q * k.val = Q * j₀ := rfl
    have hq_lt : q.val < Q := q.isLt
    exact ⟨k, hinterval k (by omega) (by omega)⟩

/-- **Kolmogorov's `(d + 1)`-fold pigeonhole covering theorem**: for any `0 < m` and any point
`x : Fin d → I`, there is a subset `A : Finset (Fin (2 * d + 1))` of cardinality at least `d + 1`
such that `x` lies in a `q`-shifted grid cube for every `q ∈ A`. -/
theorem exists_finset_kolmogorovGridCube_cover {d m : ℕ} (hm : 0 < m) (x : Fin d → I) :
    ∃ A : Finset (Fin (2 * d + 1)),
      d + 1 ≤ A.card ∧
      ∀ q ∈ A, ∃ k : Fin d → Fin (m + 2), x ∈ kolmogorovGridCube d m q k := by
  classical
  choose qBad hqBad using fun p : Fin d ↦
    exists_grid_interval_of_ne hm (x p).property.1 (x p).property.2
  let bad : Finset (Fin (2 * d + 1)) := Finset.univ.image qBad
  let A : Finset (Fin (2 * d + 1)) := Finset.univ \ bad
  refine ⟨A, ?_, fun q hq ↦ ?_⟩
  · have hbad_card : bad.card ≤ d := (Finset.card_image_le).trans (by simp)
    have hA_card : A.card = (2 * d + 1) - bad.card := by simp [A, Finset.card_sdiff]
    omega
  · have hq_not_bad : ∀ p : Fin d, q ≠ qBad p := fun p heq ↦
      (Finset.mem_sdiff.mp hq).2 (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, heq.symm⟩)
    choose k hk using fun p ↦ hqBad p q (hq_not_bad p)
    exact ⟨k, mem_kolmogorovGridCube.mpr hk⟩

/-! ### Section 3: Baire-Category Existence of Separating Inner Functions -/

private def monotoneUnitInnerSet (d : ℕ) : Set (Fin (2 * d + 1) → C(I, ℝ)) :=
  {ψ | ∀ q, Monotone (ψ q) ∧ ∀ t : I, ψ q t ∈ Set.Icc (0 : ℝ) 1}

private lemma isClosed_monotoneUnitInnerSet (d : ℕ) : IsClosed (monotoneUnitInnerSet d) := by
  have heval : ∀ (q : Fin (2 * d + 1)) (t : I),
      Continuous (fun ψ : Fin (2 * d + 1) → C(I, ℝ) ↦ ψ q t) := fun q t ↦
    (continuous_iff_continuousAt.mpr fun _ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
      ⟨ε, hε, fun _ hg ↦ (ContinuousMap.dist_apply_le_dist t).trans_lt hg⟩).comp
      (continuous_apply q)
  have hEq : monotoneUnitInnerSet d =
      (⋂ (q : Fin (2 * d + 1)) (a : I) (b : I) (_ : a ≤ b),
        {ψ : Fin (2 * d + 1) → C(I, ℝ) | ψ q a ≤ ψ q b}) ∩
      (⋂ (q : Fin (2 * d + 1)) (t : I),
        {ψ : Fin (2 * d + 1) → C(I, ℝ) | (0 : ℝ) ≤ ψ q t ∧ ψ q t ≤ 1}) := by
    ext ψ
    simp only [monotoneUnitInnerSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_Icc]
    constructor
    · intro h
      exact ⟨fun q a b hab ↦ (h q).1 hab, fun q t ↦ (h q).2 t⟩
    · rintro ⟨h1, h2⟩ q
      exact ⟨fun a b hab ↦ h1 q a b hab, fun t ↦ h2 q t⟩
  rw [hEq]
  refine IsClosed.inter
    (isClosed_iInter fun q ↦ isClosed_iInter fun a ↦ isClosed_iInter fun b ↦
      isClosed_iInter fun _ ↦ isClosed_le (heval q a) (heval q b))
    (isClosed_iInter fun q ↦ isClosed_iInter fun t ↦
      (isClosed_le continuous_const (heval q t)).inter (isClosed_le (heval q t) continuous_const))

private def factoredInner {d : ℕ} (μ : Fin d → ℝ) (ψ : Fin (2 * d + 1) → C(I, ℝ)) :
    Fin (2 * d + 1) → Fin d → C(I, ℝ) :=
  fun q p ↦ (μ p) • ψ q

private def factoredSeparatingAtScale (d m : ℕ) (μ : Fin d → ℝ) :
    Set (monotoneUnitInnerSet d) :=
  {ψ | Pairwise (Disjoint on fun r : Fin (2 * d + 1) × (Fin d → Fin (m + 2)) ↦
    (kolmogorovInnerSum (factoredInner μ ψ.val) r.1) '' kolmogorovGridCube d m r.1 r.2)}

private lemma isOpen_factoredSeparatingAtScale (d m : ℕ) {μ : Fin d → ℝ}
    (hμ_pos : ∀ p, 0 < μ p) (hμ_sum : ∑ p, μ p ≤ 1) :
    IsOpen (factoredSeparatingAtScale d m μ) := by
  have hEq : factoredSeparatingAtScale d m μ =
      ⋂ (r₁ : Fin (2 * d + 1) × (Fin d → Fin (m + 2)))
        (r₂ : Fin (2 * d + 1) × (Fin d → Fin (m + 2))) (_ : r₁ ≠ r₂),
        {ψ : monotoneUnitInnerSet d |
          Disjoint
            ((kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1) ''
              kolmogorovGridCube d m r₁.1 r₁.2)
            ((kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1) ''
              kolmogorovGridCube d m r₂.1 r₂.2)} := by
    ext ψ; simp [factoredSeparatingAtScale, Pairwise]
  rw [hEq]
  refine isOpen_iInter_of_finite fun r₁ ↦ isOpen_iInter_of_finite fun r₂ ↦
    isOpen_iInter_of_finite fun _ ↦ ?_
  rw [Metric.isOpen_iff]
  intro ψ hψ
  by_cases hne :
      (kolmogorovGridCube d m r₁.1 r₁.2).Nonempty ∧ (kolmogorovGridCube d m r₂.1 r₂.2).Nonempty
  · rcases hne with ⟨hne₁, hne₂⟩
    let f : (Fin d → I) × (Fin d → I) → ℝ := fun z ↦
      |kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1 z.1 -
        kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1 z.2|
    have hf_cont : Continuous f :=
      (((kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1).continuous.comp continuous_fst).sub
        ((kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1).continuous.comp continuous_snd)).abs
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_kolmogorovGridCube d m r₁.1 r₁.2).prod
        (isCompact_kolmogorovGridCube d m r₂.1 r₂.2)).exists_isMinOn
        (hne₁.prod hne₂) hf_cont.continuousOn
    let δ : ℝ := f z₀
    have hδ_pos : 0 < δ := abs_pos.mpr <| sub_ne_zero.mpr fun heq ↦
      Set.disjoint_left.mp hψ ⟨z₀.1, hz₀_mem.1, rfl⟩ ⟨z₀.2, hz₀_mem.2, heq.symm⟩
    let rad : ℝ := δ / 3
    refine ⟨rad, div_pos hδ_pos (by positivity), fun ψ' hψ' ↦ ?_⟩
    rw [Metric.mem_ball] at hψ'
    have hsum_err : ∀ (q : Fin (2 * d + 1)) (x : Fin d → I),
        |kolmogorovInnerSum (factoredInner μ ψ'.val) q x -
          kolmogorovInnerSum (factoredInner μ ψ.val) q x| ≤ rad := by
      intro q x
      simp only [kolmogorovInnerSum_apply, factoredInner, smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ p : Fin d, |μ p * (ψ'.val q (x p) - ψ.val q (x p))|
          ≤ ∑ p : Fin d, μ p * rad := Finset.sum_le_sum fun p _ ↦ by
            rw [abs_mul, abs_of_pos (hμ_pos p)]
            refine mul_le_mul_of_nonneg_left ?_ (hμ_pos p).le
            have h1 : dist (ψ'.val q (x p)) (ψ.val q (x p)) ≤ dist (ψ'.val q) (ψ.val q) :=
              ContinuousMap.dist_apply_le_dist (x p)
            rw [Real.dist_eq] at h1
            exact (h1.trans (dist_le_pi_dist ψ'.val ψ.val q)).trans hψ'.le
        _ = (∑ p : Fin d, μ p) * rad := (Finset.sum_mul ..).symm
        _ ≤ 1 * rad := mul_le_mul_of_nonneg_right hμ_sum (by dsimp [rad]; positivity)
        _ = rad := one_mul rad
    rw [Set.mem_ofPred_eq, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hy_eq⟩
    have hmin : δ ≤ f (x, y) := hz₀_min ⟨hx, hy⟩
    have htri : f (x, y) ≤
        |kolmogorovInnerSum (factoredInner μ ψ'.val) r₁.1 x -
          kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1 x| +
        |kolmogorovInnerSum (factoredInner μ ψ'.val) r₂.1 y -
          kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1 y| := by
      dsimp only [f]
      have heq :
          kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1 x -
            kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1 y =
          (kolmogorovInnerSum (factoredInner μ ψ'.val) r₂.1 y -
            kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1 y) -
          (kolmogorovInnerSum (factoredInner μ ψ'.val) r₁.1 x -
            kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1 x) := by linarith
      rw [heq]
      linarith [abs_sub
        (kolmogorovInnerSum (factoredInner μ ψ'.val) r₂.1 y -
          kolmogorovInnerSum (factoredInner μ ψ.val) r₂.1 y)
        (kolmogorovInnerSum (factoredInner μ ψ'.val) r₁.1 x -
          kolmogorovInnerSum (factoredInner μ ψ.val) r₁.1 x)]
    have h2rad : 2 * rad < δ := by dsimp [rad]; linarith
    linarith [hsum_err r₁.1 x, hsum_err r₂.1 y]
  · refine ⟨1, zero_lt_one, fun _ _ ↦ ?_⟩
    rw [not_and_or, Set.not_nonempty_iff_eq_empty, Set.not_nonempty_iff_eq_empty] at hne
    rw [Set.mem_ofPred_eq]
    rcases hne with h1 | h2
    · simp [h1]
    · simp [h2]

private lemma exists_rat_btwn_notMem_finset (S : Finset ℚ) {a b : ℝ} (hab : a < b) :
    ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b ∧ r ∉ S := by
  classical
  let S' : Finset ℚ := S.filter fun r ↦ a < (r : ℝ)
  by_cases hS : S'.Nonempty
  · let m₀ : ℝ := min b (S'.inf' hS fun r ↦ (r : ℝ))
    have hm₀_gt : a < m₀ :=
      lt_min hab ((Finset.lt_inf'_iff _).mpr fun r hr ↦ (Finset.mem_filter.mp hr).2)
    obtain ⟨r, har, hrm⟩ := exists_rat_btwn hm₀_gt
    refine ⟨r, har, hrm.trans_le (min_le_left _ _), fun hrS ↦ ?_⟩
    have hle : m₀ ≤ (r : ℝ) := (min_le_right _ _).trans
      (Finset.inf'_le (fun s : ℚ ↦ (s : ℝ)) (Finset.mem_filter.mpr ⟨hrS, har⟩))
    linarith
  · obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    refine ⟨r, har, hrb, fun hrS ↦ ?_⟩
    exact (Finset.filter_eq_empty_iff.mp (Finset.not_nonempty_iff_eq_empty.mp hS) hrS) har

private lemma exists_injective_rat_btwn {α : Type*} [Finite α] (l u : α → ℝ)
    (hlu : ∀ a, l a < u a) :
    ∃ v : α → ℚ, (∀ a, l a < (v a : ℝ) ∧ (v a : ℝ) < u a) ∧ Function.Injective v := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let N : ℕ := Fintype.card α
  let e : α ≃ Fin N := Fintype.equivFin α
  have hbuild : ∀ k (hk : k ≤ N), ∃ f : Fin k → ℚ,
      (∀ i : Fin k, let a := e.symm ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        l a < (f i : ℝ) ∧ (f i : ℝ) < u a) ∧
      Function.Injective f := by
    intro k hk
    induction k with
    | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ k ih =>
      obtain ⟨f, hf_b, hf_inj⟩ := ih (Nat.le_of_succ_le hk)
      let S : Finset ℚ := Finset.univ.image f
      let ak := e.symm ⟨k, hk⟩
      obtain ⟨r, hr1, hr2, hrS⟩ := exists_rat_btwn_notMem_finset S (hlu ak)
      refine ⟨Fin.snoc f r, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa [ak] using ⟨hr1, hr2⟩
        | cast i' => simpa using hf_b i'
      · intro i₁ i₂ hi
        induction i₁ using Fin.lastCases with
        | last =>
          induction i₂ using Fin.lastCases with
          | last => rfl
          | cast i₂' =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hi
            exact False.elim (hrS (Finset.mem_image.mpr ⟨i₂', Finset.mem_univ i₂', hi.symm⟩))
        | cast i₁' =>
          induction i₂ using Fin.lastCases with
          | last =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc] at hi
            exact False.elim (hrS (Finset.mem_image.mpr ⟨i₁', Finset.mem_univ i₁', hi⟩))
          | cast i₂' =>
            simp only [Fin.snoc_castSucc] at hi
            exact congrArg Fin.castSucc (hf_inj hi)
  obtain ⟨f, hf_b, hf_inj⟩ := hbuild N le_rfl
  exact ⟨fun a ↦ f (e a), fun a ↦ by simpa using hf_b (e a), fun a₁ a₂ h ↦ e.injective (hf_inj h)⟩

private def unitRamp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

private lemma monotone_unitRamp {a b : ℝ} (hab : a < b) : Monotone (unitRamp a b) := by
  intro _ _ hst; have hden : 0 < b - a := sub_pos.mpr hab; unfold unitRamp; gcongr

private lemma unitRamp_eq_zero {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : unitRamp a b t = 0 := by
  have hle : (t - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le
  simp [unitRamp, min_eq_right (hle.trans zero_le_one), hle]

private lemma unitRamp_eq_one {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : unitRamp a b t = 1 := by
  have hge : 1 ≤ (t - a) / (b - a) := (one_le_div (sub_pos.mpr hab)).mpr (by linarith)
  simp [unitRamp, min_eq_left hge]

private lemma kolmogorovGridLeft_mem_Icc {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (k : Fin (m + 2)) : kolmogorovGridLeft d m q k ∈ Set.Icc (-1 : ℝ) 3 := by
  have hden := gridDenom_pos d hm
  have hq_nn : (0 : ℝ) ≤ (q.val : ℝ) := Nat.cast_nonneg _
  have hq_le : (q.val : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  have hk_nn : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hk_le : (k.val : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hQ : (0 : ℝ) ≤ 2 * (d : ℝ) + 1 := by positivity
  rw [Set.mem_Icc, kolmogorovGridLeft_def, le_div_iff₀ hden, div_le_iff₀ hden]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  constructor <;> nlinarith

private lemma kolmogorovGridLeft_zero_le_zero {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    kolmogorovGridLeft d m q 0 ≤ 0 := by
  rw [kolmogorovGridLeft_def]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (gridDenom_pos d hm).le
  have hq : (q.val : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp q.isLt
  simp only [Fin.val_zero, mul_zero, zero_add]
  linarith

private lemma kolmogorovGridLeft_last_ge_one {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1)) :
    1 ≤ kolmogorovGridLeft d m q (Fin.last (m + 1)) := by
  rw [kolmogorovGridLeft_def, one_le_div (gridDenom_pos d hm)]
  have hq : (0 : ℝ) ≤ (q.val : ℝ) := Nat.cast_nonneg _
  simp only [Fin.val_last, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith

private lemma kolmogorovGridLeft_succ_sub {d m : ℕ} (hm : 0 < m) (q : Fin (2 * d + 1))
    (i : Fin (m + 1)) :
    kolmogorovGridLeft d m q i.succ - kolmogorovGridLeft d m q i.castSucc = 1 / (m : ℝ) := by
  rw [kolmogorovGridLeft_def, kolmogorovGridLeft_def, ← sub_div]
  have hQ_ne : (2 * (d : ℝ) + 1) ≠ 0 := by positivity
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one]
  field_simp [hQ_ne, hm_ne]
  ring

private lemma exists_mem_Icc_step {m : ℕ} (a : Fin (m + 2) → ℝ) {t : ℝ}
    (ht0 : a 0 ≤ t) (ht1 : t ≤ a (Fin.last (m + 1))) :
    ∃ i : Fin (m + 1), t ∈ Set.Icc (a i.castSucc) (a i.succ) := by
  have haux : ∀ n (hn : n ≤ m), t ≤ a ⟨n + 1, by omega⟩ →
      ∃ i : Fin (m + 1), i.val ≤ n ∧ t ∈ Set.Icc (a i.castSucc) (a i.succ) := by
    intro n
    induction n with
    | zero =>
      exact fun _ hle ↦ ⟨⟨0, Nat.succ_pos _⟩, le_rfl, by simpa using ht0, by simpa using hle⟩
    | succ n ih =>
      intro hn hle
      by_cases hmid : t ≤ a ⟨n + 1, by omega⟩
      · obtain ⟨i, hi_le, hi_mem⟩ := ih (Nat.le_of_succ_le hn) hmid
        exact ⟨i, Nat.le_succ_of_le hi_le, hi_mem⟩
      · push Not at hmid
        exact ⟨⟨n + 1, by omega⟩, le_rfl, by simpa using hmid.le, by simpa using hle⟩
  obtain ⟨i, _, hi⟩ := haux m le_rfl (by simpa [Fin.last] using ht1)
  exact ⟨i, hi⟩

private lemma fin_telesc_sum {m : ℕ} (a : Fin (m + 2) → ℝ) (k : Fin (m + 2)) :
    a 0 + ∑ i : Fin (m + 1), (if i.val < k.val then a i.succ - a i.castSucc else 0) = a k := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hsplit : ∀ i : Fin (m + 1),
        (if i.val < j.succ.val then a i.succ - a i.castSucc else 0) =
        (if i.val < j.castSucc.val then a i.succ - a i.castSucc else 0) +
        (if i = j then a i.succ - a i.castSucc else 0) := by
      intro i
      by_cases hlt : i.val < j.val
      · have hne : i ≠ j := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
        simp [hlt, hne, Nat.lt_succ_of_lt hlt]
      · by_cases heq : i = j
        · subst heq; simp
        · have hnot : ¬ i.val < j.val + 1 := fun h ↦
            hlt (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h) fun h' ↦ heq (Fin.ext h'))
          simp [hlt, heq, hnot]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith

private lemma dense_iUnion_factoredSeparatingAtScale (d m₀ : ℕ) {μ : Fin d → ℝ}
    (hμ_li : LinearIndependent ℚ μ) :
    Dense (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), factoredSeparatingAtScale d m μ) := by
  rw [Metric.dense_iff]
  intro ψ ε hε
  set ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le_one : ε' ≤ 1 := min_le_right ε 1
  let ext : Fin (2 * d + 1) → ℝ → ℝ :=
    fun q t ↦ ψ.val q (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hext_cont : ∀ q, Continuous (ext q) :=
    fun q ↦ (ψ.val q).continuous.comp continuous_projIcc
  have hext_mono : ∀ q, Monotone (ext q) :=
    fun q ↦ (ψ.property q).1.comp (monotone_projIcc zero_le_one)
  have hext_mem : ∀ q t, ext q t ∈ Set.Icc (0 : ℝ) 1 :=
    fun q t ↦ (ψ.property q).2 (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have huc : ∀ q : Fin (2 * d + 1),
      ∃ ρ > 0, ∀ s ∈ Set.Icc (-1 : ℝ) 3, ∀ t ∈ Set.Icc (-1 : ℝ) 3,
        |s - t| < ρ → |ext q s - ext q t| < ε' / 4 := by
    intro q
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (hext_cont q).continuousOn)
      (ε' / 4) (by positivity)
    exact ⟨ρ, hρ_pos, fun s hs t ht hst ↦ by
      simpa [Real.dist_eq] using hρ s hs t ht (by simpa [Real.dist_eq] using hst)⟩
  choose ρ hρ_pos hρ using huc
  let ρ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty ρ
  have hρ₀_pos : 0 < ρ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ ↦ hρ_pos q
  have hρ₀_le : ∀ q, ρ₀ ≤ ρ q := fun q ↦ Finset.inf'_le ρ (Finset.mem_univ q)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hρ₀_pos
  let m : ℕ := max (m₀ + 1) (N + 1)
  have hm_ge : m₀ + 1 ≤ m := le_max_left _ _
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos m₀) hm_ge
  have hm_inv_lt : 1 / (m : ℝ) < ρ₀ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast le_max_right (m₀ + 1) (N + 1))).trans_lt hN
  let y : Fin (2 * d + 1) → Fin (m + 2) → ℝ :=
    fun q k ↦ ext q (kolmogorovGridLeft d m q k)
  let l : Fin (2 * d + 1) × Fin (m + 2) → ℝ := fun qk ↦
    (1 - ε' / 4) * y qk.1 qk.2 + (qk.2.val : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε' / 4)
  let u : Fin (2 * d + 1) × Fin (m + 2) → ℝ := fun qk ↦
    (1 - ε' / 4) * y qk.1 qk.2 + ((qk.2.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε' / 4)
  have hlu : ∀ qk, l qk < u qk := fun qk ↦ by
    dsimp [l, u]
    have hlt : (qk.2.val : ℝ) / ((m + 2 : ℕ) : ℝ) < ((qk.2.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) :=
      div_lt_div_of_pos_right (by simp) (by positivity)
    nlinarith
  obtain ⟨v', hv'_bounds, hv'_inj⟩ := exists_injective_rat_btwn l u hlu
  let v : Fin (2 * d + 1) → Fin (m + 2) → ℚ := fun q k ↦ v' (q, k)
  have hv_mem : ∀ q k, (v q k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun q k ↦ by
    have hy := hext_mem q (kolmogorovGridLeft d m q k)
    have hb := hv'_bounds (q, k)
    have h0 : 0 ≤ l (q, k) := by
      dsimp [l]; exact add_nonneg (mul_nonneg (by linarith) hy.1) (by positivity)
    have h1 : u (q, k) ≤ 1 := by
      dsimp [u]
      have hk_le : ((k.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast k.isLt
      have hterm1 : (1 - ε' / 4) * y q k ≤ 1 - ε' / 4 := by
        simpa using mul_le_mul_of_nonneg_left hy.2 (by linarith : 0 ≤ 1 - ε' / 4)
      have hterm2 : ((k.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε' / 4) ≤ ε' / 4 := by
        simpa using mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ ε' / 4)
      linarith
    exact ⟨h0.trans hb.1.le, hb.2.le.trans h1⟩
  have hv_mono : ∀ q (i : Fin (m + 1)), (v q i.castSucc : ℝ) ≤ (v q i.succ : ℝ) := fun q i ↦ by
    have hy : y q i.castSucc ≤ y q i.succ :=
      hext_mono q (kolmogorovGridLeft_mono hm_pos q i.castSucc_le_succ)
    have hcoeff : u (q, i.castSucc) ≤ l (q, i.succ) := by
      dsimp [u, l]
      have hmul : (1 - ε' / 4) * y q i.castSucc ≤ (1 - ε' / 4) * y q i.succ :=
        mul_le_mul_of_nonneg_left hy (by linarith)
      linarith
    exact ((hv'_bounds (q, i.castSucc)).2.trans_le hcoeff).le.trans (hv'_bounds (q, i.succ)).1.le
  let g : Fin (2 * d + 1) → ℝ → ℝ := fun q t ↦
    (v q 0 : ℝ) + ∑ i : Fin (m + 1), ((v q i.succ : ℝ) - (v q i.castSucc : ℝ)) *
      unitRamp (kolmogorovGridRight d m q i.castSucc) (kolmogorovGridLeft d m q i.succ) t
  have hg_cont : ∀ q, Continuous (g q) := fun q ↦ by
    have hramp : ∀ i : Fin (m + 1), Continuous
        (unitRamp (kolmogorovGridRight d m q i.castSucc) (kolmogorovGridLeft d m q i.succ)) :=
      fun _ ↦ by unfold unitRamp; fun_prop
    fun_prop
  have hg_mono : ∀ q, Monotone (g q) := fun q _ _ hst ↦
    add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (monotone_unitRamp (kolmogorovGridRight_lt_succ_left hm_pos q i) hst)
      (sub_nonneg.mpr (hv_mono q i)))
  have hg_const : ∀ q (k : Fin (m + 2)) (t : ℝ),
      t ∈ Set.Icc (kolmogorovGridLeft d m q k) (kolmogorovGridRight d m q k) →
      g q t = (v q k : ℝ) := by
    intro q k t ht
    have hterm : ∀ i : Fin (m + 1),
        ((v q i.succ : ℝ) - (v q i.castSucc : ℝ)) *
          unitRamp (kolmogorovGridRight d m q i.castSucc)
            (kolmogorovGridLeft d m q i.succ) t =
        if i.val < k.val then (v q i.succ : ℝ) - (v q i.castSucc : ℝ) else 0 := by
      intro i
      have hsep := kolmogorovGridRight_lt_succ_left hm_pos q i
      split_ifs with hik
      · rw [unitRamp_eq_one hsep ((kolmogorovGridLeft_mono hm_pos q hik).trans ht.1), mul_one]
      · have hik_le : k ≤ i.castSucc := Fin.le_def.mpr (Nat.le_of_not_lt hik)
        rw [unitRamp_eq_zero hsep (ht.2.trans (kolmogorovGridRight_mono hm_pos q hik_le)),
          mul_zero]
    simp only [g, hterm]
    exact fin_telesc_sum (fun k ↦ (v q k : ℝ)) k
  let ψ' : monotoneUnitInnerSet d :=
    ⟨fun q ↦ ⟨fun t : I ↦ g q (t : ℝ), (hg_cont q).comp continuous_subtypeVal⟩, fun q ↦ by
      refine ⟨fun _ _ hab ↦ hg_mono q (Subtype.coe_le_coe.mpr hab), fun t ↦ ?_⟩
      have hlo : (v q 0 : ℝ) ≤ g q (t : ℝ) := by
        rw [← hg_const q 0 _ ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q 0⟩]
        exact hg_mono q ((kolmogorovGridLeft_zero_le_zero hm_pos q).trans t.property.1)
      have hhi : g q (t : ℝ) ≤ (v q (Fin.last (m + 1)) : ℝ) := by
        rw [← hg_const q (Fin.last (m + 1)) _
          ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q (Fin.last (m + 1))⟩]
        exact hg_mono q (t.property.2.trans (kolmogorovGridLeft_last_ge_one hm_pos q))
      exact ⟨(hv_mem q 0).1.trans hlo, hhi.trans (hv_mem q (Fin.last (m + 1))).2⟩⟩
  have hψ'_sep : ψ' ∈ factoredSeparatingAtScale d m μ := by
    intro r₁ r₂ hne
    dsimp only [onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y', hy', hy_eq⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact hne (Prod.ext (Fin.ext (by omega)) (funext fun p ↦ Fin.elim0 p))
    · have hx_sum : kolmogorovInnerSum (factoredInner μ ψ'.val) r₁.1 x =
          ∑ p : Fin d, μ p * (v r₁.1 (r₁.2 p) : ℝ) := by
        rw [kolmogorovInnerSum_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by
          simp only [factoredInner, smul_apply, smul_eq_mul]
          exact congrArg (μ p * ·)
            (hg_const r₁.1 (r₁.2 p) (x p : ℝ) (mem_kolmogorovGridCube.mp hx p))
      have hy_sum : kolmogorovInnerSum (factoredInner μ ψ'.val) r₂.1 y' =
          ∑ p : Fin d, μ p * (v r₂.1 (r₂.2 p) : ℝ) := by
        rw [kolmogorovInnerSum_apply]
        exact Finset.sum_congr rfl fun p _ ↦ by
          simp only [factoredInner, smul_apply, smul_eq_mul]
          exact congrArg (μ p * ·)
            (hg_const r₂.1 (r₂.2 p) (y' p : ℝ) (mem_kolmogorovGridCube.mp hy' p))
      have heq_sum : ∑ p : Fin d, μ p * (v r₁.1 (r₁.2 p) : ℝ) =
          ∑ p : Fin d, μ p * (v r₂.1 (r₂.2 p) : ℝ) :=
        hx_sum.symm.trans (hy_eq.symm.trans hy_sum)
      have hcomb : ∑ p : Fin d, (v r₁.1 (r₁.2 p) - v r₂.1 (r₂.2 p)) • μ p = 0 := by
        simp only [Rat.smul_def, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
        simpa [mul_comm] using heq_sum
      have hpair : ∀ p : Fin d, (r₁.1, r₁.2 p) = (r₂.1, r₂.2 p) := fun p ↦
        hv'_inj (sub_eq_zero.mp ((Fintype.linearIndependent_iff.mp hμ_li) _ hcomb p))
      exact hne (Prod.ext (Prod.ext_iff.mp (hpair ⟨0, hd⟩)).1
        (funext fun p ↦ (Prod.ext_iff.mp (hpair p)).2))
  have hv_err : ∀ q k, |(v q k : ℝ) - y q k| < ε' / 4 := fun q k ↦ by
    have hy := hext_mem q (kolmogorovGridLeft d m q k)
    have hb := hv'_bounds (q, k)
    have hk_le : ((k.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast k.isLt
    have hlo : y q k - ε' / 4 ≤ l (q, k) := by
      dsimp [l]
      have h1 : (ε' / 4) * y q k ≤ ε' / 4 := by
        simpa using mul_le_mul_of_nonneg_left hy.2 (by positivity : 0 ≤ ε' / 4)
      have h2 : 0 ≤ (k.val : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε' / 4) := by positivity
      linarith
    have hhi : u (q, k) ≤ y q k + ε' / 4 := by
      dsimp [u]
      have h1 : 0 ≤ (ε' / 4) * y q k := mul_nonneg (by positivity) hy.1
      have h2 : ((k.val + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) * (ε' / 4) ≤ ε' / 4 := by
        simpa using mul_le_mul_of_nonneg_right hk_le (by positivity : 0 ≤ ε' / 4)
      linarith
    rw [abs_lt]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hdist : dist ψ' ψ < ε := by
    change dist ψ'.val ψ.val < ε
    refine lt_of_lt_of_le ?_ (min_le_left ε 1)
    rw [dist_pi_lt_iff hε'_pos]; intro q
    rw [ContinuousMap.dist_lt_iff hε'_pos]; intro t
    obtain ⟨i, hi⟩ := exists_mem_Icc_step (kolmogorovGridLeft d m q)
      ((kolmogorovGridLeft_zero_le_zero hm_pos q).trans t.property.1)
      (t.property.2.trans (kolmogorovGridLeft_last_ge_one hm_pos q))
    have ht_Icc : (t : ℝ) ∈ Set.Icc (-1 : ℝ) 3 :=
      ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    have hstep_len := kolmogorovGridLeft_succ_sub hm_pos q i
    have herr_L : |y q i.castSucc - ext q (t : ℝ)| < ε' / 4 := by
      refine hρ q _ (kolmogorovGridLeft_mem_Icc hm_pos q _) _ ht_Icc ?_
      have hsub : |kolmogorovGridLeft d m q i.castSucc - (t : ℝ)| ≤ 1 / (m : ℝ) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.1)]; linarith [hi.2, hstep_len]
      exact hsub.trans_lt (hm_inv_lt.trans_le (hρ₀_le q))
    have herr_R : |y q i.succ - ext q (t : ℝ)| < ε' / 4 := by
      refine hρ q _ (kolmogorovGridLeft_mem_Icc hm_pos q _) _ ht_Icc ?_
      have hsub : |kolmogorovGridLeft d m q i.succ - (t : ℝ)| ≤ 1 / (m : ℝ) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hi.2)]; linarith [hi.1, hstep_len]
      exact hsub.trans_lt (hm_inv_lt.trans_le (hρ₀_le q))
    have hg_lo : (v q i.castSucc : ℝ) ≤ g q (t : ℝ) := by
      rw [← hg_const q i.castSucc _ ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q _⟩]
      exact hg_mono q hi.1
    have hg_hi : g q (t : ℝ) ≤ (v q i.succ : ℝ) := by
      rw [← hg_const q i.succ _ ⟨le_rfl, kolmogorovGridLeft_le_right hm_pos q _⟩]
      exact hg_mono q hi.2
    have hext_val : ext q (t : ℝ) = ψ.val q t := by simp [ext, Set.projIcc_val zero_le_one]
    have hvL := hv_err q i.castSucc
    have hvR := hv_err q i.succ
    rw [Real.dist_eq, show ψ'.val q t = g q (t : ℝ) from rfl, ← hext_val, abs_lt]
    rw [abs_lt] at herr_L herr_R hvL hvR
    constructor <;> linarith
  exact ⟨ψ', by simpa [Metric.mem_ball, dist_comm] using hdist,
    Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm_ge, hψ'_sep⟩⟩⟩

/-- **Factored Lorentz–Kahane Baire-category separation theorem**: for every dimension `d : ℕ`,
there exist universal monotone `[0, 1]`-valued continuous profiles
`ψ₀ : Fin (2 * d + 1) → C(I, ℝ)` and positive weights `μ : Fin d → ℝ` summing to at most `1`
whose factored coordinate sums `kolmogorovInnerSum (fun q p ↦ (μ p) • ψ₀ q)` simultaneously
separate all `(q, k)`-indexed shifted grid cubes across all channels `q` at infinitely many
scales `m ≥ m₀ + 1`. -/
theorem exists_factored_monotone_separating_kolmogorovInnerSum (d : ℕ) :
    ∃ (ψ₀ : Fin (2 * d + 1) → C(I, ℝ)) (μ : Fin d → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧
      (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, 0 < μ p) ∧ (∑ p, μ p ≤ 1) ∧
      ∀ m₀ : ℕ, ∃ m ≥ m₀ + 1,
        Pairwise (Disjoint on fun r : Fin (2 * d + 1) × (Fin d → Fin (m + 2)) ↦
          (kolmogorovInnerSum (fun q p ↦ (μ p) • ψ₀ q) r.1) ''
            kolmogorovGridCube d m r.1 r.2) := by
  obtain ⟨μ, hμ_li, hμ_mem⟩ := Real.exists_linearIndependent_mem_Ioo_fin ℚ
    (l := fun _ : Fin d ↦ (0 : ℝ)) (u := fun _ : Fin d ↦ 1 / ((d : ℝ) + 1))
    (fun _ ↦ div_pos one_pos (by positivity))
  have hμ_pos : ∀ p, 0 < μ p := fun p ↦ (hμ_mem p).1
  have hμ_sum : ∑ p : Fin d, μ p ≤ 1 := by
    calc ∑ p : Fin d, μ p ≤ ∑ _p : Fin d, (1 / ((d : ℝ) + 1)) :=
          Finset.sum_le_sum fun p _ ↦ (hμ_mem p).2.le
      _ = (d : ℝ) / ((d : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hclosed : IsClosed (monotoneUnitInnerSet d) := isClosed_monotoneUnitInnerSet d
  have hcm : TopologicalSpace.IsCompletelyMetrizableSpace (monotoneUnitInnerSet d) :=
    hclosed.isCompletelyMetrizableSpace
  have hbaire : BaireSpace (monotoneUnitInnerSet d) :=
    BaireSpace.of_completelyPseudoMetrizable
  have hne : Nonempty (monotoneUnitInnerSet d) :=
    ⟨⟨0, fun _ ↦ ⟨fun _ _ _ ↦ le_rfl, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩⟩
  have hopen : ∀ m₀ : ℕ,
      IsOpen (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), factoredSeparatingAtScale d m μ) :=
    fun m₀ ↦ isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦
      isOpen_factoredSeparatingAtScale d m hμ_pos hμ_sum
  have hd : ∀ m₀ : ℕ,
      Dense (⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), factoredSeparatingAtScale d m μ) :=
    fun m₀ ↦ dense_iUnion_factoredSeparatingAtScale d m₀ hμ_li
  have hdense :
      Dense (⋂ m₀ : ℕ, ⋃ (m : ℕ) (_ : m₀ + 1 ≤ m), factoredSeparatingAtScale d m μ) :=
    dense_iInter_of_isOpen_nat hopen hd
  obtain ⟨ψ₀, hψ₀⟩ := hdense.nonempty
  refine ⟨ψ₀.val, μ, fun q ↦ (ψ₀.property q).1, fun q t ↦ (ψ₀.property q).2 t, hμ_pos, hμ_sum,
    fun m₀ ↦ ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hψ₀ m₀)
  obtain ⟨hm_ge, hsep⟩ := Set.mem_iUnion.mp hm
  exact ⟨m, hm_ge, fun r₁ r₂ hne ↦ @hsep r₁ r₂ hne⟩

/-- **Kahane's Baire-category separation theorem**: for every dimension `d : ℕ`, there exist
monotone continuous inner coordinate functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` whose
coordinate sums `kolmogorovInnerSum φ q` separate all distinct `q`-shifted grid cubes at
infinitely many scales `m ≥ m₀ + 1`. -/
theorem exists_monotone_separating_kolmogorovInnerSum (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ m₀ : ℕ, ∃ m ≥ m₀ + 1, ∀ q : Fin (2 * d + 1),
        Pairwise (Disjoint on fun k : Fin d → Fin (m + 2) ↦
          (kolmogorovInnerSum φ q) '' kolmogorovGridCube d m q k) := by
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hsep⟩ :=
    exists_factored_monotone_separating_kolmogorovInnerSum d
  refine ⟨fun q p ↦ (μ p) • ψ₀ q,
    fun q p _ _ hab ↦ mul_le_mul_of_nonneg_left (hmono q hab) (hμ_pos p).le, fun m₀ ↦ ?_⟩
  obtain ⟨m, hm_ge, hm_sep⟩ := hsep m₀
  exact ⟨m, hm_ge, fun q k₁ k₂ hne ↦ @hm_sep (q, k₁) (q, k₂) (by simp [hne])⟩

/-- **Factored separating compact box cover theorem**: for every dimension `d : ℕ`, there exist
universal monotone `[0, 1]`-valued continuous inner profiles `ψ₀ : Fin (2 * d + 1) → C(I, ℝ)` and
positive weights `μ : Fin d → ℝ` summing to at most `1` such that for every mesh `δ > 0`, there
exist `N : ℕ` and compact boxes `B q i ⊆ Fin d → I` of diameter `< δ` whose factored inner-sum
images are pairwise disjoint across all `(q, i)` simultaneously, and such that every point
`x : Fin d → I` is covered by `B q i` for at least `d + 1` shifts `q`. -/
theorem exists_factored_separating_box_cover_kolmogorovInnerSum (d : ℕ) :
    ∃ (ψ₀ : Fin (2 * d + 1) → C(I, ℝ)) (μ : Fin d → ℝ),
      (∀ q, Monotone (ψ₀ q)) ∧
      (∀ q t, ψ₀ q t ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ p, 0 < μ p) ∧ (∑ p, μ p ≤ 1) ∧
      ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
        (∀ q i, IsCompact (B q i)) ∧
        (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
        Pairwise (Disjoint on fun r : Fin (2 * d + 1) × Fin N ↦
          (kolmogorovInnerSum (fun q p ↦ (μ p) • ψ₀ q) r.1) '' B r.1 r.2) ∧
        (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
          d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i) := by
  obtain ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, hsep⟩ :=
    exists_factored_monotone_separating_kolmogorovInnerSum d
  refine ⟨ψ₀, μ, hmono, hrange, hμ_pos, hμ_sum, fun δ hδ ↦ ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm_ge, hm_sep⟩ := hsep m₀
  have hm_pos : 0 < m := lt_of_lt_of_le (Nat.succ_pos m₀) hm_ge
  have hm_lt : 1 / (m : ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hm_ge)).trans_lt hm₀
  let N : ℕ := Fintype.card (Fin d → Fin (m + 2))
  let e : (Fin d → Fin (m + 2)) ≃ Fin N := Fintype.equivFin (Fin d → Fin (m + 2))
  refine ⟨N, fun q i ↦ kolmogorovGridCube d m q (e.symm i),
    fun q i ↦ isCompact_kolmogorovGridCube d m q (e.symm i),
    fun q i x hx y hy ↦ (kolmogorovGridCube_dist_le hm_pos hx hy).trans_lt hm_lt,
    fun r₁ r₂ hr ↦ @hm_sep (r₁.1, e.symm r₁.2) (r₂.1, e.symm r₂.2)
      (fun heq ↦ let ⟨h1, h2⟩ := Prod.mk.inj heq; hr (Prod.ext h1 (e.symm.injective h2))),
    fun x ↦ ?_⟩
  obtain ⟨A, hA_card, hA_cov⟩ := exists_finset_kolmogorovGridCube_cover hm_pos x
  refine ⟨A, hA_card, fun q hq ↦ ?_⟩
  obtain ⟨k, hk⟩ := hA_cov q hq
  exact ⟨e k, by simpa using hk⟩

/-- **Separating compact box cover theorem**: for every dimension `d : ℕ`, there exist universal
monotone continuous inner functions `φ : Fin (2 * d + 1) → Fin d → C(I, ℝ)` such that for
every mesh `δ > 0`, there exist `N : ℕ` and compact boxes `B q i ⊆ Fin d → I` of diameter `< δ`
whose `kolmogorovInnerSum φ q`-images are pairwise disjoint for each `q`, and such that every
point `x : Fin d → I` is covered by `B q i` for at least `d + 1` shifts `q`. -/
theorem exists_separating_box_cover_kolmogorovInnerSum (d : ℕ) :
    ∃ φ : Fin (2 * d + 1) → Fin d → C(I, ℝ),
      (∀ q p, Monotone (φ q p)) ∧
      ∀ δ > 0, ∃ (N : ℕ) (B : Fin (2 * d + 1) → Fin N → Set (Fin d → I)),
        (∀ q i, IsCompact (B q i)) ∧
        (∀ q i, ∀ x ∈ B q i, ∀ y ∈ B q i, dist x y < δ) ∧
        (∀ q, Pairwise (Disjoint on fun i : Fin N ↦ (kolmogorovInnerSum φ q) '' B q i)) ∧
        (∀ x : Fin d → I, ∃ A : Finset (Fin (2 * d + 1)),
          d + 1 ≤ A.card ∧ ∀ q ∈ A, ∃ i : Fin N, x ∈ B q i) := by
  obtain ⟨ψ₀, μ, hmono, _, hμ_pos, _, hcover⟩ :=
    exists_factored_separating_box_cover_kolmogorovInnerSum d
  refine ⟨fun q p ↦ (μ p) • ψ₀ q,
    fun q p _ _ hab ↦ mul_le_mul_of_nonneg_left (hmono q hab) (hμ_pos p).le, fun δ hδ ↦ ?_⟩
  obtain ⟨N, B, hcomp, hdiam, hdisj, hcov⟩ := hcover δ hδ
  exact ⟨N, B, hcomp, hdiam, fun q i j hij ↦ @hdisj (q, i) (q, j) (by simp [hij]), hcov⟩

end ContinuousMap
