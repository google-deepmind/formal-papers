module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Nested Dyadic Cube Partitions and Telescopic Kantorovich–Rubinstein Bounds

This module constructs nested dyadic partitions of one-dimensional intervals $[-R, R]$ and
$p$-dimensional sup-norm cubes $[-R, R]^p = \overline{B}_\infty(0, R) \subseteq (\mathrm{Fin}\,p
\to \mathbb{R})$, and establishes the Fournier–Guillin multiscale telescopic Kantorovich–Rubinstein
inequality together with the global shell-plus-tail $1$-Wasserstein bound on
$\mathrm{Fin}\,p \to \mathbb{R}$:

1. **One-dimensional dyadic intervals and midpoints**: `fgDyadicInterval`, `dyadicMidpoint`,
   `fgDyadicParent`, Borel measurability, pairwise disjointness, exact cover of $[-R, R]$,
   child-to-parent inclusion, and midpoint approximation bounds at scale $R / 2^L$.
2. **$p$-dimensional dyadic cubes in sup-norm**: `DyadicCellIdx`, `fgDyadicCube`,
   `fgDyadicCubeCenter`, `fgDyadicCubeParent`, cardinality $2^{p L}$, Borel measurability,
   pairwise disjointness, exact cover of `Metric.closedBall (0 : Fin p → ℝ) R`, and sup-norm
   diameter/refinement bounds.
3. **Multiscale telescopic Kantorovich–Rubinstein bound on measurable shells**: for any measurable
   $B \subseteq \overline{B}_\infty(0, R)$ and any $1$-Lipschitz function $f$ with $f(0) = 0$,
   `abs_setIntegral_sub_le_fgDyadicCube_sum` and `sSup_abs_setIntegral_sub_le_fgDyadicCube_sum`
   bound $\bigl|\int_B f\,d\nu - \int_B f\,d\mu\bigr|$ by the dyadic tree discrepancy across depths
   $1, \dots, L$ plus the truncation remainder $(R / 2^L)(\nu(B) + \mu(B))$.
4. **Global shell-plus-tail $W_1$ bound**: `toReal_wassersteinEDist_one_le_sum_sSup_add_tail`
   combines Kantorovich–Rubinstein duality (`TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero`)
   over a finite measurable disjoint cover of $\overline{B}_\infty(0, R_*)$ with first-moment tail
   integrals on $\overline{B}_\infty(0, R_*)^c$.
5. **Concrete two-dimensional witness**: explicit verification on `Fin 2 → ℝ` at $R = 1$, $L = 1$.

## Main declarations

- `MeasureTheory.fgDyadicInterval`, `MeasureTheory.dyadicMidpoint`, `MeasureTheory.fgDyadicParent`,
  `MeasureTheory.measurableSet_fgDyadicInterval`,
  `MeasureTheory.pairwise_disjoint_fgDyadicInterval`, `MeasureTheory.iUnion_fgDyadicInterval`,
  `MeasureTheory.fgDyadicInterval_subset_parent`, `MeasureTheory.abs_dyadicMidpoint_sub_parent_le`,
  `MeasureTheory.abs_sub_dyadicMidpoint_le`, `MeasureTheory.dyadicMidpoint_mem_Icc`.
- `MeasureTheory.DyadicCellIdx`, `MeasureTheory.card_dyadicCellIdx`,
  `MeasureTheory.fgDyadicCube`, `MeasureTheory.fgDyadicCubeCenter`,
  `MeasureTheory.fgDyadicCubeParent`, `MeasureTheory.measurableSet_fgDyadicCube`,
  `MeasureTheory.pairwise_disjoint_fgDyadicCube`, `MeasureTheory.iUnion_fgDyadicCube`,
  `MeasureTheory.fgDyadicCube_subset_parent`, `MeasureTheory.norm_fgDyadicCubeCenter_sub_parent_le`,
  `MeasureTheory.norm_sub_fgDyadicCubeCenter_le`.
- `MeasureTheory.abs_setIntegral_sub_le_fgDyadicCube_sum`,
  `MeasureTheory.sSup_abs_setIntegral_sub_le_fgDyadicCube_sum`,
  `MeasureTheory.toReal_wassersteinEDist_one_le_sum_sSup_add_tail`.
- `MeasureTheory.card_dyadicCellIdx_two_one`, `MeasureTheory.fgDyadicCube_two_one_zero`,
  `MeasureTheory.fgDyadicCubeCenter_two_one_zero`, `MeasureTheory.dyadicTree_plane_witness`.

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### One-Dimensional Dyadic Intervals and Midpoints -/

section OneDimensional

/-- The $k$-th level-$L$ dyadic subinterval of $[-R, R]$, closed at the left endpoint for $k = 0$
and half-open $(a_k, b_k]$ for $k > 0$, with step length $2R / 2^L$. -/
noncomputable def fgDyadicInterval (R : ℝ) (L : ℕ) (k : Fin (2 ^ L)) : Set ℝ :=
  let step := 2 * R / (2 ^ L : ℝ)
  let left := -R + (k.val : ℝ) * step
  let right := -R + ((k.val + 1 : ℕ) : ℝ) * step
  if k.val = 0 then Set.Icc left right else Set.Ioc left right

/-- Definitional unfolding of `fgDyadicInterval`. -/
theorem fgDyadicInterval_def (R : ℝ) (L : ℕ) (k : Fin (2 ^ L)) :
    fgDyadicInterval R L k =
      let step := 2 * R / (2 ^ L : ℝ)
      let left := -R + (k.val : ℝ) * step
      let right := -R + ((k.val + 1 : ℕ) : ℝ) * step
      if k.val = 0 then Set.Icc left right else Set.Ioc left right :=
  rfl

/-- Evaluation of `fgDyadicInterval` at the leftmost cell $k = 0$. -/
theorem fgDyadicInterval_of_val_eq_zero {R : ℝ} {L : ℕ} {k : Fin (2 ^ L)} (hk : k.val = 0) :
    fgDyadicInterval R L k = Set.Icc (-R) (-R + 2 * R / (2 ^ L : ℝ)) := by
  simp [fgDyadicInterval_def, hk]

/-- Evaluation of `fgDyadicInterval` at any cell $k$ with $k > 0$. -/
@[simp, grind =]
theorem fgDyadicInterval_of_val_ne_zero {R : ℝ} {L : ℕ} {k : Fin (2 ^ L)} (hk : k.val ≠ 0) :
    fgDyadicInterval R L k =
      Set.Ioc (-R + (k.val : ℝ) * (2 * R / (2 ^ L : ℝ)))
        (-R + ((k.val + 1 : ℕ) : ℝ) * (2 * R / (2 ^ L : ℝ))) :=
  ite_eq_right hk

/-- At depth $L = 0$, every level-$0$ dyadic interval equals $[-R, R]$. -/
@[simp, grind =]
theorem fgDyadicInterval_zero (R : ℝ) (k : Fin (2 ^ 0)) :
    fgDyadicInterval R 0 k = Set.Icc (-R) R := by
  have hk : k.val = 0 := by omega
  rw [fgDyadicInterval_of_val_eq_zero hk]
  ring_nf

/-- At depth $L = 0$ and index $0$, `fgDyadicInterval R 0 0 = Set.Icc (-R) R`. -/
theorem fgDyadicInterval_zero_zero (R : ℝ) :
    fgDyadicInterval R 0 0 = Set.Icc (-R) R :=
  fgDyadicInterval_zero R 0

/-- The midpoint $-R + (k + 1/2)(2R / 2^L)$ of `fgDyadicInterval R L k`. -/
noncomputable def dyadicMidpoint (R : ℝ) (L : ℕ) (k : Fin (2 ^ L)) : ℝ :=
  -R + ((k.val : ℝ) + 1 / 2) * (2 * R / (2 ^ L : ℝ))

/-- Definitional unfolding of `dyadicMidpoint`. -/
theorem dyadicMidpoint_def (R : ℝ) (L : ℕ) (k : Fin (2 ^ L)) :
    dyadicMidpoint R L k = -R + ((k.val : ℝ) + 1 / 2) * (2 * R / (2 ^ L : ℝ)) :=
  rfl

/-- At depth $L = 0$, the midpoint of the root interval $[-R, R]$ is $0$. -/
@[simp, grind =]
theorem dyadicMidpoint_zero (R : ℝ) (k : Fin (2 ^ 0)) :
    dyadicMidpoint R 0 k = 0 := by
  have hk : k.val = 0 := by omega
  rw [dyadicMidpoint_def, hk]
  ring

/-- At depth $L = 0$ and index $0$, `dyadicMidpoint R 0 0 = 0`. -/
theorem dyadicMidpoint_zero_zero (R : ℝ) :
    dyadicMidpoint R 0 0 = 0 :=
  dyadicMidpoint_zero R 0

/-- Parent index $\lfloor k / 2 \rfloor \in \mathrm{Fin}(2^L)$ of a level-$(L + 1)$ dyadic cell
$k \in \mathrm{Fin}(2^{L+1})$. -/
def fgDyadicParent {L : ℕ} (k : Fin (2 ^ (L + 1))) : Fin (2 ^ L) :=
  ⟨k.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.isLt)⟩

/-- Definitional unfolding of `fgDyadicParent`. -/
theorem fgDyadicParent_def {L : ℕ} (k : Fin (2 ^ (L + 1))) :
    fgDyadicParent k = ⟨k.val / 2, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using k.isLt)⟩ :=
  rfl

/-- Underlying natural-number index of `fgDyadicParent k`. -/
@[simp, grind =]
theorem val_fgDyadicParent {L : ℕ} (k : Fin (2 ^ (L + 1))) :
    (fgDyadicParent k).val = k.val / 2 :=
  rfl

private lemma mem_fgDyadicInterval_bounds {R : ℝ} {L : ℕ} {k : Fin (2 ^ L)} {t : ℝ}
    (ht : t ∈ fgDyadicInterval R L k) :
    -R + (k.val : ℝ) * (2 * R / (2 ^ L : ℝ)) ≤ t ∧
      t ≤ -R + ((k.val + 1 : ℕ) : ℝ) * (2 * R / (2 ^ L : ℝ)) := by
  rw [fgDyadicInterval_def] at ht
  split_ifs at ht with hk
  · exact ht
  · exact ⟨ht.1.le, ht.2⟩

/-- Every one-dimensional dyadic interval is Borel measurable. -/
@[measurability]
theorem measurableSet_fgDyadicInterval (R : ℝ) (L : ℕ) (k : Fin (2 ^ L)) :
    MeasurableSet (fgDyadicInterval R L k) := by
  rw [fgDyadicInterval_def]
  split_ifs
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

/-- At any fixed depth $L$, the one-dimensional dyadic intervals `fgDyadicInterval R L k` are
pairwise disjoint. -/
theorem pairwise_disjoint_fgDyadicInterval (R : ℝ) (L : ℕ) :
    Pairwise (Disjoint on fgDyadicInterval R L) := by
  have hlt : ∀ {i j : Fin (2 ^ L)}, i.val < j.val →
      Disjoint (fgDyadicInterval R L i) (fgDyadicInterval R L j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t hti htj
    have hi := mem_fgDyadicInterval_bounds hti
    have hj0 : j.val ≠ 0 := by omega
    rw [fgDyadicInterval_of_val_ne_zero hj0] at htj
    set s : ℝ := 2 * R / (2 ^ L : ℝ)
    rcases lt_or_ge s 0 with hs | hs
    · have hbad : (-R + ((j.val + 1 : ℕ) : ℝ) * s) < -R + (j.val : ℝ) * s := by
        push_cast
        linarith
      linarith [htj.1, htj.2]
    · have hle : ((i.val + 1 : ℕ) : ℝ) * s ≤ (j.val : ℝ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hs
      linarith [hi.2, htj.1]
  intro i j hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Every level-$(L + 1)$ dyadic interval is contained in its level-$L$ parent interval. -/
theorem fgDyadicInterval_subset_parent (R : ℝ) (L : ℕ) (k : Fin (2 ^ (L + 1))) :
    fgDyadicInterval R (L + 1) k ⊆ fgDyadicInterval R L (fgDyadicParent k) := by
  intro t ht
  set s : ℝ := 2 * R / (2 ^ (L + 1) : ℝ)
  have hstep : 2 * R / (2 ^ L : ℝ) = 2 * s := by
    simp only [s, pow_succ]
    ring
  by_cases hk0 : k.val = 0
  · have hp0 : (fgDyadicParent k).val = 0 := by simp [hk0]
    rw [fgDyadicInterval_of_val_eq_zero hk0] at ht
    change -R ≤ t ∧ t ≤ -R + s at ht
    rw [fgDyadicInterval_of_val_eq_zero hp0, hstep]
    exact ⟨ht.1, by linarith [ht.1, ht.2]⟩
  · rw [fgDyadicInterval_of_val_ne_zero hk0] at ht
    have ht1 : -R + (k.val : ℝ) * s < t := ht.1
    have ht2 : t ≤ -R + ((k.val + 1 : ℕ) : ℝ) * s := ht.2
    have hs : 0 < s := by
      have hlt : -R + (k.val : ℝ) * s < -R + ((k.val + 1 : ℕ) : ℝ) * s := ht1.trans_le ht2
      push_cast at hlt
      linarith
    set q : ℕ := k.val / 2
    have hdiv : 2 * q ≤ k.val ∧ k.val + 1 ≤ 2 * (q + 1) := by omega
    have hleft : -R + (q : ℝ) * (2 * s) < t := by
      have h1 : (2 * q : ℝ) * s ≤ (k.val : ℝ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv.1) hs.le
      linarith
    have hright : t ≤ -R + ((q + 1 : ℕ) : ℝ) * (2 * s) := by
      have h2 : ((k.val + 1 : ℕ) : ℝ) * s ≤ (2 * (q + 1) : ℕ) * s :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdiv.2) hs.le
      push_cast at h2 ht2 ⊢
      linarith
    rw [fgDyadicInterval_def, val_fgDyadicParent, hstep]
    split_ifs
    · exact ⟨hleft.le, hright⟩
    · exact ⟨hleft, hright⟩

private lemma fgDyadicInterval_eq_union_children {R : ℝ} (hR : 0 ≤ R) (L : ℕ) (q : Fin (2 ^ L)) :
    fgDyadicInterval R L q =
      fgDyadicInterval R (L + 1) ⟨2 * q.val, by have := q.isLt; rw [pow_succ]; omega⟩ ∪
        fgDyadicInterval R (L + 1) ⟨2 * q.val + 1, by have := q.isLt; rw [pow_succ]; omega⟩ := by
  set s : ℝ := 2 * R / (2 ^ (L + 1) : ℝ)
  have hs : 0 ≤ s := div_nonneg (by linarith) (by positivity)
  have hstep : 2 * R / (2 ^ L : ℝ) = 2 * s := by
    simp only [s, pow_succ]
    ring
  let c₀ : Fin (2 ^ (L + 1)) := ⟨2 * q.val, by have := q.isLt; rw [pow_succ]; omega⟩
  let c₁ : Fin (2 ^ (L + 1)) := ⟨2 * q.val + 1, by have := q.isLt; rw [pow_succ]; omega⟩
  have hc₁ : c₁.val ≠ 0 := by simp [c₁]
  by_cases hq0 : q.val = 0
  · have hc₀ : c₀.val = 0 := by simp [c₀, hq0]
    rw [fgDyadicInterval_of_val_eq_zero hq0, fgDyadicInterval_of_val_eq_zero hc₀,
      fgDyadicInterval_of_val_ne_zero hc₁, hstep]
    have hmid : -R ≤ -R + s ∧ -R + s ≤ -R + 2 * s := ⟨by linarith, by linarith⟩
    have heq₁ : -R + (c₁.val : ℝ) * s = -R + s := by simp [c₁, hq0]
    have heq₂ : -R + ((c₁.val + 1 : ℕ) : ℝ) * s = -R + 2 * s := by
      simp [c₁, hq0]
    rw [heq₁, heq₂, Set.Icc_union_Ioc_eq_Icc hmid.1 hmid.2]
  · have hc₀ : c₀.val ≠ 0 := by simp [c₀, hq0]
    rw [fgDyadicInterval_of_val_ne_zero hq0, fgDyadicInterval_of_val_ne_zero hc₀,
      fgDyadicInterval_of_val_ne_zero hc₁, hstep]
    have heq₀ : -R + (c₀.val : ℝ) * s = -R + (q.val : ℝ) * (2 * s) := by
      simp [c₀]
      ring
    have heq_mid : -R + ((c₀.val + 1 : ℕ) : ℝ) * s = -R + (c₁.val : ℝ) * s := by
      simp [c₀, c₁]
    have heq₁ : -R + ((c₁.val + 1 : ℕ) : ℝ) * s = -R + ((q.val + 1 : ℕ) : ℝ) * (2 * s) := by
      simp [c₁]
      ring
    rw [heq₀, heq_mid, heq₁]
    apply (Set.Ioc_union_Ioc_eq_Ioc ?_ ?_).symm
    · simp only [c₁]
      push_cast
      linarith
    · simp only [c₁]
      push_cast
      linarith

/-- For $0 < R$, the level-$L$ dyadic intervals partition $[-R, R]$ cleanly. -/
theorem iUnion_fgDyadicInterval {R : ℝ} (hR : 0 < R) (L : ℕ) :
    (⋃ k : Fin (2 ^ L), fgDyadicInterval R L k) = Set.Icc (-R) R := by
  induction L with
  | zero =>
    ext t
    simp
  | succ L ih =>
    rw [← ih]
    refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ ?_) (Set.iUnion_subset fun q ↦ ?_)
    · exact (fgDyadicInterval_subset_parent R L k).trans (Set.subset_iUnion _ (fgDyadicParent k))
    · rw [fgDyadicInterval_eq_union_children hR.le L q]
      exact Set.union_subset (Set.subset_iUnion _ _) (Set.subset_iUnion _ _)

/-- The distance between a level-$(L + 1)$ dyadic midpoint and its parent's midpoint is at most
$R / 2^{L + 1}$ whenever $0 \le R$. -/
theorem abs_dyadicMidpoint_sub_parent_le {R : ℝ} (hR : 0 ≤ R) (L : ℕ)
    (k : Fin (2 ^ (L + 1))) :
    |dyadicMidpoint R (L + 1) k - dyadicMidpoint R L (fgDyadicParent k)| ≤
      R / (2 ^ (L + 1) : ℝ) := by
  set h : ℝ := R / (2 ^ (L + 1) : ℝ)
  have hh : 0 ≤ h := div_nonneg hR (by positivity)
  have hstep1 : 2 * R / (2 ^ (L + 1) : ℝ) = 2 * h := by simp only [h]; ring
  have hstep0 : 2 * R / (2 ^ L : ℝ) = 4 * h := by
    simp only [h, pow_succ]
    ring
  rw [dyadicMidpoint_def, dyadicMidpoint_def, val_fgDyadicParent, hstep1, hstep0]
  set q : ℕ := k.val / 2
  have hrem : k.val = 2 * q ∨ k.val = 2 * q + 1 := by omega
  rcases hrem with hk | hk <;>
    · rw [hk]
      push_cast
      rw [abs_le]
      constructor <;> linarith

/-- Every point of `fgDyadicInterval R L k` lies within $R / 2^L$ of `dyadicMidpoint R L k`. -/
theorem abs_sub_dyadicMidpoint_le {R : ℝ} {L : ℕ} {k : Fin (2 ^ L)} {t : ℝ}
    (ht : t ∈ fgDyadicInterval R L k) :
    |t - dyadicMidpoint R L k| ≤ R / (2 ^ L : ℝ) := by
  obtain ⟨hlo, hhi⟩ := mem_fgDyadicInterval_bounds ht
  rw [dyadicMidpoint_def]
  set h : ℝ := R / (2 ^ L : ℝ)
  have hstep : 2 * R / (2 ^ L : ℝ) = 2 * h := by simp only [h]; ring
  rw [hstep] at hlo hhi ⊢
  push_cast at hhi
  rw [abs_le]
  constructor <;> linarith

/-- Every dyadic midpoint lies in $[-R, R]$ whenever $0 \le R$. -/
theorem dyadicMidpoint_mem_Icc {R : ℝ} (hR : 0 ≤ R) (L : ℕ) (k : Fin (2 ^ L)) :
    dyadicMidpoint R L k ∈ Set.Icc (-R) R := by
  rw [dyadicMidpoint_def]
  have hstep_nonneg : 0 ≤ 2 * R / (2 ^ L : ℝ) := div_nonneg (by linarith) (by positivity)
  have hk_hi : (k.val : ℝ) + 1 / 2 ≤ (2 ^ L : ℝ) := by
    have hlt : k.val + 1 ≤ 2 ^ L := k.isLt
    have hcast : (k.val : ℝ) + 1 ≤ (2 ^ L : ℝ) := by exact_mod_cast hlt
    linarith
  constructor
  · have hpos : 0 ≤ ((k.val : ℝ) + 1 / 2) * (2 * R / (2 ^ L : ℝ)) := by positivity
    linarith
  · have hmul : ((k.val : ℝ) + 1 / 2) * (2 * R / (2 ^ L : ℝ)) ≤
        (2 ^ L : ℝ) * (2 * R / (2 ^ L : ℝ)) :=
      mul_le_mul_of_nonneg_right hk_hi hstep_nonneg
    have hpow : (2 ^ L : ℝ) ≠ 0 := by positivity
    have hcancel : (2 ^ L : ℝ) * (2 * R / (2 ^ L : ℝ)) = 2 * R := by field_simp
    linarith

end OneDimensional

/-! ### $p$-Dimensional Dyadic Cubes in Sup-Norm -/

section Cubes

/-- Index type `Fin p → Fin (2 ^ L)` for the $2^{p L}$ dyadic subcubes of $[-R, R]^p$ at depth
$L$. -/
abbrev DyadicCellIdx (p L : ℕ) : Type :=
  Fin p → Fin (2 ^ L)

/-- There are exactly $2^{p L}$ dyadic cells at depth $L$ in dimension $p$. -/
theorem card_dyadicCellIdx (p L : ℕ) :
    Fintype.card (DyadicCellIdx p L) = 2 ^ (p * L) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The $p$-dimensional dyadic cube $\prod_{i=1}^p I_{R, L, u_i} \subseteq (\mathrm{Fin}\,p \to
\mathbb{R})$. -/
noncomputable def fgDyadicCube (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) :
    Set (Fin p → ℝ) :=
  Set.pi Set.univ fun i : Fin p ↦ fgDyadicInterval R L (u i)

/-- Definitional unfolding of `fgDyadicCube`. -/
theorem fgDyadicCube_def (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) :
    fgDyadicCube p R L u = Set.pi Set.univ fun i : Fin p ↦ fgDyadicInterval R L (u i) :=
  rfl

/-- Coordinatewise membership characterization for `fgDyadicCube`. -/
@[simp, grind =]
theorem mem_fgDyadicCube_iff {p : ℕ} {R : ℝ} {L : ℕ} {u : DyadicCellIdx p L} {x : Fin p → ℝ} :
    x ∈ fgDyadicCube p R L u ↔ ∀ i : Fin p, x i ∈ fgDyadicInterval R L (u i) := by
  simp [fgDyadicCube_def]

/-- Center point of `fgDyadicCube p R L u`, given coordinatewise by `dyadicMidpoint`. -/
noncomputable def fgDyadicCubeCenter (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) :
    Fin p → ℝ :=
  fun i ↦ dyadicMidpoint R L (u i)

/-- Definitional unfolding of `fgDyadicCubeCenter`. -/
theorem fgDyadicCubeCenter_def (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) :
    fgDyadicCubeCenter p R L u = fun i ↦ dyadicMidpoint R L (u i) :=
  rfl

/-- Coordinate evaluation of `fgDyadicCubeCenter`. -/
@[simp, grind =]
theorem fgDyadicCubeCenter_apply (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) (i : Fin p) :
    fgDyadicCubeCenter p R L u i = dyadicMidpoint R L (u i) :=
  rfl

/-- At depth $L = 0$, the center of the root dyadic cube is the origin $0$. -/
@[simp, grind =]
theorem fgDyadicCubeCenter_zero (p : ℕ) (R : ℝ) (u : DyadicCellIdx p 0) :
    fgDyadicCubeCenter p R 0 u = 0 := by
  ext i
  simp

/-- Coordinatewise parent map from level-$(L + 1)$ dyadic cell indices to level-$L$ indices. -/
def fgDyadicCubeParent {p L : ℕ} (u : DyadicCellIdx p (L + 1)) : DyadicCellIdx p L :=
  fun i ↦ fgDyadicParent (u i)

/-- Definitional unfolding of `fgDyadicCubeParent`. -/
theorem fgDyadicCubeParent_def {p L : ℕ} (u : DyadicCellIdx p (L + 1)) :
    fgDyadicCubeParent u = fun i ↦ fgDyadicParent (u i) :=
  rfl

/-- Coordinate evaluation of `fgDyadicCubeParent`. -/
@[simp, grind =]
theorem fgDyadicCubeParent_apply {p L : ℕ} (u : DyadicCellIdx p (L + 1)) (i : Fin p) :
    fgDyadicCubeParent u i = fgDyadicParent (u i) :=
  rfl

/-- Every $p$-dimensional dyadic cube is Borel measurable. -/
@[measurability]
theorem measurableSet_fgDyadicCube (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p L) :
    MeasurableSet (fgDyadicCube p R L u) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_fgDyadicInterval R L (u i)

/-- Distinct dyadic cell indices at depth $L$ yield disjoint cubes in $\mathrm{Fin}\,p \to
\mathbb{R}$. -/
theorem pairwise_disjoint_fgDyadicCube (p : ℕ) (R : ℝ) (L : ℕ) :
    Pairwise (Disjoint on fgDyadicCube p R L) := by
  intro u v huv
  have hex : ∃ i : Fin p, u i ≠ v i := by
    by_contra h
    push Not at h
    exact huv (funext h)
  obtain ⟨i, hi⟩ := hex
  change Disjoint (fgDyadicCube p R L u) (fgDyadicCube p R L v)
  rw [Set.disjoint_left]
  intro x hxu hxv
  exact Set.disjoint_left.1 (pairwise_disjoint_fgDyadicInterval R L hi)
    (mem_fgDyadicCube_iff.1 hxu i) (mem_fgDyadicCube_iff.1 hxv i)

/-- For $0 < R$, the level-$L$ dyadic cubes cover the sup-norm closed ball
`Metric.closedBall (0 : Fin p → ℝ) R`. -/
theorem iUnion_fgDyadicCube (p : ℕ) {R : ℝ} (hR : 0 < R) (L : ℕ) :
    (⋃ u : DyadicCellIdx p L, fgDyadicCube p R L u) = Metric.closedBall (0 : Fin p → ℝ) R := by
  ext x
  rw [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
  simp only [mem_fgDyadicCube_iff, Real.norm_eq_abs, abs_le, ← Set.mem_Icc,
    ← iUnion_fgDyadicInterval hR L, Set.mem_iUnion]
  exact ⟨fun ⟨u, hu⟩ i ↦ ⟨u i, hu i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, fun i ↦ (h i).choose_spec⟩⟩

/-- Every level-$(L + 1)$ dyadic cube is contained in its level-$L$ parent cube. -/
theorem fgDyadicCube_subset_parent (p : ℕ) (R : ℝ) (L : ℕ) (u : DyadicCellIdx p (L + 1)) :
    fgDyadicCube p R (L + 1) u ⊆ fgDyadicCube p R L (fgDyadicCubeParent u) := by
  intro x hx
  rw [mem_fgDyadicCube_iff] at hx ⊢
  intro i
  exact fgDyadicInterval_subset_parent R L (u i) (hx i)

/-- The sup-norm distance between a level-$(L + 1)$ cube center and its parent cube center is at
most $R / 2^{L + 1}$ whenever $0 \le R$. -/
theorem norm_fgDyadicCubeCenter_sub_parent_le (p : ℕ) {R : ℝ} (hR : 0 ≤ R) (L : ℕ)
    (u : DyadicCellIdx p (L + 1)) :
    ‖fgDyadicCubeCenter p R (L + 1) u - fgDyadicCubeCenter p R L (fgDyadicCubeParent u)‖ ≤
      R / (2 ^ (L + 1) : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg hR (by positivity))]
  intro i
  simpa [Real.norm_eq_abs] using abs_dyadicMidpoint_sub_parent_le hR L (u i)

/-- Every point in `fgDyadicCube p R L u` lies within sup-norm distance $R / 2^L$ of
`fgDyadicCubeCenter p R L u` whenever $0 \le R$. -/
theorem norm_sub_fgDyadicCubeCenter_le {p : ℕ} {R : ℝ} (hR : 0 ≤ R) {L : ℕ}
    {u : DyadicCellIdx p L} {x : Fin p → ℝ} (hx : x ∈ fgDyadicCube p R L u) :
    ‖x - fgDyadicCubeCenter p R L u‖ ≤ R / (2 ^ L : ℝ) := by
  rw [pi_norm_le_iff_of_nonneg (div_nonneg hR (by positivity))]
  intro i
  simpa [Real.norm_eq_abs] using abs_sub_dyadicMidpoint_le (mem_fgDyadicCube_iff.1 hx i)

end Cubes

/-! ### Telescopic Kantorovich–Rubinstein Bound on Measurable Shells -/

section TelescopicKR

private lemma fgDyadicCube_eq_biUnion_children {p : ℕ} {R : ℝ} (hR : 0 < R) (m : ℕ)
    (w : DyadicCellIdx p m) :
    fgDyadicCube p R m w =
      ⋃ u ∈ Finset.univ.filter (fun u : DyadicCellIdx p (m + 1) ↦ fgDyadicCubeParent u = w),
        fgDyadicCube p R (m + 1) u := by
  classical
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iUnion₂_subset fun u hu ↦ ?_)
  · have hball : x ∈ Metric.closedBall (0 : Fin p → ℝ) R := by
      rw [← iUnion_fgDyadicCube p hR m]
      exact Set.mem_iUnion_of_mem w hx
    rw [← iUnion_fgDyadicCube p hR (m + 1), Set.mem_iUnion] at hball
    obtain ⟨u, hxu⟩ := hball
    have hparent : fgDyadicCubeParent u = w := by
      by_contra hne
      exact Set.disjoint_left.1 (pairwise_disjoint_fgDyadicCube p R m hne)
        (fgDyadicCube_subset_parent p R m u hxu) hx
    exact Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ u, hparent⟩) hxu
  · rw [Finset.mem_filter] at hu
    exact hu.2 ▸ fgDyadicCube_subset_parent p R m u

private lemma measureReal_inter_fgDyadicCube_eq_sum_children {p : ℕ} {R : ℝ} (hR : 0 < R)
    {ρ : Measure (Fin p → ℝ)} [IsFiniteMeasure ρ] {B : Set (Fin p → ℝ)} (hB_meas : MeasurableSet B)
    (m : ℕ) (w : DyadicCellIdx p m) :
    ρ.real (B ∩ fgDyadicCube p R m w) =
      ∑ u ∈ Finset.univ.filter (fun u : DyadicCellIdx p (m + 1) ↦ fgDyadicCubeParent u = w),
        ρ.real (B ∩ fgDyadicCube p R (m + 1) u) := by
  classical
  set F := Finset.univ.filter (fun u : DyadicCellIdx p (m + 1) ↦ fgDyadicCubeParent u = w)
  have hpart : B ∩ fgDyadicCube p R m w = ⋃ u ∈ F, (B ∩ fgDyadicCube p R (m + 1) u) := by
    rw [fgDyadicCube_eq_biUnion_children hR m w, Set.inter_iUnion₂]
  rw [hpart]
  refine measureReal_biUnion_finset ?_
    (fun u _ ↦ hB_meas.inter (measurableSet_fgDyadicCube p R _ u))
  intro u _ v _ huv
  exact (pairwise_disjoint_fgDyadicCube p R (m + 1) huv).mono
    Set.inter_subset_right Set.inter_subset_right

private lemma set_eq_biUnion_inter_fgDyadicCube {p : ℕ} {R : ℝ} (hR : 0 < R) {B : Set (Fin p → ℝ)}
    (hB : B ⊆ Metric.closedBall (0 : Fin p → ℝ) R) (L : ℕ) :
    B = ⋃ u ∈ (Finset.univ : Finset (DyadicCellIdx p L)), B ∩ fgDyadicCube p R L u := by
  have hinter : B = B ∩ Metric.closedBall (0 : Fin p → ℝ) R := (Set.inter_eq_left.2 hB).symm
  conv_lhs => rw [hinter, ← iUnion_fgDyadicCube p hR L, Set.inter_iUnion]
  simp

private lemma integrableOn_of_lipschitzWith_subset_closedBall {p : ℕ} {R : ℝ}
    {ρ : Measure (Fin p → ℝ)} [IsFiniteMeasure ρ] {B : Set (Fin p → ℝ)} (hB_meas : MeasurableSet B)
    (hB : B ⊆ Metric.closedBall (0 : Fin p → ℝ) R) {f : (Fin p → ℝ) → ℝ}
    (hf : LipschitzWith 1 f) : IntegrableOn f B ρ := by
  refine Integrable.of_bound hf.continuous.aestronglyMeasurable (|f 0| + R) ?_
  filter_upwards [ae_restrict_of_forall_mem hB_meas hB] with x hx
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hlip := hf.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right, NNReal.coe_one, one_mul] at hlip
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]

private lemma abs_setIntegral_sub_dyadicApprox_le {p : ℕ} {R : ℝ} (hR : 0 < R)
    {ρ : Measure (Fin p → ℝ)} [IsFiniteMeasure ρ] {B : Set (Fin p → ℝ)} (hB_meas : MeasurableSet B)
    (hB : B ⊆ Metric.closedBall (0 : Fin p → ℝ) R) {f : (Fin p → ℝ) → ℝ} (hf : LipschitzWith 1 f)
    (L : ℕ) :
    |(∫ x in B, f x ∂ρ) -
        ∑ u : DyadicCellIdx p L,
          f (fgDyadicCubeCenter p R L u) * ρ.real (B ∩ fgDyadicCube p R L u)| ≤
      (R / (2 ^ L : ℝ)) * ρ.real B := by
  have hintB : IntegrableOn f B ρ :=
    integrableOn_of_lipschitzWith_subset_closedBall hB_meas hB hf
  have hcell_meas (u : DyadicCellIdx p L) : MeasurableSet (B ∩ fgDyadicCube p R L u) :=
    hB_meas.inter (measurableSet_fgDyadicCube p R L u)
  have hdisj : ((Finset.univ : Finset (DyadicCellIdx p L)) : Set (DyadicCellIdx p L)).Pairwise
      (Disjoint on fun u ↦ B ∩ fgDyadicCube p R L u) := fun u _ v _ huv ↦
    (pairwise_disjoint_fgDyadicCube p R L huv).mono Set.inter_subset_right Set.inter_subset_right
  have hint_split : ∫ x in B, f x ∂ρ =
      ∑ u : DyadicCellIdx p L, ∫ x in B ∩ fgDyadicCube p R L u, f x ∂ρ := by
    conv_lhs => rw [set_eq_biUnion_inter_fgDyadicCube hR hB L]
    exact integral_biUnion_finset Finset.univ (fun u _ ↦ hcell_meas u) hdisj
      (fun u _ ↦ hintB.mono_set Set.inter_subset_left)
  have hmass_split : ρ.real B = ∑ u : DyadicCellIdx p L, ρ.real (B ∩ fgDyadicCube p R L u) := by
    conv_lhs => rw [set_eq_biUnion_inter_fgDyadicCube hR hB L]
    exact measureReal_biUnion_finset hdisj (fun u _ ↦ hcell_meas u)
  rw [hint_split, hmass_split, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  have hconst : f (fgDyadicCubeCenter p R L u) * ρ.real (B ∩ fgDyadicCube p R L u) =
      ∫ _ in B ∩ fgDyadicCube p R L u, f (fgDyadicCubeCenter p R L u) ∂ρ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [hconst,
    ← integral_sub (hintB.mono_set Set.inter_subset_left) (integrableOn_const (by simp))]
  calc |∫ x in B ∩ fgDyadicCube p R L u, (f x - f (fgDyadicCubeCenter p R L u)) ∂ρ|
      ≤ ∫ x in B ∩ fgDyadicCube p R L u, ‖f x - f (fgDyadicCubeCenter p R L u)‖ ∂ρ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ f x - f (fgDyadicCubeCenter p R L u))
    _ ≤ ∫ _ in B ∩ fgDyadicCube p R L u, (R / (2 ^ L : ℝ)) ∂ρ := by
        refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) (hcell_meas u) fun x hx ↦ ?_
        · exact ((hintB.mono_set Set.inter_subset_left).sub (integrableOn_const (by simp))).norm
        · have hlip := hf.dist_le_mul x (fgDyadicCubeCenter p R L u)
          rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, ← Real.norm_eq_abs] at hlip
          exact hlip.trans (norm_sub_fgDyadicCubeCenter_le hR.le hx.2)
    _ = (R / (2 ^ L : ℝ)) * ρ.real (B ∩ fgDyadicCube p R L u) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Multiscale telescopic Kantorovich–Rubinstein bound on a measurable shell.** For any
measurable set $B \subseteq \overline{B}_\infty(0, R)$ ($R > 0$), finite measures $\mu, \nu$ on
$\mathrm{Fin}\,p \to \mathbb{R}$, depth $L \in \mathbb{N}$, and any $1$-Lipschitz function $f$ with
$f(0) = 0$, the expectation discrepancy of $f$ on $B$ is bounded by the dyadic tree discrepancy
across depths $1, \dots, L$ plus the level-$L$ quantization error $(R / 2^L)(\nu(B) + \mu(B))$. -/
theorem abs_setIntegral_sub_le_fgDyadicCube_sum {p : ℕ} {R : ℝ} (hR : 0 < R) (L : ℕ)
    {μ ν : Measure (Fin p → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set (Fin p → ℝ)} (hB_meas : MeasurableSet B)
    (hB : B ⊆ Metric.closedBall (0 : Fin p → ℝ) R) {f : (Fin p → ℝ) → ℝ}
    (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) :
    |(∫ x in B, f x ∂ν) - (∫ x in B, f x ∂μ)| ≤
      (∑ m ∈ Finset.range L, (R / (2 ^ (m + 1) : ℝ)) *
          ∑ u : DyadicCellIdx p (m + 1),
            |ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)|) +
        (R / (2 ^ L : ℝ)) * (ν.real B + μ.real B) := by
  classical
  let Δ : ∀ m : ℕ, ℝ := fun m ↦
    ∑ u : DyadicCellIdx p m,
      f (fgDyadicCubeCenter p R m u) *
        (ν.real (B ∩ fgDyadicCube p R m u) - μ.real (B ∩ fgDyadicCube p R m u))
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hf0]
  have hΔ_step (m : ℕ) : |Δ (m + 1) - Δ m| ≤
      (R / (2 ^ (m + 1) : ℝ)) *
        ∑ u : DyadicCellIdx p (m + 1),
          |ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)| := by
    have hΔm : Δ m = ∑ u : DyadicCellIdx p (m + 1),
        f (fgDyadicCubeCenter p R m (fgDyadicCubeParent u)) *
          (ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)) := by
      simp only [Δ, measureReal_inter_fgDyadicCube_eq_sum_children hR hB_meas m,
        ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u hu ↦ ?_).trans
        (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fgDyadicCubeParent) (fun _ _ ↦ Finset.mem_univ _)
          (fun u : DyadicCellIdx p (m + 1) ↦
            f (fgDyadicCubeCenter p R m (fgDyadicCubeParent u)) *
              (ν.real (B ∩ fgDyadicCube p R (m + 1) u) -
                μ.real (B ∩ fgDyadicCube p R (m + 1) u))))
      rw [(Finset.mem_filter.1 hu).2]
    have hdiff : Δ (m + 1) - Δ m = ∑ u : DyadicCellIdx p (m + 1),
        (f (fgDyadicCubeCenter p R (m + 1) u) -
          f (fgDyadicCubeCenter p R m (fgDyadicCubeParent u))) *
          (ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)) := by
      rw [hΔm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hdiff, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hlip := hf.dist_le_mul (fgDyadicCubeCenter p R (m + 1) u)
      (fgDyadicCubeCenter p R m (fgDyadicCubeParent u))
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at hlip
    exact hlip.trans (norm_fgDyadicCubeCenter_sub_parent_le p hR.le m u)
  have hΔL : |Δ L| ≤ ∑ m ∈ Finset.range L, (R / (2 ^ (m + 1) : ℝ)) *
      ∑ u : DyadicCellIdx p (m + 1),
        |ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)| := by
    induction L with
    | zero => simp [hΔ0]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc |Δ (m + 1)| = |Δ m + (Δ (m + 1) - Δ m)| := by ring_nf
        _ ≤ |Δ m| + |Δ (m + 1) - Δ m| := abs_add_le _ _
        _ ≤ _ := add_le_add ih (hΔ_step m)
  have hν_rem := abs_setIntegral_sub_dyadicApprox_le hR hB_meas hB hf L (ρ := ν)
  have hμ_rem := abs_setIntegral_sub_dyadicApprox_le hR hB_meas hB hf L (ρ := μ)
  set Sν := ∑ u : DyadicCellIdx p L,
    f (fgDyadicCubeCenter p R L u) * ν.real (B ∩ fgDyadicCube p R L u)
  set Sμ := ∑ u : DyadicCellIdx p L,
    f (fgDyadicCubeCenter p R L u) * μ.real (B ∩ fgDyadicCube p R L u)
  have hΔL_split : Δ L = Sν - Sμ := by
    simp only [Δ, Sν, Sμ, mul_sub, Finset.sum_sub_distrib]
  calc |(∫ x in B, f x ∂ν) - (∫ x in B, f x ∂μ)|
      = |Δ L + (((∫ x in B, f x ∂ν) - Sν) - ((∫ x in B, f x ∂μ) - Sμ))| := by
        rw [hΔL_split]; ring_nf
    _ ≤ |Δ L| + (|(∫ x in B, f x ∂ν) - Sν| + |(∫ x in B, f x ∂μ) - Sμ|) :=
        (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
    _ ≤ _ := by linarith

/-- Supremum form of `abs_setIntegral_sub_le_fgDyadicCube_sum` over all $1$-Lipschitz functions $f$
vanishing at $0$. -/
theorem sSup_abs_setIntegral_sub_le_fgDyadicCube_sum {p : ℕ} {R : ℝ} (hR : 0 < R) (L : ℕ)
    {μ ν : Measure (Fin p → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set (Fin p → ℝ)} (hB_meas : MeasurableSet B)
    (hB : B ⊆ Metric.closedBall (0 : Fin p → ℝ) R) :
    sSup ((fun f : (Fin p → ℝ) → ℝ ↦ |(∫ x in B, f x ∂ν) - (∫ x in B, f x ∂μ)|) ''
        {f | LipschitzWith 1 f ∧ f 0 = 0}) ≤
      (∑ m ∈ Finset.range L, (R / (2 ^ (m + 1) : ℝ)) *
          ∑ u : DyadicCellIdx p (m + 1),
            |ν.real (B ∩ fgDyadicCube p R (m + 1) u) - μ.real (B ∩ fgDyadicCube p R (m + 1) u)|) +
        (R / (2 ^ L : ℝ)) * (ν.real B + μ.real B) := by
  have hne : ((fun f : (Fin p → ℝ) → ℝ ↦ |(∫ x in B, f x ∂ν) - (∫ x in B, f x ∂μ)|) ''
      {f | LipschitzWith 1 f ∧ f 0 = 0}).Nonempty :=
    ⟨_, fun _ ↦ 0, ⟨(LipschitzWith.const 0).weaken (by simp), rfl⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
  exact abs_setIntegral_sub_le_fgDyadicCube_sum hR L hB_meas hB hf hf0

end TelescopicKR

/-! ### Global Shell-Plus-Tail $1$-Wasserstein Bound -/

section ShellPlusTail

/-- **Global shell-plus-tail $1$-Wasserstein bound on $\mathrm{Fin}\,p \to \mathbb{R}$.** Let
$\mu, \nu$ be probability measures on $\mathrm{Fin}\,p \to \mathbb{R}$ with finite first moments,
and let $(B_j)_{j \in \kappa}$ be a finite measurable pairwise-disjoint family covering
$\overline{B}_\infty(0, R_*)$. Then $W_1(\nu, \mu)$ is at most the sum of the shell dual suprema
over $1$-Lipschitz functions vanishing at $0$ plus the first-moment tail integrals of $\nu$ and
$\mu$ outside $\overline{B}_\infty(0, R_*)$. -/
theorem toReal_wassersteinEDist_one_le_sum_sSup_add_tail {p : ℕ} {R_star : ℝ}
    {μ ν : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {κ : Type*} [Fintype κ] {B : κ → Set (Fin p → ℝ)}
    (hB_meas : ∀ j, MeasurableSet (B j))
    (hB_disj : Pairwise (Disjoint on B))
    (hcover : Metric.closedBall (0 : Fin p → ℝ) R_star ⊆ ⋃ j : κ, B j) :
    (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
      (∑ j : κ, sSup ((fun f : (Fin p → ℝ) → ℝ ↦
          |(∫ x in B j, f x ∂ν) - (∫ x in B j, f x ∂μ)|) ''
            {f | LipschitzWith 1 f ∧ f 0 = 0})) +
        (∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ν) +
        (∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ) := by
  set Fset : Set ((Fin p → ℝ) → ℝ) := {f | LipschitzWith 1 f ∧ f 0 = 0}
  have h0_mem : (fun _ : Fin p → ℝ ↦ (0 : ℝ)) ∈ Fset :=
    ⟨(LipschitzWith.const 0).weaken (by simp), rfl⟩
  have hnorm_ν : Integrable (fun x : Fin p → ℝ ↦ ‖x‖) ν :=
    hν.integrable_of_lipschitzWith lipschitzWith_one_norm
  have hnorm_μ : Integrable (fun x : Fin p → ℝ ↦ ‖x‖) μ :=
    hμ.integrable_of_lipschitzWith lipschitzWith_one_norm
  have hfx_le {f : (Fin p → ℝ) → ℝ} (hf : LipschitzWith 1 f) (hf0 : f 0 = 0) (x : Fin p → ℝ) :
      ‖f x‖ ≤ ‖x‖ := by
    have hlip := hf.dist_le_mul x 0
    rw [Real.dist_eq, hf0, sub_zero, dist_zero_right, NNReal.coe_one, one_mul,
      ← Real.norm_eq_abs] at hlip
    exact hlip
  have hbdd (j : κ) : BddAbove
      ((fun f : (Fin p → ℝ) → ℝ ↦ |(∫ x in B j, f x ∂ν) - (∫ x in B j, f x ∂μ)|) '' Fset) := by
    refine ⟨(∫ x, ‖x‖ ∂ν) + (∫ x, ‖x‖ ∂μ), ?_⟩
    rintro _ ⟨f, ⟨hf, hf0⟩, rfl⟩
    have hfν : Integrable f ν := hν.integrable_of_lipschitzWith hf
    have hfμ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
    have h1 : |∫ x in B j, f x ∂ν| ≤ ∫ x, ‖x‖ ∂ν :=
      (norm_integral_le_integral_norm f).trans <|
        (integral_mono hfν.norm.integrableOn hnorm_ν.integrableOn (hfx_le hf hf0)).trans
          (setIntegral_le_integral hnorm_ν (.of_forall fun x ↦ norm_nonneg x))
    have h2 : |∫ x in B j, f x ∂μ| ≤ ∫ x, ‖x‖ ∂μ :=
      (norm_integral_le_integral_norm f).trans <|
        (integral_mono hfμ.norm.integrableOn hnorm_μ.integrableOn (hfx_le hf hf0)).trans
          (setIntegral_le_integral hnorm_μ (.of_forall fun x ↦ norm_nonneg x))
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  set RHS : ℝ :=
    (∑ j : κ, sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        |(∫ x in B j, f x ∂ν) - (∫ x in B j, f x ∂μ)|) '' Fset)) +
      (∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ν) +
      (∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ)
  have hRHS_nonneg : 0 ≤ RHS := by
    have hsum : 0 ≤ ∑ j : κ, sSup ((fun f : (Fin p → ℝ) → ℝ ↦
        |(∫ x in B j, f x ∂ν) - (∫ x in B j, f x ∂μ)|) '' Fset) :=
      Finset.sum_nonneg fun j _ ↦ le_csSup_of_le (hbdd j) ⟨_, h0_mem, rfl⟩ (by simp)
    have ht1 : 0 ≤ ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ν :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun x _ ↦ norm_nonneg x
    have ht2 : 0 ≤ ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ :=
      setIntegral_nonneg Metric.isClosed_closedBall.measurableSet.compl fun x _ ↦ norm_nonneg x
    linarith
  refine ENNReal.toReal_le_of_le_ofReal hRHS_nonneg ?_
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hν hμ (0 : Fin p → ℝ)]
  refine iSup₂_le fun f hf ↦ iSup_le fun hf0 ↦ ENNReal.ofReal_le_ofReal ?_
  have hfν : Integrable f ν := hν.integrable_of_lipschitzWith hf
  have hfμ : Integrable f μ := hμ.integrable_of_lipschitzWith hf
  set U : Set (Fin p → ℝ) := ⋃ j : κ, B j
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
  have hUc_sub : Uᶜ ⊆ (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ :=
    Set.compl_subset_compl.2 hcover
  have hsplit_ν := integral_add_compl hU_meas hfν
  have hsplit_μ := integral_add_compl hU_meas hfμ
  have hU_eq : U = ⋃ j ∈ (Finset.univ : Finset κ), B j := by simp [U]
  have hU_sum (ρ : Measure (Fin p → ℝ)) (hρ : Integrable f ρ) :
      ∫ x in U, f x ∂ρ = ∑ j : κ, ∫ x in B j, f x ∂ρ := by
    rw [hU_eq]
    exact integral_biUnion_finset Finset.univ (fun j _ ↦ hB_meas j)
      (fun i _ j _ hij ↦ hB_disj hij) (fun j _ ↦ hρ.integrableOn)
  have hshell : (∫ x in U, f x ∂ν) - (∫ x in U, f x ∂μ) ≤
      ∑ j : κ, sSup ((fun g : (Fin p → ℝ) → ℝ ↦
        |(∫ x in B j, g x ∂ν) - (∫ x in B j, g x ∂μ)|) '' Fset) := by
    rw [hU_sum ν hfν, hU_sum μ hfμ, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans
      (le_csSup (hbdd j) ⟨f, ⟨hf, hf0⟩, rfl⟩)
  have htail (ρ : Measure (Fin p → ℝ)) (hρf : Integrable f ρ)
      (hρn : Integrable (fun x : Fin p → ℝ ↦ ‖x‖) ρ) :
      |∫ x in Uᶜ, f x ∂ρ| ≤ ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ρ :=
    (norm_integral_le_integral_norm f).trans <|
      (integral_mono hρf.norm.integrableOn hρn.integrableOn (hfx_le hf hf0)).trans
        (setIntegral_mono_set hρn.integrableOn (ae_of_all _ fun x ↦ norm_nonneg x)
          (Filter.Eventually.of_forall hUc_sub))
  have htail_ν : ∫ x in Uᶜ, f x ∂ν ≤
      ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ν :=
    (le_abs_self _).trans (htail ν hfν hnorm_ν)
  have htail_μ : -(∫ x in Uᶜ, f x ∂μ) ≤
      ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ :=
    (neg_le_abs _).trans (htail μ hfμ hnorm_μ)
  linarith

end ShellPlusTail

/-! ### Concrete Non-Vacuity Witness on $\mathrm{Fin}\,2 \to \mathbb{R}$ ($R = 1$, $L = 1$) -/

section Witness

/-- At $p = 2$ and $L = 1$, there are $2^{2 \cdot 1} = 4$ dyadic subcubes of $[-1, 1]^2$. -/
theorem card_dyadicCellIdx_two_one :
    Fintype.card (DyadicCellIdx 2 1) = 4 := by
  rw [card_dyadicCellIdx]
  norm_num

/-- Explicit evaluation of the bottom-left dyadic subcube $[-1, 0]^2$ of $[-1, 1]^2$ at $R = 1$,
$L = 1$. -/
theorem fgDyadicCube_two_one_zero :
    fgDyadicCube 2 1 1 0 = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 0 := by
  ext x
  simp only [mem_fgDyadicCube_iff, Set.mem_univ_pi, Pi.zero_apply]
  refine forall_congr' fun _ ↦ ?_
  rw [fgDyadicInterval_of_val_eq_zero rfl]
  norm_num

/-- Explicit evaluation of the center $(-1/2, -1/2)$ of `fgDyadicCube 2 1 1 0`. -/
theorem fgDyadicCubeCenter_two_one_zero :
    fgDyadicCubeCenter 2 1 1 0 = fun _ : Fin 2 ↦ (-1 / 2 : ℝ) := by
  ext i
  rw [fgDyadicCubeCenter_apply, dyadicMidpoint_def]
  simp
  norm_num

/-- Joint non-vacuity witness on `Fin 2 → ℝ` at $R = 1$, $L = 1$: the four dyadic cubes partition
`Metric.closedBall (0 : Fin 2 → ℝ) 1`, and two distinct Dirac laws inside $[-1, 1]^2$ satisfy the
global shell-plus-tail $W_1$ bound with vanishing tail integrals and positive Wasserstein-1
separation. -/
theorem dyadicTree_plane_witness :
    let x₀ : Fin 2 → ℝ := fun _ ↦ (-1 / 2 : ℝ)
    let x₁ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let μ : Measure (Fin 2 → ℝ) := Measure.dirac x₀
    let ν : Measure (Fin 2 → ℝ) := Measure.dirac x₁
    (⋃ u : DyadicCellIdx 2 1, fgDyadicCube 2 1 1 u) = Metric.closedBall (0 : Fin 2 → ℝ) 1 ∧
      0 < (TauCeti.wassersteinEDist 1 ν μ).toReal ∧
      (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
        ∑ u : DyadicCellIdx 2 1,
          ((∑ m ∈ Finset.range 1, ((1 : ℝ) / (2 ^ (m + 1) : ℝ)) *
              ∑ v : DyadicCellIdx 2 (m + 1),
                |ν.real (fgDyadicCube 2 1 1 u ∩ fgDyadicCube 2 1 (m + 1) v) -
                  μ.real (fgDyadicCube 2 1 1 u ∩ fgDyadicCube 2 1 (m + 1) v)|) +
            ((1 : ℝ) / (2 ^ 1 : ℝ)) * (ν.real (fgDyadicCube 2 1 1 u) +
              μ.real (fgDyadicCube 2 1 1 u))) := by
  intro x₀ x₁ μ ν
  have hcover := iUnion_fgDyadicCube 2 zero_lt_one 1
  refine ⟨hcover, ?_, ?_⟩
  · have hdist : TauCeti.wassersteinEDist 1 ν μ = edist x₁ x₀ :=
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x₁ x₀
    have hnorm : dist x₁ x₀ = 1 := by
      rw [dist_eq_norm]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        simp only [Pi.sub_apply, x₁, x₀, Real.norm_eq_abs]
        norm_num
      · have h0 : |(x₁ - x₀) 0| ≤ ‖x₁ - x₀‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₀) (0 : Fin 2)
        have hval : |(x₁ - x₀) 0| = 1 := by
          simp [x₀, x₁]
          norm_num
        linarith
    rw [hdist, edist_dist, hnorm]
    simp
  · have hμ_mom : TauCeti.HasFiniteMoment 1 μ := TauCeti.hasFiniteMoment_dirac 1 x₀
    have hν_mom : TauCeti.HasFiniteMoment 1 ν := TauCeti.hasFiniteMoment_dirac 1 x₁
    have hx₀_ball : x₀ ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp [x₀]; norm_num
    have hx₁_ball : x₁ ∈ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _; simp [x₁]; norm_num
    have htail_ν : ∫ x in (Metric.closedBall (0 : Fin 2 → ℝ) 1)ᶜ, ‖x‖ ∂ν = 0 := by
      rw [Measure.restrict_eq_zero.2, integral_zero_measure]
      rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
      simp [hx₁_ball]
    have htail_μ : ∫ x in (Metric.closedBall (0 : Fin 2 → ℝ) 1)ᶜ, ‖x‖ ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.2, integral_zero_measure]
      rw [Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet.compl]
      simp [hx₀_ball]
    have hglobal := toReal_wassersteinEDist_one_le_sum_sSup_add_tail hμ_mom hν_mom
      (measurableSet_fgDyadicCube 2 1 1) (pairwise_disjoint_fgDyadicCube 2 1 1) hcover.symm.subset
    rw [htail_ν, htail_μ, add_zero, add_zero] at hglobal
    refine hglobal.trans (Finset.sum_le_sum fun u _ ↦ ?_)
    have hsub : fgDyadicCube 2 1 1 u ⊆ Metric.closedBall (0 : Fin 2 → ℝ) 1 := by
      rw [← hcover]
      exact Set.subset_iUnion _ u
    exact sSup_abs_setIntegral_sub_le_fgDyadicCube_sum zero_lt_one 1
      (measurableSet_fgDyadicCube 2 1 1 u) hsub

end Witness

end MeasureTheory
