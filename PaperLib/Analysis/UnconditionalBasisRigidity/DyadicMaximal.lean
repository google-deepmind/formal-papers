module

public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicPacking

/-!
# 1D Dyadic Maximal Function and Fefferman–Stein Inequality

This module establishes the 1D finite-grid dyadic maximal inequalities and applies them to the
dyadic square-function quasi-norm from `DyadicPacking`:

1. **Doob's maximal inequalities**: sharp weak-$(1, 1)$ (`doob_weak_one`) and strong-$(q, q)$ for
   $q > 1$ (`doob_strong_lp`).
2. **Vector-valued weak-$(1, 1)$ inequality** (`dyadicMax_ellq_weak_one`) for the 1D dyadic
   maximal operator on $\ell^q$ ($q > 1$) via the Calderón–Zygmund decomposition at height $t$.
3. **1D dyadic Fefferman–Stein inequality at $s = 2 < q$** (`dyadicFeffermanStein_two`) via
   Marcinkiewicz interpolation between weak-$(1, 1)$ and strong-$(q, q)$.
4. **First-coordinate $m$-step dyadic sub-rectangle comparison**
   (`dyadicSquarePow_le_of_subIntervals`): replacing coordinate `0` of every dyadic rectangle by
   an $m$-step subinterval yields a quasi-equivalent square function for $0 < p < 2$.

## Main declarations

- `PolydiscHardy.dyadicIntervalsUpTo`, `PolydiscHardy.dyadicIntervalAvg`,
  `PolydiscHardy.dyadicMax`
- `PolydiscHardy.doob_weak_one`, `PolydiscHardy.doob_strong_lp`
- `PolydiscHardy.dyadicMax_ellq_weak_one`, `PolydiscHardy.dyadicFeffermanStein_two`
- `PolydiscHardy.dyadicSquarePow_le_of_subIntervals`
-/

public section

open Finset Function

namespace PolydiscHardy

/-! ### Section 1: 1D dyadic maximal function and Doob's inequalities -/

/-- All 1D dyadic intervals of level `≤ N`. -/
def dyadicIntervalsUpTo (N : ℕ) : Finset DyadicInterval :=
  (range (N + 1)).biUnion fun j ↦ univ.image fun r : Fin (2 ^ j) ↦ ⟨j, r⟩

@[simp] theorem mem_dyadicIntervalsUpTo_iff {N : ℕ} {I : DyadicInterval} :
    I ∈ dyadicIntervalsUpTo N ↔ I.level ≤ N := by
  simp only [dyadicIntervalsUpTo, mem_biUnion, mem_range, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, r, rfl⟩; dsimp only; omega
  · intro h; exact ⟨I.level, Nat.lt_succ_of_le h, I.pos, rfl⟩

/-- Average of `g : Fin (2 ^ N) → ℝ` over a dyadic interval `I` (of level `≤ N`). -/
noncomputable def dyadicIntervalAvg {N : ℕ} (I : DyadicInterval) (g : Fin (2 ^ N) → ℝ) : ℝ :=
  I.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), g y)

theorem dyadicIntervalAvg_def {N : ℕ} (I : DyadicInterval) (g : Fin (2 ^ N) → ℝ) :
    dyadicIntervalAvg I g =
      I.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), g y) := by
  rfl

theorem dyadicIntervalAvg_nonneg {N : ℕ} (I : DyadicInterval) {g : Fin (2 ^ N) → ℝ}
    (hg : ∀ y, 0 ≤ g y) : 0 ≤ dyadicIntervalAvg I g :=
  mul_nonneg (inv_nonneg.mpr I.len_nonneg)
    (mul_nonneg (by positivity) (sum_nonneg fun y _ ↦ hg y))

theorem dyadicIntervalAvg_add {N : ℕ} (I : DyadicInterval) (f g : Fin (2 ^ N) → ℝ) :
    dyadicIntervalAvg I (fun y ↦ f y + g y) = dyadicIntervalAvg I f + dyadicIntervalAvg I g := by
  simp only [dyadicIntervalAvg, sum_add_distrib, mul_add]

/-- 1D dyadic maximal function on `Fin (2 ^ N)`. -/
noncomputable def dyadicMax {N : ℕ} (g : Fin (2 ^ N) → ℝ) (x : Fin (2 ^ N)) : ℝ :=
  ((dyadicIntervalsUpTo N).filter fun I ↦ I.memGrid x).sup'
    ⟨DyadicInterval.singletonGrid x,
      mem_filter.mpr ⟨mem_dyadicIntervalsUpTo_iff.mpr (DyadicInterval.singletonGrid_level x).le,
        (DyadicInterval.memGrid_singletonGrid x x).mpr rfl⟩⟩
    fun I ↦ dyadicIntervalAvg I g

theorem le_dyadicMax {N : ℕ} {g : Fin (2 ^ N) → ℝ} (x : Fin (2 ^ N)) :
    g x ≤ dyadicMax g x := by
  have hmem : DyadicInterval.singletonGrid x ∈
      (dyadicIntervalsUpTo N).filter fun I ↦ I.memGrid x :=
    mem_filter.mpr ⟨mem_dyadicIntervalsUpTo_iff.mpr (DyadicInterval.singletonGrid_level x).le,
      (DyadicInterval.memGrid_singletonGrid x x).mpr rfl⟩
  have havg : dyadicIntervalAvg (DyadicInterval.singletonGrid x) g = g x := by
    rw [dyadicIntervalAvg, DyadicInterval.len_def, DyadicInterval.singletonGrid_level]
    have hfilt : (univ.filter fun y : Fin (2 ^ N) ↦ (DyadicInterval.singletonGrid x).memGrid y) =
        {x} := by
      ext y; simp [DyadicInterval.memGrid_singletonGrid]
    rw [hfilt, sum_singleton, inv_inv]
    field_simp
  rw [dyadicMax]
  exact havg ▸ le_sup' (fun I ↦ dyadicIntervalAvg I g) hmem

theorem dyadicIntervalAvg_le_dyadicMax {N : ℕ} {g : Fin (2 ^ N) → ℝ} {I : DyadicInterval}
    {x : Fin (2 ^ N)} (hx : I.memGrid x) : dyadicIntervalAvg I g ≤ dyadicMax g x := by
  rw [dyadicMax]
  exact le_sup' (fun J ↦ dyadicIntervalAvg J g)
    (mem_filter.mpr ⟨mem_dyadicIntervalsUpTo_iff.mpr hx.1, hx⟩)

theorem dyadicMax_nonneg {N : ℕ} {g : Fin (2 ^ N) → ℝ} (hg : ∀ x, 0 ≤ g x) (x : Fin (2 ^ N)) :
    0 ≤ dyadicMax g x := (hg x).trans (le_dyadicMax x)

theorem dyadicMax_add_le {N : ℕ} (f g : Fin (2 ^ N) → ℝ) (x : Fin (2 ^ N)) :
    dyadicMax (fun y ↦ f y + g y) x ≤ dyadicMax f x + dyadicMax g x := by
  dsimp only [dyadicMax]
  refine sup'_le _ _ fun I hI ↦ ?_
  rw [dyadicIntervalAvg_add]
  exact add_le_add (le_sup' (fun J ↦ dyadicIntervalAvg J f) hI)
    (le_sup' (fun J ↦ dyadicIntervalAvg J g) hI)

theorem dyadicMax_mono {N : ℕ} {f g : Fin (2 ^ N) → ℝ} (h : ∀ y, f y ≤ g y) (x : Fin (2 ^ N)) :
    dyadicMax f x ≤ dyadicMax g x := by
  dsimp only [dyadicMax]
  refine sup'_le _ _ fun I hI ↦ ?_
  refine le_trans ?_ (le_sup' (fun J ↦ dyadicIntervalAvg J g) hI)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ h y) (by positivity))
    (inv_nonneg.mpr I.len_nonneg)

/-- Maximal dyadic intervals in `dyadicIntervalsUpTo N` where `dyadicIntervalAvg I g > t`. -/
private noncomputable def maximalAbove {N : ℕ} (g : Fin (2 ^ N) → ℝ) (t : ℝ) :
    Finset DyadicInterval := by
  classical
  let S := (dyadicIntervalsUpTo N).filter fun I ↦ t < dyadicIntervalAvg I g
  exact S.filter fun J ↦ ∀ K ∈ S, K.contains J → K = J

private lemma maximalAbove_props {N : ℕ} (g : Fin (2 ^ N) → ℝ) (t : ℝ) :
    (∀ J ∈ maximalAbove g t, J.level ≤ N ∧ t < dyadicIntervalAvg J g) ∧
    (∀ J₁ ∈ maximalAbove g t, ∀ J₂ ∈ maximalAbove g t, J₁ ≠ J₂ →
      Disjoint (univ.filter fun x : Fin (2 ^ N) ↦ J₁.memGrid x)
               (univ.filter fun x : Fin (2 ^ N) ↦ J₂.memGrid x)) ∧
    (univ.filter (fun x : Fin (2 ^ N) ↦ t < dyadicMax g x) =
      (maximalAbove g t).biUnion fun J ↦ univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x) ∧
    (∀ J ∈ maximalAbove g t, ∀ h : 0 < J.level,
      dyadicIntervalAvg (J.parent h) g ≤ t) := by
  classical
  let S := (dyadicIntervalsUpTo N).filter fun I ↦ t < dyadicIntervalAvg I g
  have hM_def : maximalAbove g t = S.filter fun J ↦ ∀ K ∈ S, K.contains J → K = J := by
    simp [maximalAbove, S]
  have h1 : ∀ J ∈ maximalAbove g t, J.level ≤ N ∧ t < dyadicIntervalAvg J g := fun J hJ ↦ by
    rw [hM_def, mem_filter] at hJ
    have hJS := mem_filter.mp hJ.1
    exact ⟨mem_dyadicIntervalsUpTo_iff.mp hJS.1, hJS.2⟩
  have h2 : ∀ J₁ ∈ maximalAbove g t, ∀ J₂ ∈ maximalAbove g t, J₁ ≠ J₂ →
      Disjoint (univ.filter fun x : Fin (2 ^ N) ↦ J₁.memGrid x)
               (univ.filter fun x : Fin (2 ^ N) ↦ J₂.memGrid x) := by
    intro J₁ hJ₁ J₂ hJ₂ hne
    rw [hM_def, mem_filter] at hJ₁ hJ₂
    rw [disjoint_left]; intro x hx₁ hx₂
    rcases DyadicInterval.contains_or_contains_of_memGrid
      (mem_filter.mp hx₁).2 (mem_filter.mp hx₂).2 with h12 | h21
    · exact hne (hJ₂.2 J₁ hJ₁.1 h12)
    · exact hne (hJ₁.2 J₂ hJ₂.1 h21).symm
  have h3 : univ.filter (fun x : Fin (2 ^ N) ↦ t < dyadicMax g x) =
      (maximalAbove g t).biUnion fun J ↦ univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro hlt
      rw [dyadicMax] at hlt
      obtain ⟨I, hI, hIeq⟩ := Finset.exists_mem_eq_sup' _ (fun I ↦ dyadicIntervalAvg I g)
      have hIt : t < dyadicIntervalAvg I g := hIeq ▸ hlt
      have hIS : I ∈ S := mem_filter.mpr ⟨(mem_filter.mp hI).1, hIt⟩
      let anc := S.filter fun K ↦ K.contains I
      obtain ⟨J, hJ, hmin⟩ := anc.exists_min_image DyadicInterval.level
        ⟨I, mem_filter.mpr ⟨hIS, I.contains_refl⟩⟩
      rw [mem_filter] at hJ
      refine ⟨J, ?_, DyadicInterval.memGrid_of_contains hJ.2 (mem_filter.mp hI).2⟩
      rw [hM_def, mem_filter]
      refine ⟨hJ.1, fun K hK hKJ ↦ ?_⟩
      have hle1 : J.level ≤ K.level :=
        hmin K (mem_filter.mpr ⟨hK, DyadicInterval.contains_trans hKJ hJ.2⟩)
      exact DyadicInterval.eq_of_contains_and_level_eq hKJ (le_antisymm hKJ.1 hle1)
    · rintro ⟨J, hJ, hxJ⟩
      exact (h1 J hJ).2.trans_le (dyadicIntervalAvg_le_dyadicMax hxJ)
  have h4 : ∀ J ∈ maximalAbove g t, ∀ h : 0 < J.level, dyadicIntervalAvg (J.parent h) g ≤ t := by
    intro J hJ hpos
    by_contra hgt; push Not at hgt
    have hpS : J.parent hpos ∈ S := by
      refine mem_filter.mpr ⟨mem_dyadicIntervalsUpTo_iff.mpr ?_, hgt⟩
      rw [DyadicInterval.parent_level]
      exact (Nat.sub_le _ _).trans (h1 J hJ).1
    rw [hM_def, mem_filter] at hJ
    have heq := hJ.2 (J.parent hpos) hpS (J.parent_contains hpos)
    have hlv := congrArg DyadicInterval.level heq
    rw [DyadicInterval.parent_level] at hlv; omega
  exact ⟨h1, h2, h3, h4⟩

/-- **Sharp Doob weak-$(1, 1)$ inequality** on `Fin (2 ^ N)`. -/
theorem doob_weak_one {N : ℕ} {g : Fin (2 ^ N) → ℝ} (t : ℝ) :
    t * (((2 : ℝ) ^ N)⁻¹ *
      ((univ.filter fun x : Fin (2 ^ N) ↦ t < dyadicMax g x).card : ℝ)) ≤
      ((2 : ℝ) ^ N)⁻¹ *
        ∑ x ∈ univ.filter (fun x : Fin (2 ^ N) ↦ t < dyadicMax g x), g x := by
  obtain ⟨h1, h2, h3, _⟩ := maximalAbove_props g t
  rw [h3]
  have hpair : Set.PairwiseDisjoint (maximalAbove g t : Set DyadicInterval)
      (fun J ↦ univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x) :=
    fun J₁ hJ₁ J₂ hJ₂ hne ↦ h2 J₁ hJ₁ J₂ hJ₂ hne
  rw [card_biUnion hpair, Nat.cast_sum, sum_biUnion hpair, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun J hJ ↦ ?_
  have havg := (h1 J hJ).2.le
  rw [dyadicIntervalAvg, inv_mul_eq_div, le_div_iff₀ J.len_pos] at havg
  rw [DyadicInterval.card_filter_memGrid_real J (h1 J hJ).1]
  exact havg

/-- **Doob's strong-$(q, q)$ inequality** on `Fin (2 ^ N)` for `q > 1`. -/
theorem doob_strong_lp {N : ℕ} {q : ℝ} (hq : 1 < q) {g : Fin (2 ^ N) → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (dyadicMax g x) ^ q) ^ (1 / q) ≤
      ((2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (1 - q))) *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (g x) ^ q) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have h1q : 0 < 1 - (2 : ℝ) ^ (1 - q) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let A : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (dyadicMax g x) ^ q
  let B : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (g x) ^ q
  have hA0 : 0 ≤ A := mul_nonneg (by positivity)
    (sum_nonneg fun x _ ↦ Real.rpow_nonneg (dyadicMax_nonneg hg x) _)
  have hB0 : 0 ≤ B := mul_nonneg (by positivity)
    (sum_nonneg fun x _ ↦ Real.rpow_nonneg (hg x) _)
  rcases hA0.eq_or_lt with hA_eq | hA_pos
  · change A ^ (1 / q) ≤ _
    rw [← hA_eq, Real.zero_rpow (one_div_pos.mpr hq0).ne']; positivity
  let Xpos := univ.filter fun x : Fin (2 ^ N) ↦ 0 < dyadicMax g x
  let kOf : Fin (2 ^ N) → ℤ := fun x ↦
    if h : 0 < dyadicMax g x then (exists_zpow_two_lt_le h).choose else 0
  let K : Finset ℤ := Xpos.image kOf
  have hlow : (2 : ℝ) ^ (-q) * A ≤
      ∑ k ∈ K, ((2 : ℝ) ^ k) ^ q *
        (((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x).card : ℝ)) := by
    have hswap : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ q *
          (((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x).card : ℝ)) =
        ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x), ((2 : ℝ) ^ k) ^ q := by
      have hc : ∀ k : ℤ,
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x).card : ℝ) =
            ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < dyadicMax g x then (1 : ℝ) else 0 :=
        fun k ↦ by simp
      simp_rw [hc, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hswap]
    dsimp [A]; rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-q)), mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
    rcases (dyadicMax_nonneg hg x).eq_or_lt with hx0 | hxpos
    · rw [← hx0, Real.zero_rpow hq0.ne', mul_zero]
      exact sum_nonneg fun _ _ ↦ by positivity
    · have hspec := (exists_zpow_two_lt_le hxpos).choose_spec
      have hk_mem : kOf x ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x) := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxpos⟩, rfl⟩, ?_⟩
        dsimp [kOf]; simp only [hxpos, ↓reduceDIte]; exact hspec.1
      have hterm := single_le_sum (f := fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ q)
        (fun _ _ ↦ by positivity) hk_mem
      have hle2 : (2 : ℝ) ^ (-q) * (dyadicMax g x) ^ q ≤ ((2 : ℝ) ^ (kOf x)) ^ q := by
        have hle_k : dyadicMax g x ≤ (2 : ℝ) ^ (kOf x + 1) := by
          dsimp [kOf]; simp only [hxpos, ↓reduceDIte]; exact hspec.2
        have hpow := Real.rpow_le_rpow hxpos.le hle_k hq0.le
        rw [zpow_add_one₀ two_ne_zero, Real.mul_rpow (by positivity) zero_le_two] at hpow
        calc (2 : ℝ) ^ (-q) * (dyadicMax g x) ^ q
            ≤ (2 : ℝ) ^ (-q) * (((2 : ℝ) ^ (kOf x)) ^ q * (2 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = ((2 : ℝ) ^ (-q) * (2 : ℝ) ^ q) * ((2 : ℝ) ^ (kOf x)) ^ q := by ring
          _ = ((2 : ℝ) ^ (kOf x)) ^ q := by
              rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      exact hle2.trans hterm
  have hup : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ q *
        (((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x).card : ℝ)) ≤
      (1 - (2 : ℝ) ^ (1 - q))⁻¹ * (B ^ (1 / q) * A ^ (1 - 1 / q)) := by
    have hstep1 : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ q *
          (((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x).card : ℝ)) ≤
        ∑ k ∈ K, ((2 : ℝ) ^ k) ^ (q - 1) *
          (((2 : ℝ) ^ N)⁻¹ *
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x), g x) := by
      refine sum_le_sum fun k _ ↦ ?_
      have hsplit : ((2 : ℝ) ^ k) ^ q = ((2 : ℝ) ^ k) ^ (q - 1) * (2 : ℝ) ^ k := by
        rw [← Real.rpow_add_one (by positivity : (2 : ℝ) ^ k ≠ 0), sub_add_cancel]
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_left (doob_weak_one ((2 : ℝ) ^ k)) (by positivity)
    have hswap2 : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ (q - 1) *
          (((2 : ℝ) ^ N)⁻¹ *
            ∑ x ∈ univ.filter (fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ k < dyadicMax g x), g x) =
        ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          g x * ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x),
            ((2 : ℝ) ^ k) ^ (q - 1) := by
      simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hgeo : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          g x * ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x),
            ((2 : ℝ) ^ k) ^ (q - 1) ≤
        (1 - (2 : ℝ) ^ (1 - q))⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), g x * (dyadicMax g x) ^ (q - 1)) := by
      have hneg : -(q - 1) = 1 - q := by ring
      conv_rhs => rw [← mul_assoc, mul_comm ((1 - (2 : ℝ) ^ (1 - q))⁻¹), mul_assoc, mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
      rcases (dyadicMax_nonneg hg x).eq_or_lt with hx0 | hxpos
      · have hfilt : K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x) = ∅ := by
          ext k; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
          intro _; rw [← hx0]; positivity
        rw [hfilt, sum_empty, mul_zero]
        exact mul_nonneg (inv_nonneg.mpr h1q.le)
          (mul_nonneg (hg x) (Real.rpow_nonneg (dyadicMax_nonneg hg x) _))
      · have hs := sum_zpow_two_rpow_lt_le hq1 hxpos K
        rw [hneg] at hs
        calc g x * ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < dyadicMax g x),
              ((2 : ℝ) ^ k) ^ (q - 1)
            ≤ g x * ((1 - (2 : ℝ) ^ (1 - q))⁻¹ * (dyadicMax g x) ^ (q - 1)) :=
              mul_le_mul_of_nonneg_left hs (hg x)
          _ = (1 - (2 : ℝ) ^ (1 - q))⁻¹ * (g x * (dyadicMax g x) ^ (q - 1)) := by ring
    let q' : ℝ := q / (q - 1)
    have hconj : q.HolderConjugate q' := by
      rw [Real.holderConjugate_iff]
      refine ⟨hq, ?_⟩
      dsimp [q']; field_simp [hq0.ne', hq1.ne']; ring
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) hconj
      (fun x _ ↦ hg x) (fun x _ ↦ Real.rpow_nonneg (dyadicMax_nonneg hg x) (q - 1))
    have hpow_q' : ∀ x : Fin (2 ^ N), ((dyadicMax g x) ^ (q - 1)) ^ q' = (dyadicMax g x) ^ q :=
      fun x ↦ by
        rw [← Real.rpow_mul (dyadicMax_nonneg hg x)]
        congr 1; dsimp [q']; field_simp [hq1.ne']
    simp_rw [hpow_q'] at hholder
    have hnorm_scale : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), g x * (dyadicMax g x) ^ (q - 1) ≤
        B ^ (1 / q) * A ^ (1 - 1 / q) := by
      have h1q' : 1 / q' = 1 - 1 / q := by dsimp [q']; field_simp [hq0.ne', hq1.ne']
      have hfactor : ((2 : ℝ) ^ N)⁻¹ =
          (((2 : ℝ) ^ N)⁻¹) ^ (1 / q) * (((2 : ℝ) ^ N)⁻¹) ^ (1 - 1 / q) := by
        rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), g x * (dyadicMax g x) ^ (q - 1)
          ≤ ((2 : ℝ) ^ N)⁻¹ * ((∑ x : Fin (2 ^ N), g x ^ q) ^ (1 / q) *
              (∑ x : Fin (2 ^ N), (dyadicMax g x) ^ q) ^ (1 / q')) :=
            mul_le_mul_of_nonneg_left hholder (by positivity)
        _ = B ^ (1 / q) * A ^ (1 - 1 / q) := by
            rw [h1q', hfactor,
              Real.mul_rpow (by positivity) (sum_nonneg fun x _ ↦ Real.rpow_nonneg (hg x) _),
              Real.mul_rpow (by positivity)
                (sum_nonneg fun x _ ↦ Real.rpow_nonneg (dyadicMax_nonneg hg x) _)]
            ring
    exact hstep1.trans
      (hswap2 ▸ hgeo.trans (mul_le_mul_of_nonneg_left hnorm_scale (inv_nonneg.mpr h1q.le)))
  have hcomb := hlow.trans hup
  have hA_split : A = A ^ (1 / q) * A ^ (1 - 1 / q) := by
    rw [← Real.rpow_add hA_pos, add_sub_cancel, Real.rpow_one]
  have hApow_pos : 0 < A ^ (1 - 1 / q) := Real.rpow_pos_of_pos hA_pos _
  conv_lhs at hcomb => rw [hA_split]
  rw [← mul_assoc, ← mul_assoc] at hcomb
  have hcancel := le_of_mul_le_mul_right hcomb hApow_pos
  have hmul2 := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ q)
  rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul,
    ← mul_assoc, div_eq_mul_inv] at hmul2
  exact hmul2

private lemma doob_strong_lp_pow {N : ℕ} {q : ℝ} (hq : 1 < q) {g : Fin (2 ^ N) → ℝ}
    (hg : ∀ x, 0 ≤ g x) :
    ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (dyadicMax g x) ^ q ≤
      ((2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (1 - q))) ^ q *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (g x) ^ q) := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1q : 0 < 1 - (2 : ℝ) ^ (1 - q) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hL : 0 ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (dyadicMax g x) ^ q :=
    mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ Real.rpow_nonneg (dyadicMax_nonneg hg x) _)
  have hR : 0 ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (g x) ^ q :=
    mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ Real.rpow_nonneg (hg x) _)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL _) (doob_strong_lp hq hg) hq0.le
  rwa [← Real.rpow_mul hL, one_div_mul_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hR _),
    ← Real.rpow_mul hR, one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow

/-! ### Section 2: Vector-valued weak-$(1, 1)$ and 1D Fefferman–Stein ($s = 2 < q$) -/

/-- **Vector-valued weak-$(1, 1)$ inequality** for the 1D dyadic maximal operator on `ℓ^q`
(`q > 1`). -/
theorem dyadicMax_ellq_weak_one {ι : Type*} (S : Finset ι) {N : ℕ} {q : ℝ} (hq : 1 < q)
    {g : ι → Fin (2 ^ N) → ℝ} (hg : ∀ i ∈ S, ∀ x, 0 ≤ g i x) {t : ℝ} (ht : 0 < t) :
    let G : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (g i x) ^ q) ^ (1 / q)
    let M : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g i) x) ^ q) ^ (1 / q)
    let Cq : ℝ := (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (1 - q))
    ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t < M x).card : ℝ) ≤
      (1 + (2 * Cq) ^ q * (1 + (2 : ℝ) ^ q)) * t⁻¹ *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
  classical
  intro G M Cq
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have h1q : 0 < 1 - (2 : ℝ) ^ (1 - q) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  have hCq_pos : 0 < Cq := div_pos (by positivity) h1q
  have hG_nonneg : ∀ x, 0 ≤ G x := fun x ↦
    Real.rpow_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi x) _) _
  let Ω := univ.filter fun x : Fin (2 ^ N) ↦ t < dyadicMax G x
  have hΩ_bound : ((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ) ≤
      t⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
    have hdoob := doob_weak_one (g := G) t
    have hsub_sum : ∑ x ∈ Ω, G x ≤ ∑ x : Fin (2 ^ N), G x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Ω) fun x _ _ ↦ hG_nonneg x
    conv_rhs => rw [inv_mul_eq_div]
    rw [le_div_iff₀ ht, mul_comm]
    exact hdoob.trans (mul_le_mul_of_nonneg_left hsub_sum (by positivity))
  let g₁ : ι → Fin (2 ^ N) → ℝ := fun i x ↦ if x ∈ Ω then 0 else g i x
  let g₂ : ι → Fin (2 ^ N) → ℝ := fun i x ↦ if x ∈ Ω then g i x else 0
  let g₂bar : ι → Fin (2 ^ N) → ℝ := fun i x ↦
    ∑ J ∈ maximalAbove G t, if J.memGrid x then dyadicIntervalAvg J (g i) else 0
  obtain ⟨hM1, hM2, hM3, hM4⟩ := maximalAbove_props G t
  have hM_pair : Set.PairwiseDisjoint (maximalAbove G t : Set DyadicInterval)
      (fun J ↦ univ.filter fun x : Fin (2 ^ N) ↦ J.memGrid x) :=
    fun J₁ hJ₁ J₂ hJ₂ hne ↦ hM2 J₁ hJ₁ J₂ hJ₂ hne
  have hg₁_nn : ∀ i ∈ S, ∀ x, 0 ≤ g₁ i x := fun i hi x ↦ by
    dsimp [g₁]; split_ifs <;> [exact le_rfl; exact hg i hi x]
  have hg₂bar_nn : ∀ i ∈ S, ∀ x, 0 ≤ g₂bar i x := fun i hi x ↦
    sum_nonneg fun J _ ↦ by
      split_ifs <;> [exact dyadicIntervalAvg_nonneg J (hg i hi); exact le_rfl]
  by_cases hroot : DyadicInterval.root ∈ maximalAbove G t
  · have hΩ_univ : Ω = univ := by
      ext x; simp only [Ω, mem_univ, iff_true]
      rw [hM3, mem_biUnion]
      exact ⟨DyadicInterval.root, hroot,
        mem_filter.mpr ⟨mem_univ x, DyadicInterval.root_memGrid x⟩⟩
    have hcard_le : (univ.filter fun x : Fin (2 ^ N) ↦ t < M x).card ≤ Ω.card := by
      rw [hΩ_univ]; exact card_le_card (subset_univ _)
    calc ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t < M x).card : ℝ)
        ≤ ((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_le) (by positivity)
      _ ≤ 1 * t⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
          rw [one_mul]; exact hΩ_bound
      _ ≤ (1 + (2 * Cq) ^ q * (1 + (2 : ℝ) ^ q)) * t⁻¹ *
            (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
              (inv_nonneg.mpr ht.le))
            (mul_nonneg (by positivity) (sum_nonneg fun x _ ↦ hG_nonneg x))
  have havg_J : ∀ J ∈ maximalAbove G t, dyadicIntervalAvg J G ≤ 2 * t := fun J hJ ↦ by
    have hpos : 0 < J.level := by
      by_contra h0
      have hl0 : J.level = 0 := Nat.eq_zero_of_not_pos h0
      exact hroot (DyadicInterval.eq_root_of_level_zero hl0 ▸ hJ)
    have hpar := hM4 J hJ hpos
    have hsubJ : (univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y) ⊆
        (univ.filter fun y : Fin (2 ^ N) ↦ (J.parent hpos).memGrid y) := fun y hy ↦
      mem_filter.mpr ⟨mem_univ y, DyadicInterval.memGrid_of_contains (J.parent_contains hpos)
        (mem_filter.mp hy).2⟩
    have hsum_le : ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), G y ≤
        ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ (J.parent hpos).memGrid y), G y :=
      sum_le_sum_of_subset_of_nonneg hsubJ fun y _ _ ↦ hG_nonneg y
    have hle2 : dyadicIntervalAvg J G ≤ 2 * dyadicIntervalAvg (J.parent hpos) G := by
      rw [dyadicIntervalAvg, dyadicIntervalAvg, J.parent_len hpos, mul_inv]
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹))
        (inv_nonneg.mpr J.len_nonneg)
      calc J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), G y)
          ≤ J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ (J.parent hpos).memGrid y), G y) := h2
        _ = 2 * ((2 : ℝ)⁻¹ * J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ (J.parent hpos).memGrid y), G y)) := by
            ring
    exact hle2.trans (by linarith)
  have hΩ_iff : ∀ y : Fin (2 ^ N), y ∈ Ω ↔ ∃ J ∈ maximalAbove G t, J.memGrid y := fun y ↦ by
    change y ∈ univ.filter (fun z : Fin (2 ^ N) ↦ t < dyadicMax G z) ↔ _
    rw [hM3]; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  have hmax_bad : ∀ i ∈ S, ∀ x : Fin (2 ^ N), x ∉ Ω →
      dyadicMax (g₂ i) x ≤ dyadicMax (g₂bar i) x := by
    intro i _ x hxΩ
    dsimp only [dyadicMax]
    refine sup'_le _ _ fun I hI ↦ ?_
    refine le_trans ?_ (le_sup' (fun K ↦ dyadicIntervalAvg K (g₂bar i)) hI)
    have hxI : I.memGrid x := (mem_filter.mp hI).2
    suffices hsum_eq : ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), g₂ i y =
        ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), g₂bar i y by
      rw [dyadicIntervalAvg, dyadicIntervalAvg, hsum_eq]
    have hsplit_I : ∀ f : Fin (2 ^ N) → ℝ, (∀ y, y ∉ Ω → f y = 0) →
        ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), f y =
          ∑ J ∈ (maximalAbove G t).filter (fun J ↦ I.contains J),
            ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), f y := by
      intro f hf
      have hmem_eq : (univ.filter fun y : Fin (2 ^ N) ↦ I.memGrid y) ∩ Ω =
          ((maximalAbove G t).filter fun J ↦ I.contains J).biUnion
            fun J ↦ univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y := by
        ext y
        simp only [mem_inter, mem_filter, mem_univ, true_and, mem_biUnion]
        constructor
        · rintro ⟨hyI, hyΩ⟩
          obtain ⟨J, hJ, hyJ'⟩ := (hΩ_iff y).mp hyΩ
          rcases DyadicInterval.contains_or_contains_of_memGrid hyI hyJ' with hIJ | hJI
          · exact ⟨J, ⟨hJ, hIJ⟩, hyJ'⟩
          · exact False.elim (hxΩ ((hΩ_iff x).mpr
              ⟨J, hJ, DyadicInterval.memGrid_of_contains hJI hxI⟩))
        · rintro ⟨J, ⟨hJ, hIJ⟩, hyJ⟩
          exact ⟨DyadicInterval.memGrid_of_contains hIJ hyJ, (hΩ_iff y).mpr ⟨J, hJ, hyJ⟩⟩
      calc ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ I.memGrid y), f y
          = ∑ y ∈ (univ.filter fun y : Fin (2 ^ N) ↦ I.memGrid y) ∩ Ω, f y := by
            symm
            exact sum_subset inter_subset_left fun y hy hy_not ↦
              hf y fun hyΩ ↦ hy_not (mem_inter.mpr ⟨hy, hyΩ⟩)
        _ = ∑ J ∈ (maximalAbove G t).filter (fun J ↦ I.contains J),
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), f y := by
            rw [hmem_eq, sum_biUnion (hM_pair.subset (filter_subset _ _))]
    have hg₂_zero : ∀ y, y ∉ Ω → g₂ i y = 0 := fun y hy ↦ by simp [g₂, hy]
    have hg₂bar_zero : ∀ y, y ∉ Ω → g₂bar i y = 0 := fun y hy ↦ by
      refine sum_eq_zero fun J hJ ↦ ?_
      split_ifs with hyJ
      · exact False.elim (hy ((hΩ_iff y).mpr ⟨J, hJ, hyJ⟩))
      · rfl
    rw [hsplit_I (g₂ i) hg₂_zero, hsplit_I (g₂bar i) hg₂bar_zero]
    refine sum_congr rfl fun J hJ ↦ ?_
    have hJM : J ∈ maximalAbove G t := (mem_filter.mp hJ).1
    have hsum1 : ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g₂ i y =
        ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y := by
      refine sum_congr rfl fun y hy ↦ ?_
      have hyΩ : y ∈ Ω := (hΩ_iff y).mpr ⟨J, hJM, (mem_filter.mp hy).2⟩
      simp [g₂, hyΩ]
    have hsum2 : ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g₂bar i y =
        ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y := by
      have hconst : ∀ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y),
          g₂bar i y = dyadicIntervalAvg J (g i) := fun y hy ↦ by
        dsimp [g₂bar]
        rw [sum_eq_single J]
        · simp [(mem_filter.mp hy).2]
        · intro J' hJ' hne
          split_ifs with hyJ'
          · exact False.elim (disjoint_left.mp (hM2 J hJM J' hJ' hne.symm) hy
              (mem_filter.mpr ⟨mem_univ y, hyJ'⟩))
          · rfl
        · intro hnot; exact False.elim (hnot hJM)
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, dyadicIntervalAvg]
      have hcard := DyadicInterval.card_filter_memGrid_real J (hM1 J hJM).1
      have hlen : J.len ≠ 0 := J.len_pos.ne'
      calc ((univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y).card : ℝ) *
            (J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y))
          = ((((2 : ℝ) ^ N)⁻¹ *
              ((univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y).card : ℝ)) * J.len⁻¹) *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y := by ring
        _ = (J.len * J.len⁻¹) *
              ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y := by rw [hcard]
        _ = ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ J.memGrid y), g i y := by
            rw [mul_inv_cancel₀ hlen, one_mul]
    rw [hsum1, hsum2]
  have hg₁_Lq : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (g₁ i x) ^ q ≤
      t ^ (q - 1) * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
    conv_rhs => rw [← mul_assoc, mul_comm (t ^ (q - 1)), mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
    by_cases hxΩ : x ∈ Ω
    · have h0 : ∑ i ∈ S, (g₁ i x) ^ q = 0 :=
        sum_eq_zero fun i _ ↦ by simp [g₁, hxΩ, Real.zero_rpow hq0.ne']
      rw [h0]; exact mul_nonneg (by positivity) (hG_nonneg x)
    · have hGx : G x ≤ t := by
        have hnot : ¬ (t < dyadicMax G x) := fun h ↦ hxΩ (mem_filter.mpr ⟨mem_univ x, h⟩)
        exact (le_dyadicMax x).trans (not_lt.mp hnot)
      have hsum_eq : ∑ i ∈ S, (g₁ i x) ^ q = (G x) ^ q := by
        have : ∑ i ∈ S, (g₁ i x) ^ q = ∑ i ∈ S, (g i x) ^ q :=
          sum_congr rfl fun i _ ↦ by simp [g₁, hxΩ]
        rw [this]; dsimp [G]
        rw [← Real.rpow_mul (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi x) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one]
      rw [hsum_eq]
      calc (G x) ^ q = (G x) ^ (q - 1) * G x := by
            rcases (hG_nonneg x).eq_or_lt with h0 | hpos
            · rw [← h0, Real.zero_rpow hq0.ne', mul_zero]
            · rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
        _ ≤ t ^ (q - 1) * G x :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hG_nonneg x) hGx (sub_pos.mpr hq).le) (hG_nonneg x)
  have hg₂bar_Lq : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (g₂bar i x) ^ q ≤
      (2 : ℝ) ^ q * t ^ (q - 1) * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
    have hpt_J : ∀ J ∈ maximalAbove G t,
        ∑ i ∈ S, (dyadicIntervalAvg J (g i)) ^ q ≤ (2 * t) ^ q := fun J hJ ↦ by
      let Iset := univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y
      have hmink := lp_sum_le_of_nonneg Iset S hq.le
        (f := fun y i ↦ J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * g i y))
        (fun y _ i hi ↦ mul_nonneg (inv_nonneg.mpr J.len_nonneg)
          (mul_nonneg (by positivity) (hg i hi y)))
      have hLHS : (∑ i ∈ S, (dyadicIntervalAvg J (g i)) ^ q) ^ (1 / q) =
          (∑ i ∈ S, (∑ y ∈ Iset, J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * g i y)) ^ q) ^ (1 / q) := by
        congr 1; refine sum_congr rfl fun i _ ↦ ?_
        rw [dyadicIntervalAvg, mul_sum, mul_sum]
      have hRHS : ∑ y ∈ Iset,
            (∑ i ∈ S, (J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * g i y)) ^ q) ^ (1 / q) =
          dyadicIntervalAvg J G := by
        rw [dyadicIntervalAvg, mul_sum, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        have hfact : ∀ i ∈ S, (J.len⁻¹ * (((2 : ℝ) ^ N)⁻¹ * g i y)) ^ q =
            (J.len⁻¹ * ((2 : ℝ) ^ N)⁻¹) ^ q * (g i y) ^ q := fun i hi ↦ by
          rw [← mul_assoc,
            Real.mul_rpow (mul_nonneg (inv_nonneg.mpr J.len_nonneg) (by positivity)) (hg i hi y)]
        have hc_nn : 0 ≤ J.len⁻¹ * ((2 : ℝ) ^ N)⁻¹ :=
          mul_nonneg (inv_nonneg.mpr J.len_nonneg) (by positivity)
        rw [sum_congr rfl hfact, ← mul_sum,
          Real.mul_rpow (Real.rpow_nonneg hc_nn _)
            (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi y) _),
          ← Real.rpow_mul hc_nn, mul_one_div_cancel hq0.ne', Real.rpow_one, mul_assoc]
      have hle := hLHS ▸ (hmink.trans (hRHS.le.trans (havg_J J hJ)))
      have hsum_nn : 0 ≤ ∑ i ∈ S, (dyadicIntervalAvg J (g i)) ^ q :=
        sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicIntervalAvg_nonneg J (hg i hi)) _
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hle hq0.le
      rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    have hpt_x : ∀ x : Fin (2 ^ N),
        ∑ i ∈ S, (g₂bar i x) ^ q ≤ if x ∈ Ω then (2 * t) ^ q else 0 := fun x ↦ by
      by_cases hxΩ : x ∈ Ω
      · simp only [hxΩ, ↓reduceIte]
        have hxU : x ∈ (maximalAbove G t).biUnion
            fun J ↦ univ.filter fun y : Fin (2 ^ N) ↦ J.memGrid y := by
          change x ∈ univ.filter (fun y : Fin (2 ^ N) ↦ t < dyadicMax G y) at hxΩ
          rwa [hM3] at hxΩ
        obtain ⟨J, hJ, hxJ⟩ := mem_biUnion.mp hxU
        have heq : ∀ i, g₂bar i x = dyadicIntervalAvg J (g i) := fun i ↦ by
          dsimp [g₂bar]; rw [sum_eq_single J]
          · simp [(mem_filter.mp hxJ).2]
          · intro J' hJ' hne; split_ifs with h'
            · exact False.elim (disjoint_left.mp (hM2 J hJ J' hJ' hne.symm) hxJ
                (mem_filter.mpr ⟨mem_univ x, h'⟩))
            · rfl
          · intro hnot; exact False.elim (hnot hJ)
        simp_rw [heq]; exact hpt_J J hJ
      · simp only [hxΩ, ↓reduceIte]
        have h0 : ∀ i, g₂bar i x = 0 := fun i ↦ sum_eq_zero fun J hJ ↦ by
          split_ifs with h'
          · have hx_in : x ∈ Ω := by
              change x ∈ univ.filter fun y : Fin (2 ^ N) ↦ t < dyadicMax G y
              rw [hM3]
              exact mem_biUnion.mpr ⟨J, hJ, mem_filter.mpr ⟨mem_univ x, h'⟩⟩
            exact False.elim (hxΩ hx_in)
          · rfl
        simp [h0, Real.zero_rpow hq0.ne']
    calc ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (g₂bar i x) ^ q
        ≤ ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (if x ∈ Ω then (2 * t) ^ q else 0) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ hpt_x x) (by positivity)
      _ = (2 * t) ^ q * (((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ)) := by
          rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
            filter_mem_eq_inter, univ_inter]; ring
      _ ≤ (2 * t) ^ q * (t⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x)) :=
          mul_le_mul_of_nonneg_left hΩ_bound (by positivity)
      _ = (2 : ℝ) ^ q * t ^ (q - 1) * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x) := by
          rw [Real.mul_rpow zero_le_two ht.le, Real.rpow_sub ht, Real.rpow_one]; ring
  let M₁ : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g₁ i) x) ^ q) ^ (1 / q)
  let M₂ : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g₂bar i) x) ^ q) ^ (1 / q)
  have hstrong : ∀ (h : ι → Fin (2 ^ N) → ℝ), (∀ i ∈ S, ∀ x, 0 ≤ h i x) →
      ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (dyadicMax (h i) x) ^ q ≤
        Cq ^ q * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (h i x) ^ q) := by
    intro h hh
    rw [sum_comm, mul_sum, sum_comm, mul_sum, mul_sum]
    exact sum_le_sum fun i hi ↦ doob_strong_lp_pow hq (hh i hi)
  have hM_le : ∀ x : Fin (2 ^ N), x ∉ Ω → M x ≤ M₁ x + M₂ x := fun x hxΩ ↦ by
    have hpt : ∀ i ∈ S, dyadicMax (g i) x ≤ dyadicMax (g₁ i) x + dyadicMax (g₂bar i) x := by
      intro i hi
      have hadd : g i = fun y ↦ g₁ i y + g₂ i y := funext fun y ↦ by
        dsimp [g₁, g₂]; split_ifs <;> ring
      rw [hadd]
      exact (dyadicMax_add_le (g₁ i) (g₂ i) x).trans
        (add_le_add_right (hmax_bad i hi x hxΩ) _)
    calc M x = (∑ i ∈ S, (dyadicMax (g i) x) ^ q) ^ (1 / q) := rfl
      _ ≤ (∑ i ∈ S, (dyadicMax (g₁ i) x + dyadicMax (g₂bar i) x) ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow
            (sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hg i hi) x) _)
            (sum_le_sum fun i hi ↦
              Real.rpow_le_rpow (dyadicMax_nonneg (hg i hi) x) (hpt i hi) hq0.le)
            (one_div_pos.mpr hq0).le
      _ ≤ M₁ x + M₂ x :=
          Real.Lp_add_le_of_nonneg S hq.le
            (fun i hi ↦ dyadicMax_nonneg (hg₁_nn i hi) x)
            (fun i hi ↦ dyadicMax_nonneg (hg₂bar_nn i hi) x)
  have hsub_sets : (univ.filter fun x : Fin (2 ^ N) ↦ t < M x) ⊆
      Ω ∪ (univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₁ x) ∪
          (univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₂ x) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact mem_union_left _ (mem_union_left _ hxΩ)
    · have hlt := (mem_filter.mp hx).2.trans_le (hM_le x hxΩ)
      by_cases h1 : t / 2 < M₁ x
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ x, h1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, by linarith⟩)
  have hcheb : ∀ (h : ι → Fin (2 ^ N) → ℝ), (∀ i ∈ S, ∀ x, 0 ≤ h i x) →
      ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦
          t / 2 < (∑ i ∈ S, (dyadicMax (h i) x) ^ q) ^ (1 / q)).card : ℝ) ≤
        (2 / t) ^ q *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (dyadicMax (h i) x) ^ q) := by
    intro h hh
    let A := univ.filter fun x : Fin (2 ^ N) ↦
      t / 2 < (∑ i ∈ S, (dyadicMax (h i) x) ^ q) ^ (1 / q)
    have hpt : ∀ x ∈ A, (t / 2) ^ q ≤ ∑ i ∈ S, (dyadicMax (h i) x) ^ q := fun x hx ↦ by
      have hpow := Real.rpow_le_rpow (half_pos ht).le (mem_filter.mp hx).2.le hq0.le
      rwa [← Real.rpow_mul
          (sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hh i hi) x) _),
        one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
    have hsum := (sum_le_sum hpt).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ ↦
        sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hh i hi) x) _)
    rw [sum_const, nsmul_eq_mul] at hsum
    have h2t : (2 / t) ^ q * (t / 2) ^ q = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have : 2 / t * (t / 2) = 1 := by field_simp [ht.ne']
      rw [this, Real.one_rpow]
    calc ((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ)
        = 1 * (((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ)) := (one_mul _).symm
      _ = (2 / t) ^ q * (((2 : ℝ) ^ N)⁻¹ * ((A.card : ℝ) * (t / 2) ^ q)) := by
          rw [← h2t]; ring
      _ ≤ (2 / t) ^ q *
            (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (dyadicMax (h i) x) ^ q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)
  have hcard_union : ((univ.filter fun x : Fin (2 ^ N) ↦ t < M x).card : ℝ) ≤
      (Ω.card : ℝ) + ((univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₁ x).card : ℝ) +
        ((univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₂ x).card : ℝ) := by
    have hnat := (card_le_card hsub_sets).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast hnat
  have h1_bound := (hcheb g₁ hg₁_nn).trans
    (mul_le_mul_of_nonneg_left ((hstrong g₁ hg₁_nn).trans
      (mul_le_mul_of_nonneg_left hg₁_Lq (by positivity))) (by positivity))
  have h2_bound := (hcheb g₂bar hg₂bar_nn).trans
    (mul_le_mul_of_nonneg_left ((hstrong g₂bar hg₂bar_nn).trans
      (mul_le_mul_of_nonneg_left hg₂bar_Lq (by positivity))) (by positivity))
  have ht_alg : (2 / t) ^ q * Cq ^ q * t ^ (q - 1) = (2 * Cq) ^ q * t⁻¹ := by
    rw [Real.div_rpow zero_le_two ht.le, Real.mul_rpow zero_le_two hCq_pos.le,
      Real.rpow_sub ht, Real.rpow_one]
    have htq : t ^ q ≠ 0 := (Real.rpow_pos_of_pos ht q).ne'
    field_simp
  let avgG : ℝ := ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), G x
  calc ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t < M x).card : ℝ)
      ≤ ((2 : ℝ) ^ N)⁻¹ * (Ω.card : ℝ) +
          ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₁ x).card : ℝ) +
          ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t / 2 < M₂ x).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hcard_union (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
        linarith
    _ ≤ t⁻¹ * avgG +
          (2 / t) ^ q * (Cq ^ q * (t ^ (q - 1) * avgG)) +
          (2 / t) ^ q * (Cq ^ q * ((2 : ℝ) ^ q * t ^ (q - 1) * avgG)) :=
        add_le_add (add_le_add hΩ_bound h1_bound) h2_bound
    _ = (1 + (2 * Cq) ^ q * (1 + (2 : ℝ) ^ q)) * t⁻¹ * avgG := by
        have h1 : (2 / t) ^ q * (Cq ^ q * (t ^ (q - 1) * avgG)) =
            ((2 * Cq) ^ q * t⁻¹) * avgG := by rw [← ht_alg]; ring
        have h2 : (2 / t) ^ q * (Cq ^ q * ((2 : ℝ) ^ q * t ^ (q - 1) * avgG)) =
            ((2 * Cq) ^ q * (2 : ℝ) ^ q * t⁻¹) * avgG := by
          rw [show (2 / t) ^ q * (Cq ^ q * ((2 : ℝ) ^ q * t ^ (q - 1) * avgG)) =
            ((2 / t) ^ q * Cq ^ q * t ^ (q - 1)) * (2 : ℝ) ^ q * avgG by ring, ht_alg]
          ring
        rw [h1, h2]; ring

/-- **1D dyadic Fefferman–Stein inequality at $s = 2 < q$**:
for every `q > 2`, there exists `C(q) > 0` (independent of `N`, `S`, and `g`) such that
`2^(-N) ∑ x, (∑ i ∈ S, (dyadicMax (g i) x)^q)^(2/q) ≤ C(q) * 2^(-N) ∑ x, (∑ i ∈ S, (g i x)^q)^(2/q)`
holds uniformly. -/
theorem dyadicFeffermanStein_two {q : ℝ} (hq : 2 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} (S : Finset ι) {N : ℕ} {g : ι → Fin (2 ^ N) → ℝ},
      (∀ i ∈ S, ∀ x, 0 ≤ g i x) →
        ((2 : ℝ) ^ N)⁻¹ *
            ∑ x : Fin (2 ^ N), ((∑ i ∈ S, (dyadicMax (g i) x) ^ q) ^ (1 / q)) ^ 2 ≤
          C * (((2 : ℝ) ^ N)⁻¹ *
            ∑ x : Fin (2 ^ N), ((∑ i ∈ S, (g i x) ^ q) ^ (1 / q)) ^ 2) := by
  classical
  have hq1 : 1 < q := lt_trans one_lt_two hq
  have hq0 : 0 < q := lt_trans zero_lt_one hq1
  have h1q : 0 < 1 - (2 : ℝ) ^ (1 - q) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let Cq : ℝ := (2 : ℝ) ^ q / (1 - (2 : ℝ) ^ (1 - q))
  have hCq_pos : 0 < Cq := div_pos (by positivity) h1q
  let C1 : ℝ := 1 + (2 * Cq) ^ q * (1 + (2 : ℝ) ^ q)
  have hC1_pos : 0 < C1 := by positivity
  have h2q : 0 < q - 2 := sub_pos.mpr hq
  have h1_2q : 0 < 1 - (2 : ℝ) ^ (-(q - 2)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr h2q))
  let C : ℝ := 16 * (2 * C1 + Cq ^ q * (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹)
  refine ⟨C, by positivity, ?_⟩
  intro ι S N g hg
  let G : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (g i x) ^ q) ^ (1 / q)
  let M : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g i) x) ^ q) ^ (1 / q)
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦
    Real.rpow_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi x) _) _
  have hM_nn : ∀ x, 0 ≤ M x := fun x ↦
    Real.rpow_nonneg (sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hg i hi) x) _) _
  let Xpos := univ.filter fun x : Fin (2 ^ N) ↦ 0 < M x
  let kOf : Fin (2 ^ N) → ℤ := fun x ↦
    if h : 0 < M x then (exists_zpow_two_lt_le (half_pos h)).choose else 0
  let K : Finset ℤ := Xpos.image kOf
  have hstep1 : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (M x) ^ 2 ≤
      16 * ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
        (((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ)) := by
    have hswap : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
          (((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ)) =
        ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ (k + 1) < M x), ((2 : ℝ) ^ k) ^ 2 := by
      have hc : ∀ k : ℤ,
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ) =
            ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ (k + 1) < M x then (1 : ℝ) else 0 := fun k ↦ by simp
      simp_rw [hc, mul_sum, mul_ite, mul_one, mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [sum_filter]
      refine sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hswap]
    conv_rhs => rw [← mul_assoc, mul_comm (16 : ℝ), mul_assoc, mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)
    rcases (hM_nn x).eq_or_lt with hx0 | hxpos
    · rw [← hx0, sq, zero_mul]
      exact mul_nonneg (by norm_num) (sum_nonneg fun k _ ↦ sq_nonneg ((2 : ℝ) ^ k))
    · have hspec := (exists_zpow_two_lt_le (half_pos hxpos)).choose_spec
      have hk_mem : kOf x ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ (k + 1) < M x) := by
        refine mem_filter.mpr ⟨mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ x, hxpos⟩, rfl⟩, ?_⟩
        dsimp [kOf]
        simp only [hxpos, ↓reduceDIte]
        rw [zpow_add_one₀ two_ne_zero]
        linarith [hspec.1]
      have hterm := single_le_sum (f := fun k : ℤ ↦ ((2 : ℝ) ^ k) ^ 2)
        (fun k _ ↦ sq_nonneg ((2 : ℝ) ^ k)) hk_mem
      have hle_M : M x ≤ 4 * (2 : ℝ) ^ (kOf x) := by
        have h2 : M x / 2 ≤ (2 : ℝ) ^ (kOf x + 1) := by
          dsimp [kOf]; simp only [hxpos, ↓reduceDIte]; exact hspec.2
        rw [zpow_add_one₀ two_ne_zero] at h2; linarith
      have hsq : (M x) ^ 2 ≤ 16 * ((2 : ℝ) ^ (kOf x)) ^ 2 := by
        have := mul_self_le_mul_self (hM_nn x) hle_M
        linarith
      exact hsq.trans (mul_le_mul_of_nonneg_left hterm (by norm_num))
  have htrunc : ∀ k : ℤ,
      ((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ) ≤
        C1 * ((2 : ℝ) ^ k)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0) +
        Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0) := by
    intro k
    let t : ℝ := (2 : ℝ) ^ k
    have ht : 0 < t := by positivity
    let g_hi : ι → Fin (2 ^ N) → ℝ := fun i x ↦ if t < G x then g i x else 0
    let g_lo : ι → Fin (2 ^ N) → ℝ := fun i x ↦ if G x ≤ t then g i x else 0
    have hhi_nn : ∀ i ∈ S, ∀ x, 0 ≤ g_hi i x := fun i hi x ↦ by
      dsimp [g_hi]; split_ifs <;> [exact hg i hi x; exact le_rfl]
    have hlo_nn : ∀ i ∈ S, ∀ x, 0 ≤ g_lo i x := fun i hi x ↦ by
      dsimp [g_lo]; split_ifs <;> [exact hg i hi x; exact le_rfl]
    let M_hi : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g_hi i) x) ^ q) ^ (1 / q)
    let M_lo : Fin (2 ^ N) → ℝ := fun x ↦ (∑ i ∈ S, (dyadicMax (g_lo i) x) ^ q) ^ (1 / q)
    have hM_sub : ∀ x : Fin (2 ^ N), M x ≤ M_hi x + M_lo x := fun x ↦ by
      have hpt : ∀ i ∈ S, dyadicMax (g i) x ≤ dyadicMax (g_hi i) x + dyadicMax (g_lo i) x := by
        intro i _
        have heq : g i = fun y ↦ g_hi i y + g_lo i y := funext fun y ↦ by
          dsimp [g_hi, g_lo]
          by_cases h : t < G y
          · simp only [h, not_le.mpr h, ↓reduceIte, add_zero]
          · simp only [h, not_lt.mp h, ↓reduceIte, zero_add]
        rw [heq]; exact dyadicMax_add_le (g_hi i) (g_lo i) x
      calc M x ≤ (∑ i ∈ S, (dyadicMax (g_hi i) x + dyadicMax (g_lo i) x) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow
              (sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hg i hi) x) _)
              (sum_le_sum fun i hi ↦
                Real.rpow_le_rpow (dyadicMax_nonneg (hg i hi) x) (hpt i hi) hq0.le)
              (one_div_pos.mpr hq0).le
        _ ≤ M_hi x + M_lo x :=
            Real.Lp_add_le_of_nonneg S hq1.le
              (fun i hi ↦ dyadicMax_nonneg (hhi_nn i hi) x)
              (fun i hi ↦ dyadicMax_nonneg (hlo_nn i hi) x)
    have hsubset : (univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x) ⊆
        (univ.filter fun x : Fin (2 ^ N) ↦ t < M_hi x) ∪
        (univ.filter fun x : Fin (2 ^ N) ↦ t < M_lo x) := by
      intro x hx
      have hlt : 2 * t < M x := by
        have := (mem_filter.mp hx).2
        rw [zpow_add_one₀ two_ne_zero] at this; dsimp [t]; linarith
      have hsum := hlt.trans_le (hM_sub x)
      by_cases h1 : t < M_hi x
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, by linarith⟩)
    have hhi_bound : ((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_hi x).card : ℝ) ≤
        C1 * t⁻¹ * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if t < G x then G x else 0) := by
      have hw := dyadicMax_ellq_weak_one S hq1 hhi_nn ht
      have heq_G : ∀ x : Fin (2 ^ N),
          (∑ i ∈ S, (g_hi i x) ^ q) ^ (1 / q) = if t < G x then G x else 0 := fun x ↦ by
        split_ifs with h
        · dsimp only [g_hi]; simp only [h, ↓reduceIte]; rfl
        · dsimp only [g_hi]
          simp only [h, ↓reduceIte, Real.zero_rpow hq0.ne', sum_const_zero,
            Real.zero_rpow (one_div_pos.mpr hq0).ne']
      simpa only [heq_G] using hw
    have hlo_bound : ((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_lo x).card : ℝ) ≤
        Cq ^ q * (t ^ q)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ t then (G x) ^ q else 0) := by
      let A := univ.filter fun x : Fin (2 ^ N) ↦ t < M_lo x
      have hpt : ∀ x ∈ A, t ^ q ≤ ∑ i ∈ S, (dyadicMax (g_lo i) x) ^ q := fun x hx ↦ by
        have hpow := Real.rpow_le_rpow ht.le (mem_filter.mp hx).2.le hq0.le
        rwa [← Real.rpow_mul
            (sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hlo_nn i hi) x) _),
          one_div_mul_cancel hq0.ne', Real.rpow_one] at hpow
      have hcheb : t ^ q * (((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ)) ≤
          ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (dyadicMax (g_lo i) x) ^ q := by
        have hs := (sum_le_sum hpt).trans
          (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun x _ _ ↦
            sum_nonneg fun i hi ↦ Real.rpow_nonneg (dyadicMax_nonneg (hlo_nn i hi) x) _)
        rw [sum_const, nsmul_eq_mul] at hs
        calc t ^ q * (((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ))
            = ((2 : ℝ) ^ N)⁻¹ * ((A.card : ℝ) * t ^ q) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
      have hdoob : ((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), ∑ i ∈ S, (dyadicMax (g_lo i) x) ^ q ≤
          Cq ^ q * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ t then (G x) ^ q else 0) := by
        rw [sum_comm, mul_sum]
        have hEq : ∑ x : Fin (2 ^ N), (if G x ≤ t then (G x) ^ q else 0) =
            ∑ i ∈ S, ∑ x : Fin (2 ^ N), (g_lo i x) ^ q := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ ↦ ?_
          split_ifs with h
          · dsimp only [g_lo]
            simp only [h, ↓reduceIte]
            dsimp only [G]
            rw [← Real.rpow_mul (sum_nonneg fun i hi ↦ Real.rpow_nonneg (hg i hi x) _),
              one_div_mul_cancel hq0.ne', Real.rpow_one]
          · dsimp only [g_lo]; simp only [h, ↓reduceIte, Real.zero_rpow hq0.ne', sum_const_zero]
        rw [hEq, mul_sum, mul_sum]
        exact sum_le_sum fun i hi ↦ doob_strong_lp_pow hq1 (hlo_nn i hi)
      have hcomb := hcheb.trans hdoob
      have htq_pos : 0 < t ^ q := Real.rpow_pos_of_pos ht q
      calc ((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ)
          = (t ^ q)⁻¹ * (t ^ q * (((2 : ℝ) ^ N)⁻¹ * (A.card : ℝ))) := by
            rw [← mul_assoc, inv_mul_cancel₀ htq_pos.ne', one_mul]
        _ ≤ (t ^ q)⁻¹ * (Cq ^ q *
              (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ t then (G x) ^ q else 0)) :=
            mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr htq_pos.le)
        _ = Cq ^ q * (t ^ q)⁻¹ *
              (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ t then (G x) ^ q else 0) := by
            ring
    have hcard : ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ) ≤
        ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_hi x).card : ℝ) +
        ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_lo x).card : ℝ) := by
      exact_mod_cast (card_le_card hsubset).trans (card_union_le _ _)
    calc ((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ)
        ≤ ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_hi x).card : ℝ) +
          ((2 : ℝ) ^ N)⁻¹ * ((univ.filter fun x : Fin (2 ^ N) ↦ t < M_lo x).card : ℝ) := by
          have := mul_le_mul_of_nonneg_left hcard (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ N)⁻¹)
          linarith
      _ ≤ _ := add_le_add hhi_bound hlo_bound
  have hsum_hi : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
        (C1 * ((2 : ℝ) ^ k)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0)) ≤
      (2 * C1) * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (G x) ^ 2) := by
    have hswap : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
          (C1 * ((2 : ℝ) ^ k)⁻¹ *
            (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0)) =
        C1 * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          G x * ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < G x), ((2 : ℝ) ^ k) ^ (1 : ℝ)) := by
      have hterm : ∀ k : ℤ, ((2 : ℝ) ^ k) ^ 2 * (C1 * ((2 : ℝ) ^ k)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0)) =
          C1 * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
            if (2 : ℝ) ^ k < G x then G x * ((2 : ℝ) ^ k) ^ (1 : ℝ) else 0) := fun k ↦ by
        simp_rw [Real.rpow_one, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
        split_ifs <;> [field_simp; simp]
      simp_rw [hterm, ← mul_sum]
      congr 2; rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, sum_filter]
    rw [hswap, show 2 * C1 * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (G x) ^ 2) =
      C1 * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), 2 * (G x) ^ 2) by rw [← mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)) hC1_pos.le
    rcases (hG_nn x).eq_or_lt with h0 | hpos
    · have hfilt : K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < G x) = ∅ := by
        ext k; simp only [mem_filter, notMem_empty, iff_false, not_and, not_lt]
        intro _; rw [← h0]; positivity
      rw [hfilt, sum_empty, mul_zero]; positivity
    · have hgeo := sum_zpow_two_rpow_lt_le zero_lt_one hpos K
      rw [Real.rpow_one, Real.rpow_neg_one] at hgeo
      have hinv : (1 - (2 : ℝ)⁻¹)⁻¹ = 2 := by norm_num
      rw [hinv] at hgeo
      calc G x * ∑ k ∈ K.filter (fun k : ℤ ↦ (2 : ℝ) ^ k < G x), ((2 : ℝ) ^ k) ^ (1 : ℝ)
          ≤ G x * (2 * G x) := mul_le_mul_of_nonneg_left hgeo (hG_nn x)
        _ = 2 * (G x) ^ 2 := by ring
  have hsum_lo : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
        (Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0)) ≤
      (Cq ^ q * (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹) *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (G x) ^ 2) := by
    have hswap : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
          (Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
            (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0)) =
        Cq ^ q * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
          (G x) ^ q *
            ∑ k ∈ K.filter (fun k : ℤ ↦ G x ≤ (2 : ℝ) ^ k), ((2 : ℝ) ^ k) ^ (-(q - 2))) := by
      have hterm : ∀ k : ℤ, ((2 : ℝ) ^ k) ^ 2 * (Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
          (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0)) =
          Cq ^ q * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
            if G x ≤ (2 : ℝ) ^ k then (G x) ^ q * ((2 : ℝ) ^ k) ^ (-(q - 2)) else 0) := fun k ↦ by
        simp_rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        have hpow : ((2 : ℝ) ^ k) ^ 2 * (((2 : ℝ) ^ k) ^ q)⁻¹ = ((2 : ℝ) ^ k) ^ (-(q - 2)) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ k) 2, Nat.cast_ofNat,
            ← Real.rpow_neg (by positivity), ← Real.rpow_add (by positivity)]
          congr 1; ring
        split_ifs
        · rw [← hpow]; ring
        · simp
      simp_rw [hterm, ← mul_sum]
      congr 2; rw [sum_comm]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum, sum_filter]
    rw [hswap, show Cq ^ q * (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹ *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (G x) ^ 2) =
      Cq ^ q * (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N),
        (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹ * (G x) ^ 2) by rw [← mul_sum]; ring]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by positivity)) (by positivity)
    rcases (hG_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hq0.ne', zero_mul]; positivity
    · have hgeo := sum_zpow_two_neg_rpow_ge_le h2q hpos K
      calc (G x) ^ q * ∑ k ∈ K.filter (fun k : ℤ ↦ G x ≤ (2 : ℝ) ^ k), ((2 : ℝ) ^ k) ^ (-(q - 2))
          ≤ (G x) ^ q * ((1 - (2 : ℝ) ^ (-(q - 2)))⁻¹ * (G x) ^ (-(q - 2))) :=
            mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹ * ((G x) ^ q * (G x) ^ (-(q - 2))) := by ring
        _ = (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹ * (G x) ^ 2 := by
            rw [← Real.rpow_add hpos, show q + -(q - 2) = (2 : ℝ) by ring, Real.rpow_two]
  have htot : ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
        (((2 : ℝ) ^ N)⁻¹ *
          ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ)) ≤
      (2 * C1 + Cq ^ q * (1 - (2 : ℝ) ^ (-(q - 2)))⁻¹) *
        (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), (G x) ^ 2) := by
    calc ∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
          (((2 : ℝ) ^ N)⁻¹ *
            ((univ.filter fun x : Fin (2 ^ N) ↦ (2 : ℝ) ^ (k + 1) < M x).card : ℝ))
        ≤ ∑ k ∈ K, (((2 : ℝ) ^ k) ^ 2 *
              (C1 * ((2 : ℝ) ^ k)⁻¹ *
                (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0)) +
            ((2 : ℝ) ^ k) ^ 2 *
              (Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
                (((2 : ℝ) ^ N)⁻¹ *
                  ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0))) :=
          sum_le_sum fun k _ ↦ by
            rw [← mul_add]; exact mul_le_mul_of_nonneg_left (htrunc k) (sq_nonneg _)
      _ = (∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
              (C1 * ((2 : ℝ) ^ k)⁻¹ *
                (((2 : ℝ) ^ N)⁻¹ * ∑ x : Fin (2 ^ N), if (2 : ℝ) ^ k < G x then G x else 0))) +
          (∑ k ∈ K, ((2 : ℝ) ^ k) ^ 2 *
              (Cq ^ q * (((2 : ℝ) ^ k) ^ q)⁻¹ *
                (((2 : ℝ) ^ N)⁻¹ *
                  ∑ x : Fin (2 ^ N), if G x ≤ (2 : ℝ) ^ k then (G x) ^ q else 0))) :=
          sum_add_distrib
      _ ≤ _ := by linarith
  exact hstep1.trans ((mul_le_mul_of_nonneg_left htot (by norm_num)).trans_eq (by dsimp [C]; ring))

/-! ### Section 3: First-coordinate $m$-step dyadic sub-rectangle comparison -/

/-- **First-coordinate $m$-step dyadic sub-rectangle square-function comparison**:
for `0 < p < 2`, `1 ≤ d`, `m : ℕ`, there exists `C > 0` such that whenever
`Φ : DyadicRect d → DyadicRect d` splits ONLY coordinate `0` into an `m`-step subinterval
(`Φ R 0 ∈ (R 0).subIntervals m` and `Φ R i = R i` for `i ≠ 0`), every finite `F` and nonnegative
`w` satisfy
`dyadicSquarePow p F w ≤ C * dyadicSquarePow p (F.image Φ) (fun Q ↦ ∑ R ∈ F with Φ R = Q, w R)`.
-/
theorem dyadicSquarePow_le_of_subIntervals {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hp2 : p < 2) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Φ : DyadicRect d → DyadicRect d),
      (∀ R, Φ R ⟨0, hd⟩ ∈ (R ⟨0, hd⟩).subIntervals m) →
      (∀ R (i : Fin d), i ≠ ⟨0, hd⟩ → Φ R i = R i) →
      ∀ (F : Finset (DyadicRect d)) (w : DyadicRect d → ℝ), (∀ R ∈ F, 0 ≤ w R) →
        dyadicSquarePow p F w ≤
          C * dyadicSquarePow p (F.image Φ) (fun Q ↦ ∑ R ∈ F.filter (fun R ↦ Φ R = Q), w R) := by
  classical
  let q : ℝ := 4 / p
  have hq : 2 < q := by dsimp [q]; rw [lt_div_iff₀ hp]; linarith
  have hq0 : 0 < q := lt_trans zero_lt_two hq
  obtain ⟨CFS, hCFS_pos, hFS⟩ := dyadicFeffermanStein_two hq
  let r : ℝ := p / 2
  have hr : 0 < r := half_pos hp
  refine ⟨(2 : ℝ) ^ m * CFS, by positivity, ?_⟩
  intro Φ hΦ0 hΦrest F w hw
  have hΦ_inj : Function.Injective Φ := by
    intro R₁ R₂ heq
    funext i
    by_cases hi : i = ⟨0, hd⟩
    · subst hi
      exact DyadicInterval.eq_of_mem_subIntervals (hΦ0 R₁) (heq ▸ hΦ0 R₂)
    · have := congrFun heq i
      rw [hΦrest R₁ i hi, hΦrest R₂ i hi] at this; exact this
  let wΦ : DyadicRect d → ℝ := fun Q ↦ ∑ R ∈ F.filter (fun R ↦ Φ R = Q), w R
  have hwΦ : ∀ R ∈ F, wΦ (Φ R) = w R := fun R hR ↦ by
    dsimp [wΦ]
    rw [sum_eq_single R]
    · intro R' hR' hne
      exact False.elim (hne (hΦ_inj (mem_filter.mp hR').2))
    · intro hnot; exact False.elim (hnot (mem_filter.mpr ⟨hR, rfl⟩))
  let N := max (DyadicRect.maxLevel F) (DyadicRect.maxLevel (F.image Φ))
  have hNF : DyadicRect.maxLevel F ≤ N := le_max_left _ _
  have hNΦ : DyadicRect.maxLevel (F.image Φ) ≤ N := le_max_right _ _
  rw [dyadicSquarePow_eq_gridAvg p F w hNF, dyadicSquarePow_eq_gridAvg p (F.image Φ) wΦ hNΦ]
  let i₀ : Fin d := ⟨0, hd⟩
  let eCoord : (Fin d → Fin (2 ^ N)) ≃ Fin (2 ^ N) × ({i : Fin d // i ≠ i₀} → Fin (2 ^ N)) :=
    { toFun := fun x ↦ (x i₀, fun j ↦ x j.val)
      invFun := fun p i ↦ if h : i = i₀ then p.1 else p.2 ⟨i, h⟩
      left_inv := fun x ↦ funext fun i ↦ by
        dsimp only; split_ifs with h
        · subst h; rfl
        · rfl
      right_inv := fun ⟨x₀, x'⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.property]) }
  rw [dyadicGridAvg_def, dyadicGridAvg_def, ← eCoord.symm.sum_comp, ← eCoord.symm.sum_comp,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun x' _ ↦ ?_
  let g : DyadicRect d → Fin (2 ^ N) → ℝ := fun R x₀ ↦
    if (∀ j : {i : Fin d // i ≠ i₀}, (R j.val).memGrid (x' j)) ∧ (Φ R i₀).memGrid x₀ then
      (w R * (Φ R).vol ^ (-(1 / p))) ^ r
    else 0
  have hg_nn : ∀ R ∈ F, ∀ x₀, 0 ≤ g R x₀ := fun R hR x₀ ↦ by
    dsimp [g]; split_ifs
    · exact Real.rpow_nonneg (mul_nonneg (hw R hR) (Real.rpow_nonneg (Φ R).vol_nonneg _)) _
    · exact le_rfl
  have hpt_LHS : ∀ x₀ : Fin (2 ^ N),
      (dyadicSqAt p F w N (eCoord.symm (x₀, x'))) ^ (p / 2) ≤
        (2 : ℝ) ^ m * ((∑ R ∈ F, (dyadicMax (g R) x₀) ^ q) ^ (1 / q)) ^ 2 := fun x₀ ↦ by
    have hvol_Φ : ∀ R : DyadicRect d, (Φ R).vol = ((2 : ℝ) ^ m)⁻¹ * R.vol := fun R ↦ by
      rw [DyadicRect.vol_def, DyadicRect.vol_def,
        ← mul_prod_erase univ (fun i ↦ (Φ R i).len) (mem_univ i₀),
        ← mul_prod_erase univ (fun i ↦ (R i).len) (mem_univ i₀),
        DyadicInterval.len_of_mem_subIntervals (hΦ0 R)]
      have hrest : ∏ i ∈ univ.erase i₀, (Φ R i).len = ∏ i ∈ univ.erase i₀, (R i).len :=
        prod_congr rfl fun i hi ↦ by rw [hΦrest R i (mem_erase.mp hi).1]
      rw [hrest, mul_assoc]
    have hterm : ∀ R ∈ F,
        (if R.memGrid (eCoord.symm (x₀, x')) then (w R) ^ 2 * R.vol ^ (-(2 / p)) else 0) ≤
          (2 : ℝ) ^ (2 * (m : ℝ) / p) * (dyadicMax (g R) x₀) ^ q := fun R hR ↦ by
      split_ifs with hmem
      · have hrest_ok : ∀ j : {i : Fin d // i ≠ i₀}, (R j.val).memGrid (x' j) := fun j ↦ by
          have := hmem j.val
          simpa [eCoord, j.property] using this
        have h0_ok : (R i₀).memGrid x₀ := by
          have := hmem i₀; simpa [eCoord] using this
        have havg_eq : dyadicIntervalAvg (R i₀) (g R) =
            ((2 : ℝ) ^ m)⁻¹ * (w R * (Φ R).vol ^ (-(1 / p))) ^ r := by
          have hΦ_sub : (univ.filter fun y : Fin (2 ^ N) ↦ (Φ R i₀).memGrid y) ⊆
              (univ.filter fun y : Fin (2 ^ N) ↦ (R i₀).memGrid y) := fun y hy ↦
            mem_filter.mpr ⟨mem_univ y, DyadicInterval.memGrid_of_contains
              ((DyadicInterval.mem_subIntervals_iff.mp (hΦ0 R)).2) (mem_filter.mp hy).2⟩
          rw [dyadicIntervalAvg]
          have hsum_g : ∑ y ∈ univ.filter (fun y : Fin (2 ^ N) ↦ (R i₀).memGrid y), g R y =
              ((univ.filter fun y : Fin (2 ^ N) ↦ (Φ R i₀).memGrid y).card : ℝ) *
                (w R * (Φ R).vol ^ (-(1 / p))) ^ r := by
            have heq_f : ∀ y, g R y = if (Φ R i₀).memGrid y then
                (w R * (Φ R).vol ^ (-(1 / p))) ^ r else 0 := fun y ↦ by
              dsimp [g]; simp [hrest_ok]
            simp_rw [heq_f]
            rw [← sum_filter, filter_filter]
            have hfilt : (univ.filter fun y : Fin (2 ^ N) ↦
                  (R i₀).memGrid y ∧ (Φ R i₀).memGrid y) =
                univ.filter fun y : Fin (2 ^ N) ↦ (Φ R i₀).memGrid y := by
              ext y; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun h ↦ h.2,
                fun h ↦ ⟨(mem_filter.mp (hΦ_sub (mem_filter.mpr ⟨mem_univ y, h⟩))).2, h⟩⟩
            rw [hfilt, sum_const, nsmul_eq_mul]
          rw [hsum_g]
          have hcard := DyadicInterval.card_filter_memGrid_real (Φ R i₀)
            ((DyadicRect.level_le_maxLevel (mem_image_of_mem Φ hR) i₀).trans hNΦ)
          have hlen_Φ := DyadicInterval.len_of_mem_subIntervals (hΦ0 R)
          have hlen_ne : (R i₀).len ≠ 0 := (R i₀).len_pos.ne'
          calc (R i₀).len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
                (((univ.filter fun y : Fin (2 ^ N) ↦ (Φ R i₀).memGrid y).card : ℝ) *
                  (w R * (Φ R).vol ^ (-(1 / p))) ^ r))
              = (R i₀).len⁻¹ * (((2 : ℝ) ^ N)⁻¹ *
                  ((univ.filter fun y : Fin (2 ^ N) ↦ (Φ R i₀).memGrid y).card : ℝ)) *
                  (w R * (Φ R).vol ^ (-(1 / p))) ^ r := by ring
            _ = (R i₀).len⁻¹ * (Φ R i₀).len * (w R * (Φ R).vol ^ (-(1 / p))) ^ r := by rw [hcard]
            _ = ((2 : ℝ) ^ m)⁻¹ * (w R * (Φ R).vol ^ (-(1 / p))) ^ r := by
                dsimp only [i₀]; rw [hlen_Φ]; field_simp
        have havg_le := havg_eq ▸ dyadicIntervalAvg_le_dyadicMax (g := g R) h0_ok
        have hbase_nn : 0 ≤ w R * (Φ R).vol ^ (-(1 / p)) :=
          mul_nonneg (hw R hR) (Real.rpow_nonneg (Φ R).vol_nonneg _)
        have hpow_q := Real.rpow_le_rpow
          (mul_nonneg (by positivity) (Real.rpow_nonneg hbase_nn _)) havg_le hq0.le
        have hLHS_eq : (w R) ^ 2 * R.vol ^ (-(2 / p)) =
            (2 : ℝ) ^ (2 * (m : ℝ) / p) *
              (((2 : ℝ) ^ m)⁻¹ * (w R * (Φ R).vol ^ (-(1 / p))) ^ r) ^ q := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hbase_nn _),
            ← Real.rpow_mul hbase_nn,
            show r * q = (2 : ℝ) by dsimp [r, q]; field_simp [hp.ne']; norm_num,
            Real.rpow_two, mul_pow, hvol_Φ R,
            Real.mul_rpow (by positivity) R.vol_nonneg,
            mul_pow, ← Real.rpow_natCast (R.vol ^ _) 2, ← Real.rpow_mul R.vol_nonneg,
            ← Real.rpow_natCast (((2 : ℝ) ^ m)⁻¹ ^ (-(1 / p))) 2,
            ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_neg zero_le_two,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
          have h1 : -(1 / p) * (2 : ℕ) = -(2 / p) := by push_cast; ring
          rw [h1]
          have h2 : (2 : ℝ) ^ (2 * (m : ℝ) / p) *
              ((2 : ℝ) ^ (-(m : ℝ) * q) * (2 : ℝ) ^ (-(m : ℝ) * -(2 / p))) = 1 := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            have hexp : 2 * (m : ℝ) / p + (-(m : ℝ) * q + -(m : ℝ) * -(2 / p)) = 0 := by
              dsimp [q]; field_simp [hp.ne']; ring
            rw [hexp, Real.rpow_zero]
          calc (w R) ^ 2 * R.vol ^ (-(2 / p))
              = 1 * ((w R) ^ 2 * R.vol ^ (-(2 / p))) := (one_mul _).symm
            _ = _ := by rw [← h2]; ring
        rw [hLHS_eq]
        exact mul_le_mul_of_nonneg_left hpow_q (by positivity)
      · exact mul_nonneg (by positivity) (Real.rpow_nonneg (dyadicMax_nonneg (hg_nn R hR) x₀) _)
    have hsum_le : dyadicSqAt p F w N (eCoord.symm (x₀, x')) ≤
        (2 : ℝ) ^ (2 * (m : ℝ) / p) * ∑ R ∈ F, (dyadicMax (g R) x₀) ^ q := by
      rw [dyadicSqAt_def, mul_sum]; exact sum_le_sum hterm
    have hp2' := Real.rpow_le_rpow (dyadicSqAt_nonneg _ _ _ _ _) hsum_le hr.le
    rw [Real.mul_rpow (by positivity)
        (sum_nonneg fun R hR ↦ Real.rpow_nonneg (dyadicMax_nonneg (hg_nn R hR) x₀) _),
      ← Real.rpow_mul zero_le_two,
      show 2 * (m : ℝ) / p * (p / 2) = (m : ℝ) by field_simp [hp.ne'],
      Real.rpow_natCast] at hp2'
    have hpow2 : ((∑ R ∈ F, (dyadicMax (g R) x₀) ^ q) ^ (1 / q)) ^ 2 =
        (∑ R ∈ F, (dyadicMax (g R) x₀) ^ q) ^ (p / 2) := by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul
          (sum_nonneg fun R hR ↦ Real.rpow_nonneg (dyadicMax_nonneg (hg_nn R hR) x₀) _)]
      congr 1; dsimp [q]; field_simp [hp.ne']; ring
    rwa [hpow2]
  have hpt_RHS : ∀ x₀ : Fin (2 ^ N),
      ((∑ R ∈ F, (g R x₀) ^ q) ^ (1 / q)) ^ 2 =
        (dyadicSqAt p (F.image Φ) wΦ N (eCoord.symm (x₀, x'))) ^ (p / 2) := fun x₀ ↦ by
    have hpow2 : ((∑ R ∈ F, (g R x₀) ^ q) ^ (1 / q)) ^ 2 =
        (∑ R ∈ F, (g R x₀) ^ q) ^ (p / 2) := by
      rw [← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (sum_nonneg fun R hR ↦ Real.rpow_nonneg (hg_nn R hR x₀) _)]
      congr 1; dsimp [q]; field_simp [hp.ne']; ring
    rw [hpow2]; congr 1
    rw [dyadicSqAt_def, sum_image (fun R₁ _ R₂ _ h ↦ hΦ_inj h)]
    refine sum_congr rfl fun R hR ↦ ?_
    have hmem_iff : (Φ R).memGrid (eCoord.symm (x₀, x')) ↔
        (∀ j : {i : Fin d // i ≠ i₀}, (R j.val).memGrid (x' j)) ∧ (Φ R i₀).memGrid x₀ := by
      constructor
      · intro h
        refine ⟨fun j ↦ ?_, by simpa [eCoord] using h i₀⟩
        have := h j.val
        rw [hΦrest R j.val j.property] at this
        simpa [eCoord, j.property] using this
      · rintro ⟨hrest, h0⟩ i
        by_cases hi : i = i₀
        · subst hi; simpa [eCoord] using h0
        · rw [hΦrest R i hi]; simpa [eCoord, hi] using hrest ⟨i, hi⟩
    dsimp only [g]; simp only [hmem_iff]
    split_ifs
    · rw [hwΦ R hR,
        ← Real.rpow_mul (mul_nonneg (hw R hR) (Real.rpow_nonneg (Φ R).vol_nonneg _)),
        show r * q = (2 : ℝ) by dsimp [r, q]; field_simp [hp.ne']; norm_num,
        Real.rpow_two, mul_pow,
        ← Real.rpow_natCast ((Φ R).vol ^ _) 2, ← Real.rpow_mul (Φ R).vol_nonneg]
      congr 2; push_cast; ring
    · exact Real.zero_rpow hq0.ne'
  have hFS_x' := hFS F hg_nn
  have hfactor : ((2 : ℝ) ^ (N * d))⁻¹ = ((2 : ℝ) ^ (N * (d - 1)))⁻¹ * ((2 : ℝ) ^ N)⁻¹ := by
    have hNd : N * d = N * (d - 1) + N := by
      have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      conv_lhs => rw [this]; rw [mul_add, mul_one]
    rw [hNd, pow_add, mul_inv]
  calc ((2 : ℝ) ^ (N * d))⁻¹ *
        ∑ x₀ : Fin (2 ^ N), (dyadicSqAt p F w N (eCoord.symm (x₀, x'))) ^ (p / 2)
      ≤ ((2 : ℝ) ^ (N * d))⁻¹ * ∑ x₀ : Fin (2 ^ N),
          (2 : ℝ) ^ m * ((∑ R ∈ F, (dyadicMax (g R) x₀) ^ q) ^ (1 / q)) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x₀ _ ↦ hpt_LHS x₀) (by positivity)
    _ = ((2 : ℝ) ^ (N * (d - 1)))⁻¹ * ((2 : ℝ) ^ m *
          (((2 : ℝ) ^ N)⁻¹ *
            ∑ x₀ : Fin (2 ^ N), ((∑ R ∈ F, (dyadicMax (g R) x₀) ^ q) ^ (1 / q)) ^ 2)) := by
        rw [← mul_sum, hfactor]; ring
    _ ≤ ((2 : ℝ) ^ (N * (d - 1)))⁻¹ * ((2 : ℝ) ^ m *
          (CFS * (((2 : ℝ) ^ N)⁻¹ *
            ∑ x₀ : Fin (2 ^ N), ((∑ R ∈ F, (g R x₀) ^ q) ^ (1 / q)) ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFS_x' (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ m * CFS * (((2 : ℝ) ^ (N * d))⁻¹ *
          ∑ x₀ : Fin (2 ^ N),
            (dyadicSqAt p (F.image Φ) wΦ N (eCoord.symm (x₀, x'))) ^ (p / 2)) := by
        simp_rw [hpt_RHS]; rw [hfactor]; ring

end PolydiscHardy

end
