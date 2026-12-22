module

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import PaperLib.NumberTheory.Discrepancy.Sequence

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.Real.Besicovitch
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Multidimensional Equidistribution Modulo One and Kronecker--Weyl Theorem

This module develops multidimensional equidistribution modulo one for sequences
$s : \mathbb{N} \to \mathbb{R}^k$ ($k \in \mathbb{N}$), connecting half-open box discrepancies,
uniform distribution in $[0, 1]^k$, subcube grid approximations, multidimensional Weyl criteria on
`UnitAddTorus (Fin k)`, and the multidimensional Kronecker--Weyl theorem under
$\mathbb{Q}$-linear independence of $(1, \theta_0, \dots, \theta_{k-1})$.

## Main declarations

- `Real.IsEquidistributedModOneMulti`: `1`-indexed sequential equidistribution modulo `1` on
  `ℕ → Fin k → ℝ`, with permanence, `0`-indexed `Finset.range` equivalence, coordinate projection,
  singleton-hyperplane zero-density, `IsUniformlyDistributedCube`, open/anchored box, and `Fin 1`
  equivalences (`Real.isEquidistributedModOneMulti_finOne_iff`).
- `Real.gridBox`: half-open subcubes partitioning $[0, 1)^k$, with public API (`Real.gridBox_def`,
  `Real.mem_gridBox_iff`, `Real.measurableSet_gridBox`, `Real.gridBox_subset_unitCube`,
  `Real.pairwiseDisjoint_gridBox`, `Real.exists_mem_gridBox_of_mem_unitCube`,
  `Real.dist_le_inv_of_mem_gridBox`, `Real.isPreconnected_gridBox`,
  `Real.tendsto_cesaro_gridBox`).
- `Real.measurePreserving_torusMk_unitCube`, `Real.integral_unitCube_torusMk`,
  `Real.tendsto_cesaro_continuousMap_of_isEquidistributedModOneMulti`,
  `Real.tendsto_cesaro_continuousMap_complex_of_isEquidistributedModOneMulti`,
  `Real.isEquidistributedModOneMulti_of_forall_continuousMap`,
  `Real.isEquidistributedModOneMulti_iff_forall_continuousMap`,
  `Real.isEquidistributedModOneMulti_iff_forall_continuousMap_complex`,
  `Real.isEquidistributedModOneMulti_iff_forall_mFourier`: multidimensional Weyl criteria on
  `UnitAddTorus (Fin k)`.
- `Real.isEquidistributedModOneMulti_nat_mul_add_iff`,
  `Real.isEquidistributedModOneMulti_nat_mul_iff`,
  `Real.isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent`,
  `Real.tendsto_card_filter_fract_nat_mul_add_Ico`,
  `Real.tendsto_card_filter_fract_nat_mul_add_Ico_zero`,
  `Real.tendsto_card_filter_fract_nat_mul_add_Ioo`,
  `Real.linearIndependent_cons_one_sqrt_two_sqrt_three`,
  `Real.isEquidistributedModOneMulti_nat_mul_sqrt_two_sqrt_three`,
  `Real.not_isEquidistributedModOneMulti_nat_mul_sqrt_two_two_sqrt_two`: multidimensional
  Kronecker--Weyl theorem and $k = 2$ witnesses.
-/

@[expose] public section

open scoped BigOperators ENNReal

open PaperLib.MeasureTheory

namespace Real

/-! ### 1. Multidimensional Equidistribution, Permanence, and Box Equivalences -/

/-- A sequence $s : \mathbb{N} \to \mathbb{R}^k$ is equidistributed modulo $1$ if for every
axis-aligned half-open box $\prod_{i=1}^k [a_i, b_i) \subseteq [0, 1]^k$, the proportion of
$n \in \{1, \dots, N\}$ with $\{s_n\} \in \prod_{i=1}^k [a_i, b_i)$ converges to
$\prod_{i=1}^k (b_i - a_i)$ as $N \to \infty$. -/
def IsEquidistributedModOneMulti {k : ℕ} (s : ℕ → Fin k → ℝ) : Prop :=
  ∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) /
        (N : ℝ))
      Filter.atTop (nhds (∏ i : Fin k, (b i - a i)))

/-- Definitional equality for `Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_def {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s =
      (∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
        Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (∏ i : Fin k, (b i - a i)))) := rfl

/-- Unfolding `iff` characterization for `Real.IsEquidistributedModOneMulti`. -/
@[simp, grind =]
theorem isEquidistributedModOneMulti_iff {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔
      ∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
        Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) := Iff.rfl

/-- Pointwise agreement of fractional parts transfers `Real.IsEquidistributedModOneMulti`. -/
theorem IsEquidistributedModOneMulti.congr {k : ℕ} {s t : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s)
    (h : ∀ n i, Int.fract (s n i) = Int.fract (t n i)) : IsEquidistributedModOneMulti t :=
  fun a b ha hab hb ↦ by simpa only [← h] using hs a b ha hab hb

/-- `Real.IsEquidistributedModOneMulti` depends only on the coordinatewise fractional parts. -/
theorem isEquidistributedModOneMulti_congr {k : ℕ} {s t : ℕ → Fin k → ℝ}
    (h : ∀ n i, Int.fract (s n i) = Int.fract (t n i)) :
    IsEquidistributedModOneMulti s ↔ IsEquidistributedModOneMulti t :=
  ⟨fun hs ↦ hs.congr h, fun ht ↦ ht.congr fun n i ↦ (h n i).symm⟩

/-- Replacing $s$ by its coordinatewise fractional-part sequence preserves
`Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_fract_iff {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti (fun n i ↦ Int.fract (s n i)) ↔ IsEquidistributedModOneMulti s :=
  isEquidistributedModOneMulti_congr fun n i ↦ Int.fract_fract (s n i)

/-- Perturbing a sequence by an integer-vector sequence $z : \mathbb{N} \to \mathbb{Z}^k$ preserves
`Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_add_int_iff {k : ℕ} (s : ℕ → Fin k → ℝ) (z : ℕ → Fin k → ℤ) :
    IsEquidistributedModOneMulti (fun n i ↦ s n i + (z n i : ℝ)) ↔ IsEquidistributedModOneMulti s :=
  isEquidistributedModOneMulti_congr fun n i ↦ Int.fract_add_intCast (s n i) (z n i)

private lemma abs_card_filter_Icc_sub_range_le_one (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) - (((Finset.range N).filter P).card : ℝ)| ≤ 1 := by
  set c := ((Finset.range (N + 1)).filter P).card
  have h1 : (((Finset.Icc 1 N).filter P).card : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.2⟩
  have h2 : (c : ℝ) ≤ (((Finset.Icc 1 N).filter P).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card (t := insert 0 ((Finset.Icc 1 N).filter P)) fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases eq_or_ne k 0 with rfl | _
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk.2⟩)).trans (Finset.card_insert_le _ _)
  have h3 : (((Finset.range N).filter P).card : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast Finset.card_le_card fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk.2⟩
  have h4 : (c : ℝ) ≤ (((Finset.range N).filter P).card : ℝ) + 1 := by
    exact_mod_cast (Finset.card_le_card (t := insert N ((Finset.range N).filter P)) fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk
      rcases eq_or_ne k N with rfl | _
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), hk.2⟩)).trans (Finset.card_insert_le _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_div_card_filter_Icc_sub_range_le (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    |(((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) -
      (((Finset.range N).filter P).card : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [← sub_div, abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right (abs_card_filter_Icc_sub_range_le_one P N) hNpos.le

private lemma card_filter_Icc_eq_range_shift (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    ((Finset.Icc 1 N).filter P).card = ((Finset.range N).filter fun n ↦ P (n + 1)).card := by
  refine Finset.card_bij (fun n _ ↦ n - 1) ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.sub_add_cancel hn.1.1]
    exact hn.2
  · intro n₁ hn₁ n₂ hn₂ h
    rw [Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
    omega
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk.2⟩, by omega⟩

private lemma tendsto_of_abs_sub_le_inv_nat {f g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (hfg : ∀ N : ℕ, |f N - g N| ≤ 1 / (N : ℝ)) : Filter.Tendsto f Filter.atTop (nhds L) := by
  have hdiff : Filter.Tendsto (fun N : ℕ ↦ f N - g N) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_atTop_nhds_zero_nat (fun _ ↦ norm_nonneg _)
        (fun N ↦ by simpa only [Real.norm_eq_abs] using hfg N))
  simpa only [zero_add, sub_add_cancel] using hdiff.add hg

/-- Shifting a sequence equidistributed modulo $1$ in $\mathbb{R}^k$ by $m \in \mathbb{N}$
preserves `Real.IsEquidistributedModOneMulti`. -/
theorem IsEquidistributedModOneMulti.shift {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s) (m : ℕ) :
    IsEquidistributedModOneMulti (fun n ↦ s (n + m)) := by
  induction m with
  | zero => simpa only [Nat.add_zero] using hs
  | succ m ih =>
    intro a b ha hab hb; refine tendsto_of_abs_sub_le_inv_nat (ih a b ha hab hb) fun N ↦ ?_
    let P := fun n ↦ ∀ i : Fin k, a i ≤ Int.fract (s (n + m) i) ∧ Int.fract (s (n + m) i) < b i
    have hc := card_filter_Icc_eq_range_shift P N
    simp only [P, show ∀ n : ℕ, n + 1 + m = n + (m + 1) by omega] at hc
    rw [abs_sub_comm, hc, abs_sub_comm]; exact abs_div_card_filter_Icc_sub_range_le _ N

private lemma IsEquidistributedModOneMulti.of_succ {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti (fun n ↦ s (n + 1))) : IsEquidistributedModOneMulti s := by
  intro a b ha hab hb
  refine tendsto_of_abs_sub_le_inv_nat (hs a b ha hab hb) fun N ↦ ?_
  let P := fun n ↦ ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i
  rw [card_filter_Icc_eq_range_shift P N, abs_sub_comm]
  exact abs_div_card_filter_Icc_sub_range_le (fun n ↦ P (n + 1)) N

/-- If a shifted sequence $n \mapsto s(n + m)$ is equidistributed modulo $1$ in $\mathbb{R}^k$, then
$s$ itself is equidistributed modulo $1$. -/
theorem IsEquidistributedModOneMulti.of_shift {k : ℕ} {s : ℕ → Fin k → ℝ} {m : ℕ}
    (hs : IsEquidistributedModOneMulti (fun n ↦ s (n + m))) : IsEquidistributedModOneMulti s := by
  induction m generalizing s with
  | zero => simpa only [Nat.add_zero] using hs
  | succ m ih =>
    have hfn : (fun n : ℕ ↦ s (n + 1 + m)) = (fun n : ℕ ↦ s (n + (m + 1))) :=
      funext fun n ↦ congrArg s (by omega)
    exact (ih (hfn ▸ hs)).of_succ

/-- Multidimensional equidistribution modulo $1$ is invariant under index shifts $n \mapsto n + m$.
-/
theorem isEquidistributedModOneMulti_shift_iff {k : ℕ} {s : ℕ → Fin k → ℝ} (m : ℕ) :
    IsEquidistributedModOneMulti (fun n ↦ s (n + m)) ↔ IsEquidistributedModOneMulti s :=
  ⟨IsEquidistributedModOneMulti.of_shift, fun hs ↦ hs.shift m⟩

/-- Equivalence between `1`-indexed (`Finset.Icc 1 N`) and `0`-indexed (`Finset.range N`)
definitions of `Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_iff_range {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔
      ∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
        Filter.Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) :=
  ⟨fun hs a b ha hab hb ↦ tendsto_of_abs_sub_le_inv_nat (hs a b ha hab hb) fun N ↦ by
      rw [abs_sub_comm]; exact abs_div_card_filter_Icc_sub_range_le _ N,
    fun hr a b ha hab hb ↦ tendsto_of_abs_sub_le_inv_nat (hr a b ha hab hb)
      (abs_div_card_filter_Icc_sub_range_le _)⟩

/-- Equivalence between `Real.IsEquidistributedModOneMulti s` and uniform distribution in
$[0, 1]^k$ (`NumberTheory.Discrepancy.IsUniformlyDistributedCube`) for the fractional-part sequence
$n \mapsto (\{s_{n, i}\})_i$. -/
theorem isEquidistributedModOneMulti_iff_isUniformlyDistributedCube {k : ℕ}
    (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔
      NumberTheory.Discrepancy.IsUniformlyDistributedCube (fun n i ↦ Int.fract (s n i)) := by
  classical
  rw [isEquidistributedModOneMulti_iff, NumberTheory.Discrepancy.isUniformlyDistributedCube_def]
  refine ⟨fun hs a ha b hb hab ↦ ?_, fun hud a b ha hab hb ↦ ?_⟩
  · rw [NumberTheory.Discrepancy.volume_real_axisBox hab]
    refine (hs a b ha.1 hab hb.2).congr fun N ↦ ?_
    have hfilt : (Finset.Icc 1 N).filter (fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) =
        @Finset.filter ℕ
          (fun j ↦ (fun i ↦ Int.fract (s j i)) ∈ NumberTheory.Discrepancy.axisBox a b)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) :=
      Finset.filter_congr fun n _ ↦ by simp only [NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]
    rw [hfilt]
  · have hlim := hud a ⟨ha, fun i ↦ (hab i).trans (hb i)⟩
      b ⟨fun i ↦ (ha i).trans (hab i), hb⟩ hab
    rw [NumberTheory.Discrepancy.volume_real_axisBox hab] at hlim
    refine hlim.congr fun N ↦ ?_
    have hfilt : @Finset.filter ℕ
          (fun j ↦ (fun i ↦ Int.fract (s j i)) ∈ NumberTheory.Discrepancy.axisBox a b)
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) =
        (Finset.Icc 1 N).filter (fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) :=
      Finset.filter_congr fun n _ ↦ by simp only [NumberTheory.Discrepancy.mem_axisBox, Set.mem_Ico]
    rw [hfilt]

/-- Each coordinate $n \mapsto s_{n, i_0}$ of an equidistributed sequence in $\mathbb{R}^k$ is
`Real.IsEquidistributedModOne`. -/
theorem IsEquidistributedModOneMulti.coord {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s) (i₀ : Fin k) :
    IsEquidistributedModOne (fun n ↦ s n i₀) := by
  rw [isEquidistributedModOne_iff_Ico]; intro u v hu huv hv
  let a := Function.update (0 : Fin k → ℝ) i₀ u; let b := Function.update (1 : Fin k → ℝ) i₀ v
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [a, hu]
    · simp [a, hi]
  have hab : ∀ i, a i ≤ b i := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [a, b, huv.le]
    · simp [a, b, hi]
  have hb : ∀ i, b i ≤ 1 := fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi
    · simp [b, hv]
    · simp [b, hi]
  have hprod : (∏ i : Fin k, (b i - a i)) = v - u := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ b i - a i) (Finset.mem_univ i₀),
      Finset.prod_eq_one fun i hi ↦ by simp [a, b, (Finset.mem_erase.mp hi).1]]
    simp [a, b]
  have hlim := hs a b ha hab hb; rw [hprod] at hlim
  refine hlim.congr fun N ↦ ?_
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦
        ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) =
      (Finset.Icc 1 N).filter (fun n ↦ u ≤ Int.fract (s n i₀) ∧ Int.fract (s n i₀) < v) := by
    refine Finset.filter_congr fun n _ ↦ ⟨fun h ↦ by simpa [a, b] using h i₀, fun h i ↦ ?_⟩
    rcases eq_or_ne i i₀ with rfl | hi
    · simpa [a, b] using h
    · simp [a, b, hi, Int.fract_nonneg, Int.fract_lt_one]
  rw [hfilt]

/-- Singleton coordinate hyperplane zero-density: if $s : \mathbb{N} \to \mathbb{R}^k$ is
equidistributed modulo $1$, then for every coordinate $i_0$ and value $c \in \mathbb{R}$, the
asymptotic frequency of $\{s_{n, i_0}\} = c$ is $0$. -/
theorem tendsto_card_fract_coord_eq_zero {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s) (i₀ : Fin k) (c : ℝ) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
      Int.fract (s n i₀) = c).card : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
  (hs.coord i₀).tendsto_card_fract_eq_zero c

/-- Open-box $(a_i, b_i)$ characterization of `Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_iff_Ioo {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔
      ∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
        Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
          ∀ i : Fin k, a i < Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) := by
  classical
  rw [isEquidistributedModOneMulti_iff_isUniformlyDistributedCube,
    NumberTheory.Discrepancy.isUniformlyDistributedCube_iff_openBox]
  refine ⟨fun hud a b ha hab hb ↦ ?_, fun hoo a ha b hb hab ↦ ?_⟩
  · rw [← NumberTheory.Discrepancy.volume_real_axisBox hab]
    refine (hud a ⟨ha, fun i ↦ (hab i).trans (hb i)⟩
      b ⟨fun i ↦ (ha i).trans (hab i), hb⟩ hab).congr fun N ↦ ?_
    have hfilt : @Finset.filter ℕ
          (fun j ↦ (fun i ↦ Int.fract (s j i)) ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) =
        (Finset.Icc 1 N).filter (fun n ↦
          ∀ i : Fin k, a i < Int.fract (s n i) ∧ Int.fract (s n i) < b i) :=
      Finset.filter_congr fun n _ ↦ by simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
        forall_true_left]
    rw [hfilt]
  · rw [NumberTheory.Discrepancy.volume_real_axisBox hab]
    refine (hoo a b ha.1 hab hb.2).congr fun N ↦ ?_
    have hfilt : (Finset.Icc 1 N).filter (fun n ↦
          ∀ i : Fin k, a i < Int.fract (s n i) ∧ Int.fract (s n i) < b i) =
        @Finset.filter ℕ
          (fun j ↦ (fun i ↦ Int.fract (s j i)) ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
          (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) :=
      Finset.filter_congr fun n _ ↦ by simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo,
        forall_true_left]
    rw [hfilt]

private lemma tendsto_mixed_box_of_anchored {k : ℕ} (s : ℕ → Fin k → ℝ)
    (h0 : ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        ∀ i : Fin k, Int.fract (s n i) < t i).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (∏ i : Fin k, t i))) (J : Finset (Fin k)) :
    ∀ a b : Fin k → ℝ, (∀ i, 0 ≤ a i) → (∀ i, a i ≤ b i) → (∀ i, b i ≤ 1) →
      Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n ↦
        (∀ i ∈ J, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) ∧
        (∀ i ∉ J, Int.fract (s n i) < b i)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((∏ i ∈ J, (b i - a i)) * (∏ i ∈ Finset.univ \ J, b i))) := by
  classical
  induction J using Finset.induction_on with
  | empty => intro a b ha hab hb; simpa using h0 b (fun i ↦ (ha i).trans (hab i)) hb
  | @insert j J hj ih =>
    intro a b ha hab hb
    let a' := Function.update a j 0; let b' := Function.update b j (a j)
    have ha' : ∀ i, 0 ≤ a' i := fun i ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simp [a']
      · simp [a', ha, hi]
    have hab' : ∀ i, a' i ≤ b' i := fun i ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simp [a', b', ha]
      · simp [a', b', hab, hi]
    have hb' : ∀ i, b' i ≤ 1 := fun i ↦ by
      rcases eq_or_ne i j with rfl | hi
      · simpa [b'] using (hab i).trans (hb i)
      · simpa [b', hi] using hb i
    let Q (A B : Fin k → ℝ) (K : Finset (Fin k)) (N : ℕ) := (Finset.Icc 1 N).filter fun n ↦
      (∀ i ∈ K, A i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < B i) ∧
      (∀ i ∉ K, Int.fract (s n i) < B i)
    have hcard_eq : ∀ N : ℕ, ((Q a b (insert j J) N).card : ℝ) =
        ((Q a b J N).card : ℝ) - ((Q a' b' J N).card : ℝ) := fun N ↦ by
      have hdisj : Disjoint (Q a b (insert j J) N) (Q a' b' J N) := by
        rw [Finset.disjoint_filter]; intro n _ ⟨h1, _⟩ ⟨_, h2⟩
        linarith [(h1 j (Finset.mem_insert_self j J)).1,
          show Int.fract (s n j) < a j from by simpa [b'] using h2 j hj]
      have hunion : Q a b (insert j J) N ∪ Q a' b' J N = Q a b J N := by
        ext n; simp only [Q, Finset.mem_union, Finset.mem_filter]
        refine ⟨?_, fun ⟨hn, h1, h2⟩ ↦ ?_⟩
        · rintro (⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩)
          · refine ⟨hn, fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi), fun i hi ↦ ?_⟩
            rcases eq_or_ne i j with rfl | hij
            · exact (h1 i (Finset.mem_insert_self i J)).2
            · exact h2 i fun hm ↦ hij ((Finset.mem_insert.mp hm).resolve_right hi)
          · refine ⟨hn, fun i hi ↦ by
              simpa [a', b', show i ≠ j from fun h ↦ hj (h ▸ hi)] using h1 i hi, fun i hi ↦ ?_⟩
            rcases eq_or_ne i j with rfl | hij
            · exact (by simpa [b'] using h2 i hj : Int.fract (s n i) < a i).trans_le (hab i)
            · simpa [b', hij] using h2 i hi
        · by_cases hlt : Int.fract (s n j) < a j
          · refine Or.inr ⟨hn, fun i hi ↦ by
              simpa [a', b', show i ≠ j from fun h ↦ hj (h ▸ hi)] using h1 i hi, fun i hi ↦ ?_⟩
            rcases eq_or_ne i j with rfl | hij
            · simp [b', hlt]
            · simp [b', hij, h2 i hi]
          · push Not at hlt; refine Or.inl ⟨hn, fun i hi ↦ ?_, fun i hi ↦ h2 i fun hm ↦
              hi (Finset.mem_insert_of_mem hm)⟩
            rcases Finset.mem_insert.mp hi with rfl | hiJ
            · exact ⟨hlt, h2 i hj⟩
            · exact h1 i hiJ
      have hnat := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj] at hnat
      have hreal := congrArg (Nat.cast (R := ℝ)) hnat; push_cast at hreal; linarith
    have hprod_eq : (∏ i ∈ J, (b i - a i)) * (∏ i ∈ Finset.univ \ J, b i) -
        (∏ i ∈ J, (b' i - a' i)) * (∏ i ∈ Finset.univ \ J, b' i) =
        (∏ i ∈ insert j J, (b i - a i)) * (∏ i ∈ Finset.univ \ insert j J, b i) := by
      have hjU : j ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hU_erase : (Finset.univ \ J).erase j = Finset.univ \ insert j J := by ext x; simp
      have hU1 : (∏ i ∈ Finset.univ \ J, b i) = b j * ∏ i ∈ Finset.univ \ insert j J, b i := by
        rw [← Finset.mul_prod_erase _ b hjU, hU_erase]
      have hU2 : (∏ i ∈ Finset.univ \ J, b' i) = a j * ∏ i ∈ Finset.univ \ insert j J, b i := by
        rw [← Finset.mul_prod_erase _ b' hjU, hU_erase]; simp only [b', Function.update_self]
        congr 1; exact Finset.prod_congr rfl fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ (Finset.mem_sdiff.mp hi).2
            (h ▸ Finset.mem_insert_self j J)
          simp only [Function.update_of_ne hij]
      have hJ : ∏ i ∈ J, (b' i - a' i) = ∏ i ∈ J, (b i - a i) :=
        Finset.prod_congr rfl fun i hi ↦ by
          have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
          simp only [a', b', Function.update_of_ne hij]
      rw [hJ, hU1, hU2, Finset.prod_insert hj]; ring
    rw [← hprod_eq]
    exact ((ih a b ha hab hb).sub (ih a' b' ha' hab' hb')).congr fun N ↦ by
      rw [show (((Finset.Icc 1 N).filter fun n ↦
        (∀ i ∈ insert j J, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) ∧
        (∀ i ∉ insert j J, Int.fract (s n i) < b i)).card : ℝ) = (Q a b (insert j J) N).card
        from rfl, hcard_eq N, sub_div]

/-- Anchored $[0, t_i)$ Kuipers--Niederreiter characterization of
`Real.IsEquidistributedModOneMulti`. -/
theorem isEquidistributedModOneMulti_iff_Ico_zero {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔
      ∀ t : Fin k → ℝ, (∀ i, 0 ≤ t i) → (∀ i, t i ≤ 1) →
        Filter.Tendsto
          (fun N : ℕ ↦
            (((Finset.Icc 1 N).filter fun n ↦
              ∀ i : Fin k, Int.fract (s n i) < t i).card : ℝ) / (N : ℝ))
          Filter.atTop (nhds (∏ i : Fin k, t i)) := by
  refine ⟨fun hs t ht0 ht1 ↦ ?_, fun h0 a b ha hab hb ↦ ?_⟩
  · simpa only [Pi.zero_apply, sub_zero, Int.fract_nonneg, true_and] using
      hs 0 t (fun _ ↦ le_rfl) ht0 ht1
  · simpa only [Finset.mem_univ, forall_true_left, not_true_eq_false, IsEmpty.forall_iff,
      implies_true, and_true, Finset.sdiff_self, Finset.prod_empty, mul_one] using
      tendsto_mixed_box_of_anchored s h0 Finset.univ a b ha hab hb

/-- In dimension $k = 1$, `Real.IsEquidistributedModOneMulti` is equivalent to
`Real.IsEquidistributedModOne`. -/
theorem isEquidistributedModOneMulti_finOne_iff (s : ℕ → ℝ) :
    IsEquidistributedModOneMulti (fun n (_ : Fin 1) ↦ s n) ↔ IsEquidistributedModOne s := by
  rw [isEquidistributedModOneMulti_iff_isUniformlyDistributedCube]
  exact NumberTheory.Discrepancy.isUniformlyDistributedCube_finOne_fract_iff s

/-! ### 2. Multidimensional Weyl Criterion and Torus Haar Bridge -/

/-- The coordinatewise quotient projection `UnitAddTorus.torusMk` preserves Lebesgue-Haar measure
from `PaperLib.MeasureTheory.unitCube k` onto `UnitAddTorus (Fin k)`. -/
theorem measurePreserving_torusMk_unitCube (k : ℕ) :
    MeasureTheory.MeasurePreserving (UnitAddTorus.torusMk (d := Fin k))
      (MeasureTheory.volume.restrict (PaperLib.MeasureTheory.unitCube k)) MeasureTheory.volume := by
  have h1 : MeasureTheory.MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1)) MeasureTheory.volume := by
    rw [MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc]
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  rw [show MeasureTheory.volume.restrict (unitCube k) = MeasureTheory.Measure.pi
      fun _ : Fin k ↦ MeasureTheory.volume.restrict (Set.Ico (0 : ℝ) 1) from by
      rw [PaperLib.MeasureTheory.unitCube_def, MeasureTheory.volume_pi,
        MeasureTheory.Measure.restrict_pi_pi],
    show (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin k))) =
      MeasureTheory.Measure.pi fun _ : Fin k ↦
        (MeasureTheory.volume : MeasureTheory.Measure UnitAddCircle) from MeasureTheory.volume_pi]
  exact MeasureTheory.measurePreserving_pi _ _ fun _ ↦ h1

/-- Integral over `UnitAddTorus (Fin k)` equals the Lebesgue integral over `unitCube k` pulled back
along `UnitAddTorus.torusMk`. -/
theorem integral_unitCube_torusMk {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddTorus (Fin k) → E) :
    (∫ x in PaperLib.MeasureTheory.unitCube k, f (UnitAddTorus.torusMk x)) =
      ∫ y : UnitAddTorus (Fin k), f y := by
  have hIoc : MeasureTheory.volume.restrict
        {x : Fin k → ℝ | ∀ i, x i ∈ Set.Ioc ((0 : Fin k → ℝ) i) ((0 : Fin k → ℝ) i + 1)} =
      MeasureTheory.volume.restrict (PaperLib.MeasureTheory.unitCube k) := by
    have hset : {x : Fin k → ℝ |
          ∀ i, x i ∈ Set.Ioc ((0 : Fin k → ℝ) i) ((0 : Fin k → ℝ) i + 1)} =
        Set.pi Set.univ fun _ : Fin k ↦ Set.Ioc (0 : ℝ) 1 := by ext x; simp
    rw [hset, PaperLib.MeasureTheory.unitCube_def, MeasureTheory.volume_pi,
      MeasureTheory.Measure.restrict_pi_pi, MeasureTheory.Measure.restrict_pi_pi]
    congr 1; funext _
    exact (MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ico_ae_eq_Ioc).symm
  have hpre : ∫ y : UnitAddTorus (Fin k), f y =
      ∫ x : Fin k → ℝ in {x | ∀ i, x i ∈ Set.Ioc ((0 : Fin k → ℝ) i) ((0 : Fin k → ℝ) i + 1)},
        f fun i ↦ ↑(x i) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact UnitAddTorus.integral_preimage f 0
  rw [hpre, hIoc]
  simp only [UnitAddTorus.torusMk_def]

private lemma torusMk_fract {k : ℕ} (x : Fin k → ℝ) :
    UnitAddTorus.torusMk (fun i ↦ Int.fract (x i)) = UnitAddTorus.torusMk x := by
  ext i
  have hz : (((-⌊x i⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).2 ⟨-⌊x i⌋, by simp⟩
  rw [UnitAddTorus.torusMk_apply, UnitAddTorus.torusMk_apply, Int.fract, sub_eq_add_neg,
    ← Int.cast_neg, AddCircle.coe_add, hz, add_zero]

/-- Axis-aligned half-open subcube $\prod_{i=1}^k [c_i / M, (c_i + 1) / M)$ of $[0, 1)^k$ indexed
by $c : \mathrm{Fin}\,k \to \mathrm{Fin}\,M$. -/
noncomputable def gridBox {k : ℕ} (M : ℕ) (c : Fin k → Fin M) : Set (Fin k → ℝ) :=
  NumberTheory.Discrepancy.axisBox (fun i ↦ (c i : ℝ) / (M : ℝ))
    (fun i ↦ ((c i : ℝ) + 1) / (M : ℝ))

/-- Definitional equality for `Real.gridBox`. -/
theorem gridBox_def {k : ℕ} (M : ℕ) (c : Fin k → Fin M) :
    gridBox M c = NumberTheory.Discrepancy.axisBox (fun i ↦ (c i : ℝ) / (M : ℝ))
      (fun i ↦ ((c i : ℝ) + 1) / (M : ℝ)) := rfl

/-- Membership characterization for `Real.gridBox`. -/
@[simp, grind =]
theorem mem_gridBox_iff {k M : ℕ} (c : Fin k → Fin M) (x : Fin k → ℝ) :
    x ∈ gridBox M c ↔
      ∀ i : Fin k, (c i : ℝ) / (M : ℝ) ≤ x i ∧ x i < ((c i : ℝ) + 1) / (M : ℝ) :=
  NumberTheory.Discrepancy.mem_axisBox

/-- Every subcube `Real.gridBox M c` is Borel measurable. -/
theorem measurableSet_gridBox {k M : ℕ} (c : Fin k → Fin M) : MeasurableSet (gridBox M c) :=
  NumberTheory.Discrepancy.measurableSet_axisBox _ _

/-- Every subcube `Real.gridBox M c` is preconnected. -/
theorem isPreconnected_gridBox {k M : ℕ} (c : Fin k → Fin M) : IsPreconnected (gridBox M c) :=
  (convex_pi fun _ _ ↦ convex_Ico _ _).isPreconnected

/-- For $M \ge 1$, each subcube `Real.gridBox M c` is contained in
`PaperLib.MeasureTheory.unitCube k`. -/
theorem gridBox_subset_unitCube {k M : ℕ} (hM : 1 ≤ M) (c : Fin k → Fin M) :
    gridBox M c ⊆ PaperLib.MeasureTheory.unitCube k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  intro x hx; rw [PaperLib.MeasureTheory.mem_unitCube]; intro i
  obtain ⟨hlo, hhi⟩ := (mem_gridBox_iff c x).mp hx i
  exact ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hMpos.le) hlo,
    lt_of_lt_of_le hhi ((div_le_one hMpos).mpr (by exact_mod_cast (c i).isLt))⟩

/-- Distinct subcubes `Real.gridBox M c` are pairwise disjoint. -/
theorem pairwiseDisjoint_gridBox {k M : ℕ} :
    ((Finset.univ : Finset (Fin k → Fin M)) : Set (Fin k → Fin M)).PairwiseDisjoint
      (gridBox (k := k) M) := by
  intro c₁ _ c₂ _ hne; change Disjoint (gridBox M c₁) (gridBox M c₂); rw [Set.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ : ∃ i : Fin k, c₁ i ≠ c₂ i := by by_contra! hall; exact hne (funext hall)
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  obtain ⟨h1lo, h1hi⟩ := (mem_gridBox_iff c₁ x).mp hx₁ i
  obtain ⟨h2lo, h2hi⟩ := (mem_gridBox_iff c₂ x).mp hx₂ i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hlt
  · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((c₁ i : ℕ) : ℝ) + 1 ≤ c₂ i) hM0]
  · linarith [div_le_div_of_nonneg_right (by exact_mod_cast hlt : ((c₂ i : ℕ) : ℝ) + 1 ≤ c₁ i) hM0]

/-- For $M \ge 1$, every point of `PaperLib.MeasureTheory.unitCube k` belongs to some
`Real.gridBox M c`. -/
theorem exists_mem_gridBox_of_mem_unitCube {k M : ℕ} (hM : 1 ≤ M) {x : Fin k → ℝ}
    (hx : x ∈ PaperLib.MeasureTheory.unitCube k) : ∃ c : Fin k → Fin M, x ∈ gridBox M c := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; rw [mem_unitCube] at hx
  let c : Fin k → Fin M := fun i ↦
    ⟨⌊(M : ℝ) * x i⌋₊, (Nat.floor_lt (mul_nonneg hMpos.le (hx i).1)).mpr (by nlinarith [(hx i).2])⟩
  refine ⟨c, (mem_gridBox_iff c x).mpr fun i ↦ ⟨?_, ?_⟩⟩
  · refine (div_le_iff₀ hMpos).mpr ?_
    simpa [c, mul_comm] using Nat.floor_le (mul_nonneg hMpos.le (hx i).1)
  · refine (lt_div_iff₀ hMpos).mpr ?_
    simpa [c, mul_comm] using Nat.lt_floor_add_one ((M : ℝ) * x i)

private lemma biUnion_gridBox_eq_unitCube {k M : ℕ} (hM : 1 ≤ M) :
    (⋃ c : Fin k → Fin M, gridBox M c) = PaperLib.MeasureTheory.unitCube k := by
  ext x; simp only [Set.mem_iUnion]
  exact ⟨fun ⟨c, hc⟩ ↦ gridBox_subset_unitCube hM c hc,
    fun hx ↦ exists_mem_gridBox_of_mem_unitCube hM hx⟩

/-- Two points in the same subcube `Real.gridBox M c` ($M \ge 1$) have $\ell^\infty$-distance at
most $1 / M$. -/
theorem dist_le_inv_of_mem_gridBox {k M : ℕ} (hM : 1 ≤ M) {c : Fin k → Fin M}
    {x y : Fin k → ℝ} (hx : x ∈ gridBox M c) (hy : y ∈ gridBox M c) :
    dist x y ≤ 1 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [dist_pi_le_iff (by positivity)]; intro i
  obtain ⟨hx1, hx2⟩ := (mem_gridBox_iff c x).mp hx i
  obtain ⟨hy1, hy2⟩ := (mem_gridBox_iff c y).mp hy i
  have hdiv : ((c i : ℝ) + 1) / (M : ℝ) - (c i : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by ring
  rw [Real.dist_eq, abs_le]; exact ⟨by linarith, by linarith⟩

/-- For an equidistributed sequence modulo $1$, the empirical frequency of $\{s_n\} \in
\mathrm{gridBox}\,M\,c$ converges to the Lebesgue volume of `Real.gridBox M c`. -/
theorem tendsto_cesaro_gridBox {k M : ℕ} (hM : 1 ≤ M) {s : ℕ → Fin k → ℝ}
    (hs : IsEquidistributedModOneMulti s) (c : Fin k → Fin M) :
    Filter.Tendsto (fun N : ℕ ↦
      (@Finset.filter ℕ (fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ gridBox M c)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card / (N : ℝ))
      Filter.atTop (nhds (MeasureTheory.volume.real (gridBox M c))) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let a := fun i : Fin k ↦ (c i : ℝ) / (M : ℝ); let b := fun i : Fin k ↦ ((c i : ℝ) + 1) / (M : ℝ)
  have hab : ∀ i, a i ≤ b i := fun i ↦ div_le_div_of_nonneg_right (by linarith) hMpos.le
  have hvol : MeasureTheory.volume.real (gridBox M c) = ∏ i : Fin k, (b i - a i) := by
    rw [gridBox_def]; exact NumberTheory.Discrepancy.volume_real_axisBox hab
  rw [hvol]
  refine (hs a b (fun i ↦ div_nonneg (Nat.cast_nonneg _) hMpos.le) hab
    (fun i ↦ (div_le_one hMpos).mpr (by exact_mod_cast (c i).isLt))).congr fun N ↦ ?_
  have hfilt : (Finset.Icc 1 N).filter (fun n ↦
        ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) =
      @Finset.filter ℕ (fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ gridBox M c)
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N) :=
    Finset.filter_congr fun n _ ↦ by simp only [mem_gridBox_iff, a, b]
  rw [hfilt]

/-- Forward direction of the multidimensional Weyl continuous-observable criterion: if
$s : \mathbb{N} \to \mathbb{R}^k$ is equidistributed modulo $1$, then for every continuous function
$F : C((\mathbb{R}/\mathbb{Z})^k, \mathbb{R})$, the Cesàro averages
$N^{-1} \sum_{n=1}^N F(\pi(s_n))$ converge to the Haar integral $\int F$. -/
theorem tendsto_cesaro_continuousMap_of_isEquidistributedModOneMulti {k : ℕ}
    {s : ℕ → Fin k → ℝ} (hs : IsEquidistributedModOneMulti s)
    (F : C(UnitAddTorus (Fin k), ℝ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y)) := by
  classical
  let G := fun x : Fin k → ℝ ↦ F (UnitAddTorus.torusMk x)
  have hG_cont : Continuous G := F.continuous.comp UnitAddTorus.continuous_torusMk
  have huc := (isCompact_univ_pi fun _ : Fin k ↦
    isCompact_Icc (a := (0 : ℝ)) (b := (1 : ℝ))).uniformContinuousOn_of_continuous
      hG_cont.continuousOn
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 4) (by positivity)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    subst h0; linarith [hM_gt, one_div_pos.mpr hδ_pos]
  have hM_inv : 1 / (M : ℝ) < δ := (div_lt_iff₀ (Nat.cast_pos.mpr hM1)).mpr
    (((div_lt_iff₀ hδ_pos).mp hM_gt).trans_eq (mul_comm _ _))
  let x₀ : (Fin k → Fin M) → Fin k → ℝ := fun c i ↦ (c i : ℝ) / (M : ℝ)
  have hbox_close : ∀ c {x}, x ∈ gridBox M c → |G x - G (x₀ c)| < ε / 4 := fun c x hx ↦ by
    simpa only [Real.dist_eq] using hδ x (fun i _ ↦
      ⟨(PaperLib.MeasureTheory.mem_unitCube.mp (gridBox_subset_unitCube hM1 c hx) i).1,
        (PaperLib.MeasureTheory.mem_unitCube.mp (gridBox_subset_unitCube hM1 c hx) i).2.le⟩) (x₀ c)
      (fun i _ ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg M),
        (div_le_one (Nat.cast_pos.mpr hM1)).mpr (by exact_mod_cast (c i).isLt.le)⟩)
      ((dist_le_inv_of_mem_gridBox hM1 hx ((mem_gridBox_iff c (x₀ c)).mpr fun i ↦
        ⟨le_rfl, div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hM1)⟩)).trans_lt hM_inv)
  have hint_c : ∀ c : Fin k → Fin M, MeasureTheory.IntegrableOn G (gridBox M c) := fun c ↦
    hG_cont.continuousOn.integrableOn_Icc.mono_set fun x hx ↦
      ⟨fun i ↦ (PaperLib.MeasureTheory.mem_unitCube.mp (gridBox_subset_unitCube hM1 c hx) i).1,
        fun i ↦ (PaperLib.MeasureTheory.mem_unitCube.mp (gridBox_subset_unitCube hM1 c hx) i).2.le⟩
  have hint_eq : ∫ y : UnitAddTorus (Fin k), F y =
      ∑ c : Fin k → Fin M, ∫ x in gridBox M c, G x := by
    rw [← integral_unitCube_torusMk, ← biUnion_gridBox_eq_unitCube hM1]
    exact MeasureTheory.integral_iUnion_fintype
      (fun c ↦ measurableSet_gridBox c)
      (fun c₁ c₂ hne ↦ pairwiseDisjoint_gridBox (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne)
      hint_c
  let S_int := ∑ c : Fin k → Fin M, G (x₀ c) * MeasureTheory.volume.real (gridBox M c)
  have hint_close : |(∫ y : UnitAddTorus (Fin k), F y) - S_int| ≤ ε / 4 := by
    rw [hint_eq, ← Finset.sum_sub_distrib]
    have hsum_vol : ∑ c : Fin k → Fin M, MeasureTheory.volume.real (gridBox M c) = 1 := by
      rw [← MeasureTheory.measureReal_biUnion_finset pairwiseDisjoint_gridBox
        (fun c _ ↦ measurableSet_gridBox c) (fun c _ ↦
          ((MeasureTheory.measure_mono (gridBox_subset_unitCube hM1 c)).trans_lt
            (by rw [PaperLib.MeasureTheory.volume_unitCube]; exact ENNReal.one_lt_top)).ne),
        show (⋃ c ∈ (Finset.univ : Finset (Fin k → Fin M)), gridBox M c) = ⋃ c, gridBox M c
          from by simp,
        biUnion_gridBox_eq_unitCube hM1, PaperLib.MeasureTheory.volume_real_unitCube]
    calc |∑ c : Fin k → Fin M, ((∫ x in gridBox M c, G x) - G (x₀ c) *
          MeasureTheory.volume.real (gridBox M c))|
        ≤ ∑ c : Fin k → Fin M, |(∫ x in gridBox M c, G x) - G (x₀ c) *
          MeasureTheory.volume.real (gridBox M c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin k → Fin M, (ε / 4) * MeasureTheory.volume.real (gridBox M c) :=
          Finset.sum_le_sum fun c _ ↦ by
            have hv : MeasureTheory.volume (gridBox M c) < ⊤ :=
              (MeasureTheory.measure_mono (gridBox_subset_unitCube hM1 c)).trans_lt
                (by rw [PaperLib.MeasureTheory.volume_unitCube]; exact ENNReal.one_lt_top)
            rw [mul_comm (G (x₀ c)), ← smul_eq_mul, ← MeasureTheory.setIntegral_const (G (x₀ c)),
              ← MeasureTheory.integral_sub (hint_c c) (MeasureTheory.integrableOn_const hv.ne),
              ← Real.norm_eq_abs]
            exact MeasureTheory.norm_setIntegral_le_of_norm_le_const hv fun x hx ↦ by
              simpa only [Real.norm_eq_abs] using (hbox_close c hx).le
      _ = ε / 4 := by rw [← Finset.mul_sum, hsum_vol, mul_one]
  let emp := fun N : ℕ ↦ ∑ c : Fin k → Fin M, G (x₀ c) *
    ((@Finset.filter ℕ (fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ gridBox M c)
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 N)).card / (N : ℝ))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_finsetSum Finset.univ fun c _ ↦
    (tendsto_cesaro_gridBox hM1 hs c).const_mul (G (x₀ c))) (ε / 4) (by positivity)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hN)
  have hemp_close : |emp N - S_int| < ε / 4 := by
    simpa only [Real.dist_eq] using hN₀ N (le_of_max_le_left hN)
  let P (c : Fin k → Fin M) :=
    (Finset.Icc 1 N).filter fun n ↦ (fun i ↦ Int.fract (s n i)) ∈ gridBox M c
  have hP_disj :
      ((Finset.univ : Finset (Fin k → Fin M)) : Set (Fin k → Fin M)).PairwiseDisjoint P := by
    intro c₁ _ c₂ _ hne; change Disjoint (P c₁) (P c₂); rw [Finset.disjoint_left]; intro n hn₁ hn₂
    exact Set.disjoint_left.mp (pairwiseDisjoint_gridBox (Finset.mem_univ c₁)
      (Finset.mem_univ c₂) hne) (Finset.mem_filter.mp hn₁).2 (Finset.mem_filter.mp hn₂).2
  have hP_union : Finset.univ.biUnion P = Finset.Icc 1 N := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, P]
    exact ⟨fun ⟨_, hn, _⟩ ↦ hn, fun hn ↦ by
      obtain ⟨c, hc⟩ := exists_mem_gridBox_of_mem_unitCube hM1
        (PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
      exact ⟨c, hn, hc⟩⟩
  have hsplit : ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) =
      ∑ c : Fin k → Fin M, ∑ n ∈ P c, G (fun i ↦ Int.fract (s n i)) := by
    rw [Finset.sum_congr rfl fun n _ ↦ show F (UnitAddTorus.torusMk (s n)) =
        G (fun i ↦ Int.fract (s n i)) from by simp only [G, torusMk_fract],
      ← hP_union, Finset.sum_biUnion hP_disj]
  have hemp_eq : emp N = (N : ℝ)⁻¹ * ∑ c : Fin k → Fin M, ∑ n ∈ P c, G (x₀ c) := by
    simp only [emp, P, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hsum_close :
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) - emp N| ≤ ε / 4 := by
    rw [hsplit, hemp_eq, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le),
      ← Finset.sum_sub_distrib]
    have hinner : ∑ c : Fin k → Fin M,
        |(∑ n ∈ P c, G (fun i ↦ Int.fract (s n i))) - (∑ n ∈ P c, G (x₀ c))| ≤
        (N : ℝ) * (ε / 4) := by
      calc ∑ c : Fin k → Fin M,
          |(∑ n ∈ P c, G (fun i ↦ Int.fract (s n i))) - (∑ n ∈ P c, G (x₀ c))|
          ≤ ∑ c : Fin k → Fin M, ∑ _n ∈ P c, (ε / 4) := by
            refine Finset.sum_le_sum fun c _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun n hn ↦ (hbox_close c (Finset.mem_filter.mp hn).2).le)
        _ = (N : ℝ) * (ε / 4) := by
            rw [← Finset.sum_biUnion hP_disj, hP_union, Finset.sum_const, Nat.card_Icc,
              Nat.add_sub_cancel, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hinner)
      (inv_nonneg.mpr hNpos.le)).trans_eq (inv_mul_cancel_left₀ hNpos.ne' _)
  rw [Real.dist_eq, show (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) -
      ∫ y : UnitAddTorus (Fin k), F y =
      ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) - emp N) +
      (emp N - S_int) - ((∫ y : UnitAddTorus (Fin k), F y) - S_int) by ring]
  have h1 := abs_add_le
    ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) - emp N) (emp N - S_int)
  have h2 := abs_sub
    ((N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)) - emp N + (emp N - S_int))
    ((∫ y : UnitAddTorus (Fin k), F y) - S_int)
  linarith [h1, h2, hsum_close, hemp_close, hint_close]

/-- Complex continuous-observable forward direction of the multidimensional Weyl criterion: if
$s : \mathbb{N} \to \mathbb{R}^k$ is equidistributed modulo $1$, then for every
$F : C((\mathbb{R}/\mathbb{Z})^k, \mathbb{C})$, $N^{-1} \sum_{n=1}^N F(\pi(s_n)) \to \int F$. -/
theorem tendsto_cesaro_continuousMap_complex_of_isEquidistributedModOneMulti {k : ℕ}
    {s : ℕ → Fin k → ℝ} (hs : IsEquidistributedModOneMulti s)
    (F : C(UnitAddTorus (Fin k), ℂ)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y)) := by
  let Fre : C(UnitAddTorus (Fin k), ℝ) :=
    ⟨fun y ↦ (F y).re, Complex.continuous_re.comp F.continuous⟩
  let Fim : C(UnitAddTorus (Fin k), ℝ) :=
    ⟨fun y ↦ (F y).im, Complex.continuous_im.comp F.continuous⟩
  have hF_int : MeasureTheory.Integrable (fun y : UnitAddTorus (Fin k) ↦ F y) :=
    F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint_eq : ∫ y : UnitAddTorus (Fin k), F y =
      ((∫ y : UnitAddTorus (Fin k), Fre y : ℝ) : ℂ) +
        Complex.I * ((∫ y : UnitAddTorus (Fin k), Fim y : ℝ) : ℂ) := by
    have hre : ∫ y : UnitAddTorus (Fin k), Fre y = (∫ y : UnitAddTorus (Fin k), F y).re := by
      simpa [Fre] using Complex.reCLM.integral_comp_comm hF_int
    have him : ∫ y : UnitAddTorus (Fin k), Fim y = (∫ y : UnitAddTorus (Fin k), F y).im := by
      simpa [Fim] using Complex.imCLM.integral_comp_comm hF_int
    rw [hre, him, mul_comm Complex.I _]
    exact (Complex.re_add_im _).symm
  rw [hint_eq]
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cesaro_continuousMap_of_isEquidistributedModOneMulti hs Fre)).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cesaro_continuousMap_of_isEquidistributedModOneMulti hs Fim)).const_mul
      Complex.I)).congr fun N ↦ by apply Complex.ext <;> simp [Fre, Fim]

private noncomputable def periodicTent (c r δ x : ℝ) : ℝ :=
  max 0 (min 1 ((r + δ - distInt (x - c)) / δ))

private lemma continuous_periodicTent (c r δ : ℝ) : Continuous (periodicTent c r δ) :=
  continuous_const.max (continuous_const.min
    ((continuous_const.sub (continuous_distInt.comp (continuous_id.sub continuous_const))).div_const
      δ))

private lemma periodic_periodicTent (c r δ : ℝ) : Function.Periodic (periodicTent c r δ) 1 :=
  fun x ↦ by simp only [periodicTent, show x + 1 - c = (x - c) + 1 by ring, distInt_add_one]

private lemma periodicTent_bounds (c r δ x : ℝ) :
    0 ≤ periodicTent c r δ x ∧ periodicTent c r δ x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) : distInt u = |u| := by
  refine le_antisymm (distInt_le_abs u) ?_
  obtain ⟨m, hm⟩ := exists_int_distInt_eq u; rw [hm]
  rcases le_or_gt m (-1) with hm1 | hm1
  · have hmR : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
    exact hu.trans ((le_abs_self _).trans' (by linarith [(abs_le.mp hu).1]))
  · rcases le_or_gt 1 m with hm2 | hm2
    · have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      exact hu.trans ((neg_le_abs _).trans' (by linarith [(abs_le.mp hu).2]))
    · have hm0 : m = 0 := by omega
      subst hm0; simp

private lemma periodicTent_eq_one_of_abs_le {c r δ x : ℝ} (hδ : 0 < δ) (h : |x - c| ≤ r) :
    periodicTent c r δ x = 1 := by
  have h1 : 1 ≤ (r + δ - distInt (x - c)) / δ :=
    (one_le_div hδ).mpr (by linarith [(distInt_le_abs (x - c)).trans h])
  simp [periodicTent, min_eq_left h1]

private lemma periodicTent_eq_zero_of_abs_ge {c r δ x : ℝ} (hδ : 0 < δ) (_hrδ : r + δ ≤ 1 / 2)
    (hx1 : |x - c| ≤ 1 / 2) (hx2 : r + δ ≤ |x - c|) : periodicTent c r δ x = 0 := by
  have hdist := distInt_eq_abs_of_abs_le_half hx1
  have h0 : (r + δ - distInt (x - c)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [periodicTent, min_eq_right (h0.trans zero_le_one), h0]

private lemma periodicTent_intervalIntegral_bounds {c r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hrδ : r + δ < 1 / 2) : 2 * r ≤ ∫ x in (0 : ℝ)..1, periodicTent c r δ x ∧
      ∫ x in (0 : ℝ)..1, periodicTent c r δ x ≤ 2 * (r + δ) := by
  have hshift : ∫ x in (0 : ℝ)..1, periodicTent c r δ x =
      ∫ x in (c - 1 / 2)..(c + 1 / 2), periodicTent c r δ x := by
    simpa only [zero_add, show c - 1 / 2 + 1 = c + 1 / 2 by ring] using
      (periodic_periodicTent c r δ).intervalIntegral_add_eq 0 (c - 1 / 2)
  have hint (a b : ℝ) : IntervalIntegrable (periodicTent c r δ) MeasureTheory.volume a b :=
    (continuous_periodicTent c r δ).intervalIntegrable a b
  rw [hshift]; refine ⟨?_, ?_⟩
  · have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (c - 1 / 2) (c - r)) (hint (c - r) (c + 1 / 2))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (c - r) (c + r)) (hint (c + r) (c + 1 / 2))).symm
    have h1 : 0 ≤ ∫ x in (c - 1 / 2)..(c - r), periodicTent c r δ x :=
      intervalIntegral.integral_nonneg (by linarith : c - 1 / 2 ≤ c - r)
        fun x _ ↦ (periodicTent_bounds c r δ x).1
    have h3 : 0 ≤ ∫ x in (c + r)..(c + 1 / 2), periodicTent c r δ x :=
      intervalIntegral.integral_nonneg (by linarith : c + r ≤ c + 1 / 2)
        fun x _ ↦ (periodicTent_bounds c r δ x).1
    have h2 : ∫ x in (c - r)..(c + r), periodicTent c r δ x = 2 * r :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact periodicTent_eq_one_of_abs_le hδ
          (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans
        (by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring)
    linarith
  · have hs1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (c - 1 / 2) (c - (r + δ))) (hint (c - (r + δ)) (c + 1 / 2))).symm
    have hs2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint (c - (r + δ)) (c + (r + δ))) (hint (c + (r + δ)) (c + 1 / 2))).symm
    have h1 : ∫ x in (c - 1 / 2)..(c - (r + δ)), periodicTent c r δ x = 0 :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact periodicTent_eq_zero_of_abs_ge hδ hrδ.le (abs_le.mpr ⟨by linarith [hx.1],
          by linarith [hx.2]⟩) (le_abs.mpr (Or.inr (by linarith [hx.2])))).trans
        intervalIntegral.integral_zero
    have h3 : ∫ x in (c + (r + δ))..(c + 1 / 2), periodicTent c r δ x = 0 :=
      (intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact periodicTent_eq_zero_of_abs_ge hδ hrδ.le (abs_le.mpr ⟨by linarith [hx.1],
          by linarith [hx.2]⟩) (le_abs.mpr (Or.inl (by linarith [hx.1])))).trans
        intervalIntegral.integral_zero
    have h2 := intervalIntegral.integral_mono_on (by linarith : c - (r + δ) ≤ c + (r + δ))
      (hint _ _) intervalIntegrable_const fun x _ ↦ (periodicTent_bounds c r δ x).2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h2; linarith

private noncomputable def coordBoxTent (a b r δ : ℝ) : C(UnitAddCircle, ℝ) :=
  if b - a < 1 then
    ⟨(periodic_periodicTent ((a + b) / 2) r δ).lift,
      continuous_coinduced_dom.mpr (continuous_periodicTent _ _ _)⟩
  else 1

private lemma coordBoxTent_coe (a b r δ x : ℝ) (h1 : b - a < 1) :
    coordBoxTent a b r δ (x : UnitAddCircle) = periodicTent ((a + b) / 2) r δ x := by
  simp [coordBoxTent, h1]

private lemma integral_coordBoxTent_eq {a b r δ : ℝ} (h1 : b - a < 1) :
    (∀ t, 0 ≤ coordBoxTent a b r δ t ∧ coordBoxTent a b r δ t ≤ 1) ∧
      ∫ t : UnitAddCircle, coordBoxTent a b r δ t =
        ∫ x in (0 : ℝ)..1, periodicTent ((a + b) / 2) r δ x := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t; rw [coordBoxTent_coe a b r δ u h1]
    exact periodicTent_bounds _ _ _ _
  · rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
    exact intervalIntegral.integral_congr fun x _ ↦ coordBoxTent_coe a b r δ x h1

private lemma coordBoxTent_lower_bounds {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hδ : 0 < δ)
    (hδ1 : b - a < 1 → 4 * δ < b - a ∧ 4 * δ < 1 - (b - a)) :
    let ψ := coordBoxTent a b ((b - a) / 2 - 2 * δ) δ
    (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      0 ≤ ∫ t : UnitAddCircle, ψ t ∧ ∫ t : UnitAddCircle, ψ t ≤ b - a ∧
      (b - a) - 4 * δ ≤ ∫ t : UnitAddCircle, ψ t := by
  intro ψ
  by_cases h1 : b - a < 1
  · obtain ⟨h_ab, h_1ab⟩ := hδ1 h1
    obtain ⟨hbnd, hint⟩ := integral_coordBoxTent_eq (r := (b - a) / 2 - 2 * δ) (δ := δ) h1
    obtain ⟨hlo, hhi⟩ := periodicTent_intervalIntegral_bounds (c := (a + b) / 2)
      (r := (b - a) / 2 - 2 * δ) (δ := δ) (by linarith) hδ (by linarith)
    refine ⟨hbnd, ?_, by linarith, by linarith⟩
    rw [hint]; exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦
      (periodicTent_bounds _ _ _ _).1
  · have heq1 : b - a = 1 := le_antisymm (by linarith) (not_lt.mp h1)
    have hψ : ψ = 1 := by simp [ψ, coordBoxTent, h1]
    have hint1 : ∫ t : UnitAddCircle, ψ t = 1 := by simp [hψ]
    rw [hint1, heq1]
    exact ⟨fun t ↦ by simp [hψ], zero_le_one, le_rfl, by linarith⟩

private lemma coordBoxTent_upper_bounds {a b δ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hδ : 0 < δ) (hδ1 : b - a < 1 → 4 * δ < 1 - (b - a)) :
    let ψ := coordBoxTent a b ((b - a) / 2) δ
    (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      b - a ≤ ∫ t : UnitAddCircle, ψ t ∧ ∫ t : UnitAddCircle, ψ t ≤ 1 ∧
      ∫ t : UnitAddCircle, ψ t ≤ (b - a) + 2 * δ := by
  intro ψ
  by_cases h1 : b - a < 1
  · have h_1ab := hδ1 h1
    obtain ⟨hbnd, hint⟩ := integral_coordBoxTent_eq (r := (b - a) / 2) (δ := δ) h1
    obtain ⟨hlo, hhi⟩ := periodicTent_intervalIntegral_bounds (c := (a + b) / 2)
      (r := (b - a) / 2) (δ := δ) (by linarith) hδ (by linarith)
    have hle1 : ∫ t : UnitAddCircle, ψ t ≤ 1 := by
      simpa using MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun t ↦ (hbnd t).1)
        (MeasureTheory.integrable_const (μ := MeasureTheory.volume) (1 : ℝ))
        (Filter.Eventually.of_forall fun t ↦ (hbnd t).2)
    exact ⟨hbnd, by linarith, hle1, by linarith⟩
  · have heq1 : b - a = 1 := le_antisymm (by linarith) (not_lt.mp h1)
    have hψ : ψ = 1 := by simp [ψ, coordBoxTent, h1]
    have hint1 : ∫ t : UnitAddCircle, ψ t = 1 := by simp [hψ]
    rw [hint1, heq1]
    exact ⟨fun t ↦ by simp [hψ], le_rfl, le_rfl, by linarith⟩

private lemma mem_Ico_of_innerTent_pos {a b δ x : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hδ : 0 < δ)
    (hpos : 0 < periodicTent ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ x) : a ≤ x ∧ x < b := by
  have hlt : distInt (x - (a + b) / 2) < (b - a) / 2 - δ := by
    by_contra! hge
    have hle : (((b - a) / 2 - 2 * δ) + δ - distInt (x - (a + b) / 2)) / δ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have h0 : periodicTent ((a + b) / 2) ((b - a) / 2 - 2 * δ) δ x = 0 := by
      simp [periodicTent, min_eq_right (hle.trans zero_le_one), hle]
    linarith
  obtain ⟨m, hm⟩ := exists_int_distInt_eq (x - (a + b) / 2); rw [hm] at hlt
  have hm0 : m = 0 := by
    rcases le_or_gt m (-1) with hm1 | hm1
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
      linarith [(abs_lt.mp hlt).2]
    · rcases le_or_gt 1 m with hm2 | hm2
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith [(abs_lt.mp hlt).1]
      · omega
  subst hm0; simp only [Int.cast_zero, sub_zero, abs_lt] at hlt
  exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩

private lemma prod_sub_prod_le_sum_sub {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hab : ∀ i ∈ s, a i ≤ b i) (hb : ∀ i ∈ s, b i ≤ 1) :
    ∏ i ∈ s, b i - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (b i - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_s := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hab_s := fun j hj ↦ hab j (Finset.mem_insert_of_mem hj)
    have hb_s := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    nlinarith [Finset.prod_le_one₀ (fun j hj ↦ (ha_s j hj).trans (hab_s j hj)) hb_s,
      Finset.prod_le_prod₀ ha_s hab_s, ha i (Finset.mem_insert_self i s),
      hab i (Finset.mem_insert_self i s), hb i (Finset.mem_insert_self i s), ih ha_s hab_s hb_s]

private lemma isEquidistributedModOneMulti_of_forall_continuousMap_aux {k : ℕ}
    {s : ℕ → Fin k → ℝ}
    (hF : ∀ F : C(UnitAddTorus (Fin k), ℝ),
      Filter.Tendsto
        (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
        Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y)))
    {a b : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i < b i) (hb : ∀ i, b i ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦
          ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) /
        (N : ℝ))
      Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) := by
  classical
  by_cases hk0 : k = 0
  · subst hk0; simp only [Finset.univ_eq_empty, Finset.prod_empty, IsEmpty.forall_iff,
      Finset.filter_true, Nat.card_Icc, Nat.add_sub_cancel]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    exact (div_self (Nat.cast_ne_zero.mpr hN.ne')).symm
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
  rw [Metric.tendsto_atTop]; intro ε hε
  let gapSet := Finset.univ.filter fun i : Fin k ↦ b i - a i < 1
  let δ₀ := min (ε / (8 * (k : ℝ))) (if hne : gapSet.Nonempty then
    gapSet.inf' hne (fun i ↦ min ((b i - a i) / 5) ((1 - (b i - a i)) / 5)) else 1)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]; intro i hi; have h1 := (Finset.mem_filter.mp hi).2
      have h0 := sub_pos.mpr (hab i); exact lt_min (by linarith) (by linarith)
    · exact zero_lt_one)
  have hδ_bound : ∀ i : Fin k, b i - a i < 1 →
      4 * δ₀ < b i - a i ∧ 4 * δ₀ < 1 - (b i - a i) := fun i hi ↦ by
    have hmem : i ∈ gapSet := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    have hle : δ₀ ≤ min ((b i - a i) / 5) ((1 - (b i - a i)) / 5) := by
      refine (min_le_right _ _).trans ?_
      split_ifs with hne
      · exact Finset.inf'_le _ hmem
      · exact (hne ⟨i, hmem⟩).elim
    exact ⟨by linarith [le_trans hle (min_le_left _ _), sub_pos.mpr (hab i)],
      by linarith [le_trans hle (min_le_right _ _)]⟩
  let ψin : Fin k → C(UnitAddCircle, ℝ) := fun i ↦
    coordBoxTent (a i) (b i) ((b i - a i) / 2 - 2 * δ₀) δ₀
  let ψout : Fin k → C(UnitAddCircle, ℝ) := fun i ↦
    coordBoxTent (a i) (b i) ((b i - a i) / 2) δ₀
  let Φin : C(UnitAddTorus (Fin k), ℝ) := ⟨fun y ↦ ∏ i : Fin k, ψin i (y i),
    continuous_finsetProd _ fun i _ ↦ (ψin i).continuous.comp (continuous_apply i)⟩
  let Φout : C(UnitAddTorus (Fin k), ℝ) := ⟨fun y ↦ ∏ i : Fin k, ψout i (y i),
    continuous_finsetProd _ fun i _ ↦ (ψout i).continuous.comp (continuous_apply i)⟩
  have hψin_b := fun i ↦ coordBoxTent_lower_bounds (ha i) (hb i) hδ₀_pos (hδ_bound i)
  have hψout_b := fun i ↦
    coordBoxTent_upper_bounds (ha i) (hab i) (hb i) hδ₀_pos (fun h1 ↦ (hδ_bound i h1).2)
  have hΦ_int : ∀ ψ : Fin k → C(UnitAddCircle, ℝ), (∫ y : UnitAddTorus (Fin k),
      ∏ i : Fin k, ψ i (y i)) = ∏ i : Fin k, ∫ t : UnitAddCircle, ψ i t := fun ψ ↦
    MeasureTheory.integral_fintype_prod_volume_eq_prod (fun i t ↦ ψ i t)
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  have hprod_in_close : (∏ i : Fin k, (b i - a i)) - (∫ y : UnitAddTorus (Fin k), Φin y) ≤
      ε / 2 := by
    rw [show ∫ y : UnitAddTorus (Fin k), Φin y = ∏ i : Fin k, ∫ t, ψin i t from hΦ_int ψin]
    refine (prod_sub_prod_le_sum_sub Finset.univ (fun i _ ↦ (hψin_b i).2.1)
      (fun i _ ↦ (hψin_b i).2.2.1) (fun i _ ↦ by linarith [ha i, hb i])).trans ?_
    calc ∑ i : Fin k, ((b i - a i) - ∫ t : UnitAddCircle, ψin i t)
        ≤ ∑ _i : Fin k, 4 * δ₀ := Finset.sum_le_sum fun i _ ↦ by linarith [(hψin_b i).2.2.2]
      _ ≤ 4 * (k : ℝ) * (ε / (8 * (k : ℝ))) := by
          have hk0R : (0 : ℝ) ≤ 4 * (k : ℝ) := by positivity
          calc ∑ _i : Fin k, 4 * δ₀ = 4 * (k : ℝ) * δ₀ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
            _ ≤ 4 * (k : ℝ) * (ε / (8 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hk0R
      _ = ε / 2 := by field_simp [hkR]; ring
  have hprod_out_close :
      (∫ y : UnitAddTorus (Fin k), Φout y) - (∏ i : Fin k, (b i - a i)) ≤ ε / 2 := by
    rw [show ∫ y : UnitAddTorus (Fin k), Φout y = ∏ i : Fin k, ∫ t, ψout i t from hΦ_int ψout]
    refine (prod_sub_prod_le_sum_sub Finset.univ (fun i _ ↦ sub_nonneg.mpr (hab i).le)
      (fun i _ ↦ (hψout_b i).2.1) (fun i _ ↦ (hψout_b i).2.2.1)).trans ?_
    calc ∑ i : Fin k, ((∫ t : UnitAddCircle, ψout i t) - (b i - a i))
        ≤ ∑ _i : Fin k, 2 * δ₀ := Finset.sum_le_sum fun i _ ↦ by linarith [(hψout_b i).2.2.2]
      _ ≤ 2 * (k : ℝ) * (ε / (8 * (k : ℝ))) := by
          have hk0R : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
          calc ∑ _i : Fin k, 2 * δ₀ = 2 * (k : ℝ) * δ₀ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
            _ ≤ 2 * (k : ℝ) * (ε / (8 * (k : ℝ))) :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hk0R
      _ ≤ ε / 2 := by rw [show 2 * (k : ℝ) * (ε / (8 * (k : ℝ))) = ε / 4 by field_simp [hkR]; ring]
                      linarith
  have hpt_in : ∀ n : ℕ, Φin (UnitAddTorus.torusMk (s n)) ≤
      (if ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i then (1 : ℝ) else 0) := by
    intro n; split_ifs with hmem
    · change ∏ i : Fin k, ψin i (UnitAddTorus.torusMk (s n) i) ≤ 1
      exact Finset.prod_le_one₀ (fun i _ ↦ ((hψin_b i).1 _).1) (fun i _ ↦ ((hψin_b i).1 _).2)
    · push Not at hmem; rcases hmem with ⟨i₀, hi₀⟩
      have h1 : b i₀ - a i₀ < 1 := by
        by_contra! hge; have hba : b i₀ - a i₀ = 1 := le_antisymm (by linarith [ha i₀, hb i₀]) hge
        exact (hi₀ ((by linarith [ha i₀, hb i₀, hba] : a i₀ = 0) ▸ Int.fract_nonneg _)).not_gt
          ((by linarith [ha i₀, hb i₀, hba] : b i₀ = 1) ▸ Int.fract_lt_one _)
      have hz : ψin i₀ (UnitAddTorus.torusMk (s n) i₀) = 0 := by
        rw [show UnitAddTorus.torusMk (s n) i₀ = ((Int.fract (s n i₀) : ℝ) : UnitAddCircle) from by
            rw [← torusMk_fract (s n), UnitAddTorus.torusMk_apply],
          show ψin i₀ = coordBoxTent (a i₀) (b i₀) ((b i₀ - a i₀) / 2 - 2 * δ₀) δ₀ from rfl,
          coordBoxTent_coe _ _ _ _ _ h1]
        by_contra hne
        have hbox := mem_Ico_of_innerTent_pos (ha i₀) (hb i₀) (Int.fract_nonneg _)
          (Int.fract_lt_one _) hδ₀_pos (lt_of_le_of_ne ((periodicTent_bounds _ _ _ _).1)
            (Ne.symm hne))
        exact hbox.2.not_ge (hi₀ hbox.1)
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) hz).le
  have hpt_out : ∀ n : ℕ,
      (if ∀ i : Fin k, a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i then (1 : ℝ) else 0) ≤
        Φout (UnitAddTorus.torusMk (s n)) := fun n ↦ by
    split_ifs with hmem
    · change 1 ≤ ∏ i : Fin k, ψout i (UnitAddTorus.torusMk (s n) i)
      rw [Finset.prod_eq_one fun i _ ↦ by
        by_cases h1 : b i - a i < 1
        · rw [show UnitAddTorus.torusMk (s n) i = ((Int.fract (s n i) : ℝ) : UnitAddCircle) from by
              rw [← torusMk_fract (s n), UnitAddTorus.torusMk_apply],
            show ψout i = coordBoxTent (a i) (b i) ((b i - a i) / 2) δ₀ from rfl,
            coordBoxTent_coe _ _ _ _ _ h1]
          exact periodicTent_eq_one_of_abs_le hδ₀_pos
            (abs_le.mpr ⟨by linarith [(hmem i).1], by linarith [(hmem i).2]⟩)
        · simp [ψout, coordBoxTent, h1]]
    · change 0 ≤ ∏ i : Fin k, ψout i (UnitAddTorus.torusMk (s n) i)
      exact Finset.prod_nonneg fun i _ ↦ ((hψout_b i).1 _).1
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hF Φin) (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hF Φout) (ε / 2) (by positivity)
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hN)
  have h_in_N := hN₁ N ((le_max_left N₁ N₂).trans (le_of_max_le_left hN))
  have h_out_N := hN₂ N ((le_max_right N₁ N₂).trans (le_of_max_le_left hN))
  rw [Real.dist_eq] at h_in_N h_out_N ⊢
  have hcard_eq : (((Finset.Icc 1 N).filter fun n ↦ ∀ i : Fin k,
      a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i).card : ℝ) / (N : ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (if ∀ i : Fin k,
        a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i then (1 : ℝ) else 0) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_comm, div_eq_mul_inv]
  have hs1 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.Icc 1 N) fun n _ ↦ hpt_in n) (inv_nonneg.mpr hNpos.le)
  have hs2 := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.Icc 1 N) fun n _ ↦ hpt_out n) (inv_nonneg.mpr hNpos.le)
  rw [hcard_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp h_in_N).1, hs1, hprod_in_close],
    by linarith [(abs_lt.mp h_out_N).2, hs2, hprod_out_close]⟩

/-- Converse of the multidimensional Weyl continuous-observable criterion: if Cesàro averages
$N^{-1} \sum_{n=1}^N F(\pi(s_n))$ converge to $\int F$ for all $F \in C((\mathbb{R}/\mathbb{Z})^k,
\mathbb{R})$, then $s$ is equidistributed modulo $1$ in $\mathbb{R}^k$. -/
theorem isEquidistributedModOneMulti_of_forall_continuousMap {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hF : ∀ F : C(UnitAddTorus (Fin k), ℝ), Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y))) : IsEquidistributedModOneMulti s := by
  intro a b ha hab hb
  by_cases hlt : ∀ i : Fin k, a i < b i
  · exact isEquidistributedModOneMulti_of_forall_continuousMap_aux hF ha hlt hb
  · push Not at hlt; rcases hlt with ⟨i₀, hi₀⟩
    have heq : a i₀ = b i₀ := le_antisymm (hab i₀) hi₀
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith)]
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hfilt : (Finset.Icc 1 N).filter (fun n ↦ ∀ i : Fin k,
        a i ≤ Int.fract (s n i) ∧ Int.fract (s n i) < b i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n _ h; linarith [h i₀]
    simp [hfilt]

/-- Continuous real-observable equivalence for multidimensional equidistribution modulo $1$. -/
theorem isEquidistributedModOneMulti_iff_forall_continuousMap {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔ ∀ F : C(UnitAddTorus (Fin k), ℝ), Filter.Tendsto
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y)) :=
  ⟨fun hs F ↦ tendsto_cesaro_continuousMap_of_isEquidistributedModOneMulti hs F,
    isEquidistributedModOneMulti_of_forall_continuousMap⟩

/-- Continuous complex-observable equivalence for multidimensional equidistribution modulo $1$. -/
theorem isEquidistributedModOneMulti_iff_forall_continuousMap_complex {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔ ∀ F : C(UnitAddTorus (Fin k), ℂ), Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), F y)) := by
  refine ⟨fun hs F ↦ tendsto_cesaro_continuousMap_complex_of_isEquidistributedModOneMulti hs F,
    fun hC ↦ isEquidistributedModOneMulti_of_forall_continuousMap fun F ↦ ?_⟩
  let Fc : C(UnitAddTorus (Fin k), ℂ) :=
    ⟨fun y ↦ (F y : ℂ), Complex.continuous_ofReal.comp F.continuous⟩
  have hlim := Complex.continuous_re.continuousAt.tendsto.comp (hC Fc)
  have hint : (∫ y : UnitAddTorus (Fin k), Fc y).re = ∫ y : UnitAddTorus (Fin k), F y := by
    have hofReal : ∫ y : UnitAddTorus (Fin k), Fc y = ((∫ y, F y : ℝ) : ℂ) := by
      simpa [Fc] using Complex.ofRealCLM.integral_comp_comm
        (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [hofReal, Complex.ofReal_re]
  rw [hint] at hlim; exact hlim.congr fun N ↦ by simp [Fc]

private lemma tendsto_cesaro_span_mFourier_of_forall {k : ℕ} {s : ℕ → Fin k → ℝ}
    (hmf : ∀ h : Fin k → ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds 0)) {P : C(UnitAddTorus (Fin k), ℂ)}
    (hP : P ∈ Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin k)))) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ *
      ∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds (∫ y : UnitAddTorus (Fin k), P y)) := by
  have hint_fn : ∀ f : C(UnitAddTorus (Fin k), ℂ),
      MeasureTheory.Integrable (fun y : UnitAddTorus (Fin k) ↦ f y) := fun f ↦
    f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨h, rfl⟩; rw [TauCeti.UnitAddTorus.integral_mFourier]
    by_cases hh : h = 0
    · subst hh; simp only [↓reduceIte, UnitAddTorus.mFourier_zero, one_apply,
        Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
      refine tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_gt_atTop 0] with N hN
        exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')).symm)
    · simp only [hh, ↓reduceIte]; exact hmf h hh
  | zero => simp
  | add f g _ _ ihf ihg =>
    simp only [add_apply, Finset.sum_add_distrib, mul_add,
      MeasureTheory.integral_add (hint_fn f) (hint_fn g)]; exact ihf.add ihg
  | smul c f _ ihf =>
    have h_int : (∫ y : UnitAddTorus (Fin k), (c • f) y) = c * ∫ y, f y := by
      simpa only [smul_apply, smul_eq_mul] using
        MeasureTheory.integral_const_mul c (fun y : UnitAddTorus (Fin k) ↦ f y)
    rw [h_int]; refine (ihf.const_mul c).congr fun N ↦ ?_
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

/-- **Multidimensional Weyl character criterion**: a sequence $s : \mathbb{N} \to \mathbb{R}^k$ is
equidistributed modulo $1$ if and only if for every nonzero integer frequency vector
$h : \mathrm{Fin}\,k \to \mathbb{Z}$, the character averages
$N^{-1} \sum_{n=1}^N \chi_h(\pi(s_n))$ converge to $0$ as $N \to \infty$. -/
theorem isEquidistributedModOneMulti_iff_forall_mFourier {k : ℕ} (s : ℕ → Fin k → ℝ) :
    IsEquidistributedModOneMulti s ↔ ∀ h : Fin k → ℤ, h ≠ 0 → Filter.Tendsto (fun N : ℕ ↦
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, UnitAddTorus.mFourier h (UnitAddTorus.torusMk (s n)))
      Filter.atTop (nhds 0) := by
  refine ⟨fun hs h hh ↦ ?_, fun hmf ↦ ?_⟩
  · have hlim := tendsto_cesaro_continuousMap_complex_of_isEquidistributedModOneMulti hs
      (UnitAddTorus.mFourier h)
    rw [TauCeti.UnitAddTorus.integral_mFourier] at hlim
    simpa [hh] using hlim
  · rw [isEquidistributedModOneMulti_iff_forall_continuousMap_complex]; intro F
    rw [Metric.tendsto_atTop]; intro ε hε
    have hcl : F ∈
        (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin k)))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourier_closure_eq_top]
      exact Submodule.mem_top
    have hcl' : F ∈ closure ((Submodule.span ℂ
        (Set.range (UnitAddTorus.mFourier (d := Fin k))) : Submodule ℂ _) :
          Set C(UnitAddTorus (Fin k), ℂ)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hcl
    obtain ⟨P, hP_mem, hFP⟩ := Metric.mem_closure_iff.mp hcl' (ε / 3) (by positivity)
    rw [dist_eq_norm] at hFP
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_cesaro_span_mFourier_of_forall hmf hP_mem) (ε / 3) (by positivity)
    refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hN)
    have hP_N : ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) -
        ∫ y : UnitAddTorus (Fin k), P y‖ < ε / 3 := by
      simpa [dist_eq_norm] using hN₀ N (le_of_max_le_left hN)
    have h1 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n))‖ ≤
        ‖F - P‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
        (F - P).norm_coe_le_norm _).trans_eq (by simp))) (by positivity)).trans_eq
        (inv_mul_cancel_left₀ hNpos.ne' _)
    have h2 : ‖∫ y : UnitAddTorus (Fin k), (F - P) y‖ ≤ ‖F - P‖ := by
      simpa only [MeasureTheory.probReal_univ, mul_one] using
        MeasureTheory.norm_integral_le_of_norm_le_const
          (μ := (MeasureTheory.volume : MeasureTheory.Measure (UnitAddTorus (Fin k))))
          (C := ‖F - P‖) (Filter.Eventually.of_forall fun y ↦ (F - P).norm_coe_le_norm y)
    have he1 : (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n)) =
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n))) -
        (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) := by
      simp only [sub_apply, Finset.sum_sub_distrib, mul_sub]
    have hint_f (G : C(UnitAddTorus (Fin k), ℂ)) :
        MeasureTheory.Integrable (fun y : UnitAddTorus (Fin k) ↦ G y) MeasureTheory.volume :=
      G.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have he2 : ∫ y : UnitAddTorus (Fin k), (F - P) y =
        (∫ y : UnitAddTorus (Fin k), F y) - ∫ y : UnitAddTorus (Fin k), P y := by
      simpa only [sub_apply] using MeasureTheory.integral_sub (hint_f F) (hint_f P)
    rw [dist_eq_norm, show (N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, F (UnitAddTorus.torusMk (s n))) -
        ∫ y, F y = ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n))) +
        ((N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) - ∫ y, P y) -
        ∫ y, (F - P) y by rw [he1, he2]; ring_nf]
    calc ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n))) +
          ((N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) - ∫ y, P y) -
          ∫ y, (F - P) y‖
        ≤ ‖((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n))) +
          ((N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) - ∫ y, P y)‖ +
          ‖∫ y, (F - P) y‖ := norm_sub_le _ _
      _ ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (F - P) (UnitAddTorus.torusMk (s n))‖ +
          ‖(N : ℂ)⁻¹ * (∑ n ∈ Finset.Icc 1 N, P (UnitAddTorus.torusMk (s n))) - ∫ y, P y‖ +
          ‖∫ y, (F - P) y‖ := add_le_add (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

/-! ### 3. Multidimensional Kronecker--Weyl Theorem and 2D Witnesses -/

private lemma sum_Icc_sub_range_eq {E : Type*} [AddCommGroup E] (f : ℕ → E) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.range N, f n = f N - f 0 := by
  have h1 : (∑ n ∈ Finset.range (N + 1), f n) = f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
    have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 N = Finset.range (N + 1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
      omega
    rw [← hunion, Finset.sum_union (Finset.disjoint_singleton_left.mpr (by simp)),
      Finset.sum_singleton]
  have h2 := Finset.sum_range_succ f N
  calc (∑ n ∈ Finset.Icc 1 N, f n) - ∑ n ∈ Finset.range N, f n
      = (∑ n ∈ Finset.Icc 1 N, f n + f 0) - (∑ n ∈ Finset.range N, f n + f 0) :=
          (add_sub_add_right_eq_sub _ _ _).symm
    _ = (∑ n ∈ Finset.range N, f n + f N) - (∑ n ∈ Finset.range N, f n + f 0) := by
          rw [add_comm _ (f 0), ← h1, h2]
    _ = f N - f 0 := add_sub_add_left_eq_sub _ _ _

/-- **Multidimensional Kronecker--Weyl theorem**: for any frequency vector $\theta : \mathrm{Fin}\,k
\to \mathbb{R}$ and shift $\eta : \mathrm{Fin}\,k \to \mathbb{R}$, the affine sequence
$n \mapsto n\theta + \eta$ is equidistributed modulo $1$ in $\mathbb{R}^k$ if and only if
$(1, \theta_0, \dots, \theta_{k-1})$ is $\mathbb{Q}$-linearly independent. -/
theorem isEquidistributedModOneMulti_nat_mul_add_iff {k : ℕ} (θ η : Fin k → ℝ) :
    IsEquidistributedModOneMulti (fun n i ↦ (n : ℝ) * θ i + η i) ↔
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) := by
  rw [← UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one]
  refine ⟨fun hs ↦ ?_, fun hθ ↦ ?_⟩
  · by_contra hres; rw [UnitAddTorus.isNonResonantModZ_iff] at hres; push Not at hres
    rcases hres with ⟨γ, hγ, m, hm⟩
    have hlim := (isEquidistributedModOneMulti_iff_forall_mFourier _).mp hs γ hγ
    have hconst : ∀ n : ℕ, UnitAddTorus.mFourier γ
        (UnitAddTorus.torusMk (fun i ↦ (n : ℝ) * θ i + η i)) =
        UnitAddTorus.mFourier γ (UnitAddTorus.torusMk η) := fun n ↦ by
      rw [show UnitAddTorus.torusMk (fun i ↦ (n : ℝ) * θ i + η i) =
          UnitAddTorus.torusMk η + n • UnitAddTorus.torusMk θ from
          by ext i; simp [UnitAddTorus.torusMk_apply, add_comm],
        UnitAddTorus.mFourier_apply_add, UnitAddTorus.mFourier_nsmul,
        UnitAddTorus.mFourier_torusMk_eq_one_iff.mpr ⟨m, hm⟩, one_pow, mul_one]
    have hlim' : Filter.Tendsto
        (fun _ : ℕ ↦ UnitAddTorus.mFourier γ (UnitAddTorus.torusMk η))
        Filter.atTop (nhds 0) := by
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [hconst, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ← mul_assoc]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]
    have h0 := tendsto_nhds_unique hlim' tendsto_const_nhds
    have hnorm := UnitAddTorus.norm_mFourier_apply γ (UnitAddTorus.torusMk η)
    rw [← h0, norm_zero] at hnorm; norm_num at hnorm
  · rw [isEquidistributedModOneMulti_iff_forall_mFourier]; intro h hh
    simp_rw [show ∀ n : ℕ, UnitAddTorus.torusMk (fun i ↦ (n : ℝ) * θ i + η i) =
        UnitAddTorus.torusMk η + n • UnitAddTorus.torusMk θ from fun n ↦ by
      ext i; simp [UnitAddTorus.torusMk_apply, add_comm]]
    have hrange := UnitAddTorus.tendsto_cesaro_add_nsmul_mFourier_of_isNonResonantModZ hθ
      (UnitAddTorus.torusMk η) h
    rw [TauCeti.UnitAddTorus.integral_mFourier] at hrange
    simp only [hh, ↓reduceIte] at hrange
    have hdiff : Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        UnitAddTorus.mFourier h (UnitAddTorus.torusMk η + n • UnitAddTorus.torusMk θ) -
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, UnitAddTorus.mFourier h
          (UnitAddTorus.torusMk η + n • UnitAddTorus.torusMk θ)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) ?_ (by
        simpa only [mul_zero] using (tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 : ℝ)).congr
          fun (N : ℕ) ↦ mul_one_div (2 : ℝ) (N : ℝ))
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [Real.norm_of_nonneg (norm_nonneg _), ← mul_sub, sum_Icc_sub_range_eq _ hN, norm_mul,
        norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
        rw [UnitAddTorus.norm_mFourier_apply, UnitAddTorus.norm_mFourier_apply]; norm_num)) hNpos.le
    simpa only [add_zero, sub_add_cancel] using hdiff.add hrange

/-- Homogeneous form of the multidimensional Kronecker--Weyl theorem ($n \mapsto n\theta$). -/
theorem isEquidistributedModOneMulti_nat_mul_iff {k : ℕ} (θ : Fin k → ℝ) :
    IsEquidistributedModOneMulti (fun n i ↦ (n : ℝ) * θ i) ↔
      LinearIndependent ℚ (Fin.cons (1 : ℝ) θ) := by
  simpa only [Pi.zero_apply, add_zero] using isEquidistributedModOneMulti_nat_mul_add_iff θ 0

/-- Sufficiency wrapper for the multidimensional Kronecker--Weyl theorem: if
`LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)`, then $n \mapsto n\theta + \eta$ is equidistributed
modulo $1$ in $\mathbb{R}^k$. -/
theorem isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (η : Fin k → ℝ) :
    IsEquidistributedModOneMulti (fun n i ↦ (n : ℝ) * θ i + η i) :=
  (isEquidistributedModOneMulti_nat_mul_add_iff θ η).mpr hθ

/-- Half-open box $[a_i, b_i)$ frequency limit for $n \mapsto n\theta + \eta$ under
`LinearIndependent ℚ (Fin.cons 1 θ)`. -/
theorem tendsto_card_filter_fract_nat_mul_add_Ico {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (η a b : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n : ℕ ↦ ∀ i : Fin k,
      a i ≤ Int.fract ((n : ℝ) * θ i + η i) ∧ Int.fract ((n : ℝ) * θ i + η i) < b i).card : ℝ) /
      (N : ℝ)) Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) :=
  isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent hθ η a b ha hab hb

/-- Anchored box $[0, t_i)$ frequency limit for $n \mapsto n\theta + \eta$ under
`LinearIndependent ℚ (Fin.cons 1 θ)`. -/
theorem tendsto_card_filter_fract_nat_mul_add_Ico_zero {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (η t : Fin k → ℝ) (ht0 : ∀ i, 0 ≤ t i)
    (ht1 : ∀ i, t i ≤ 1) : Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n : ℕ ↦
      ∀ i : Fin k, Int.fract ((n : ℝ) * θ i + η i) < t i).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (∏ i : Fin k, t i)) :=
  (isEquidistributedModOneMulti_iff_Ico_zero _).mp
    (isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent hθ η) t ht0 ht1

/-- Open box $(a_i, b_i)$ frequency limit for $n \mapsto n\theta + \eta$ under
`LinearIndependent ℚ (Fin.cons 1 θ)`. -/
theorem tendsto_card_filter_fract_nat_mul_add_Ioo {k : ℕ} {θ : Fin k → ℝ}
    (hθ : LinearIndependent ℚ (Fin.cons (1 : ℝ) θ)) (η a b : Fin k → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ b i) (hb : ∀ i, b i ≤ 1) :
    Filter.Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter fun n : ℕ ↦ ∀ i : Fin k,
      a i < Int.fract ((n : ℝ) * θ i + η i) ∧ Int.fract ((n : ℝ) * θ i + η i) < b i).card : ℝ) /
      (N : ℝ)) Filter.atTop (nhds (∏ i : Fin k, (b i - a i))) :=
  (isEquidistributedModOneMulti_iff_Ioo _).mp
    (isEquidistributedModOneMulti_nat_mul_add_of_linearIndependent hθ η) a b ha hab hb

/-- Linear independence of $(1, \sqrt{2}, \sqrt{3})$ over $\mathbb{Q}$ via Besicovitch's
squarefree square-root theorem. -/
theorem linearIndependent_cons_one_sqrt_two_sqrt_three :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ![√2, √3]) := by
  let l : Fin 3 → ℕ := ![1, 2, 3]
  rw [show Fin.cons (1 : ℝ) ![√2, √3] = fun i : Fin 3 ↦ √((l i : ℕ) : ℝ) from by
    ext i; fin_cases i <;> simp [l]]
  exact Real.linearIndependent_sqrt_of_squarefree
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [l])
    (fun i ↦ by fin_cases i <;> [exact squarefree_one; exact Nat.prime_two.squarefree;
      exact Nat.prime_three.squarefree])

/-- Positive $k = 2$ non-vacuity witness: $n \mapsto (n\sqrt{2}, n\sqrt{3})$ is equidistributed
modulo $1$ in $\mathbb{R}^2$. -/
theorem isEquidistributedModOneMulti_nat_mul_sqrt_two_sqrt_three :
    IsEquidistributedModOneMulti (fun n : ℕ ↦ ![(n : ℝ) * √2, (n : ℝ) * √3]) := by
  rw [show (fun n : ℕ ↦ ![(n : ℝ) * √2, (n : ℝ) * √3]) =
    (fun (n : ℕ) (i : Fin 2) ↦ (n : ℝ) * ![√2, √3] i) from by ext n i; fin_cases i <;> rfl]
  exact (isEquidistributedModOneMulti_nat_mul_iff ![√2, √3]).mpr
    linearIndependent_cons_one_sqrt_two_sqrt_three

/-- Negative $k = 2$ non-vacuity witness: $n \mapsto (n\sqrt{2}, 2n\sqrt{2})$ is not
equidistributed modulo $1$ in $\mathbb{R}^2$ because $(1, \sqrt{2}, 2\sqrt{2})$ is
$\mathbb{Q}$-linearly dependent. -/
theorem not_isEquidistributedModOneMulti_nat_mul_sqrt_two_two_sqrt_two :
    ¬ IsEquidistributedModOneMulti (fun n : ℕ ↦ ![(n : ℝ) * √2, (n : ℝ) * (2 * √2)]) := by
  rw [show (fun n : ℕ ↦ ![(n : ℝ) * √2, (n : ℝ) * (2 * √2)]) =
      (fun (n : ℕ) (i : Fin 2) ↦ (n : ℝ) * ![√2, 2 * √2] i) from by
      ext n i; fin_cases i <;> rfl,
    isEquidistributedModOneMulti_nat_mul_iff]
  intro hli; rw [Fintype.linearIndependent_iff] at hli
  let g : Fin 3 → ℚ := ![0, 2, -1]
  let v : Fin 3 → ℝ := Fin.cons (1 : ℝ) ![√2, 2 * √2]
  have hsum : (∑ i : Fin 3, g i • v i) = 0 := by
    rw [Fin.sum_univ_three]
    simp [g, v, Rat.smul_def]
  have hg1 : g 1 = 0 := hli g hsum 1
  norm_num [g] at hg1

end Real
