module

public import Mathlib.Probability.Moments.Basic
public import PaperLib.Statistics.Asymptotic.UStatisticMoment
import PaperLib.Probability.Moments.Central
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Heffernan's Unbiased Central Moment $U$-Statistic Kernels

Definition and fundamental algebraic, analytic, and probabilistic properties of Heffernan's
degree-`k` symmetric unbiased $U$-statistic kernel `PaperLib.ProbabilityTheory.heffernanKernel`
for the `k`th central moment:

- Explicit low-order evaluations (`k = 0, 1, 2, 3, 4`), including
  `heffernanKernel 2 x = (x 0 - x 1)^2 / 2`.
- Coordinate permutation symmetry (`IsSymmetricKernel (heffernanKernel k)`).
- The exact interval-integral representation (`heffernanKernel_eq_sum_intervalIntegral`).
- Homogeneous affine equivariance (`heffernanKernel_affine`), yielding location invariance and
  degree-`k` scale homogeneity.
- Heffernan's (1997) unbiasedness theorem under product measures (`integral_pi_heffernanKernel`),
  together with unbiasedness of `empiricalUStat` and `orderedUStatistic`.

## Main definitions

- `PaperLib.ProbabilityTheory.heffernanKernel`: Heffernan's symmetric degree-`k` $U$-statistic
  kernel for the `k`th central moment.

## Main results

- `PaperLib.ProbabilityTheory.heffernanKernel_def`,
  `PaperLib.ProbabilityTheory.heffernanKernel_one`,
  `PaperLib.ProbabilityTheory.heffernanKernel_two`,
  `PaperLib.ProbabilityTheory.heffernanKernel_three`,
  `PaperLib.ProbabilityTheory.heffernanKernel_four`.
- `PaperLib.ProbabilityTheory.isSymmetricKernel_heffernanKernel`.
- `PaperLib.ProbabilityTheory.heffernanKernel_eq_sum_intervalIntegral`,
  `PaperLib.ProbabilityTheory.heffernanKernel_eq_sum_intervalIntegral_zero`.
- `PaperLib.ProbabilityTheory.heffernanKernel_affine`,
  `PaperLib.ProbabilityTheory.heffernanKernel_add_const`,
  `PaperLib.ProbabilityTheory.heffernanKernel_const_mul`,
  `PaperLib.ProbabilityTheory.heffernanKernel_neg`.
- `PaperLib.ProbabilityTheory.integrable_pi_heffernanKernel`,
  `PaperLib.ProbabilityTheory.integral_pi_heffernanKernel`,
  `PaperLib.ProbabilityTheory.integral_pi_empiricalUStat_heffernanKernel`,
  `PaperLib.ProbabilityTheory.integral_pi_orderedUStatistic_heffernanKernel`.

## References

- P. M. Heffernan, *Unbiased Estimation of Central Moments by using U-statistics*,
  J. R. Statist. Soc. B **59** (1997), no. 4, 861–863, DOI: `10.1111/1467-9868.00102`.
- A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998,
  ISBN `978-0-521-78450-4`, DOI: `10.1017/cbo9780511802256`.
* Li Tuobang, *Robust estimations from distribution structures: II. Central Moments*,
  arXiv:2403.14570 (2024) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Set Finset ProbabilityTheory
open scoped BigOperators Interval ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Definition and Low-Degree Evaluations -/

section DefinitionAndSymmetry

/-- Heffernan's symmetric degree-`k` $U$-statistic kernel for the `k`th central moment. -/
noncomputable def heffernanKernel (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k - 1),
      ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
        ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          x i₁ ^ (k - j) * ∏ m ∈ s, x m
    + (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i

/-- Definitional expansion of `PaperLib.ProbabilityTheory.heffernanKernel`. -/
lemma heffernanKernel_def (k : ℕ) (x : Fin k → ℝ) :
    heffernanKernel k x =
      ∑ j ∈ Finset.range (k - 1),
          ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
            ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
              x i₁ ^ (k - j) * ∏ m ∈ s, x m
        + (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i := by
  rw [heffernanKernel]

@[simp]
lemma heffernanKernel_zero (x : Fin 0 → ℝ) : heffernanKernel 0 x = -1 := by
  simp [heffernanKernel_def]

@[simp]
lemma heffernanKernel_one (x : Fin 1 → ℝ) : heffernanKernel 1 x = 0 := by
  simp [heffernanKernel_def]

/-- For degree `2`, Heffernan's kernel simplifies to `(x 0 - x 1) ^ 2 / 2`. -/
@[simp]
theorem heffernanKernel_two (x : Fin 2 → ℝ) :
    heffernanKernel 2 x = (x 0 - x 1) ^ 2 / 2 := by
  simp only [heffernanKernel_def, Nat.reduceSub, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.sub_zero, Nat.cast_ofNat, Finset.powersetCard_zero, Fin.sum_univ_two, Finset.prod_empty,
    mul_one, pow_one, Fin.prod_univ_two]
  ring

/-- Explicit expanded polynomial form for `heffernanKernel 3`. -/
theorem heffernanKernel_three (x : Fin 3 → ℝ) :
    heffernanKernel 3 x =
      (x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3) / 3
        - (x 0 ^ 2 * (x 1 + x 2) + x 1 ^ 2 * (x 0 + x 2) + x 2 ^ 2 * (x 0 + x 1)) / 2
        + 2 * (x 0 * x 1 * x 2) := by
  rw [heffernanKernel_def]
  have hrange : Finset.range (3 - 1) = {0, 1} := by decide
  rw [hrange, Finset.sum_pair (by decide)]
  simp only [pow_zero, Nat.sub_zero, Nat.cast_ofNat, pow_one, Nat.reduceSub,
    Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one,
    Fin.sum_univ_three, Fin.prod_univ_three]
  have he0 : (Finset.univ.erase (0 : Fin 3)).powersetCard 1 = {{1}, {2}} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 3)).powersetCard 1 = {{0}, {2}} := by decide
  have he2 : (Finset.univ.erase (2 : Fin 3)).powersetCard 1 = {{0}, {1}} := by decide
  rw [he0, he1, he2]
  simp only [Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {2}),
    Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {2}),
    Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1}),
    Finset.prod_singleton]
  ring

/-- Explicit expanded polynomial form for `heffernanKernel 4`. -/
theorem heffernanKernel_four (x : Fin 4 → ℝ) :
    heffernanKernel 4 x =
      (x 0 ^ 4 + x 1 ^ 4 + x 2 ^ 4 + x 3 ^ 4) / 4
        - (x 0 ^ 3 * (x 1 + x 2 + x 3) + x 1 ^ 3 * (x 0 + x 2 + x 3)
            + x 2 ^ 3 * (x 0 + x 1 + x 3) + x 3 ^ 3 * (x 0 + x 1 + x 2)) / 3
        + (x 0 ^ 2 * (x 1 * x 2 + x 1 * x 3 + x 2 * x 3)
            + x 1 ^ 2 * (x 0 * x 2 + x 0 * x 3 + x 2 * x 3)
            + x 2 ^ 2 * (x 0 * x 1 + x 0 * x 3 + x 1 * x 3)
            + x 3 ^ 2 * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2)) / 2
        - 3 * (x 0 * x 1 * x 2 * x 3) := by
  rw [heffernanKernel_def]
  have hrange : Finset.range (4 - 1) = {0, 1, 2} := by decide
  rw [hrange, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [pow_zero, Nat.sub_zero, Nat.cast_ofNat, pow_one, Nat.reduceSub,
    Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, mul_one,
    Fin.sum_univ_four, Fin.prod_univ_four]
  have he10 : (Finset.univ.erase (0 : Fin 4)).powersetCard 1 = {{1}, {2}, {3}} := by decide
  have he11 : (Finset.univ.erase (1 : Fin 4)).powersetCard 1 = {{0}, {2}, {3}} := by decide
  have he12 : (Finset.univ.erase (2 : Fin 4)).powersetCard 1 = {{0}, {1}, {3}} := by decide
  have he13 : (Finset.univ.erase (3 : Fin 4)).powersetCard 1 = {{0}, {1}, {2}} := by decide
  have he20 : (Finset.univ.erase (0 : Fin 4)).powersetCard 2 = {{1, 2}, {1, 3}, {2, 3}} := by
    decide
  have he21 : (Finset.univ.erase (1 : Fin 4)).powersetCard 2 = {{0, 2}, {0, 3}, {2, 3}} := by
    decide
  have he22 : (Finset.univ.erase (2 : Fin 4)).powersetCard 2 = {{0, 1}, {0, 3}, {1, 3}} := by
    decide
  have he23 : (Finset.univ.erase (3 : Fin 4)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by
    decide
  rw [he10, he11, he12, he13, he20, he21, he22, he23]
  have hs3 : ∀ (a b c : Finset (Fin 4)) (f : Finset (Fin 4) → ℝ),
      a ∉ ({b, c} : Finset (Finset (Fin 4))) → b ≠ c →
      ∑ s ∈ ({a, b, c} : Finset (Finset (Fin 4))), f s = f a + f b + f c := by
    intro a b c f habc hbc
    rw [Finset.sum_insert habc, Finset.sum_pair hbc, add_assoc]
  rw [hs3 {1} {2} {3} _ (by decide) (by decide),
    hs3 {0} {2} {3} _ (by decide) (by decide),
    hs3 {0} {1} {3} _ (by decide) (by decide),
    hs3 {0} {1} {2} _ (by decide) (by decide),
    hs3 {1, 2} {1, 3} {2, 3} _ (by decide) (by decide),
    hs3 {0, 2} {0, 3} {2, 3} _ (by decide) (by decide),
    hs3 {0, 1} {0, 3} {1, 3} _ (by decide) (by decide),
    hs3 {0, 1} {0, 2} {1, 2} _ (by decide) (by decide)]
  simp only [Finset.prod_singleton,
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
    Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1)]
  ring

/-- Heffernan's kernel is symmetric under every coordinate permutation. -/
@[grind =]
theorem isSymmetricKernel_heffernanKernel (k : ℕ) :
    IsSymmetricKernel (heffernanKernel k) := by
  intro e x
  rw [heffernanKernel_def, heffernanKernel_def]
  have hprod : ∏ i : Fin k, x (e i) = ∏ i : Fin k, x i :=
    Fintype.prod_equiv e (fun i ↦ x (e i)) (fun i ↦ x i) (fun _ ↦ rfl)
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine Fintype.sum_equiv e _ _ fun i₁ ↦ ?_
    change ∑ s ∈ (Finset.univ.erase i₁).powersetCard j, x (e i₁) ^ (k - j) * ∏ m ∈ s, x (e m) =
      ∑ s ∈ (Finset.univ.erase (e i₁)).powersetCard j, x (e i₁) ^ (k - j) * ∏ m ∈ s, x m
    refine Finset.sum_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      refine ⟨fun m hm ↦ ?_, by simpa using hs.2⟩
      rcases Finset.mem_map.mp hm with ⟨a, ha, rfl⟩
      have ha_erase := hs.1 ha
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha_erase ⊢
      exact e.injective.ne ha_erase
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective e.toEmbedding h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map e.symm.toEmbedding, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro a ha
        rcases Finset.mem_map.mp ha with ⟨b, hb, rfl⟩
        have hb_erase := ht.1 hb
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Equiv.coe_toEmbedding] at hb_erase ⊢
        intro h
        exact hb_erase (e.apply_symm_apply b ▸ congrArg e h)
      · simpa using ht.2
      · ext b
        simp
    · intro s _
      simp
  · simp [Function.comp_apply, hprod]

end DefinitionAndSymmetry

/-! ### 2. Interval-Integral Representation and Affine Equivariance -/

section IntegralAndAffine

private lemma intervalIntegral_prod_erase {k : ℕ} (c : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    ∫ u in c..x i, ∏ m ∈ Finset.univ.erase i, (u - x m) =
      ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
          ((x i ^ (k - j) - c ^ (k - j)) *
            ∑ s ∈ (Finset.univ.erase i).powersetCard j, ∏ m ∈ s, x m) := by
  have hpoly : ∀ u : ℝ,
      ∏ m ∈ Finset.univ.erase i, (u - x m) =
        ∑ j ∈ Finset.range k,
          ((-1 : ℝ) ^ j * ∑ s ∈ (Finset.univ.erase i).powersetCard j, ∏ m ∈ s, x m) *
            u ^ (k - 1 - j) := by
    intro u
    have hcard : (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_sub (fun _ ↦ u) x (Finset.univ.erase i)]
    have hlt : Finset.powerset (Finset.univ.erase i) =
        (Finset.range k).biUnion fun j ↦ (Finset.univ.erase i).powersetCard j := by
      ext s
      simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro hs
        refine ⟨s.card, ?_, hs, rfl⟩
        have hle := Finset.card_le_card hs
        rw [hcard] at hle
        have hpos : 0 < k := Fin.pos i
        omega
      · rintro ⟨j, _, hs, _⟩
        exact hs
    rw [hlt, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hscard : s.card = j := (Finset.mem_powersetCard.mp hs).2
      have hsdiff : (Finset.univ.erase i \ s).card = k - 1 - j := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hs).1, hcard, hscard]
      rw [Finset.prod_const, hsdiff, hscard]
      ring
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦
        hne ((Finset.mem_powersetCard.mp hs₁).2.symm.trans (Finset.mem_powersetCard.mp hs₂).2)
  simp_rw [hpoly]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  have hk_sub : k - 1 - j + 1 = k - j := by omega
  have hk_cast : ((k - 1 - j : ℕ) : ℝ) + 1 = ((k - j : ℕ) : ℝ) := by exact_mod_cast hk_sub
  rw [intervalIntegral.integral_const_mul, integral_pow, hk_sub, hk_cast]
  ring

private lemma deriv_prod_sub {k : ℕ} (x : Fin k → ℝ) (u : ℝ) :
    HasDerivAt (fun t ↦ ∏ m : Fin k, (t - x m))
      (∑ i : Fin k, ∏ m ∈ Finset.univ.erase i, (u - x m)) u := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      HasDerivAt (fun t ↦ t - x i) 1 u := fun i _ ↦ (hasDerivAt_id u).sub_const (x i)
  simpa using HasDerivAt.fun_finsetProd hd

private lemma sum_intervalIntegral_prod_erase_eq {k : ℕ} (c : ℝ) (x : Fin k → ℝ) :
    ∑ i : Fin k, ∫ u in (0 : ℝ)..c, ∏ m ∈ Finset.univ.erase i, (u - x m) =
      (∏ m : Fin k, (c - x m)) - (-1 : ℝ) ^ k * ∏ m : Fin k, x m := by
  have hint : ∀ i : Fin k,
      IntervalIntegrable (fun u ↦ ∏ m ∈ Finset.univ.erase i, (u - x m)) volume 0 c :=
    fun i ↦ Continuous.intervalIntegrable (by fun_prop) _ _
  have hsum : (∑ i : Fin k, ∫ u in (0 : ℝ)..c, ∏ m ∈ Finset.univ.erase i, (u - x m)) =
      ∫ u in (0 : ℝ)..c, ∑ i : Fin k, ∏ m ∈ Finset.univ.erase i, (u - x m) :=
    (intervalIntegral.integral_finsetSum fun i _ ↦ hint i).symm
  rw [hsum]
  have hcont_sum : Continuous (fun u : ℝ ↦ ∑ i : Fin k, ∏ m ∈ Finset.univ.erase i, (u - x m)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := c)
    (fun u _ ↦ deriv_prod_sub x u) (hcont_sum.intervalIntegrable (μ := volume) 0 c)
  rw [hftc]
  simp [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]

/-- Interval-integral representation of `heffernanKernel k x` relative to any base point `c`. -/
theorem heffernanKernel_eq_sum_intervalIntegral {k : ℕ} (hk : 1 ≤ k) (c : ℝ) (x : Fin k → ℝ) :
    heffernanKernel k x =
      (∑ i : Fin k, ∫ u in c..x i, ∏ m ∈ Finset.univ.erase i, (u - x m)) +
        ∏ m : Fin k, (c - x m) := by
  have hzero : heffernanKernel k x =
      (∑ i : Fin k, ∫ u in (0 : ℝ)..x i, ∏ m ∈ Finset.univ.erase i, (u - x m)) +
        (-1 : ℝ) ^ k * ∏ m : Fin k, x m := by
    simp_rw [intervalIntegral_prod_erase 0 x]
    rw [Finset.sum_comm]
    have hsplit : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert Finset.notMem_range_self]
    have hlast : ∑ i : Fin k,
        ((-1 : ℝ) ^ (k - 1) / ((k - (k - 1) : ℕ) : ℝ)) *
          ((x i ^ (k - (k - 1)) - (0 : ℝ) ^ (k - (k - 1))) *
            ∑ s ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ m ∈ s, x m) =
        (-1 : ℝ) ^ (k - 1) * (k : ℝ) * ∏ m : Fin k, x m := by
      have hk1 : k - (k - 1) = 1 := by omega
      have hcard_erase : ∀ i : Fin k, (Finset.univ.erase i : Finset (Fin k)).card = k - 1 :=
        fun i ↦ by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      simp_rw [hk1, pow_one, sub_zero, Nat.cast_one, div_one]
      have hterm : ∀ i : Fin k,
          (-1 : ℝ) ^ (k - 1) *
            (x i * ∑ s ∈ (Finset.univ.erase i).powersetCard (k - 1), ∏ m ∈ s, x m) =
            (-1 : ℝ) ^ (k - 1) * ∏ m : Fin k, x m := by
        intro i
        have hpc : (Finset.univ.erase i).powersetCard (k - 1) = {Finset.univ.erase i} := by
          rw [← hcard_erase i]
          exact Finset.powersetCard_self _
        rw [hpc, Finset.sum_singleton, Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hmain : ∑ j ∈ Finset.range (k - 1), ∑ i : Fin k,
        ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
          ((x i ^ (k - j) - (0 : ℝ) ^ (k - j)) *
            ∑ s ∈ (Finset.univ.erase i).powersetCard j, ∏ m ∈ s, x m) =
        ∑ j ∈ Finset.range (k - 1), ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
          ∑ i : Fin k, ∑ s ∈ (Finset.univ.erase i).powersetCard j,
            x i ^ (k - j) * ∏ m ∈ s, x m := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k - 1 := Finset.mem_range.mp hj
      have hkj_ne : k - j ≠ 0 := by omega
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [zero_pow hkj_ne, sub_zero, Finset.mul_sum]
    rw [hlast, hmain, heffernanKernel_def]
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    ring
  have hshift : ∀ i : Fin k,
      ∫ u in c..x i, ∏ m ∈ Finset.univ.erase i, (u - x m) =
        (∫ u in (0 : ℝ)..x i, ∏ m ∈ Finset.univ.erase i, (u - x m)) -
          ∫ u in (0 : ℝ)..c, ∏ m ∈ Finset.univ.erase i, (u - x m) := by
    intro i
    have hcont : Continuous (fun u : ℝ ↦ ∏ m ∈ Finset.univ.erase i, (u - x m)) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) c 0)
      (hcont.intervalIntegrable (μ := volume) 0 (x i))
    rw [intervalIntegral.integral_symm 0 c] at hadd
    linarith
  simp_rw [hshift, Finset.sum_sub_distrib, sum_intervalIntegral_prod_erase_eq]
  rw [hzero]
  ring

/-- Interval-integral representation of `heffernanKernel k x` anchored at `x ⟨0, hk⟩`. -/
theorem heffernanKernel_eq_sum_intervalIntegral_zero {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    heffernanKernel k x =
      ∑ i : Fin k, ∫ u in x ⟨0, hk⟩..x i, ∏ m ∈ Finset.univ.erase i, (u - x m) := by
  rw [heffernanKernel_eq_sum_intervalIntegral hk (x ⟨0, hk⟩) x]
  have h0 : ∏ m : Fin k, (x ⟨0, hk⟩ - x m) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, hk⟩) (sub_self _)
  rw [h0, add_zero]

/-- Homogeneous affine equivariance of `heffernanKernel k` (`1 ≤ k`), yielding invariance under
uniform translation and degree-`k` homogeneity under scaling. -/
theorem heffernanKernel_affine {k : ℕ} (hk : 1 ≤ k) (lam mu : ℝ) (x : Fin k → ℝ) :
    heffernanKernel k (fun i ↦ lam * x i + mu) = lam ^ k * heffernanKernel k x := by
  rcases eq_or_ne lam 0 with rfl | hlam
  · simp only [zero_mul, zero_add, zero_pow (by omega : k ≠ 0), zero_mul]
    rw [heffernanKernel_eq_sum_intervalIntegral_zero hk]
    simp [intervalIntegral.integral_same]
  · rw [heffernanKernel_eq_sum_intervalIntegral_zero hk,
      heffernanKernel_eq_sum_intervalIntegral_zero hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp :
        ∫ u in (lam * x ⟨0, hk⟩ + mu)..(lam * x i + mu),
          ∏ m ∈ Finset.univ.erase i, (u - (lam * x m + mu)) =
        lam * ∫ v in x ⟨0, hk⟩..x i,
          ∏ m ∈ Finset.univ.erase i, ((lam * v + mu) - (lam * x m + mu)) := by
      have h := intervalIntegral.integral_comp_mul_add
        (f := fun u ↦ ∏ m ∈ Finset.univ.erase i, (u - (lam * x m + mu)))
        (a := x ⟨0, hk⟩) (b := x i) hlam mu
      rw [smul_eq_mul] at h
      have h1 := congrArg (lam * ·) h.symm
      rwa [← mul_assoc, mul_inv_cancel₀ hlam, one_mul] at h1
    rw [hcomp]
    have hprod : ∀ v : ℝ,
        ∏ m ∈ Finset.univ.erase i, ((lam * v + mu) - (lam * x m + mu)) =
          lam ^ (k - 1) * ∏ m ∈ Finset.univ.erase i, (v - x m) := by
      intro v
      have hcard : (Finset.univ.erase i : Finset (Fin k)).card = k - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc
        ∏ m ∈ Finset.univ.erase i, ((lam * v + mu) - (lam * x m + mu)) =
            ∏ m ∈ Finset.univ.erase i, (lam * (v - x m)) := by
          refine Finset.prod_congr rfl fun m _ ↦ by ring
        _ = lam ^ (k - 1) * ∏ m ∈ Finset.univ.erase i, (v - x m) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
    simp_rw [hprod, intervalIntegral.integral_const_mul]
    have hpow : lam * lam ^ (k - 1) = lam ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [← mul_assoc, hpow]

@[simp]
theorem heffernanKernel_add_const {k : ℕ} (hk : 1 ≤ k) (mu : ℝ) (x : Fin k → ℝ) :
    heffernanKernel k (fun i ↦ x i + mu) = heffernanKernel k x := by
  simpa using heffernanKernel_affine hk 1 mu x

@[simp]
theorem heffernanKernel_const_mul {k : ℕ} (hk : 1 ≤ k) (lam : ℝ) (x : Fin k → ℝ) :
    heffernanKernel k (fun i ↦ lam * x i) = lam ^ k * heffernanKernel k x := by
  simpa using heffernanKernel_affine hk lam 0 x

@[simp]
theorem heffernanKernel_neg {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    heffernanKernel k (-x) = (-1 : ℝ) ^ k * heffernanKernel k x := by
  have h : (-x) = fun i ↦ (-1 : ℝ) * x i := funext fun i ↦ by simp
  rw [h, heffernanKernel_const_mul hk (-1) x]

end IntegralAndAffine

/-! ### 3. Unbiasedness of `heffernanKernel` and Associated $U$-Statistics -/

section Unbiasedness

private lemma integrable_pow_of_memLp {μ : Measure ℝ} [IsProbabilityMeasure μ] {k r : ℕ}
    (hmem : MemLp id k μ) (hr : r ≤ k) : Integrable (fun y : ℝ ↦ y ^ r) μ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · simp
  · have hkr : (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by exact_mod_cast hr
    have hmr : MemLp id r μ := hmem.mono_exponent hkr
    exact (hmr.integrable_norm_pow hr0).mono' (hmr.aestronglyMeasurable.pow r)
      (Filter.Eventually.of_forall fun y ↦ by simp)

private lemma integrable_pow_erase_prod {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id k μ) {j : ℕ} (i₁ : Fin k) (s : Finset (Fin k))
    (hs : s ∈ (Finset.univ.erase i₁).powersetCard j) :
    Integrable (fun x : Fin k → ℝ ↦ x i₁ ^ (k - j) * ∏ m ∈ s, x m)
      (Measure.pi fun _ : Fin k ↦ μ) := by
  have his : i₁ ∉ s := fun h ↦ Finset.notMem_erase i₁ _ ((Finset.mem_powersetCard.mp hs).1 h)
  let g : Fin k → ℝ → ℝ := fun m y ↦ if m = i₁ then y ^ (k - j) else if m ∈ s then y else 1
  have hfn : (fun x : Fin k → ℝ ↦ x i₁ ^ (k - j) * ∏ m ∈ s, x m) =
      fun x : Fin k → ℝ ↦ ∏ m : Fin k, g m (x m) := by
    ext x
    have hsplit : (Finset.univ : Finset (Fin k)) = insert i₁ (Finset.univ.erase i₁) :=
      (Finset.insert_erase (Finset.mem_univ i₁)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase i₁ _)]
    have hrest : ∏ m ∈ Finset.univ.erase i₁, g m (x m) = ∏ m ∈ s, x m := by
      have hcongr : ∏ m ∈ Finset.univ.erase i₁, g m (x m) =
          ∏ m ∈ Finset.univ.erase i₁, if m ∈ s then x m else 1 := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        simp [g, (Finset.mem_erase.mp hm).1]
      rw [hcongr, ← Finset.prod_filter]
      have hfilt : (Finset.univ.erase i₁).filter (· ∈ s) = s := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun hm ↦ ⟨fun heq ↦ his (heq ▸ hm), hm⟩⟩
      rw [hfilt]
    simp [g, hrest]
  rw [hfn]
  refine Integrable.fintype_prod_dep fun m ↦ ?_
  by_cases hm1 : m = i₁
  · subst hm1; simpa [g] using integrable_pow_of_memLp hmem (Nat.sub_le k j)
  · by_cases hms : m ∈ s
    · simpa [g, hm1, hms, pow_one] using integrable_pow_of_memLp hmem (Fin.pos i₁)
    · simp [g, hm1, hms]

private lemma integral_pi_pow_erase_prod {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {j : ℕ} (i₁ : Fin k) (s : Finset (Fin k))
    (hs : s ∈ (Finset.univ.erase i₁).powersetCard j) :
    ∫ x : Fin k → ℝ, x i₁ ^ (k - j) * ∏ m ∈ s, x m ∂(Measure.pi fun _ : Fin k ↦ μ) =
      moment id (k - j) μ * moment id 1 μ ^ j := by
  have his : i₁ ∉ s := fun h ↦ Finset.notMem_erase i₁ _ ((Finset.mem_powersetCard.mp hs).1 h)
  have hscard : s.card = j := (Finset.mem_powersetCard.mp hs).2
  let g : Fin k → ℝ → ℝ := fun m y ↦ if m = i₁ then y ^ (k - j) else if m ∈ s then y else 1
  have hfn : (fun x : Fin k → ℝ ↦ x i₁ ^ (k - j) * ∏ m ∈ s, x m) =
      fun x : Fin k → ℝ ↦ ∏ m : Fin k, g m (x m) := by
    ext x
    have hsplit : (Finset.univ : Finset (Fin k)) = insert i₁ (Finset.univ.erase i₁) :=
      (Finset.insert_erase (Finset.mem_univ i₁)).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase i₁ _)]
    have hrest : ∏ m ∈ Finset.univ.erase i₁, g m (x m) = ∏ m ∈ s, x m := by
      have hcongr : ∏ m ∈ Finset.univ.erase i₁, g m (x m) =
          ∏ m ∈ Finset.univ.erase i₁, if m ∈ s then x m else 1 := by
        refine Finset.prod_congr rfl fun m hm ↦ ?_
        simp [g, (Finset.mem_erase.mp hm).1]
      rw [hcongr, ← Finset.prod_filter]
      have hfilt : (Finset.univ.erase i₁).filter (· ∈ s) = s := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun hm ↦ ⟨fun heq ↦ his (heq ▸ hm), hm⟩⟩
      rw [hfilt]
    simp [g, hrest]
  rw [hfn, integral_fintype_prod_eq_prod (μ := fun _ : Fin k ↦ μ) g]
  have hsplit : (Finset.univ : Finset (Fin k)) = insert i₁ (Finset.univ.erase i₁) :=
    (Finset.insert_erase (Finset.mem_univ i₁)).symm
  rw [hsplit, Finset.prod_insert (Finset.notMem_erase i₁ _)]
  have h1 : ∫ y, g i₁ y ∂μ = moment id (k - j) μ := by
    simp [g, moment_def]
  have h2 : ∏ m ∈ Finset.univ.erase i₁, ∫ y, g m y ∂μ = moment id 1 μ ^ j := by
    have hcongr : ∏ m ∈ Finset.univ.erase i₁, ∫ y, g m y ∂μ =
        ∏ m ∈ Finset.univ.erase i₁, if m ∈ s then moment id 1 μ else 1 := by
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      by_cases hms : m ∈ s
      · simp [g, (Finset.mem_erase.mp hm).1, hms, moment_def]
      · simp [g, (Finset.mem_erase.mp hm).1, hms]
    rw [hcongr, ← Finset.prod_filter]
    have hfilt : (Finset.univ.erase i₁).filter (· ∈ s) = s := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.2, fun hm ↦ ⟨fun heq ↦ his (heq ▸ hm), hm⟩⟩
    rw [hfilt, Finset.prod_const, hscard]
  rw [h1, h2]

/-- Integrability of `heffernanKernel k` under `μ^{\otimes k}` whenever `id ∈ L^k(μ)`. -/
theorem integrable_pi_heffernanKernel {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hk : 1 ≤ k) (hmem : MemLp id k μ) :
    Integrable (heffernanKernel k) (Measure.pi fun _ : Fin k ↦ μ) := by
  have hfun : heffernanKernel k = fun x ↦
      ∑ j ∈ Finset.range (k - 1), ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
        ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          x i₁ ^ (k - j) * ∏ m ∈ s, x m
      + (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i :=
    funext (heffernanKernel_def k)
  rw [hfun]
  refine Integrable.add ?_ ?_
  · refine integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun s hs ↦ integrable_pow_erase_prod hmem i₁ s hs
  · refine Integrable.const_mul ?_ _
    have hid : Integrable (fun y : ℝ ↦ y) μ := by
      simpa using integrable_pow_of_memLp hmem hk
    exact Integrable.fintype_prod_dep (f := fun _ : Fin k ↦ fun y : ℝ ↦ y) fun _ ↦ hid

/-- **Heffernan's Unbiasedness Theorem (1997)**: for every `k ≥ 2` and probability measure `μ` on
`ℝ` with finite `k`th moment (`MemLp id k μ`), the expectation of `heffernanKernel k` under the
product measure `μ^{\otimes k}` equals `centralMoment id k μ`. -/
theorem integral_pi_heffernanKernel {k : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hk : 2 ≤ k) (hmem : MemLp id k μ) :
    ∫ x : Fin k → ℝ, heffernanKernel k x ∂(Measure.pi fun _ : Fin k ↦ μ) =
      centralMoment id k μ := by
  have hk1 : 1 ≤ k := by omega
  have hint1 : Integrable (fun x : Fin k → ℝ ↦
      ∑ j ∈ Finset.range (k - 1), ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
        ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          x i₁ ^ (k - j) * ∏ m ∈ s, x m) (Measure.pi fun _ : Fin k ↦ μ) := by
    refine integrable_finsetSum _ fun j _ ↦ Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun s hs ↦ integrable_pow_erase_prod hmem i₁ s hs
  have hint2 : Integrable (fun x : Fin k → ℝ ↦
      (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) * ∏ i : Fin k, x i) (Measure.pi fun _ : Fin k ↦ μ) := by
    have hid : Integrable (fun y : ℝ ↦ y) μ := by
      simpa using integrable_pow_of_memLp hmem hk1
    exact (Integrable.fintype_prod_dep (f := fun _ : Fin k ↦ fun y : ℝ ↦ y) fun _ ↦ hid).const_mul _
  have h1 : ∫ x : Fin k → ℝ, heffernanKernel k x ∂(Measure.pi fun _ : Fin k ↦ μ) =
      (∑ j ∈ Finset.range (k - 1), ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
        ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          ∫ x : Fin k → ℝ, x i₁ ^ (k - j) * ∏ m ∈ s, x m ∂(Measure.pi fun _ : Fin k ↦ μ)) +
      (-1 : ℝ) ^ (k - 1) * ((k : ℝ) - 1) *
        ∫ x : Fin k → ℝ, ∏ i : Fin k, x i ∂(Measure.pi fun _ : Fin k ↦ μ) := by
    simp_rw [heffernanKernel_def]
    rw [integral_add hint1 hint2, integral_finsetSum _ fun j _ ↦ Integrable.const_mul
      (integrable_finsetSum _ fun i₁ _ ↦
        integrable_finsetSum _ fun s hs ↦ integrable_pow_erase_prod hmem i₁ s hs) _,
      integral_const_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    rw [integral_finsetSum _ fun i₁ _ ↦
      integrable_finsetSum _ fun s hs ↦ integrable_pow_erase_prod hmem i₁ s hs]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    exact integral_finsetSum _ fun s hs ↦ integrable_pow_erase_prod hmem i₁ s hs
  rw [h1]
  have hprod_id : ∫ x : Fin k → ℝ, ∏ i : Fin k, x i ∂(Measure.pi fun _ : Fin k ↦ μ) =
      moment id 1 μ ^ k := by
    rw [integral_fintype_prod_eq_pow (μ := μ) (fun y : ℝ ↦ y)]
    simp [moment_def, Fintype.card_fin]
  rw [hprod_id]
  have hterm : ∀ j ∈ Finset.range (k - 1),
      ((-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ)) *
        ∑ i₁ : Fin k, ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          ∫ x : Fin k → ℝ, x i₁ ^ (k - j) * ∏ m ∈ s, x m ∂(Measure.pi fun _ : Fin k ↦ μ) =
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * moment id (k - j) μ * moment id 1 μ ^ j := by
    intro j hj
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hsum_s : ∀ i₁ : Fin k,
        ∑ s ∈ (Finset.univ.erase i₁).powersetCard j,
          ∫ x : Fin k → ℝ, x i₁ ^ (k - j) * ∏ m ∈ s, x m ∂(Measure.pi fun _ : Fin k ↦ μ) =
        (((k - 1).choose j : ℕ) : ℝ) * (moment id (k - j) μ * moment id 1 μ ^ j) := by
      intro i₁
      rw [Finset.sum_congr rfl fun s hs ↦ integral_pi_pow_erase_prod i₁ s hs, Finset.sum_const,
        Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₁),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hsum_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hchoose : k * (k - 1).choose j = (k - j) * k.choose j := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Nat.succ_sub_one, Nat.succ_eq_add_one]
      have h := Nat.add_one_mul_choose_eq m (m - j)
      have hj_le : j ≤ m := by omega
      have h1 : m.choose (m - j) = m.choose j := Nat.choose_symm hj_le
      have h2 : (m + 1).choose (m - j + 1) = (m + 1).choose j := by
        conv_rhs => rw [← Nat.choose_symm (by omega : j ≤ m + 1)]
        congr 1
        omega
      have h3 : m - j + 1 = m + 1 - j := by omega
      rw [h1, h2, h3, Nat.mul_comm ((m + 1).choose j)] at h
      exact h
    have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k - j ≠ 0)
    have hchoose_r : (k : ℝ) * ((k - 1).choose j : ℝ) = ((k - j : ℕ) : ℝ) * (k.choose j : ℝ) := by
      exact_mod_cast hchoose
    calc
      (-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ) *
          ((k : ℝ) * ((((k - 1).choose j : ℕ) : ℝ) * (moment id (k - j) μ * moment id 1 μ ^ j))) =
          (-1 : ℝ) ^ j / ((k - j : ℕ) : ℝ) *
            (((k - j : ℕ) : ℝ) * (k.choose j : ℝ) * (moment id (k - j) μ * moment id 1 μ ^ j)) := by
        rw [← mul_assoc (k : ℝ), hchoose_r]
      _ = (-1 : ℝ) ^ j * (k.choose j : ℝ) * moment id (k - j) μ * moment id 1 μ ^ j := by
        field_simp [hkj_ne]
  rw [Finset.sum_congr rfl hterm]
  have hmem_max : MemLp id (max k 1 : ℕ) μ := by simpa [max_eq_left hk1] using hmem
  rw [centralMoment_eq_sum_moment_of_memLp hmem_max]
  have hrev : ∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * (-moment id 1 μ) ^ (k - r) * moment id r μ =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ j * (k.choose j : ℝ) * moment id (k - j) μ * moment id 1 μ ^ j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub : k + 1 - 1 - j = k - j := by omega
    have hch : k.choose (k - j) = k.choose j := Nat.choose_symm hj_le
    rw [hsub, hch, show k - (k - j) = j by omega,
      show -moment id 1 μ = (-1 : ℝ) * moment id 1 μ by ring, mul_pow]
    ring
  rw [hrev]
  have hk_split1 : Finset.range (k + 1) = insert k (Finset.range k) := Finset.range_add_one
  have hk_split2 : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    exact Finset.range_add_one
  rw [hk_split1, Finset.sum_insert Finset.notMem_range_self,
    hk_split2, Finset.sum_insert Finset.notMem_range_self]
  have hkm1 : k - (k - 1) = 1 := by omega
  have hkk : k - k = 0 := Nat.sub_self k
  have hm0 : moment id 0 μ = 1 := by simp [moment_def]
  have hc_km1 : (k.choose (k - 1) : ℝ) = k := by
    have : k.choose (k - 1) = k.choose 1 := by
      conv_rhs => rw [← Nat.choose_symm (by omega : 1 ≤ k)]
    rw [this, Nat.choose_one_right]
  have hc_kk : (k.choose k : ℝ) = 1 := by simp
  have hpowk : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    ring
  have hm1_pow : moment id 1 μ * moment id 1 μ ^ (k - 1) = moment id 1 μ ^ k := by
    conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  rw [hkm1, hkk, hm0, hc_km1, hc_kk, hpowk]
  linear_combination ((-1 : ℝ) ^ (k - 1) * (k : ℝ)) * hm1_pow.symm

/-- Unbiasedness of `empiricalUStat k (heffernanKernel k)` under product measures (`2 ≤ k ≤ n`). -/
theorem integral_pi_empiricalUStat_heffernanKernel {k n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hk : 2 ≤ k) (hkn : k ≤ n) (hmem : MemLp id k μ) :
    ∫ x : Fin n → ℝ, empiricalUStat k (heffernanKernel k) x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      centralMoment id k μ := by
  have hint : ∀ e : Fin k ↪o Fin n,
      Integrable (fun x : Fin n → ℝ ↦ heffernanKernel k (x ∘ e))
        (Measure.pi fun _ : Fin n ↦ μ) := by
    intro e
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    exact hmp.integrable_comp_of_integrable (integrable_pi_heffernanKernel (by omega) hmem)
  simp_rw [empiricalUStat_def]
  rw [integral_const_mul, integral_finsetSum _ fun e _ ↦ hint e]
  have heach : ∀ e : Fin k ↪o Fin n,
      ∫ x : Fin n → ℝ, heffernanKernel k (x ∘ e) ∂(Measure.pi fun _ : Fin n ↦ μ) =
        centralMoment id k μ := by
    intro e
    have hmp := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ μ) e.toEmbedding
    have hint_pi := integrable_pi_heffernanKernel (by omega) hmem
    calc
      ∫ x : Fin n → ℝ, heffernanKernel k (x ∘ e) ∂(Measure.pi fun _ : Fin n ↦ μ) =
          ∫ y : Fin k → ℝ, heffernanKernel k y
            ∂((Measure.pi fun _ : Fin n ↦ μ).map (fun x i ↦ x (e.toEmbedding i))) :=
        (integral_map hmp.measurable.aemeasurable
          (by simpa only [hmp.map_eq] using hint_pi.aestronglyMeasurable)).symm
      _ = ∫ y : Fin k → ℝ, heffernanKernel k y ∂(Measure.pi fun _ : Fin k ↦ μ) := by
        rw [hmp.map_eq]
      _ = centralMoment id k μ := integral_pi_heffernanKernel hk hmem
  simp_rw [heach, Finset.sum_const, Finset.card_univ, card_orderEmbedding_fin, nsmul_eq_mul]
  have hne : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  field_simp [hne]

/-- Unbiasedness of `orderedUStatistic (heffernanKernel k)` under product measures (`2 ≤ k ≤ n`). -/
theorem integral_pi_orderedUStatistic_heffernanKernel {k n : ℕ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hk : 2 ≤ k) (hkn : k ≤ n) (hmem : MemLp id k μ) :
    ∫ x : Fin n → ℝ, orderedUStatistic (heffernanKernel k) x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      centralMoment id k μ := by
  simp_rw [← empiricalUStat_eq_orderedUStatistic (isSymmetricKernel_heffernanKernel k)]
  exact integral_pi_empiricalUStat_heffernanKernel hk hkn hmem

end Unbiasedness

end PaperLib.ProbabilityTheory
