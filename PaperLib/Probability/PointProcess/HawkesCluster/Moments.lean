module

public import PaperLib.Probability.PointProcess.HawkesCluster.Tree

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.Independence.RandomPrefix

/-!
# Subcritical Hawkes–Oakes Cluster-Size Moments

Computes exact moments up to order three for the Ulam–Harris Hawkes–Oakes cluster size
`clusterSizeENN` and `clusterSize` under `hawkesClusterLaw φ` in the subcritical regime
`m = ∫ t in Ici 0, φ t < 1`, establishing almost-sure finiteness and `L³` membership.

## Main declarations

- `ProbabilityTheory.lintegral_clusterSizeENN`, `ProbabilityTheory.ae_clusterSizeENN_lt_top`
- `ProbabilityTheory.memLp_clusterSize_three`
- `ProbabilityTheory.integral_clusterSize`, `ProbabilityTheory.integral_sq_clusterSize`,
  `ProbabilityTheory.integral_cube_clusterSize`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section ClusterSizeMoments

private lemma lintegral_poissonMeasure_natCast (r : ℝ≥0) :
    ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) := by
  have h := lintegral_ofReal_poissonMeasure (f := fun k : ℕ ↦ (k : ℝ))
    (fun k ↦ Nat.cast_nonneg k) r (by
      simpa using hasSum_descFactorial_poissonMeasure r 1)
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using h

private lemma lintegral_poissonMeasure_desc2 (r : ℝ≥0) :
    ∫⁻ k : ℕ, ((k * (k - 1) : ℕ) : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) ^ 2 := by
  have h := lintegral_ofReal_poissonMeasure (f := fun k : ℕ ↦ ((k.descFactorial 2 : ℕ) : ℝ))
    (fun k ↦ Nat.cast_nonneg _) r (hasSum_descFactorial_poissonMeasure r 2)
  have hdesc (k : ℕ) : k.descFactorial 2 = k * (k - 1) := by
    simp [Nat.descFactorial_succ]; ring
  simp only [hdesc, ENNReal.ofReal_natCast] at h
  rw [h, ENNReal.ofReal_pow (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]

private lemma lintegral_poissonMeasure_desc3 (r : ℝ≥0) :
    ∫⁻ k : ℕ, ((k * (k - 1) * (k - 2) : ℕ) : ℝ≥0∞) ∂poissonMeasure r = (r : ℝ≥0∞) ^ 3 := by
  have h := lintegral_ofReal_poissonMeasure (f := fun k : ℕ ↦ ((k.descFactorial 3 : ℕ) : ℝ))
    (fun k ↦ Nat.cast_nonneg _) r (hasSum_descFactorial_poissonMeasure r 3)
  have hdesc (k : ℕ) : k.descFactorial 3 = k * (k - 1) * (k - 2) := by
    simp [Nat.descFactorial_succ]; ring
  simp only [hdesc, ENNReal.ofReal_natCast] at h
  rw [h, ENNReal.ofReal_pow (NNReal.coe_nonneg r), ENNReal.ofReal_coe_nnreal]

private lemma lintegral_pi_fin_sum_pow_one {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∫⁻ x : Fin n → X, (∑ i : Fin n, g (x i)) ∂Measure.pi (fun _ ↦ Q) =
      (n : ℝ≥0∞) * ∫⁻ y, g y ∂Q := by
  rw [lintegral_finsetSum (f := fun i (x : Fin n → X) ↦ g (x i)) Finset.univ
    (fun i _ ↦ hg.comp (measurable_pi_apply i))]
  have hterm (i : Fin n) : ∫⁻ x : Fin n → X, g (x i) ∂Measure.pi (fun _ ↦ Q) = ∫⁻ y, g y ∂Q :=
    (measurePreserving_eval (fun _ : Fin n ↦ Q) i).lintegral_comp hg
  simp [hterm]

private lemma lintegral_pi_fin_mul_pair {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫⁻ x : Fin n → X, g (x i) * g (x j) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ y, g y ∂Q) * ∫⁻ y, g y ∂Q := by
  have hlaw : IndepFun (fun x : Fin n → X ↦ x i) (fun x : Fin n → X ↦ x j)
      (Measure.pi fun _ ↦ Q) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hij
  have hgij : IndepFun (fun x : Fin n → X ↦ g (x i)) (fun x : Fin n → X ↦ g (x j))
      (Measure.pi fun _ ↦ Q) := hlaw.comp hg hg
  have hmul : ∫⁻ x : Fin n → X, g (x i) * g (x j) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ x : Fin n → X, g (x i) ∂Measure.pi (fun _ ↦ Q)) *
        ∫⁻ x : Fin n → X, g (x j) ∂Measure.pi (fun _ ↦ Q) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hg.comp (measurable_pi_apply i)) (hg.comp (measurable_pi_apply j)) hgij
  rw [hmul, (measurePreserving_eval (fun _ : Fin n ↦ Q) i).lintegral_comp hg,
    (measurePreserving_eval (fun _ : Fin n ↦ Q) j).lintegral_comp hg]

private lemma lintegral_pi_fin_mul_triple {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g)
    {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∫⁻ x : Fin n → X, g (x i) * g (x j) * g (x k) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ y, g y ∂Q) ^ 3 := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin n ↦ Q) fun _ ↦ aemeasurable_id)
  have hpair : IndepFun (fun x : Fin n → X ↦ (x i, x j)) (fun x : Fin n → X ↦ x k)
      (Measure.pi fun _ ↦ Q) := by
    have h1 := hind.indepFun_finset ({i, j} : Finset (Fin n)) ({k} : Finset (Fin n))
      (by simp [hik.symm, hjk.symm]) (fun m ↦ measurable_pi_apply m)
    exact h1.comp
      ((measurable_pi_apply (⟨i, by simp⟩ : ({i, j} : Finset (Fin n)))).prodMk
        (measurable_pi_apply (⟨j, by simp⟩ : ({i, j} : Finset (Fin n)))))
      (measurable_pi_apply (⟨k, by simp⟩ : ({k} : Finset (Fin n))))
  have hprod : IndepFun (fun x : Fin n → X ↦ g (x i) * g (x j)) (fun x : Fin n → X ↦ g (x k))
      (Measure.pi fun _ ↦ Q) :=
    hpair.comp ((hg.comp measurable_fst).mul (hg.comp measurable_snd)) hg
  have hmul : ∫⁻ x : Fin n → X, g (x i) * g (x j) * g (x k) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ x : Fin n → X, g (x i) * g (x j) ∂Measure.pi (fun _ ↦ Q)) *
        ∫⁻ x : Fin n → X, g (x k) ∂Measure.pi (fun _ ↦ Q) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j)))
      (hg.comp (measurable_pi_apply k)) hprod
  rw [hmul, lintegral_pi_fin_mul_pair hg hij,
    (measurePreserving_eval (fun _ : Fin n ↦ Q) k).lintegral_comp hg]
  ring

private lemma lintegral_pi_fin_mul_sq_single {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g)
    {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∫⁻ x : Fin n → X, g (x i) ^ 2 * g (x j) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ y, g y ^ 2 ∂Q) * ∫⁻ y, g y ∂Q := by
  have hlaw : IndepFun (fun x : Fin n → X ↦ x i) (fun x : Fin n → X ↦ x j)
      (Measure.pi fun _ ↦ Q) :=
    (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun hij
  have hgij : IndepFun (fun x : Fin n → X ↦ g (x i) ^ 2) (fun x : Fin n → X ↦ g (x j))
      (Measure.pi fun _ ↦ Q) := hlaw.comp (hg.pow_const 2) hg
  have hmul : ∫⁻ x : Fin n → X, g (x i) ^ 2 * g (x j) ∂Measure.pi (fun _ ↦ Q) =
      (∫⁻ x : Fin n → X, g (x i) ^ 2 ∂Measure.pi (fun _ ↦ Q)) *
        ∫⁻ x : Fin n → X, g (x j) ∂Measure.pi (fun _ ↦ Q) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((hg.pow_const 2).comp (measurable_pi_apply i))
      (hg.comp (measurable_pi_apply j)) hgij
  rw [hmul, (measurePreserving_eval (fun _ : Fin n ↦ Q) i).lintegral_comp (hg.pow_const 2),
    (measurePreserving_eval (fun _ : Fin n ↦ Q) j).lintegral_comp hg]

private lemma lintegral_pi_fin_sum_pow_two {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∫⁻ x : Fin n → X, (∑ i : Fin n, g (x i)) ^ 2 ∂Measure.pi (fun _ ↦ Q) =
      (n : ℝ≥0∞) * (∫⁻ y, g y ^ 2 ∂Q) +
        ((n * (n - 1) : ℕ) : ℝ≥0∞) * (∫⁻ y, g y ∂Q) ^ 2 := by
  have hexp (x : Fin n → X) : (∑ i : Fin n, g (x i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, g (x i) * g (x j) := by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [lintegral_finsetSum (f := fun i (x : Fin n → X) ↦ ∑ j : Fin n, g (x i) * g (x j))
    Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))]
  have hinner (i : Fin n) :
      ∫⁻ x : Fin n → X, ∑ j : Fin n, g (x i) * g (x j) ∂Measure.pi (fun _ ↦ Q) =
        (∫⁻ y, g y ^ 2 ∂Q) + ((n - 1 : ℕ) : ℝ≥0∞) * (∫⁻ y, g y ∂Q) ^ 2 := by
    rw [lintegral_finsetSum (f := fun j (x : Fin n → X) ↦ g (x i) * g (x j))
      Finset.univ fun j _ ↦
        (hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · have hsq (x : Fin n → X) : g (x i) * g (x i) = g (x i) ^ 2 := (sq (g (x i))).symm
      simp_rw [hsq]
      exact (measurePreserving_eval (fun _ : Fin n ↦ Q) i).lintegral_comp (hg.pow_const 2)
    · have hterm : ∀ j ∈ Finset.univ.erase i,
          ∫⁻ x : Fin n → X, g (x i) * g (x j) ∂Measure.pi (fun _ ↦ Q) =
            (∫⁻ y, g y ∂Q) ^ 2 := fun j hj ↦ by
        rw [lintegral_pi_fin_mul_pair hg (Finset.ne_of_mem_erase hj).symm, sq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
  congr 1
  rw [Nat.cast_mul, mul_assoc]

private lemma lintegral_pi_fin_sum_pow_three {X : Type*} [MeasurableSpace X]
    {Q : Measure X} [IsProbabilityMeasure Q] {g : X → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    ∫⁻ x : Fin n → X, (∑ i : Fin n, g (x i)) ^ 3 ∂Measure.pi (fun _ ↦ Q) =
      (n : ℝ≥0∞) * (∫⁻ y, g y ^ 3 ∂Q) +
        3 * ((n * (n - 1) : ℕ) : ℝ≥0∞) * (∫⁻ y, g y ^ 2 ∂Q) * (∫⁻ y, g y ∂Q) +
        ((n * (n - 1) * (n - 2) : ℕ) : ℝ≥0∞) * (∫⁻ y, g y ∂Q) ^ 3 := by
  let μ := Measure.pi (fun _ : Fin n ↦ Q)
  let m1 := ∫⁻ y, g y ∂Q
  let m2 := ∫⁻ y, g y ^ 2 ∂Q
  let m3 := ∫⁻ y, g y ^ 3 ∂Q
  have hexp (x : Fin n → X) : (∑ i : Fin n, g (x i)) ^ 3 =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, g (x i) * g (x j) * g (x k) := by
    rw [pow_succ, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
  simp_rw [hexp]
  rw [lintegral_finsetSum
    (f := fun i (x : Fin n → X) ↦ ∑ j : Fin n, ∑ k : Fin n, g (x i) * g (x j) * g (x k))
    Finset.univ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
      ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).mul
        (hg.comp (measurable_pi_apply k))]
  have hI (i : Fin n) :
      ∫⁻ x, ∑ j : Fin n, ∑ k : Fin n, g (x i) * g (x j) * g (x k) ∂μ =
        m3 + 3 * ((n - 1 : ℕ) : ℝ≥0∞) * m2 * m1 +
          (((n - 1) * (n - 2) : ℕ) : ℝ≥0∞) * m1 ^ 3 := by
    rw [lintegral_finsetSum
      (f := fun j (x : Fin n → X) ↦ ∑ k : Fin n, g (x i) * g (x j) * g (x k))
      Finset.univ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
        ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).mul
          (hg.comp (measurable_pi_apply k)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag :
        ∫⁻ x, ∑ k : Fin n, g (x i) * g (x i) * g (x k) ∂μ =
          m3 + ((n - 1 : ℕ) : ℝ≥0∞) * m2 * m1 := by
      rw [lintegral_finsetSum (f := fun k (x : Fin n → X) ↦ g (x i) * g (x i) * g (x k))
        Finset.univ fun k _ ↦
          ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply i))).mul
            (hg.comp (measurable_pi_apply k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · have hcube (x : Fin n → X) : g (x i) * g (x i) * g (x i) = g (x i) ^ 3 := by ring
        simp_rw [hcube]
        exact (measurePreserving_eval (fun _ : Fin n ↦ Q) i).lintegral_comp (hg.pow_const 3)
      · have hterm : ∀ k ∈ Finset.univ.erase i,
            ∫⁻ x, g (x i) * g (x i) * g (x k) ∂μ = m2 * m1 := fun k hk ↦ by
          have hsq (x : Fin n → X) : g (x i) * g (x i) * g (x k) = g (x i) ^ 2 * g (x k) := by ring
          simp_rw [hsq]
          exact lintegral_pi_fin_mul_sq_single hg (Finset.ne_of_mem_erase hk).symm
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
    have hoff : ∀ j ∈ Finset.univ.erase i,
        ∫⁻ x, ∑ k : Fin n, g (x i) * g (x j) * g (x k) ∂μ =
          2 * m2 * m1 + ((n - 2 : ℕ) : ℝ≥0∞) * m1 ^ 3 := fun j hj ↦ by
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [lintegral_finsetSum (f := fun k (x : Fin n → X) ↦ g (x i) * g (x j) * g (x k))
        Finset.univ fun k _ ↦
          ((hg.comp (measurable_pi_apply i)).mul (hg.comp (measurable_pi_apply j))).mul
            (hg.comp (measurable_pi_apply k)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      have hki : ∫⁻ x, g (x i) * g (x j) * g (x i) ∂μ = m2 * m1 := by
        have hsq (x : Fin n → X) : g (x i) * g (x j) * g (x i) = g (x i) ^ 2 * g (x j) := by ring
        simp_rw [hsq]
        exact lintegral_pi_fin_mul_sq_single hg hij
      have hkj : ∫⁻ x, g (x i) * g (x j) * g (x j) ∂μ = m2 * m1 := by
        have hsq (x : Fin n → X) : g (x i) * g (x j) * g (x j) = g (x j) ^ 2 * g (x i) := by ring
        simp_rw [hsq]
        exact lintegral_pi_fin_mul_sq_single hg hij.symm
      have hk_other : ∀ k ∈ (Finset.univ.erase i).erase j,
          ∫⁻ x, g (x i) * g (x j) * g (x k) ∂μ = m1 ^ 3 := fun k hk ↦ by
        have hkj' : k ≠ j := Finset.ne_of_mem_erase hk
        have hki' : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
        exact lintegral_pi_fin_mul_triple hg hij hki'.symm hkj'.symm
      rw [hki, hkj, Finset.sum_congr rfl hk_other, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, show n - 1 - 1 = n - 2 by omega]
      ring
    rw [hdiag, Finset.sum_congr rfl hoff, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    ring
  dsimp only [μ] at hI
  simp_rw [hI]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ((n * (n - 1) : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) * ((n - 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
    show ((n * (n - 1) * (n - 2) : ℕ) : ℝ≥0∞) =
      (n : ℝ≥0∞) * (((n - 1) * (n - 2) : ℕ) : ℝ≥0∞) by push_cast; ring]
  ring

private lemma lintegral_clusterSizeLe_pow_step {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0)) (d : ℕ) :
    let P := hawkesClusterLaw φ
    let m : ℝ≥0∞ := ENNReal.ofReal (∫ t in Ici 0, φ t)
    let a1 := ∫⁻ ω, clusterSizeLe d ω ∂P
    let a2 := ∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P
    let a3 := ∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P
    (∫⁻ ω, clusterSizeLe (d + 1) ω ∂P = 1 + m * a1) ∧
    (∫⁻ ω, clusterSizeLe (d + 1) ω ^ 2 ∂P = (1 + m * a1) ^ 2 + m * a2) ∧
    (∫⁻ ω, clusterSizeLe (d + 1) ω ^ 3 ∂P =
      (1 + m * a1) ^ 3 + 3 * m * (1 + m * a1) * a2 + m * a3) := by
  have := isFiniteMeasure_offspringIntensity hφ hφ₀ hφi
  let P := hawkesClusterLaw φ
  let r : ℝ≥0 := (offspringIntensity φ univ).toNNReal
  have hr_coe : (r : ℝ≥0∞) = ENNReal.ofReal (∫ t in Ici 0, φ t) := by
    rw [ENNReal.coe_toNNReal (measure_ne_top _ _), offspringIntensity_univ hφ hφ₀ hφi]
  let N0 : (List ℕ → Measure ℝ≥0) → ℕ := fun ω ↦ ⌊(ω [] univ).toNNReal⌋₊
  have hm_floor : Measurable fun ν : Measure ℝ≥0 ↦ ⌊(ν univ).toNNReal⌋₊ :=
    Measurable.nat_floor (ENNReal.measurable_toNNReal.comp (Measure.measurable_coe .univ))
  have hN0_m : Measurable N0 := hm_floor.comp (measurable_pi_apply [])
  have hN0_law : HasLaw N0 (poissonMeasure r) P :=
    (isPoissonRandomMeasure_root φ).hasLaw_natFloor .univ (measure_lt_top _ _)
  have hNZ : IndepFun N0 (fun ω i ↦ clusterSubtree i ω) P :=
    (indepFun_root_clusterSubtree φ).comp hm_floor measurable_id
  have hind : iIndepFun clusterSubtree P := iIndepFun_clusterSubtree φ
  have hZ : ∀ i, HasLaw (clusterSubtree i) P P := fun i ↦
    ⟨(measurable_clusterSubtree i).aemeasurable, (measurePreserving_clusterSubtree φ i).map_eq⟩
  let g : (List ℕ → Measure ℝ≥0) → ℝ≥0∞ := clusterSizeLe d
  have hg : Measurable g := measurable_clusterSizeLe d
  let a1 := ∫⁻ ω, g ω ∂P
  let a2 := ∫⁻ ω, g ω ^ 2 ∂P
  let a3 := ∫⁻ ω, g ω ^ 3 ∂P
  have hae := ae_clusterSizeLe_succ_eq_sum_range hφ hφ₀ hφi d
  have hS1 : ∫⁻ ω, (∑ i : Fin (N0 ω), g (clusterSubtree i ω)) ∂P = (r : ℝ≥0∞) * a1 := by
    rw [hNZ.lintegral_random_prefix hind hZ hN0_law (h := fun n x ↦ ∑ i : Fin n, g (x i))
      (fun n ↦ Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i))]
    simp_rw [lintegral_pi_fin_sum_pow_one hg]
    rw [lintegral_mul_const _ Measurable.of_discrete, lintegral_poissonMeasure_natCast]
  have hS2 : ∫⁻ ω, (∑ i : Fin (N0 ω), g (clusterSubtree i ω)) ^ 2 ∂P =
      (r : ℝ≥0∞) * a2 + (r : ℝ≥0∞) ^ 2 * a1 ^ 2 := by
    rw [hNZ.lintegral_random_prefix hind hZ hN0_law (h := fun n x ↦ (∑ i : Fin n, g (x i)) ^ 2)
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)).pow_const 2)]
    simp_rw [lintegral_pi_fin_sum_pow_two hg]
    rw [lintegral_add_left (by fun_prop), lintegral_mul_const _ Measurable.of_discrete,
      lintegral_mul_const _ Measurable.of_discrete, lintegral_poissonMeasure_natCast,
      lintegral_poissonMeasure_desc2]
  have hS3 : ∫⁻ ω, (∑ i : Fin (N0 ω), g (clusterSubtree i ω)) ^ 3 ∂P =
      (r : ℝ≥0∞) * a3 + 3 * (r : ℝ≥0∞) ^ 2 * a2 * a1 + (r : ℝ≥0∞) ^ 3 * a1 ^ 3 := by
    rw [hNZ.lintegral_random_prefix hind hZ hN0_law (h := fun n x ↦ (∑ i : Fin n, g (x i)) ^ 3)
      (fun n ↦ (Finset.measurable_sum _ fun i _ ↦ hg.comp (measurable_pi_apply i)).pow_const 3)]
    simp_rw [lintegral_pi_fin_sum_pow_three hg]
    change ∫⁻ n : ℕ, ((n : ℝ≥0∞) * a3 + 3 * ((n * (n - 1) : ℕ) : ℝ≥0∞) * a2 * a1 +
        ((n * (n - 1) * (n - 2) : ℕ) : ℝ≥0∞) * a1 ^ 3) ∂poissonMeasure r = _
    rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_mul_const a3 Measurable.of_discrete,
      lintegral_mul_const (a1 ^ 3) Measurable.of_discrete]
    have hmid : (∫⁻ n : ℕ, 3 * ((n * (n - 1) : ℕ) : ℝ≥0∞) * a2 * a1 ∂poissonMeasure r) =
        3 * (r : ℝ≥0∞) ^ 2 * a2 * a1 := by
      have heq : (fun n : ℕ ↦ 3 * ((n * (n - 1) : ℕ) : ℝ≥0∞) * a2 * a1) =
          fun n ↦ ((n * (n - 1) : ℕ) : ℝ≥0∞) * (3 * a2 * a1) := by ext n; ring
      rw [heq, lintegral_mul_const _ Measurable.of_discrete, lintegral_poissonMeasure_desc2]; ring
    rw [hmid, lintegral_poissonMeasure_natCast, lintegral_poissonMeasure_desc3]
  have hfin_eq (ω : List ℕ → Measure ℝ≥0) :
      ∑ i ∈ Finset.range (N0 ω), g (clusterSubtree i ω) =
        ∑ i : Fin (N0 ω), g (clusterSubtree i ω) :=
    (Fin.sum_univ_eq_sum_range (fun i ↦ g (clusterSubtree i ω)) (N0 ω)).symm
  let Y : (List ℕ → Measure ℝ≥0) → ℝ≥0∞ := fun ω ↦ ∑ i : Fin (N0 ω), g (clusterSubtree i ω)
  have hY_m : Measurable Y := by
    have heq : Y = (fun p : ℕ × (ℕ → List ℕ → Measure ℝ≥0) ↦
        ∑ i : Fin p.1, g (p.2 i)) ∘ (fun ω ↦ (N0 ω, fun i ↦ clusterSubtree i ω)) := rfl
    rw [heq]
    refine (measurable_from_prod_countable_right fun n ↦
      Finset.measurable_sum Finset.univ fun i : Fin n ↦ fun _ ↦
        hg.comp (measurable_pi_apply (i : ℕ))).comp ?_
    exact hN0_m.prodMk (measurable_pi_iff.mpr measurable_clusterSubtree)
  have haeY : clusterSizeLe (d + 1) =ᵐ[P] fun ω ↦ 1 + Y ω := by
    filter_upwards [hae] with ω hω
    change clusterSizeLe (d + 1) ω = 1 + ∑ i : Fin (N0 ω), g (clusterSubtree i ω)
    rw [← hfin_eq ω]
    exact hω
  refine ⟨?_, ?_, ?_⟩
  · rw [lintegral_congr_ae haeY, lintegral_add_left measurable_const, lintegral_one, measure_univ,
      hS1, hr_coe]
  · have hae2 : (fun ω ↦ clusterSizeLe (d + 1) ω ^ 2) =ᵐ[P]
        fun ω ↦ 1 + 2 * Y ω + Y ω ^ 2 :=
      haeY.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
    rw [lintegral_congr_ae hae2, lintegral_add_left (by fun_prop),
      lintegral_add_left measurable_const, lintegral_one, measure_univ,
      lintegral_const_mul _ hY_m, hS1, hS2, hr_coe]
    ring
  · have hae3 : (fun ω ↦ clusterSizeLe (d + 1) ω ^ 3) =ᵐ[P]
        fun ω ↦ 1 + 3 * Y ω + 3 * Y ω ^ 2 + Y ω ^ 3 :=
      haeY.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω]; ring
    rw [lintegral_congr_ae hae3, lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
      lintegral_add_left measurable_const, lintegral_one, measure_univ,
      lintegral_const_mul _ hY_m, lintegral_const_mul _ (hY_m.pow_const 2), hS1, hS2, hS3, hr_coe]
    ring

private lemma lintegral_clusterSizeLe_le_moments {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) :
    let P := hawkesClusterLaw φ
    let m : ℝ := ∫ t in Ici 0, φ t
    ∀ d : ℕ,
      (∫⁻ ω, clusterSizeLe d ω ∂P ≤ ENNReal.ofReal (1 / (1 - m))) ∧
      (∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P ≤ ENNReal.ofReal (1 / (1 - m) ^ 3)) ∧
      (∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P ≤ ENNReal.ofReal ((1 + 2 * m) / (1 - m) ^ 5)) := by
  intro P m d
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Ici hφ₀
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  induction d with
  | zero =>
    simp only [clusterSizeLe_zero, one_pow, lintegral_one, measure_univ]
    refine ⟨?_, ?_, ?_⟩
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by rw [one_div]; exact one_le_inv₀ h1m |>.mpr (by linarith))
    · rw [← ENNReal.ofReal_one]
      have hle : (1 - m) ^ 3 ≤ 1 := by
        have h1 : 1 - m ≤ 1 := by linarith
        exact pow_le_one₀ h1m.le h1
      exact ENNReal.ofReal_le_ofReal (by
        rw [le_div_iff₀ (pow_pos h1m 3), one_mul]; exact hle)
    · rw [← ENNReal.ofReal_one]
      have hle : (1 - m) ^ 5 ≤ 1 + 2 * m := by
        have h1 : (1 - m) ^ 5 ≤ 1 := pow_le_one₀ h1m.le (by linarith)
        linarith
      exact ENNReal.ofReal_le_ofReal (by
        rw [le_div_iff₀ (pow_pos h1m 5), one_mul]; exact hle)
  | succ d ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨hs1, hs2, hs3⟩ := lintegral_clusterSizeLe_pow_step hφ hφ₀ hφi d
    have hμ1 : 1 + m * (1 / (1 - m)) = 1 / (1 - m) := by field_simp [h1m.ne']; ring
    have hμ2 : (1 / (1 - m)) ^ 2 + m * (1 / (1 - m) ^ 3) = 1 / (1 - m) ^ 3 := by
      field_simp [h1m.ne']; ring
    have hμ3 : (1 / (1 - m)) ^ 3 + 3 * m * (1 / (1 - m)) * (1 / (1 - m) ^ 3) +
        m * ((1 + 2 * m) / (1 - m) ^ 5) = (1 + 2 * m) / (1 - m) ^ 5 := by
      field_simp [h1m.ne']; ring
    have hstep1 : 1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P ≤
        ENNReal.ofReal (1 / (1 - m)) := by
      calc 1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P
          ≤ ENNReal.ofReal 1 + ENNReal.ofReal m * ENNReal.ofReal (1 / (1 - m)) := by
            rw [ENNReal.ofReal_one]; gcongr
        _ = ENNReal.ofReal (1 + m * (1 / (1 - m))) := by
            rw [← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        _ = ENNReal.ofReal (1 / (1 - m)) := by rw [hμ1]
    refine ⟨hs1.trans_le hstep1, ?_, ?_⟩
    · rw [hs2]
      calc (1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) ^ 2 +
            ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P
          ≤ ENNReal.ofReal (1 / (1 - m)) ^ 2 +
            ENNReal.ofReal m * ENNReal.ofReal (1 / (1 - m) ^ 3) := by gcongr
        _ = ENNReal.ofReal ((1 / (1 - m)) ^ 2 + m * (1 / (1 - m) ^ 3)) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hm0,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal (1 / (1 - m) ^ 3) := by rw [hμ2]
    · rw [hs3]
      calc (1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) ^ 3 +
            3 * ENNReal.ofReal m * (1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) *
              (∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P) +
            ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P
          ≤ ENNReal.ofReal (1 / (1 - m)) ^ 3 +
            ENNReal.ofReal 3 * ENNReal.ofReal m * ENNReal.ofReal (1 / (1 - m)) *
              ENNReal.ofReal (1 / (1 - m) ^ 3) +
            ENNReal.ofReal m * ENNReal.ofReal ((1 + 2 * m) / (1 - m) ^ 5) := by
              rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num]; gcongr
        _ = ENNReal.ofReal ((1 / (1 - m)) ^ 3 +
              3 * m * (1 / (1 - m)) * (1 / (1 - m) ^ 3) +
              m * ((1 + 2 * m) / (1 - m) ^ 5)) := by
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul hm0, ← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
        _ = ENNReal.ofReal ((1 + 2 * m) / (1 - m) ^ 5) := by rw [hμ3]

private lemma lintegral_clusterSizeENN_pow_eq (φ : ℝ → ℝ) (k : ℕ) :
    (⨆ d : ℕ, ∫⁻ ω, clusterSizeLe d ω ^ k ∂hawkesClusterLaw φ) =
      ∫⁻ ω, clusterSizeENN ω ^ k ∂hawkesClusterLaw φ := by
  have hmono : Monotone fun d ω ↦ clusterSizeLe d ω ^ k := fun d₁ d₂ hd ω ↦
    pow_le_pow_left (monotone_clusterSizeLe ω hd) k
  rw [← lintegral_iSup (fun d ↦ (measurable_clusterSizeLe d).pow_const k) hmono]
  refine lintegral_congr fun ω ↦ ?_
  have hsup : (⨆ d : ℕ, clusterSizeLe d ω ^ k) = (⨆ d : ℕ, clusterSizeLe d ω) ^ k := by
    refine le_antisymm (iSup_le fun d ↦
      pow_le_pow_left (le_iSup (fun n ↦ clusterSizeLe n ω) d) k) ?_
    exact le_of_tendsto (((ENNReal.continuous_pow k).tendsto _).comp
      (tendsto_atTop_iSup (monotone_clusterSizeLe ω)))
      (Eventually.of_forall fun d ↦ le_iSup (fun n ↦ clusterSizeLe n ω ^ k) d)
  simpa only [iSup_clusterSizeLe] using hsup

private lemma lintegral_clusterSizeENN_moments {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) :
    let P := hawkesClusterLaw φ
    let m : ℝ := ∫ t in Ici 0, φ t
    (∫⁻ ω, clusterSizeENN ω ∂P = ENNReal.ofReal (1 / (1 - m))) ∧
    (∫⁻ ω, clusterSizeENN ω ^ 2 ∂P = ENNReal.ofReal (1 / (1 - m) ^ 3)) ∧
    (∫⁻ ω, clusterSizeENN ω ^ 3 ∂P = ENNReal.ofReal ((1 + 2 * m) / (1 - m) ^ 5)) := by
  intro P m
  have hm0 : 0 ≤ m := setIntegral_nonneg measurableSet_Ici hφ₀
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  let I1 := ∫⁻ ω, clusterSizeENN ω ∂P
  let I2 := ∫⁻ ω, clusterSizeENN ω ^ 2 ∂P
  let I3 := ∫⁻ ω, clusterSizeENN ω ^ 3 ∂P
  have hsup1 : (⨆ d : ℕ, ∫⁻ ω, clusterSizeLe d ω ∂P) = I1 := by
    simpa only [pow_one] using lintegral_clusterSizeENN_pow_eq φ 1
  have hsup2 : (⨆ d : ℕ, ∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P) = I2 :=
    lintegral_clusterSizeENN_pow_eq φ 2
  have hsup3 : (⨆ d : ℕ, ∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P) = I3 :=
    lintegral_clusterSizeENN_pow_eq φ 3
  have hmono (k : ℕ) : Monotone fun d ↦ ∫⁻ ω, clusterSizeLe d ω ^ k ∂P := fun d₁ d₂ hd ↦
    lintegral_mono fun ω ↦ pow_le_pow_left (monotone_clusterSizeLe ω hd) k
  have ht1 : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe d ω ∂P) atTop (𝓝 I1) := by
    have h := tendsto_atTop_iSup (show Monotone fun d ↦ ∫⁻ ω, clusterSizeLe d ω ∂P from by
      simpa only [pow_one] using hmono 1)
    rwa [hsup1] at h
  have ht2 : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P) atTop (𝓝 I2) := by
    have h := tendsto_atTop_iSup (hmono 2)
    rwa [hsup2] at h
  have ht3 : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P) atTop (𝓝 I3) := by
    have h := tendsto_atTop_iSup (hmono 3)
    rwa [hsup3] at h
  have hfin1 : I1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| by
    rw [← hsup1]
    exact iSup_le fun d ↦ (lintegral_clusterSizeLe_le_moments hφ hφ₀ hφi hm d).1
  have hfin2 : I2 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| by
    rw [← hsup2]
    exact iSup_le fun d ↦ (lintegral_clusterSizeLe_le_moments hφ hφ₀ hφi hm d).2.1
  have hfin3 : I3 ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| by
    rw [← hsup3]
    exact iSup_le fun d ↦ (lintegral_clusterSizeLe_le_moments hφ hφ₀ hφi hm d).2.2
  have heq1 : I1 = 1 + ENNReal.ofReal m * I1 := by
    have hL : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe (d + 1) ω ∂P) atTop (𝓝 I1) :=
      ht1.comp (tendsto_add_atTop_nat 1)
    have hR : Tendsto (fun d ↦ 1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) atTop
        (𝓝 (1 + ENNReal.ofReal m * I1)) :=
      tendsto_const_nhds.add ((ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top)))
    exact tendsto_nhds_unique hL (hR.congr fun d ↦
      (lintegral_clusterSizeLe_pow_step hφ hφ₀ hφi d).1.symm)
  have hI1_real : I1.toReal = 1 / (1 - m) := by
    have h := congrArg ENNReal.toReal heq1
    rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1),
      ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0] at h
    have : (1 - m) * I1.toReal = 1 := by linarith
    exact eq_div_of_mul_eq h1m.ne' (by linarith)
  have hI1 : I1 = ENNReal.ofReal (1 / (1 - m)) := by
    rw [← ENNReal.ofReal_toReal hfin1, hI1_real]
  have heq2 : I2 = (1 + ENNReal.ofReal m * I1) ^ 2 + ENNReal.ofReal m * I2 := by
    have hL : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe (d + 1) ω ^ 2 ∂P) atTop (𝓝 I2) :=
      ht2.comp (tendsto_add_atTop_nat 1)
    have hR1 : Tendsto (fun d ↦ (1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) ^ 2) atTop
        (𝓝 ((1 + ENNReal.ofReal m * I1) ^ 2)) :=
      ((ENNReal.continuous_pow 2).tendsto _).comp
        (tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top)))
    have hR2 : Tendsto (fun d ↦ ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P) atTop
        (𝓝 (ENNReal.ofReal m * I2)) :=
      ENNReal.Tendsto.const_mul ht2 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_nhds_unique hL ((hR1.add hR2).congr fun d ↦
      (lintegral_clusterSizeLe_pow_step hφ hφ₀ hφi d).2.1.symm)
  have hI2_real : I2.toReal = 1 / (1 - m) ^ 3 := by
    have h := congrArg ENNReal.toReal heq2
    rw [← heq1, ENNReal.toReal_add (ENNReal.pow_ne_top hfin1)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2),
      ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hm0, hI1_real] at h
    have hne : 1 - m ≠ 0 := h1m.ne'
    have hmul : (1 - m) * I2.toReal = (1 / (1 - m)) ^ 2 := by linarith
    field_simp [hne] at hmul ⊢; linarith
  have hI2 : I2 = ENNReal.ofReal (1 / (1 - m) ^ 3) := by
    rw [← ENNReal.ofReal_toReal hfin2, hI2_real]
  have heq3 : I3 = (1 + ENNReal.ofReal m * I1) ^ 3 +
      3 * ENNReal.ofReal m * (1 + ENNReal.ofReal m * I1) * I2 + ENNReal.ofReal m * I3 := by
    have hL : Tendsto (fun d ↦ ∫⁻ ω, clusterSizeLe (d + 1) ω ^ 3 ∂P) atTop (𝓝 I3) :=
      ht3.comp (tendsto_add_atTop_nat 1)
    have hbase : Tendsto (fun d ↦ 1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) atTop
        (𝓝 (1 + ENNReal.ofReal m * I1)) :=
      tendsto_const_nhds.add (ENNReal.Tendsto.const_mul ht1 (Or.inr ENNReal.ofReal_ne_top))
    have hR1 := ((ENNReal.continuous_pow 3).tendsto _).comp hbase
    have h3m_ne : 3 * ENNReal.ofReal m ≠ ∞ :=
      ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
    have hI1_ne' : 1 + ENNReal.ofReal m * I1 ≠ ∞ := heq1 ▸ hfin1
    have hR2 : Tendsto (fun d ↦ 3 * ENNReal.ofReal m *
          (1 + ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ∂P) *
          (∫⁻ ω, clusterSizeLe d ω ^ 2 ∂P)) atTop
        (𝓝 (3 * ENNReal.ofReal m * (1 + ENNReal.ofReal m * I1) * I2)) :=
      ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hbase (Or.inr h3m_ne))
        (Or.inr hfin2) ht2 (Or.inr (ENNReal.mul_ne_top h3m_ne hI1_ne'))
    have hR3 : Tendsto (fun d ↦ ENNReal.ofReal m * ∫⁻ ω, clusterSizeLe d ω ^ 3 ∂P) atTop
        (𝓝 (ENNReal.ofReal m * I3)) :=
      ENNReal.Tendsto.const_mul ht3 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_nhds_unique hL (((hR1.add hR2).add hR3).congr fun d ↦
      (lintegral_clusterSizeLe_pow_step hφ hφ₀ hφi d).2.2.symm)
  have hI3_real : I3.toReal = (1 + 2 * m) / (1 - m) ^ 5 := by
    have h := congrArg ENNReal.toReal heq3
    have hmid_ne : 3 * ENNReal.ofReal m * I1 * I2 ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hfin1) hfin2
    rw [← heq1, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hfin1, hmid_ne⟩)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin3),
      ENNReal.toReal_add (ENNReal.pow_ne_top hfin1) hmid_ne, ENNReal.toReal_pow,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hm0, hI1_real, hI2_real] at h
    have h3 : (3 : ℝ≥0∞).toReal = 3 := by norm_num
    rw [h3] at h
    have hne : 1 - m ≠ 0 := h1m.ne'
    field_simp [hne] at h ⊢; linarith
  have hI3 : I3 = ENNReal.ofReal ((1 + 2 * m) / (1 - m) ^ 5) := by
    rw [← ENNReal.ofReal_toReal hfin3, hI3_real]
  exact ⟨hI1, hI2, hI3⟩

/-- Exact extended-real expected cluster size in the subcritical regime `m < 1`:
`∫⁻ ω, clusterSizeENN ω ∂hawkesClusterLaw φ = ENNReal.ofReal (1 / (1 - m))`. -/
theorem lintegral_clusterSizeENN {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    ∫⁻ ω, clusterSizeENN ω ∂hawkesClusterLaw φ =
      ENNReal.ofReal (1 / (1 - ∫ t in Ici 0, φ t)) :=
  (lintegral_clusterSizeENN_moments hφ hφ₀ hφi hm).1

/-- In the subcritical regime `m < 1`, the total cluster size is almost surely finite. -/
theorem ae_clusterSizeENN_lt_top {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    ∀ᵐ ω ∂hawkesClusterLaw φ, clusterSizeENN ω < ∞ :=
  ae_lt_top measurable_clusterSizeENN
    (by rw [lintegral_clusterSizeENN hφ hφ₀ hφi hm]; exact ENNReal.ofReal_ne_top)

/-- `L³` membership of `clusterSize` under `hawkesClusterLaw φ` in the subcritical regime
`m < 1`. -/
theorem memLp_clusterSize_three {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    MemLp clusterSize 3 (hawkesClusterLaw φ) := by
  have h3 := (lintegral_clusterSizeENN_moments hφ hφ₀ hφi hm).2.2
  have hae : (fun ω ↦ ‖clusterSize ω‖ₑ ^ (3 : ℝ)) =ᵐ[hawkesClusterLaw φ]
      fun ω ↦ clusterSizeENN ω ^ 3 := by
    filter_upwards [ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm] with ω hfin
    rw [clusterSize_def, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin.ne,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    measurable_clusterSize.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_congr_ae hae, h3]
  exact ENNReal.ofReal_lt_top

/-- Exact first moment of `clusterSize` in the subcritical regime `m < 1`:
`∫ ω, clusterSize ω ∂hawkesClusterLaw φ = 1 / (1 - m)`. -/
theorem integral_clusterSize {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    ∫ ω, clusterSize ω ∂hawkesClusterLaw φ = 1 / (1 - ∫ t in Ici 0, φ t) := by
  rw [funext clusterSize_def,
    integral_toReal measurable_clusterSizeENN.aemeasurable (ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm),
    lintegral_clusterSizeENN hφ hφ₀ hφi hm,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (sub_pos.mpr hm).le)]

/-- Exact second moment of `clusterSize` in the subcritical regime `m < 1`:
`∫ ω, clusterSize ω ^ 2 ∂hawkesClusterLaw φ = 1 / (1 - m) ^ 3`. -/
theorem integral_sq_clusterSize {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    ∫ ω, clusterSize ω ^ 2 ∂hawkesClusterLaw φ = 1 / (1 - ∫ t in Ici 0, φ t) ^ 3 := by
  have hae : (fun ω ↦ clusterSize ω ^ 2) =ᵐ[hawkesClusterLaw φ]
      fun ω ↦ (clusterSizeENN ω ^ 2).toReal :=
    (ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm).mono fun ω _ ↦ by
      simp [clusterSize_def, ENNReal.toReal_pow]
  rw [integral_congr_ae hae,
    integral_toReal (measurable_clusterSizeENN.pow_const 2).aemeasurable
      ((ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm).mono fun _ h ↦ ENNReal.pow_lt_top h),
    (lintegral_clusterSizeENN_moments hφ hφ₀ hφi hm).2.1,
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (pow_nonneg (sub_pos.mpr hm).le 3))]

/-- Exact third moment of `clusterSize` in the subcritical regime `m < 1`:
`∫ ω, clusterSize ω ^ 3 ∂hawkesClusterLaw φ = (1 + 2 * m) / (1 - m) ^ 5`. -/
theorem integral_cube_clusterSize {φ : ℝ → ℝ} (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) :
    ∫ ω, clusterSize ω ^ 3 ∂hawkesClusterLaw φ =
      (1 + 2 * ∫ t in Ici 0, φ t) / (1 - ∫ t in Ici 0, φ t) ^ 5 := by
  have hm0 : 0 ≤ ∫ t in Ici 0, φ t := setIntegral_nonneg measurableSet_Ici hφ₀
  have hae : (fun ω ↦ clusterSize ω ^ 3) =ᵐ[hawkesClusterLaw φ]
      fun ω ↦ (clusterSizeENN ω ^ 3).toReal :=
    (ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm).mono fun ω _ ↦ by
      simp [clusterSize_def, ENNReal.toReal_pow]
  rw [integral_congr_ae hae,
    integral_toReal (measurable_clusterSizeENN.pow_const 3).aemeasurable
      ((ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm).mono fun _ h ↦ ENNReal.pow_lt_top h),
    (lintegral_clusterSizeENN_moments hφ hφ₀ hφi hm).2.2,
    ENNReal.toReal_ofReal (div_nonneg (by linarith) (pow_nonneg (sub_pos.mpr hm).le 5))]

end ClusterSizeMoments

end ProbabilityTheory
