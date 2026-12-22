module

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Mathlib.InformationTheory.Hamming
public import TauCeti.MeasureTheory.Measure.ProductKernel

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Probability.Coupling.DoeblinMinorization

/-!
# Cai–Zhou Metric and Semimetric Assouad Inequalities

Metric and semimetric hypercube minimax lower bounds of Assouad and Cai–Zhou (2012, Lemma 2) for
arbitrary `s > 0` (including `0 < s < 1`) via a measurable minimum-distance hypercube projection,
together with total-variation, Kullback–Leibler / Pinsker, and $N$-sample i.i.d. product
specializations.

## Main declarations

- `ProbabilityTheory.hammingDist_hypercubeFlip_self`,
  `ProbabilityTheory.hammingDist_hypercubeFlip_left`,
  `ProbabilityTheory.hammingDist_eq_one_iff_exists_hypercubeFlip`: bridges between
  `hammingDist` on `Fin d → Bool` and `ProbabilityTheory.hypercubeFlip`.
- `ProbabilityTheory.assouad_semimetric_measure_iSup_erisk_ge`,
  `ProbabilityTheory.assouad_semimetric_kernel_iSup_estimatorRisk_ge`,
  `ProbabilityTheory.assouad_semimetric_minimaxRisk_lower_bound`: Cai–Zhou $s$-th power Assouad
  lower bounds for general nonnegative symmetric functions satisfying the triangle inequality.
- `ProbabilityTheory.assouadMinSepRatio`, `ProbabilityTheory.assouadMinOneSubTV`,
  `ProbabilityTheory.assouad_pseudoMetric_erisk_lower_bound`,
  `ProbabilityTheory.assouad_pseudoMetric_risk_lower_bound`,
  `ProbabilityTheory.assouad_pseudoMetric_minimaxRisk_lower_bound`: `PseudoMetricSpace`
  minimum-ratio and Bochner-integral corollaries.
- `InformationTheory.klDiv_pi_fin_const`, `ProbabilityTheory.iidSampleKernel`,
  `ProbabilityTheory.assouad_semimetric_minimaxRisk_lower_bound_of_klDiv_le`,
  `ProbabilityTheory.assouad_semimetric_iidSample_minimaxRisk_lower_bound_of_klDiv_le`,
  `ProbabilityTheory.assouad_pseudoMetric_erisk_lower_bound_of_klDiv_le`,
  `ProbabilityTheory.assouad_pseudoMetric_iid_erisk_lower_bound_of_klDiv_le`,
  `ProbabilityTheory.assouad_pseudoMetric_iid_risk_lower_bound_of_klDiv_le`: KL / Pinsker and
  $N$-sample i.i.d. product specializations.
- `ProbabilityTheory.assouad_witness_pos_fin_two`,
  `ProbabilityTheory.assouad_witness_noiseless_eq_zero`,
  `ProbabilityTheory.assouad_witness_s_neg_counterexample`: non-vacuity and sharpness witnesses.

## References

* Zehao Dou, Zhou Fan, Harrison Zhou, *Rates of estimation for high-dimensional multi-reference
  alignment*, arXiv:2205.01847 (2022) (source licensed under CC0 1.0).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal

namespace InformationTheory

/-- Exact finite-product additivity of Kullback–Leibler divergence for `N`-fold i.i.d. product
probability measures `Measure.pi fun _ : Fin N ↦ q`. -/
theorem klDiv_pi_fin_const {Z : Type*} [MeasurableSpace Z] (q₁ q₂ : Measure Z)
    [IsProbabilityMeasure q₁] [IsProbabilityMeasure q₂] (N : ℕ) :
    klDiv (Measure.pi fun _ : Fin N ↦ q₁) (Measure.pi fun _ : Fin N ↦ q₂) =
      (N : ℝ≥0∞) * klDiv q₁ q₂ := by
  simpa using klDiv_pi_const (ι := Fin N) q₁ q₂

end InformationTheory

namespace ProbabilityTheory

section HypercubeHamming

/-- Flipping coordinate `j` of a Boolean vector `u : Fin d → Bool` changes `u` at Hamming distance
exactly `1`. -/
@[simp, grind =] theorem hammingDist_hypercubeFlip_self {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    hammingDist u (hypercubeFlip u j) = 1 := by
  have hfilter : Finset.univ.filter (fun i : Fin d ↦ u i ≠ hypercubeFlip u j i) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hypercubeFlip_of_ne u hij, hij]
  rw [hammingDist, hfilter, Finset.card_singleton]

/-- Flipping coordinate `j` on the left also sits at Hamming distance `1`. -/
@[simp, grind =] theorem hammingDist_hypercubeFlip_left {d : ℕ} (u : Fin d → Bool) (j : Fin d) :
    hammingDist (hypercubeFlip u j) u = 1 := by
  rw [hammingDist_comm, hammingDist_hypercubeFlip_self]

/-- Two Boolean vectors `u, v : Fin d → Bool` lie at Hamming distance `1` if and only if `v` is a
single-coordinate flip `hypercubeFlip u j`. -/
theorem hammingDist_eq_one_iff_exists_hypercubeFlip {d : ℕ} {u v : Fin d → Bool} :
    hammingDist u v = 1 ↔ ∃ j : Fin d, v = hypercubeFlip u j := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
    refine ⟨j, funext fun i ↦ ?_⟩
    have hi : i ∈ Finset.univ.filter (fun k : Fin d ↦ u k ≠ v k) ↔ i = j := by
      rw [hj, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij
      have hne : u i ≠ v i := (Finset.mem_filter.1 (hi.2 rfl)).2
      rw [hypercubeFlip_self]
      cases hvi : v i <;> cases hui : u i <;> simp_all
    · have heq : ¬ u i ≠ v i := fun hne ↦ hij (hi.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩))
      rw [not_not] at heq
      rw [hypercubeFlip_of_ne u hij, heq]
  · rintro ⟨j, rfl⟩
    exact hammingDist_hypercubeFlip_self u j

private lemma hammingDist_cast_eq_sum_ite {m : ℕ} (τ₁ τ₂ : Fin m → Bool) :
    (hammingDist τ₁ τ₂ : ℝ) = ∑ j : Fin m, if τ₂ j ≠ τ₁ j then (1 : ℝ) else 0 := by
  rw [hammingDist, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : τ₂ j = τ₁ j
  · simp [h]
  · simp [h, Ne.symm h]

private lemma probTvDist_bind_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_def, probTvDist_def]
  exact mul_le_mul_of_nonneg_left (tvDist_comp_le κ (by simp)) (by norm_num)

end HypercubeHamming

section SemimetricAssouad

private lemma exists_measurable_min_decoder {m : ℕ} {X M : Type*} [MeasurableSpace X]
    (d : M → M → ℝ) (ψ : (Fin m → Bool) → M) (est : X → M)
    (hmeas : ∀ τ, Measurable fun x ↦ d (est x) (ψ τ)) :
    ∃ τHat : X → (Fin m → Bool),
      Measurable τHat ∧ ∀ x τ', d (est x) (ψ (τHat x)) ≤ d (est x) (ψ τ') := by
  classical
  let N : ℕ := Fintype.card (Fin m → Bool)
  let e : (Fin m → Bool) ≃ Fin N := Fintype.equivFin (Fin m → Bool)
  let good : X → ℕ → Prop := fun x k ↦
    ∃ hk : k < N, ∀ τ' : Fin m → Bool, d (est x) (ψ (e.symm ⟨k, hk⟩)) ≤ d (est x) (ψ τ')
  have hex : ∀ x : X, ∃ k : ℕ, good x k := fun x ↦ by
    obtain ⟨τ₀, _, hτ₀⟩ :=
      Finset.univ.exists_min_image (fun τ' ↦ d (est x) (ψ τ')) Finset.univ_nonempty
    refine ⟨(e τ₀).val, (e τ₀).isLt, fun τ' ↦ ?_⟩
    simpa [Fin.eta, e.symm_apply_apply] using hτ₀ τ' (Finset.mem_univ τ')
  let idx : X → ℕ := fun x ↦ Nat.find (hex x)
  let τHat : X → (Fin m → Bool) := fun x ↦ e.symm ⟨idx x, (Nat.find_spec (hex x)).1⟩
  have hgood_meas : ∀ k : ℕ, MeasurableSet {x : X | good x k} := fun k ↦ by
    by_cases hk : k < N
    · have hset : {x : X | good x k} =
          ⋂ τ' : Fin m → Bool, {x : X | d (est x) (ψ (e.symm ⟨k, hk⟩)) ≤ d (est x) (ψ τ')} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter, good]
        exact ⟨fun ⟨_, h⟩ τ' ↦ h τ', fun h ↦ ⟨hk, h⟩⟩
      rw [hset]
      exact MeasurableSet.iInter fun τ' ↦ measurableSet_le (hmeas _) (hmeas τ')
    · have hset : {x : X | good x k} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, good]
        exact fun ⟨hk', _⟩ ↦ hk hk'
      rw [hset]; exact MeasurableSet.empty
  have hidx_meas : ∀ k : ℕ, MeasurableSet {x : X | idx x = k} := fun k ↦ by
    have hset : {x : X | idx x = k} =
        {x : X | good x k} ∩ ⋂ (i : ℕ) (_ : i < k), {x : X | ¬ good x i} := by
      ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, idx, Nat.find_eq_iff]
    rw [hset]
    exact (hgood_meas k).inter (MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun _ ↦ (hgood_meas i).compl)
  have hτ_meas : ∀ τ : Fin m → Bool, MeasurableSet {x : X | τHat x = τ} := fun τ ↦ by
    have hset : {x : X | τHat x = τ} = {x : X | idx x = (e τ).val} := by
      ext x; simp only [mem_ofPred_eq, τHat]
      constructor
      · intro h
        have h' := congrArg (fun u ↦ (e u).val) h
        simpa [e.apply_symm_apply] using h'
      · intro h
        have hfin : (⟨idx x, (Nat.find_spec (hex x)).1⟩ : Fin N) = e τ := Fin.ext h
        rw [hfin, e.symm_apply_apply]
    rw [hset]; exact hidx_meas (e τ).val
  have hτHat_meas : Measurable τHat := by
    rw [measurable_pi_iff]
    intro j
    refine fun s _ ↦ ?_
    have hpre : (fun x ↦ τHat x j) ⁻¹' s =
        ⋃ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j ∈ s), {x : X | τHat x = τ} := by
      ext x
      simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ofPred_eq, exists_prop]
      exact ⟨fun hx ↦ ⟨τHat x, hx, rfl⟩, fun ⟨τ, hτs, hτeq⟩ ↦ hτeq ▸ hτs⟩
    rw [hpre]
    exact Finset.measurableSet_biUnion _ fun τ _ ↦ hτ_meas τ
  exact ⟨τHat, hτHat_meas, fun x τ' ↦ (Nat.find_spec (hex x)).2 τ'⟩

private lemma sum_hypercube_pair {m : ℕ} (j : Fin m) (f : (Fin m → Bool) → ℝ≥0∞) :
    (∑ τ : Fin m → Bool, f τ) =
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false),
        (f τ + f (hypercubeFlip τ j)) := by
  set H₀ := Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false)
  set H₁ := Finset.univ.filter (fun τ : Fin m → Bool ↦ ¬ τ j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun τ : Fin m → Bool ↦ τ j = false) f).symm
  have hbij : ∑ v ∈ H₁, f v = ∑ τ ∈ H₀, f (hypercubeFlip τ j) := by
    refine (Finset.sum_nbij' (fun τ ↦ hypercubeFlip τ j) (fun v ↦ hypercubeFlip v j)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro τ hτ
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢; simp [hτ]
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Bool.not_eq_false] at hv; simp [hv]
    · exact fun τ _ ↦ hypercubeFlip_hypercubeFlip τ j
    · exact fun v _ ↦ hypercubeFlip_hypercubeFlip v j
    · exact fun _ _ ↦ rfl
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma sum_hypercube_filter_false_real_card {m : ℕ} (j : Fin m) :
    2 * (Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false)).card = 2 ^ m := by
  have h := sum_hypercube_pair j (fun _ ↦ (1 : ℝ≥0∞))
  have hrhs : (∑ _τ ∈ Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false),
      ((1 : ℝ≥0∞) + 1)) =
      ((2 * (Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false)).card : ℕ) : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_add_one_eq_two, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ _τ : Fin m → Bool, (1 : ℝ≥0∞)) = ((2 ^ m : ℕ) : ℝ≥0∞) by simp, hrhs] at h
  exact_mod_cast h.symm

/-- **Cai–Zhou semimetric Assouad lower bound (measure-indexed form)**: for any nonnegative
symmetric function `d : M → M → ℝ` satisfying the triangle inequality, any exponent `s > 0`, any
`α ≥ 0` and `γ : ℝ` with `α * H(τ, τ') ≤ d (ψ τ) (ψ τ') ^ s` and
`γ ≤ 1 - d_TV(P τ, P (flip τ j))`, and any estimator `est : X → M` such that
`x ↦ d (est x) (ψ τ)` is measurable for all `τ`,
`((m : ℝ) / 2 ^ (s + 1) * α * γ) ≤ ⨆ τ, ∫⁻ x, ENNReal.ofReal (d (est x) (ψ τ) ^ s) ∂(P τ)`. -/
theorem assouad_semimetric_measure_iSup_erisk_ge {m : ℕ} {X M : Type*} [MeasurableSpace X]
    (d : M → M → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (ψ : (Fin m → Bool) → M)
    (P : (Fin m → Bool) → Measure X) [∀ τ, IsProbabilityMeasure (P τ)]
    {s : ℝ} (hs : 0 < s) {α γ : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ d (ψ τ) (ψ τ') ^ s)
    (htv : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)))
    (est : X → M) (hmeas : ∀ τ, Measurable fun x ↦ d (est x) (ψ τ)) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ) ≤
      ⨆ τ : Fin m → Bool, ∫⁻ x, ENNReal.ofReal (d (est x) (ψ τ) ^ s) ∂(P τ) := by
  obtain ⟨τHat, hτHat_meas, hτHat_min⟩ := exists_measurable_min_decoder d ψ est hmeas
  let A : Fin m → Bool → Set X := fun j b ↦ {x : X | τHat x j ≠ b}
  have hA_meas : ∀ j b, MeasurableSet (A j b) := fun j b ↦
    ((measurable_pi_apply j).comp hτHat_meas) (MeasurableSet.compl (measurableSet_singleton b))
  have hA_true : ∀ j, A j true = (A j false)ᶜ := fun j ↦ by
    ext x; simp [A]
  set c : ℝ := α / (2 : ℝ) ^ s
  have hc_nn : 0 ≤ c := div_nonneg hα (Real.rpow_nonneg zero_le_two s)
  have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos zero_lt_two s
  have hpt : ∀ (τ : Fin m → Bool) (x : X),
      ∑ j : Fin m, (A j (τ j)).indicator (fun _ ↦ ENNReal.ofReal c) x ≤
        ENNReal.ofReal (d (est x) (ψ τ) ^ s) := fun τ x ↦ by
    have htri_le : d (ψ τ) (ψ (τHat x)) ≤ 2 * d (est x) (ψ τ) := by
      have h1 : d (ψ τ) (ψ (τHat x)) ≤ d (ψ τ) (est x) + d (est x) (ψ (τHat x)) :=
        hd_tri _ _ _
      have h2 : d (ψ τ) (est x) = d (est x) (ψ τ) := hd_symm _ _
      have h3 : d (est x) (ψ (τHat x)) ≤ d (est x) (ψ τ) := hτHat_min x τ
      linarith
    have hrpow : d (ψ τ) (ψ (τHat x)) ^ s ≤ (2 : ℝ) ^ s * d (est x) (ψ τ) ^ s := by
      calc d (ψ τ) (ψ (τHat x)) ^ s
          ≤ (2 * d (est x) (ψ τ)) ^ s := Real.rpow_le_rpow (hd_nn _ _) htri_le hs.le
        _ = (2 : ℝ) ^ s * d (est x) (ψ τ) ^ s := Real.mul_rpow zero_le_two (hd_nn _ _)
    have hham : c * (hammingDist τ (τHat x) : ℝ) ≤ d (est x) (ψ τ) ^ s := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h2s_pos, mul_comm (d (est x) (ψ τ) ^ s)]
      exact (hsep τ (τHat x)).trans hrpow
    have hsum_ind :
        ∑ j : Fin m, (A j (τ j)).indicator (fun _ ↦ ENNReal.ofReal c) x =
          ENNReal.ofReal (c * (hammingDist τ (τHat x) : ℝ)) := by
      have hterm : ∀ j : Fin m,
          (A j (τ j)).indicator (fun _ ↦ ENNReal.ofReal c) x =
            ENNReal.ofReal (if τHat x j ≠ τ j then c else 0) := fun j ↦ by
        by_cases hj : x ∈ A j (τ j)
        · have hj' : τHat x j ≠ τ j := hj
          simp [Set.indicator_of_mem hj, hj']
        · have hj' : ¬ τHat x j ≠ τ j := hj
          simp [Set.indicator_of_notMem hj, hj']
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
        (fun j _ ↦ by split_ifs <;> positivity)]
      congr 1
      rw [hammingDist_cast_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_ind]
    exact ENNReal.ofReal_le_ofReal hham
  have hpair : ∀ (j : Fin m) (τ : Fin m → Bool), τ j = false →
      ENNReal.ofReal (c * γ) ≤
        ENNReal.ofReal c * (P τ) (A j (τ j)) +
          ENNReal.ofReal c * (P (hypercubeFlip τ j)) (A j (hypercubeFlip τ j j)) := by
    intro j τ hτj
    rw [hτj, hypercubeFlip_self, hτj, Bool.not_false, hA_true j,
      ← ofReal_measureReal (measure_ne_top (P τ) (A j false)),
      ← ofReal_measureReal (measure_ne_top (P (hypercubeFlip τ j)) (A j false)ᶜ),
      ← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul hc_nn,
      ← ENNReal.ofReal_add (mul_nonneg hc_nn measureReal_nonneg)
        (mul_nonneg hc_nn measureReal_nonneg),
      ← mul_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hc_nn)
    rw [measureReal_compl (hA_meas j false), probReal_univ]
    have hsub := abs_measureReal_sub_le_probTvDist (P τ) (P (hypercubeFlip τ j)) (hA_meas j false)
    have htvτ := htv j τ hτj
    linarith [neg_le_abs ((P τ).real (A j false) - (P (hypercubeFlip τ j)).real (A j false))]
  have hcoord : ∀ j : Fin m,
      ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (c * γ / 2) ≤
        ∑ τ : Fin m → Bool, ENNReal.ofReal c * (P τ) (A j (τ j)) := fun j ↦ by
    let H₀ := Finset.univ.filter (fun τ : Fin m → Bool ↦ τ j = false)
    rw [sum_hypercube_pair j (fun τ ↦ ENNReal.ofReal c * (P τ) (A j (τ j))),
      ← sum_hypercube_filter_false_real_card j, Nat.cast_mul, Nat.cast_ofNat]
    have h2c : 2 * ENNReal.ofReal (c * γ / 2) = ENNReal.ofReal (c * γ) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
    calc (2 : ℝ≥0∞) * H₀.card * ENNReal.ofReal (c * γ / 2)
        = ∑ _τ ∈ H₀, ENNReal.ofReal (c * γ) := by simp [← h2c]; ring
      _ ≤ ∑ τ ∈ H₀, (ENNReal.ofReal c * (P τ) (A j (τ j)) +
            ENNReal.ofReal c * (P (hypercubeFlip τ j)) (A j (hypercubeFlip τ j j))) :=
          Finset.sum_le_sum fun τ hτ ↦ hpair j τ (Finset.mem_filter.1 hτ).2
  set Msup := ⨆ τ : Fin m → Bool, ∫⁻ x, ENNReal.ofReal (d (est x) (ψ τ) ^ s) ∂(P τ)
  have hrhs_eq : (m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ = (m : ℝ) * (c * γ / 2) := by
    have hpow : (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ s * 2 := by
      rw [Real.rpow_add zero_lt_two s 1, Real.rpow_one]
    dsimp only [c]; rw [hpow]; field_simp [h2s_pos.ne']
  have hsum_lhs :
      ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ) =
        ∑ _j : Fin m, ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (c * γ / 2) := by
    rw [hrhs_eq, ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ m : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).1 ?_
  calc ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ)
      = ∑ _j : Fin m, ((2 ^ m : ℕ) : ℝ≥0∞) * ENNReal.ofReal (c * γ / 2) := hsum_lhs
    _ ≤ ∑ j : Fin m, ∑ τ : Fin m → Bool, ENNReal.ofReal c * (P τ) (A j (τ j)) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ∑ τ : Fin m → Bool, ∑ j : Fin m, ENNReal.ofReal c * (P τ) (A j (τ j)) := Finset.sum_comm
    _ = ∑ τ : Fin m → Bool, ∫⁻ x,
          (∑ j : Fin m, (A j (τ j)).indicator (fun _ ↦ ENNReal.ofReal c) x) ∂(P τ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [lintegral_finsetSum _ fun j _ ↦ measurable_const.indicator (hA_meas j (τ j))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [lintegral_indicator_const (hA_meas j (τ j))]
    _ ≤ ∑ τ : Fin m → Bool, ∫⁻ x, ENNReal.ofReal (d (est x) (ψ τ) ^ s) ∂(P τ) :=
        Finset.sum_le_sum fun τ _ ↦ lintegral_mono (hpt τ)
    _ ≤ ∑ _τ : Fin m → Bool, Msup :=
        Finset.sum_le_sum fun τ _ ↦
          le_iSup (fun τ' ↦ ∫⁻ x, ENNReal.ofReal (d (est x) (ψ τ') ^ s) ∂(P τ')) τ
    _ = ((2 ^ m : ℕ) : ℝ≥0∞) * Msup := by simp

/-- **Cai–Zhou semimetric Assouad lower bound (Markov-kernel estimator form)**: for any Markov
kernel estimator `κ : Kernel X M`, any nonnegative symmetric `d : M → M → ℝ` satisfying the
triangle inequality, `s > 0`, `α ≥ 0` and `γ : ℝ` with `α * H(τ, τ') ≤ d (ψ τ) (ψ τ') ^ s` and
`γ ≤ 1 - d_TV(P (θ τ), P (θ (flip τ j)))`, and loss `ℓ (θ τ) y ≥ ENNReal.ofReal (d y (ψ τ) ^ s)`,
`((m : ℝ) / 2 ^ (s + 1) * α * γ) ≤ ⨆ τ, estimatorRisk ℓ P κ (θ τ)`. -/
theorem assouad_semimetric_kernel_iSup_estimatorRisk_ge {m : ℕ} {Θ X M : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace M]
    (d : M → M → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (ψ : (Fin m → Bool) → M)
    (P : Kernel Θ X) [IsMarkovKernel P] (θ : (Fin m → Bool) → Θ) (ℓ : Θ → M → ℝ≥0∞)
    {s : ℝ} (hs : 0 < s) (hℓ : ∀ τ y, ENNReal.ofReal (d y (ψ τ) ^ s) ≤ ℓ (θ τ) y)
    (hmeas : ∀ τ, Measurable fun y ↦ d y (ψ τ)) {α γ : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ d (ψ τ) (ψ τ') ^ s)
    (htv : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P (θ τ)) (P (θ (hypercubeFlip τ j))))
    (κ : Kernel X M) [IsMarkovKernel κ] :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ) ≤
      ⨆ τ : Fin m → Bool, estimatorRisk ℓ P κ (θ τ) := by
  let Q : (Fin m → Bool) → Measure M := fun τ ↦ (κ ∘ₖ P) (θ τ)
  have hQ_tv : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → γ ≤ 1 - probTvDist (Q τ) (Q (hypercubeFlip τ j)) := fun j τ hτ ↦ by
    have hcomp1 : Q τ = κ ∘ₘ P (θ τ) := Kernel.comp_apply κ P (θ τ)
    have hcomp2 : Q (hypercubeFlip τ j) = κ ∘ₘ P (θ (hypercubeFlip τ j)) :=
      Kernel.comp_apply κ P (θ (hypercubeFlip τ j))
    rw [hcomp1, hcomp2]
    exact (htv j τ hτ).trans (sub_le_sub_left
      (probTvDist_bind_le κ (P (θ τ)) (P (θ (hypercubeFlip τ j)))) 1)
  have hcore := assouad_semimetric_measure_iSup_erisk_ge d hd_nn hd_symm hd_tri ψ Q hs hα
    hsep hQ_tv id hmeas
  refine hcore.trans (iSup_le fun τ ↦ ?_)
  have hle : ∫⁻ y, ENNReal.ofReal (d y (ψ τ) ^ s) ∂(Q τ) ≤ estimatorRisk ℓ P κ (θ τ) := by
    rw [estimatorRisk_def]
    exact lintegral_mono fun y ↦ hℓ τ y
  exact hle.trans (le_iSup (fun τ' ↦ estimatorRisk ℓ P κ (θ τ')) τ)

/-- **Cai–Zhou semimetric Assouad minimax lower bound**: taking the infimum over all randomized
Markov-kernel estimators `κ : Kernel X M` gives
`ENNReal.ofReal ((m : ℝ) / 2 ^ (s + 1) * α * γ) ≤ minimaxRisk ℓ P`. -/
theorem assouad_semimetric_minimaxRisk_lower_bound {m : ℕ} {Θ X M : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace M]
    (d : M → M → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (ψ : (Fin m → Bool) → M)
    (P : Kernel Θ X) [IsMarkovKernel P] (θ : (Fin m → Bool) → Θ) (ℓ : Θ → M → ℝ≥0∞)
    {s : ℝ} (hs : 0 < s) (hℓ : ∀ τ y, ENNReal.ofReal (d y (ψ τ) ^ s) ≤ ℓ (θ τ) y)
    (hmeas : ∀ τ, Measurable fun y ↦ d y (ψ τ)) {α γ : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ d (ψ τ) (ψ τ') ^ s)
    (htv : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P (θ τ)) (P (θ (hypercubeFlip τ j)))) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * γ) ≤ minimaxRisk ℓ P :=
  le_minimaxRisk_iff.2 fun κ _ ↦
    (assouad_semimetric_kernel_iSup_estimatorRisk_ge d hd_nn hd_symm hd_tri ψ P θ ℓ hs hℓ hmeas
      hα hsep htv κ).trans (iSup_le fun τ ↦ le_iSup (estimatorRisk ℓ P κ) (θ τ))

end SemimetricAssouad

section PseudoMetricAssouad

/-- Minimum separation ratio `min_{H(τ, τ') ≥ 1} dist (ψ τ) (ψ τ') ^ s / H(τ, τ')` appearing in
Cai–Zhou (2012, Lemma 2) for `1 ≤ m`. -/
noncomputable def assouadMinSepRatio {m : ℕ} (hm : 1 ≤ m) {M : Type*} [PseudoMetricSpace M]
    (ψ : (Fin m → Bool) → M) (s : ℝ) : ℝ :=
  (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) ↦
    1 ≤ hammingDist p.1 p.2).inf'
    (by
      let u₀ : Fin m → Bool := fun _ ↦ false
      refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hm⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hammingDist_hypercubeFlip_self])
    fun p ↦ dist (ψ p.1) (ψ p.2) ^ s / (hammingDist p.1 p.2 : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.assouadMinSepRatio`. -/
lemma assouadMinSepRatio_def {m : ℕ} (hm : 1 ≤ m) {M : Type*} [PseudoMetricSpace M]
    (ψ : (Fin m → Bool) → M) (s : ℝ) :
    assouadMinSepRatio hm ψ s =
      (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) ↦
        1 ≤ hammingDist p.1 p.2).inf'
        (by
          let u₀ : Fin m → Bool := fun _ ↦ false
          refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hm⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hammingDist_hypercubeFlip_self])
        fun p ↦ dist (ψ p.1) (ψ p.2) ^ s / (hammingDist p.1 p.2 : ℝ) := by rfl

/-- Nonnegativity of `ProbabilityTheory.assouadMinSepRatio`. -/
lemma assouadMinSepRatio_nonneg {m : ℕ} (hm : 1 ≤ m) {M : Type*} [PseudoMetricSpace M]
    (ψ : (Fin m → Bool) → M) (s : ℝ) : 0 ≤ assouadMinSepRatio hm ψ s := by
  rw [assouadMinSepRatio_def]
  exact Finset.le_inf' _ _ fun p _ ↦
    div_nonneg (Real.rpow_nonneg dist_nonneg s) (Nat.cast_nonneg _)

/-- Every pair `(τ, τ')` on the Boolean hypercube satisfies
`assouadMinSepRatio hm ψ s * hammingDist τ τ' ≤ dist (ψ τ) (ψ τ') ^ s`. -/
lemma assouadMinSepRatio_mul_hammingDist_le {m : ℕ} (hm : 1 ≤ m) {M : Type*} [PseudoMetricSpace M]
    (ψ : (Fin m → Bool) → M) (s : ℝ) (τ τ' : Fin m → Bool) :
    assouadMinSepRatio hm ψ s * (hammingDist τ τ' : ℝ) ≤ dist (ψ τ) (ψ τ') ^ s := by
  by_cases h0 : hammingDist τ τ' = 0
  · rw [h0, Nat.cast_zero, mul_zero]
    exact Real.rpow_nonneg dist_nonneg s
  · have hge1 : 1 ≤ hammingDist τ τ' := Nat.pos_of_ne_zero h0
    have hpos : (0 : ℝ) < (hammingDist τ τ' : ℝ) := by exact_mod_cast hge1
    have hmem : (τ, τ') ∈ Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) ↦
        1 ≤ hammingDist p.1 p.2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge1⟩
    have hle : assouadMinSepRatio hm ψ s ≤
        dist (ψ τ) (ψ τ') ^ s / (hammingDist τ τ' : ℝ) := by
      rw [assouadMinSepRatio_def]
      exact Finset.inf'_le _ hmem
    exact (le_div_iff₀ hpos).1 hle

/-- Minimum total-variation overlap `min_{H(τ, τ') = 1} (1 - d_TV(P τ, P τ'))` along Hamming edges
of the Boolean hypercube for `1 ≤ m`. -/
noncomputable def assouadMinOneSubTV {m : ℕ} (hm : 1 ≤ m) {X : Type*} [MeasurableSpace X]
    (P : (Fin m → Bool) → Measure X) : ℝ :=
  (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) ↦
    hammingDist p.1 p.2 = 1).inf'
    (by
      let u₀ : Fin m → Bool := fun _ ↦ false
      exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hm⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hm⟩⟩⟩)
    fun p ↦ 1 - probTvDist (P p.1) (P p.2)

/-- Definitional unfolding of `ProbabilityTheory.assouadMinOneSubTV`. -/
lemma assouadMinOneSubTV_def {m : ℕ} (hm : 1 ≤ m) {X : Type*} [MeasurableSpace X]
    (P : (Fin m → Bool) → Measure X) :
    assouadMinOneSubTV hm P =
      (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) ↦
        hammingDist p.1 p.2 = 1).inf'
        (by
          let u₀ : Fin m → Bool := fun _ ↦ false
          exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hm⟩),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hm⟩⟩⟩)
        fun p ↦ 1 - probTvDist (P p.1) (P p.2) := by rfl

/-- Nonnegativity of `ProbabilityTheory.assouadMinOneSubTV` for probability measures. -/
lemma assouadMinOneSubTV_nonneg {m : ℕ} (hm : 1 ≤ m) {X : Type*} [MeasurableSpace X]
    (P : (Fin m → Bool) → Measure X) [∀ τ, IsProbabilityMeasure (P τ)] :
    0 ≤ assouadMinOneSubTV hm P := by
  rw [assouadMinOneSubTV_def]
  exact Finset.le_inf' _ _ fun p _ ↦ sub_nonneg.2 (probTvDist_le_one (P p.1) (P p.2))

/-- For any Hamming-adjacent pair `u, v` (`hammingDist u v = 1`),
`assouadMinOneSubTV hm P ≤ 1 - probTvDist (P u) (P v)`. -/
lemma assouadMinOneSubTV_le_of_hammingDist_eq_one {m : ℕ} (hm : 1 ≤ m) {X : Type*}
    [MeasurableSpace X] (P : (Fin m → Bool) → Measure X) {u v : Fin m → Bool}
    (h : hammingDist u v = 1) :
    assouadMinOneSubTV hm P ≤ 1 - probTvDist (P u) (P v) := by
  rw [assouadMinOneSubTV_def]
  exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_univ (u, v), h⟩)

/-- Coordinate-flip specialization of `assouadMinOneSubTV_le_of_hammingDist_eq_one`. -/
lemma assouadMinOneSubTV_le {m : ℕ} (hm : 1 ≤ m) {X : Type*} [MeasurableSpace X]
    (P : (Fin m → Bool) → Measure X) (j : Fin m) (τ : Fin m → Bool) :
    assouadMinOneSubTV hm P ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)) :=
  assouadMinOneSubTV_le_of_hammingDist_eq_one hm P (hammingDist_hypercubeFlip_self τ j)

/-- **Cai–Zhou (2012, Lemma 2), extended-real deterministic form**: for `1 ≤ m`, `s > 0`, a
`PseudoMetricSpace M`, and any estimator `est : X → M` with measurable distances
`dist (est ·) (ψ τ)`,
`((m : ℝ) / 2 ^ (s + 1) * assouadMinSepRatio hm ψ s * assouadMinOneSubTV hm P)` bounds
`⨆ τ, ∫⁻ x, ENNReal.ofReal (dist (est x) (ψ τ) ^ s) ∂(P τ)` from below. -/
theorem assouad_pseudoMetric_erisk_lower_bound {m : ℕ} (hm : 1 ≤ m) {X M : Type*}
    [MeasurableSpace X] [PseudoMetricSpace M] (ψ : (Fin m → Bool) → M)
    (P : (Fin m → Bool) → Measure X) [∀ τ, IsProbabilityMeasure (P τ)]
    {s : ℝ} (hs : 0 < s) (est : X → M)
    (hmeas : ∀ τ, Measurable fun x ↦ dist (est x) (ψ τ)) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) *
        assouadMinSepRatio hm ψ s * assouadMinOneSubTV hm P) ≤
      ⨆ τ : Fin m → Bool, ∫⁻ x, ENNReal.ofReal (dist (est x) (ψ τ) ^ s) ∂(P τ) :=
  assouad_semimetric_measure_iSup_erisk_ge dist (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle ψ P
    hs (assouadMinSepRatio_nonneg hm ψ s)
    (assouadMinSepRatio_mul_hammingDist_le hm ψ s)
    (fun j τ _ ↦ assouadMinOneSubTV_le hm P j τ) est hmeas

/-- **Cai–Zhou (2012, Lemma 2), real Bochner-integral form**: under integrability of
`dist (est ·) (ψ τ) ^ s` for each `τ`,
`(m : ℝ) / 2 ^ (s + 1) * assouadMinSepRatio hm ψ s * assouadMinOneSubTV hm P` bounds
`⨆ τ, ∫ x, dist (est x) (ψ τ) ^ s ∂(P τ)` from below. -/
theorem assouad_pseudoMetric_risk_lower_bound {m : ℕ} (hm : 1 ≤ m) {X M : Type*}
    [MeasurableSpace X] [PseudoMetricSpace M] (ψ : (Fin m → Bool) → M)
    (P : (Fin m → Bool) → Measure X) [∀ τ, IsProbabilityMeasure (P τ)]
    {s : ℝ} (hs : 0 < s) (est : X → M)
    (hmeas : ∀ τ, Measurable fun x ↦ dist (est x) (ψ τ))
    (hint : ∀ τ, Integrable (fun x ↦ dist (est x) (ψ τ) ^ s) (P τ)) :
    (m : ℝ) / (2 : ℝ) ^ (s + 1) * assouadMinSepRatio hm ψ s * assouadMinOneSubTV hm P ≤
      ⨆ τ : Fin m → Bool, ∫ x, dist (est x) (ψ τ) ^ s ∂(P τ) := by
  let f : (Fin m → Bool) → ℝ := fun τ ↦ ∫ x, dist (est x) (ψ τ) ^ s ∂(P τ)
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hsup_nn : 0 ≤ ⨆ τ : Fin m → Bool, f τ :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg s).trans
      (le_ciSup hbdd (fun _ ↦ false))
  refine (ENNReal.ofReal_le_ofReal_iff hsup_nn).1
    ((assouad_pseudoMetric_erisk_lower_bound hm ψ P hs est hmeas).trans (iSup_le fun τ ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint τ)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg s)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd τ)

/-- **Cai–Zhou (2012, Lemma 2), Markov-kernel minimax form**: for `1 ≤ m`, `s > 0`, and
`ENNReal.ofReal (dist y (ψ τ) ^ s) ≤ ℓ (θ τ) y`, the Cai–Zhou Assouad bound lower-bounds
`minimaxRisk ℓ P`. -/
theorem assouad_pseudoMetric_minimaxRisk_lower_bound {m : ℕ} (hm : 1 ≤ m) {Θ X M : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace M] [PseudoMetricSpace M]
    (ψ : (Fin m → Bool) → M) (P : Kernel Θ X) [IsMarkovKernel P] (θ : (Fin m → Bool) → Θ)
    (ℓ : Θ → M → ℝ≥0∞) {s : ℝ} (hs : 0 < s)
    (hℓ : ∀ τ y, ENNReal.ofReal (dist y (ψ τ) ^ s) ≤ ℓ (θ τ) y)
    (hmeas : ∀ τ, Measurable fun y ↦ dist y (ψ τ)) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) *
        assouadMinSepRatio hm ψ s * assouadMinOneSubTV hm (fun τ ↦ P (θ τ))) ≤
      minimaxRisk ℓ P :=
  assouad_semimetric_minimaxRisk_lower_bound dist (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle
    ψ P θ ℓ hs hℓ hmeas (assouadMinSepRatio_nonneg hm ψ s)
    (assouadMinSepRatio_mul_hammingDist_le hm ψ s)
    (fun j τ _ ↦ assouadMinOneSubTV_le hm (fun τ' ↦ P (θ τ')) j τ)

end PseudoMetricAssouad

section KLPinskerProductAssouad

/-- The `N`-sample i.i.d. product kernel `θ ↦ (P θ)^{⊗ N}` induced by a Markov kernel
`P : Kernel Θ Z`. -/
@[expose] noncomputable def iidSampleKernel {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Kernel Θ Z) [IsMarkovKernel P] (N : ℕ) : Kernel Θ (Fin N → Z) where
  toFun θ := Measure.pi fun _ : Fin N ↦ P θ
  measurable' :=
    TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure
      (fun θ ↦ ⟨P θ, inferInstance⟩) P.measurable.subtype_mk

/-- Definitional unfolding of `ProbabilityTheory.iidSampleKernel`. -/
lemma iidSampleKernel_def {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]
    (P : Kernel Θ Z) [IsMarkovKernel P] (N : ℕ) :
    (iidSampleKernel P N : Θ → Measure (Fin N → Z)) = fun θ ↦ Measure.pi fun _ : Fin N ↦ P θ :=
  rfl

/-- Evaluating `ProbabilityTheory.iidSampleKernel P N` at `θ` returns the `N`-fold i.i.d. product
measure `(P θ)^{⊗ N}`. -/
@[simp, grind =] lemma iidSampleKernel_apply {Θ Z : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Z] (P : Kernel Θ Z) [IsMarkovKernel P] (N : ℕ) (θ : Θ) :
    iidSampleKernel P N θ = Measure.pi fun _ : Fin N ↦ P θ := rfl

instance {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] (P : Kernel Θ Z)
    [IsMarkovKernel P] (N : ℕ) : IsMarkovKernel (iidSampleKernel P N) :=
  ⟨fun θ ↦ by rw [iidSampleKernel_apply]; infer_instance⟩

private lemma one_sub_probTvDist_ge_of_klDiv_le {Z : Type*} [MeasurableSpace Z]
    (μ ν : Measure Z) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {β : ℝ} (hβ : 0 ≤ β)
    (hkl : klDiv μ ν ≤ ENNReal.ofReal β) :
    max (1 - √(β / 2)) 0 ≤ 1 - probTvDist μ ν := by
  have hfin : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  have hpin := InformationTheory.probTvDist_le_sqrt_half_klDiv hfin
  have htoReal : (klDiv μ ν).toReal ≤ β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    rwa [ENNReal.toReal_ofReal hβ] at h
  have hsqrt : √((klDiv μ ν).toReal / 2) ≤ √(β / 2) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right htoReal zero_le_two)
  exact max_le (by linarith) (sub_nonneg.2 (probTvDist_le_one μ ν))

/-- **KL / Pinsker specialization of the Cai–Zhou semimetric Assouad minimax lower bound**: if each
adjacent hypercube edge satisfies `klDiv (P (θ τ)) (P (θ (hypercubeFlip τ j))) ≤ ENNReal.ofReal β`
(`0 ≤ β`), then
`ENNReal.ofReal ((m : ℝ) / 2 ^ (s + 1) * α * max (1 - √(β / 2)) 0) ≤ minimaxRisk ℓ P`. -/
theorem assouad_semimetric_minimaxRisk_lower_bound_of_klDiv_le {m : ℕ} {Θ X M : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace M]
    (d : M → M → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (ψ : (Fin m → Bool) → M)
    (P : Kernel Θ X) [IsMarkovKernel P] (θ : (Fin m → Bool) → Θ) (ℓ : Θ → M → ℝ≥0∞)
    {s : ℝ} (hs : 0 < s) (hℓ : ∀ τ y, ENNReal.ofReal (d y (ψ τ) ^ s) ≤ ℓ (θ τ) y)
    (hmeas : ∀ τ, Measurable fun y ↦ d y (ψ τ)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ d (ψ τ) (ψ τ') ^ s)
    (hkl : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → klDiv (P (θ τ)) (P (θ (hypercubeFlip τ j))) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * max (1 - √(β / 2)) 0) ≤
      minimaxRisk ℓ P :=
  assouad_semimetric_minimaxRisk_lower_bound d hd_nn hd_symm hd_tri ψ P θ ℓ hs hℓ hmeas hα
    hsep fun j τ hτ ↦
      one_sub_probTvDist_ge_of_klDiv_le (P (θ τ)) (P (θ (hypercubeFlip τ j))) hβ (hkl j τ hτ)

/-- **$N$-sample i.i.d. KL / Pinsker Cai–Zhou semimetric Assouad minimax lower bound**: if
single-sample adjacent KL divergences satisfy
`klDiv (P (θ τ)) (P (θ (hypercubeFlip τ j))) ≤ ENNReal.ofReal β` (`0 ≤ β`), then for
`iidSampleKernel P N` (`θ ↦ (P θ)^{⊗ N}`),
`ENNReal.ofReal ((m : ℝ) / 2 ^ (s + 1) * α * max (1 - √(N * β / 2)) 0)` lower-bounds
`minimaxRisk ℓ (iidSampleKernel P N)`. -/
theorem assouad_semimetric_iidSample_minimaxRisk_lower_bound_of_klDiv_le {m N : ℕ}
    {Θ Z M : Type*} [MeasurableSpace Θ] [MeasurableSpace Z] [MeasurableSpace M]
    (d : M → M → ℝ) (hd_nn : ∀ x y, 0 ≤ d x y) (hd_symm : ∀ x y, d x y = d y x)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (ψ : (Fin m → Bool) → M)
    (P : Kernel Θ Z) [IsMarkovKernel P] (θ : (Fin m → Bool) → Θ) (ℓ : Θ → M → ℝ≥0∞)
    {s : ℝ} (hs : 0 < s) (hℓ : ∀ τ y, ENNReal.ofReal (d y (ψ τ) ^ s) ≤ ℓ (θ τ) y)
    (hmeas : ∀ τ, Measurable fun y ↦ d y (ψ τ)) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ d (ψ τ) (ψ τ') ^ s)
    (hkl : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → klDiv (P (θ τ)) (P (θ (hypercubeFlip τ j))) ≤ ENNReal.ofReal β) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) * α * max (1 - √((N : ℝ) * β / 2)) 0) ≤
      minimaxRisk ℓ (iidSampleKernel P N) := by
  refine assouad_semimetric_minimaxRisk_lower_bound_of_klDiv_le d hd_nn hd_symm hd_tri ψ
    (iidSampleKernel P N) θ ℓ hs hℓ hmeas hα (mul_nonneg (Nat.cast_nonneg N) hβ) hsep ?_
  intro j τ hτ
  rw [iidSampleKernel_apply, iidSampleKernel_apply,
    InformationTheory.klDiv_pi_fin_const (P (θ τ)) (P (θ (hypercubeFlip τ j))) N]
  calc (N : ℝ≥0∞) * klDiv (P (θ τ)) (P (θ (hypercubeFlip τ j)))
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal β := by gcongr; exact hkl j τ hτ
    _ = ENNReal.ofReal ((N : ℝ) * β) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- **KL / Pinsker Cai–Zhou Assouad bound (deterministic `PseudoMetricSpace`, extended-real)**. -/
theorem assouad_pseudoMetric_erisk_lower_bound_of_klDiv_le {m : ℕ} (hm : 1 ≤ m) {X M : Type*}
    [MeasurableSpace X] [PseudoMetricSpace M] (ψ : (Fin m → Bool) → M)
    (P : (Fin m → Bool) → Measure X) [∀ τ, IsProbabilityMeasure (P τ)]
    {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (hkl : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → klDiv (P τ) (P (hypercubeFlip τ j)) ≤ ENNReal.ofReal β)
    (est : X → M) (hmeas : ∀ τ, Measurable fun x ↦ dist (est x) (ψ τ)) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) *
        assouadMinSepRatio hm ψ s * max (1 - √(β / 2)) 0) ≤
      ⨆ τ : Fin m → Bool, ∫⁻ x, ENNReal.ofReal (dist (est x) (ψ τ) ^ s) ∂(P τ) :=
  assouad_semimetric_measure_iSup_erisk_ge dist (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle ψ P
    hs (assouadMinSepRatio_nonneg hm ψ s)
    (assouadMinSepRatio_mul_hammingDist_le hm ψ s)
    (fun j τ hτ ↦
      one_sub_probTvDist_ge_of_klDiv_le (P τ) (P (hypercubeFlip τ j)) hβ (hkl j τ hτ))
    est hmeas

/-- **$N$-sample i.i.d. KL / Pinsker Cai–Zhou Assouad bound (`PseudoMetricSpace`,
extended-real)**. -/
theorem assouad_pseudoMetric_iid_erisk_lower_bound_of_klDiv_le {m N : ℕ} (hm : 1 ≤ m)
    {Z M : Type*} [MeasurableSpace Z] [PseudoMetricSpace M] (ψ : (Fin m → Bool) → M)
    (q : (Fin m → Bool) → Measure Z) [∀ τ, IsProbabilityMeasure (q τ)]
    {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (hkl : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → klDiv (q τ) (q (hypercubeFlip τ j)) ≤ ENNReal.ofReal β)
    (est : (Fin N → Z) → M) (hmeas : ∀ τ, Measurable fun x ↦ dist (est x) (ψ τ)) :
    ENNReal.ofReal ((m : ℝ) / (2 : ℝ) ^ (s + 1) *
        assouadMinSepRatio hm ψ s * max (1 - √((N : ℝ) * β / 2)) 0) ≤
      ⨆ τ : Fin m → Bool,
        ∫⁻ x, ENNReal.ofReal (dist (est x) (ψ τ) ^ s) ∂(Measure.pi fun _ : Fin N ↦ q τ) := by
  refine assouad_pseudoMetric_erisk_lower_bound_of_klDiv_le hm ψ
    (fun τ ↦ Measure.pi fun _ : Fin N ↦ q τ) hs (mul_nonneg (Nat.cast_nonneg N) hβ) ?_ est hmeas
  intro j τ hτ
  rw [InformationTheory.klDiv_pi_fin_const (q τ) (q (hypercubeFlip τ j)) N]
  calc (N : ℝ≥0∞) * klDiv (q τ) (q (hypercubeFlip τ j))
      ≤ (N : ℝ≥0∞) * ENNReal.ofReal β := by gcongr; exact hkl j τ hτ
    _ = ENNReal.ofReal ((N : ℝ) * β) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- **$N$-sample i.i.d. KL / Pinsker Cai–Zhou Assouad bound (`PseudoMetricSpace`,
Bochner real)**. -/
theorem assouad_pseudoMetric_iid_risk_lower_bound_of_klDiv_le {m N : ℕ} (hm : 1 ≤ m)
    {Z M : Type*} [MeasurableSpace Z] [PseudoMetricSpace M] (ψ : (Fin m → Bool) → M)
    (q : (Fin m → Bool) → Measure Z) [∀ τ, IsProbabilityMeasure (q τ)]
    {s β : ℝ} (hs : 0 < s) (hβ : 0 ≤ β)
    (hkl : ∀ (j : Fin m) (τ : Fin m → Bool),
      τ j = false → klDiv (q τ) (q (hypercubeFlip τ j)) ≤ ENNReal.ofReal β)
    (est : (Fin N → Z) → M) (hmeas : ∀ τ, Measurable fun x ↦ dist (est x) (ψ τ))
    (hint : ∀ τ, Integrable (fun x ↦ dist (est x) (ψ τ) ^ s)
      (Measure.pi fun _ : Fin N ↦ q τ)) :
    (m : ℝ) / (2 : ℝ) ^ (s + 1) * assouadMinSepRatio hm ψ s *
        max (1 - √((N : ℝ) * β / 2)) 0 ≤
      ⨆ τ : Fin m → Bool,
        ∫ x, dist (est x) (ψ τ) ^ s ∂(Measure.pi fun _ : Fin N ↦ q τ) := by
  let P : (Fin m → Bool) → Measure (Fin N → Z) := fun τ ↦ Measure.pi fun _ : Fin N ↦ q τ
  let f : (Fin m → Bool) → ℝ := fun τ ↦ ∫ x, dist (est x) (ψ τ) ^ s ∂(P τ)
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  have hsup_nn : 0 ≤ ⨆ τ : Fin m → Bool, f τ :=
    (integral_nonneg fun _ ↦ Real.rpow_nonneg dist_nonneg s).trans
      (le_ciSup hbdd (fun _ ↦ false))
  refine (ENNReal.ofReal_le_ofReal_iff hsup_nn).1
    ((assouad_pseudoMetric_iid_erisk_lower_bound_of_klDiv_le hm ψ q hs hβ hkl est hmeas).trans
      (iSup_le fun τ ↦ ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint τ)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg dist_nonneg s)]
  exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd τ)

end KLPinskerProductAssouad

section Witnesses

private lemma dist_finTwoBool_eq_one {τ τ' : Fin 2 → Bool} (h : τ ≠ τ') :
    dist (fun i : Fin 2 ↦ if τ i then (1 : ℝ) else 0)
      (fun i : Fin 2 ↦ if τ' i then (1 : ℝ) else 0) = 1 := by
  have hex : ∃ i : Fin 2, τ i ≠ τ' i := by
    by_contra! hall; exact h (funext hall)
  refine le_antisymm ?_ ?_
  · rw [dist_pi_le_iff zero_le_one]
    intro i
    cases τ i <;> cases τ' i <;> simp [Real.dist_eq]
  · obtain ⟨i, hi⟩ := hex
    refine le_trans ?_ (dist_le_pi_dist (fun k : Fin 2 ↦ if τ k then (1 : ℝ) else 0)
      (fun k : Fin 2 ↦ if τ' k then (1 : ℝ) else 0) i)
    cases h1 : τ i <;> cases h2 : τ' i <;> simp_all [Real.dist_eq]

private lemma half_mul_hammingDist_le_dist_finTwoBool {s : ℝ} (τ τ' : Fin 2 → Bool) :
    (1 / 2 : ℝ) * (hammingDist τ τ' : ℝ) ≤
      dist (fun i : Fin 2 ↦ if τ i then (1 : ℝ) else 0)
        (fun i : Fin 2 ↦ if τ' i then (1 : ℝ) else 0) ^ s := by
  by_cases h : τ = τ'
  · subst h; simp only [hammingDist_self, Nat.cast_zero, mul_zero, dist_self]
    exact Real.rpow_nonneg le_rfl s
  · have hdist := dist_finTwoBool_eq_one h
    have hham : (hammingDist τ τ' : ℝ) ≤ 2 := by
      exact_mod_cast (hammingDist_le_card_fintype (x := τ) (y := τ')).trans_eq (by simp)
    rw [hdist, Real.one_rpow]
    linarith

/-- Positive `[Nontrivial]` witness on `Fin 2 → ℝ` for both `s = 2` and `s = 1 / 2`: under the
uninformative constant channel `Kernel.const (Fin 2 → Bool) (Measure.dirac false)` on `Bool`, the
Cai–Zhou Assouad minimax lower bound is strictly positive. -/
theorem assouad_witness_pos_fin_two :
    let ψ : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun τ i ↦ if τ i then 1 else 0
    let P : Kernel (Fin 2 → Bool) Bool := Kernel.const (Fin 2 → Bool) (Measure.dirac false)
    let ℓ₂ : (Fin 2 → Bool) → (Fin 2 → ℝ) → ℝ≥0∞ :=
      fun τ y ↦ ENNReal.ofReal (dist y (ψ τ) ^ (2 : ℝ))
    let ℓHalf : (Fin 2 → Bool) → (Fin 2 → ℝ) → ℝ≥0∞ :=
      fun τ y ↦ ENNReal.ofReal (dist y (ψ τ) ^ (1 / 2 : ℝ))
    (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 8) ∧ ENNReal.ofReal (1 / 8) ≤ minimaxRisk ℓ₂ P ∧
      (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (1 / 2 : ℝ))) ∧
      ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (1 / 2 : ℝ))) ≤ minimaxRisk ℓHalf P := by
  intro ψ P ℓ₂ ℓHalf
  have hmeas : ∀ τ : Fin 2 → Bool, Measurable fun y : Fin 2 → ℝ ↦ dist y (ψ τ) :=
    fun τ ↦ (continuous_id.dist continuous_const).measurable
  have htv : ∀ (j : Fin 2) (τ : Fin 2 → Bool),
      τ j = false → (1 : ℝ) ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)) := fun _ _ _ ↦ by
    simp [P]
  have h2 : ENNReal.ofReal (1 / 8) ≤ minimaxRisk ℓ₂ P := by
    have h := assouad_semimetric_minimaxRisk_lower_bound (m := 2)
      (dist : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle
      ψ P id ℓ₂ (s := 2) zero_lt_two (fun _ _ ↦ le_rfl) hmeas
      (α := 1 / 2) (γ := 1) (by norm_num)
      half_mul_hammingDist_le_dist_finTwoBool htv
    have hnum : ((2 : ℕ) : ℝ) / (2 : ℝ) ^ ((2 : ℝ) + 1) * (1 / 2 : ℝ) * 1 = 1 / 8 := by norm_num
    rwa [hnum] at h
  have hHalf : ENNReal.ofReal (1 / (2 * (2 : ℝ) ^ (1 / 2 : ℝ))) ≤ minimaxRisk ℓHalf P := by
    have h := assouad_semimetric_minimaxRisk_lower_bound (m := 2)
      (dist : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ) (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle
      ψ P id ℓHalf (s := 1 / 2) (by norm_num) (fun _ _ ↦ le_rfl) hmeas
      (α := 1 / 2) (γ := 1) (by norm_num)
      half_mul_hammingDist_le_dist_finTwoBool htv
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
    have hnum : ((2 : ℕ) : ℝ) / (2 : ℝ) ^ ((1 / 2 : ℝ) + 1) * (1 / 2 : ℝ) * 1 =
        1 / (2 * (2 : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [Real.rpow_add zero_lt_two (1 / 2 : ℝ) 1, Real.rpow_one]
      field_simp [h2pos.ne']; ring
    rwa [hnum] at h
  refine ⟨ENNReal.ofReal_pos.2 (by norm_num), h2, ?_, hHalf⟩
  exact ENNReal.ofReal_pos.2
    (div_pos one_pos (mul_pos two_pos (Real.rpow_pos_of_pos zero_lt_two _)))

/-- Negative witness on the noiseless identity channel
`Kernel.id : Kernel (Fin 2 → Bool) (Fin 2 → Bool)`: every Hamming-edge TV distance equals `1`
(so `γ = 0`), and `minimaxRisk ℓ Kernel.id = 0` for any `s > 0`. -/
theorem assouad_witness_noiseless_eq_zero {s : ℝ} (hs : 0 < s) :
    let ψ : (Fin 2 → Bool) → (Fin 2 → ℝ) := fun τ i ↦ if τ i then 1 else 0
    let P : Kernel (Fin 2 → Bool) (Fin 2 → Bool) := Kernel.id
    let ℓ : (Fin 2 → Bool) → (Fin 2 → ℝ) → ℝ≥0∞ := fun τ y ↦ ENNReal.ofReal (dist y (ψ τ) ^ s)
    (∀ (j : Fin 2) (τ : Fin 2 → Bool), 1 - probTvDist (P τ) (P (hypercubeFlip τ j)) = 0) ∧
      minimaxRisk ℓ P = 0 := by
  intro ψ P ℓ
  refine ⟨fun j τ ↦ ?_, ?_⟩
  · have hne : τ ≠ hypercubeFlip τ j := fun heq ↦ by
      have h0 : hammingDist τ (hypercubeFlip τ j) = 0 := by rw [← heq, hammingDist_self]
      rw [hammingDist_hypercubeFlip_self] at h0; omega
    have hid1 : P τ = Measure.dirac τ := Kernel.id_apply τ
    have hid2 : P (hypercubeFlip τ j) = Measure.dirac (hypercubeFlip τ j) :=
      Kernel.id_apply (hypercubeFlip τ j)
    rw [hid1, hid2, probTvDist_dirac_left, Measure.real,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hne.symm)]
    simp
  · refine nonpos_iff_eq_zero.1 ((minimaxRisk_le_iSup_estimatorRisk ℓ P
      (Kernel.deterministic ψ .of_discrete)).trans ?_)
    have hzero : ∀ τ : Fin 2 → Bool,
        estimatorRisk ℓ P (Kernel.deterministic ψ .of_discrete) τ = 0 := by
      intro τ
      rw [estimatorRisk_def, Kernel.comp_apply, Kernel.id_apply,
        Measure.dirac_bind (Kernel.deterministic ψ .of_discrete).measurable,
        Kernel.deterministic_apply, lintegral_dirac' _ (by dsimp only [ℓ]; fun_prop)]
      simp [ℓ, Real.zero_rpow hs.ne']
    simp [hzero]

/-- Sharpness witness for `0 < s`: at `s = -1 < 0` on `ℝ` with `m = 1`, `ψ false = 0`,
`ψ true = 1 / 4`, and the uninformative channel `Kernel.const (Fin 1 → Bool) (Measure.dirac false)`,
all remaining hypotheses hold with `α = 4` and `γ = 1`, yet
`minimaxRisk ℓ P < ENNReal.ofReal ((1 : ℝ) / 2 ^ ((-1 : ℝ) + 1) * 4 * 1)`. -/
theorem assouad_witness_s_neg_counterexample :
    let ψ : (Fin 1 → Bool) → ℝ := fun τ ↦ if τ 0 then 1 / 4 else 0
    let P : Kernel (Fin 1 → Bool) Bool := Kernel.const (Fin 1 → Bool) (Measure.dirac false)
    let ℓ : (Fin 1 → Bool) → ℝ → ℝ≥0∞ := fun τ y ↦ ENNReal.ofReal (dist y (ψ τ) ^ (-1 : ℝ))
    (∀ τ τ', (4 : ℝ) * (hammingDist τ τ' : ℝ) ≤ dist (ψ τ) (ψ τ') ^ (-1 : ℝ)) ∧
      (∀ (j : Fin 1) (τ : Fin 1 → Bool),
        τ j = false → (1 : ℝ) ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j))) ∧
      minimaxRisk ℓ P < ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((-1 : ℝ) + 1) * 4 * 1) := by
  intro ψ P ℓ
  refine ⟨fun τ τ' ↦ ?_, fun _ _ _ ↦ by simp [P], ?_⟩
  · by_cases h : τ = τ'
    · subst h; simp
    · have h0 : τ 0 ≠ τ' 0 := fun h0 ↦ h (funext fun i ↦ by fin_cases i; exact h0)
      have hham : hammingDist τ τ' = 1 := by
        have hle := hammingDist_le_card_fintype (x := τ) (y := τ')
        have hpos : 0 < hammingDist τ τ' := hammingDist_pos.2 h
        simp only [Fintype.card_fin] at hle; omega
      have hdist : dist (ψ τ) (ψ τ') = 1 / 4 := by
        dsimp only [ψ]; cases h1 : τ 0 <;> cases h2 : τ' 0 <;> simp_all [Real.dist_eq]
      rw [hham, hdist, Nat.cast_one, mul_one, Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num
  · let κ : Kernel Bool ℝ := Kernel.const Bool (Measure.dirac (10 : ℝ))
    have hle : minimaxRisk ℓ P ≤ ENNReal.ofReal (1 / 9) := by
      refine (minimaxRisk_le_iSup_estimatorRisk ℓ P κ).trans (iSup_le fun τ ↦ ?_)
      have hℓ_meas : Measurable (ℓ τ) :=
        ((continuous_id.dist continuous_const).measurable.pow_const (-1 : ℝ)).ennreal_ofReal
      rw [estimatorRisk_def, Kernel.comp_apply, Kernel.const_apply,
        Measure.dirac_bind κ.measurable]
      dsimp only [κ]
      rw [Kernel.const_apply, lintegral_dirac' (10 : ℝ) hℓ_meas]
      dsimp only [ℓ]
      refine ENNReal.ofReal_le_ofReal ?_
      have h9 : (9 : ℝ) ≤ dist (10 : ℝ) (ψ τ) := by
        dsimp only [ψ]; cases τ 0 <;> simp [Real.dist_eq] <;> norm_num
      rw [Real.rpow_neg dist_nonneg, Real.rpow_one, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h9
    have hlt : ENNReal.ofReal (1 / 9) <
        ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ ((-1 : ℝ) + 1) * 4 * 1) := by
      have hrhs : (1 : ℝ) / (2 : ℝ) ^ ((-1 : ℝ) + 1) * 4 * 1 = 4 := by norm_num
      rw [hrhs]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
    exact hle.trans_lt hlt

end Witnesses

end ProbabilityTheory
