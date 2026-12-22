module

public import PaperLib.Probability.MarkovChain.DoeblinCLT
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import PaperLib.Probability.MonteCarlo.Ergodicity
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Moments.Azuma

/-!
# Glynn–Ormoneit Hoeffding Inequality and Consecutive-Pair Lift for Doeblin Markov Chains

Exponential concentration inequalities of Hoeffding type for bounded observables of multi-step
Doeblin-minorized Markov chains on arbitrary measurable spaces `(E, ℰ)`, together with Doeblin
minorization inheritance for the consecutive-pair lifted chain `B_n = (X_{n-1}, X_n)`.

## Main declarations

1. **Consecutive-pair lifted Markov kernel**: `Kernel.pairLiftKernel` on `E × E`, its Markov
   property `Kernel.instIsMarkovKernelPairLiftKernel`, explicit `n`-step power formula
   `Kernel.pairLiftKernel_pow_succ_apply`, and inheritance of global Doeblin minorization
   `IsDoeblinMinorized.pairLiftKernel`.
2. **All-time geometric oscillation contraction**:
   `Kernel.tvDist_pow_apply_le_of_isDoeblinMinorized` and
   `Kernel.abs_integralOp_pow_sub_le_of_isDoeblinMinorized`.
3. **Glynn–Ormoneit Hoeffding concentration inequality**:
   `IsMarkovChain.glynnOrmoneit_hoeffding_ge_le`,
   `IsMarkovChain.glynnOrmoneit_hoeffding_le_le`,
   `IsMarkovChain.glynnOrmoneit_hoeffding_abs_ge_le`, and path-law specializations
   `Kernel.glynnOrmoneit_hoeffding_ge_le`, `Kernel.glynnOrmoneit_hoeffding_le_le`,
   `Kernel.glynnOrmoneit_hoeffding_abs_ge_le`.
4. **Non-vacuity witness**: `exists_nontrivial_doeblinHoeffding_bool`.

## References

* Wuxia Chen, Taposh Banerjee, Vahid Tarokh, *Conditional Score Learning for Quickest Change
  Detection in Markov Transition Kernels*, arXiv:2511.03953 (2025) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Consecutive-Pair Lifted Markov Kernel and Doeblin Minorization Inheritance -/

section PairLift

variable {E : Type*} [MeasurableSpace E]

/-- **Consecutive-pair transition kernel** on `E × E` associated with a Markov kernel
`κ : Kernel E E`: from `(x₀, x₁)`, the next pair `(x₁, X₂)` has law `δ_{x₁} ⊗ₘ κ`. -/
def Kernel.pairLiftKernel (κ : Kernel E E) : Kernel (E × E) (E × E) :=
  ((Kernel.id : Kernel E E) ⊗ₖ (κ.comap Prod.snd measurable_snd)).comap Prod.snd measurable_snd

/-- Evaluation of `Kernel.pairLiftKernel` at a pair `(x₀, x₁)`. -/
@[simp, grind =] theorem Kernel.pairLiftKernel_apply (κ : Kernel E E) [IsMarkovKernel κ]
    (p : E × E) :
    κ.pairLiftKernel p = Measure.dirac p.2 ⊗ₘ κ := by
  ext S hS
  change ((Kernel.id : Kernel E E) ⊗ₖ (κ.comap Prod.snd measurable_snd)) p.2 S =
    (Measure.dirac p.2 ⊗ₘ κ) S
  rw [Kernel.compProd_apply hS, Measure.compProd_apply hS, Kernel.id_apply]
  rfl

/-- `κ.pairLiftKernel` is a Markov kernel whenever `κ` is a Markov kernel. -/
instance Kernel.instIsMarkovKernelPairLiftKernel (κ : Kernel E E) [IsMarkovKernel κ] :
    IsMarkovKernel κ.pairLiftKernel := by
  rw [Kernel.pairLiftKernel]
  infer_instance

/-- Explicit `(m + 1)`-step transition distribution of `κ.pairLiftKernel`: after `m + 1` steps from
`(x₀, x₁)`, the first coordinate has law `(κ ^ m) x₁` and the second coordinate is drawn via `κ`. -/
theorem Kernel.pairLiftKernel_pow_succ_apply (κ : Kernel E E) [IsMarkovKernel κ]
    (m : ℕ) (p : E × E) :
    (κ.pairLiftKernel ^ (m + 1)) p = ((κ ^ m) p.2) ⊗ₘ κ := by
  induction m generalizing p with
  | zero =>
    rw [zero_add, pow_one, pow_zero, Kernel.one_def, Kernel.id_apply, Kernel.pairLiftKernel_apply]
  | succ m ih =>
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply, Kernel.pairLiftKernel_apply]
    ext S hS
    have h_ih : ∀ q : E × E,
        ((κ.pairLiftKernel ^ (m + 1)) q) S = ∫⁻ y, κ y (Prod.mk y ⁻¹' S) ∂(κ ^ m) q.2 :=
      fun q ↦ by rw [ih q, Measure.compProd_apply hS]
    rw [Measure.bind_apply hS (κ.pairLiftKernel ^ (m + 1)).aemeasurable,
      Measure.lintegral_compProd (Kernel.measurable_coe _ hS),
      Measure.compProd_apply hS,
      lintegral_dirac' p.2 (Kernel.measurable_coe _ hS).lintegral_kernel_prod_right']
    simp_rw [h_ih]
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply,
      Measure.lintegral_bind (κ ^ m).aemeasurable
        (Kernel.measurable_kernel_prodMk_left hS).aemeasurable]

/-- **Doeblin minorization inheritance for consecutive-pair chains**: if `κ ^ l` is globally
minorized by `lam • phi`, then `κ.pairLiftKernel ^ (l + 1)` is globally minorized by
`lam • (phi ⊗ₘ κ)`. -/
theorem IsDoeblinMinorized.pairLiftKernel {κ : Kernel E E} [IsMarkovKernel κ]
    {l : ℕ} {lam : ℝ} {phi : Measure E} (hD : IsDoeblinMinorized (κ ^ l) lam phi) :
    IsDoeblinMinorized (κ.pairLiftKernel ^ (l + 1)) lam (phi ⊗ₘ κ) := by
  rw [isDoeblinMinorized_iff] at hD ⊢
  obtain ⟨hlam, hphi, hmin⟩ := hD
  refine ⟨hlam, inferInstance, fun p S hS ↦ ?_⟩
  rw [Kernel.pairLiftKernel_pow_succ_apply, Measure.compProd_apply hS, Measure.compProd_apply hS,
    ← smul_eq_mul, ← lintegral_smul_measure]
  exact lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ hmin p.2 hB) (fun _ ↦ le_rfl)

end PairLift

/-! ### 2. All-Time Total-Variation and Oscillation Contraction -/

section OscillationContraction

variable {E : Type*} [MeasurableSpace E]

/-- **All-time geometric TV contraction** under `l`-step Doeblin minorization: for every `m : ℕ`
and `x x' : E`, `tvDist ((κ ^ m) x) ((κ ^ m) x') ≤ 2 * (1 - lam) ^ (m / l)`. -/
theorem Kernel.tvDist_pow_apply_le_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {l : ℕ} {lam : ℝ} {phi : Measure E} (hD : IsDoeblinMinorized (κ ^ l) lam phi)
    (m : ℕ) (x x' : E) :
    tvDist ((κ ^ m) x) ((κ ^ m) x') ≤ 2 * (1 - lam) ^ (m / l) := by
  have hpow : (κ ^ m) = (κ ^ (m % l)) ∘ₖ ((κ ^ l) ^ (m / l)) := by
    conv_lhs => rw [← Nat.div_add_mod m l, Nat.add_comm, Kernel.pow_add, pow_mul]
  rw [hpow, Kernel.comp_apply, Kernel.comp_apply]
  refine (tvDist_comp_le (κ ^ (m % l)) (by simp)).trans ?_
  have hq := hD.tvDist_pow_comp_le (μ := Measure.dirac x) (μ' := Measure.dirac x') (m / l)
  simpa only [Measure.dirac_bind ((κ ^ l) ^ (m / l)).measurable] using hq

/-- **All-time geometric oscillation bound** for `(κ ^ m).integralOp f` when `|f y| ≤ M`:
`|(κ ^ m).integralOp f x - (κ ^ m).integralOp f x'| ≤ 2 * M * (1 - lam) ^ (m / l)`. -/
theorem Kernel.abs_integralOp_pow_sub_le_of_isDoeblinMinorized {κ : Kernel E E} [IsMarkovKernel κ]
    {l : ℕ} {lam : ℝ} {phi : Measure E} (hD : IsDoeblinMinorized (κ ^ l) lam phi)
    {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (m : ℕ) (x x' : E) :
    |(κ ^ m).integralOp f x - (κ ^ m).integralOp f x'| ≤ 2 * M * (1 - lam) ^ (m / l) := by
  rw [Kernel.integralOp_apply, Kernel.integralOp_apply]
  calc |∫ y, f y ∂((κ ^ m) x) - ∫ y, f y ∂((κ ^ m) x')|
      ≤ M * tvDist ((κ ^ m) x) ((κ ^ m) x') := abs_integral_sub_integral_le_mul_tvDist hf hf_bdd
    _ ≤ M * (2 * (1 - lam) ^ (m / l)) :=
        mul_le_mul_of_nonneg_left (κ.tvDist_pow_apply_le_of_isDoeblinMinorized hD m x x') hM
    _ = 2 * M * (1 - lam) ^ (m / l) := by ring

private lemma sum_oscillation_bound {l : ℕ} {lam M : ℝ} (hl : 0 < l) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hM : 0 ≤ M) (K : ℕ) :
    (∑ m ∈ Finset.range K, 2 * M * (1 - lam) ^ (m / l)) ≤ 2 * (l : ℝ) * M / lam := by
  have h1m0 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
  have h1m1 : 1 - lam < 1 := sub_lt_self 1 hlam0
  have hle_big : (∑ m ∈ Finset.range K, 2 * M * (1 - lam) ^ (m / l)) ≤
      ∑ m ∈ Finset.range (K * l), 2 * M * (1 - lam) ^ (m / l) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ?_)
      (fun _ _ _ ↦ by positivity)
    exact Nat.le_mul_of_pos_right K hl
  have hblock : (∑ m ∈ Finset.range (K * l), 2 * M * (1 - lam) ^ (m / l)) =
      2 * M * (l : ℝ) * ∑ q ∈ Finset.range K, (1 - lam) ^ q := by
    have hbij : (∑ m ∈ Finset.range (K * l), 2 * M * (1 - lam) ^ (m / l)) =
        ∑ p ∈ Finset.range K ×ˢ Finset.range l, 2 * M * (1 - lam) ^ ((p.1 * l + p.2) / l) := by
      refine Finset.sum_nbij' (fun m ↦ (m / l, m % l)) (fun p ↦ p.1 * l + p.2)
        (fun m hm ↦ ?_) (fun p hp ↦ ?_) (fun m _ ↦ ?_) (fun p hp ↦ ?_) (fun m _ ↦ ?_)
      · rw [Finset.mem_range] at hm
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨Nat.div_lt_of_lt_mul (mul_comm K l ▸ hm), Nat.mod_lt m hl⟩
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_range]
        calc p.1 * l + p.2 < p.1 * l + l := Nat.add_lt_add_left hp.2 _
          _ = (p.1 + 1) * l := by ring
          _ ≤ K * l := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hp.1)
      · exact Nat.div_add_mod' m l
      · rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        ext
        · dsimp only
          rw [Nat.mul_comm p.1 l, Nat.mul_add_div hl, Nat.div_eq_of_lt hp.2, Nat.add_zero]
        · dsimp only
          rw [Nat.mul_comm p.1 l, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.2]
      · rw [Nat.div_add_mod' m l]
    rw [hbij, Finset.sum_product]
    have hinner (q : ℕ) :
        (∑ r ∈ Finset.range l, 2 * M * (1 - lam) ^ ((q * l + r) / l)) =
          2 * M * (l : ℝ) * (1 - lam) ^ q := by
      have hdiv (r : ℕ) (hr : r ∈ Finset.range l) : (q * l + r) / l = q := by
        rw [Nat.mul_comm q l, Nat.mul_add_div hl,
          Nat.div_eq_of_lt (Finset.mem_range.mp hr), Nat.add_zero]
      have hcongr :
          (∑ r ∈ Finset.range l, 2 * M * (1 - lam) ^ ((q * l + r) / l)) =
            ∑ _r ∈ Finset.range l, 2 * M * (1 - lam) ^ q :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hdiv r hr]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
  have hgeom : (∑ q ∈ Finset.range K, (1 - lam) ^ q) ≤ 1 / lam := by
    rw [geom_sum_eq (ne_of_lt h1m1)]
    have hden : 1 - lam - 1 = -lam := by ring
    have hnum : (1 - lam) ^ K - 1 = -(1 - (1 - lam) ^ K) := by ring
    rw [hden, hnum, neg_div_neg_eq]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg h1m0 K)) hlam0.le
  calc (∑ m ∈ Finset.range K, 2 * M * (1 - lam) ^ (m / l))
      ≤ 2 * M * (l : ℝ) * ∑ q ∈ Finset.range K, (1 - lam) ^ q := hblock ▸ hle_big
    _ ≤ 2 * M * (l : ℝ) * (1 / lam) := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 2 * (l : ℝ) * M / lam := by ring

end OscillationContraction

/-! ### 3. Glynn–Ormoneit Hoeffding Inequality for Doeblin Markov Chains -/

section GlynnOrmoneitHoeffding

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace E]

/-- Future conditional expectation tail
`g_{n, k}(x) = ∑_{t = k + 1}^n ((κ ^ (t - k - 1)).integralOp f) x` for `0 ≤ k < n`. -/
private def futureValue (κ : Kernel E E) (f : E → ℝ) (n k : ℕ) (x : E) : ℝ :=
  ∑ t ∈ Finset.Icc (k + 1) n, ((κ ^ (t - (k + 1))).integralOp f) x

private lemma measurable_futureValue (κ : Kernel E E) {f : E → ℝ} (hf : Measurable f) (n k : ℕ) :
    Measurable (futureValue κ f n k) :=
  Finset.measurable_sum _ fun t _ ↦ (κ ^ (t - (k + 1))).measurable_integralOp hf

private lemma abs_futureValue_le (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hf_bdd : ∀ y, |f y| ≤ M) (n k : ℕ) (x : E) :
    |futureValue κ f n k x| ≤ (n : ℝ) * M := by
  calc |futureValue κ f n k x|
      ≤ ∑ t ∈ Finset.Icc (k + 1) n, |((κ ^ (t - (k + 1))).integralOp f) x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.Icc (k + 1) n, M :=
        Finset.sum_le_sum fun t _ ↦ (κ ^ (t - (k + 1))).abs_integralOp_le hM hf_bdd x
    _ = ((Finset.Icc (k + 1) n).card : ℝ) * M := by simp
    _ ≤ (n : ℝ) * M := by
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) hM
        rw [Nat.card_Icc]
        omega

private lemma abs_futureValue_sub_le {κ : Kernel E E} [IsMarkovKernel κ]
    {l : ℕ} {lam : ℝ} {phi : Measure E} (hD : IsDoeblinMinorized (κ ^ l) lam phi)
    (hl : 0 < l) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n k : ℕ) (x x' : E) :
    |futureValue κ f n k x - futureValue κ f n k x'| ≤ 2 * (l : ℝ) * M / lam := by
  rw [futureValue, futureValue, ← Finset.sum_sub_distrib]
  calc |∑ t ∈ Finset.Icc (k + 1) n,
        (((κ ^ (t - (k + 1))).integralOp f) x - ((κ ^ (t - (k + 1))).integralOp f) x')|
      ≤ ∑ t ∈ Finset.Icc (k + 1) n,
          |((κ ^ (t - (k + 1))).integralOp f) x - ((κ ^ (t - (k + 1))).integralOp f) x'| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.Icc (k + 1) n, 2 * M * (1 - lam) ^ ((t - (k + 1)) / l) :=
        Finset.sum_le_sum fun t _ ↦
          κ.abs_integralOp_pow_sub_le_of_isDoeblinMinorized hD hM hf hf_bdd _ x x'
    _ = ∑ m ∈ Finset.range (n - k), 2 * M * (1 - lam) ^ (m / l) := by
        refine Finset.sum_nbij' (fun t ↦ t - (k + 1)) (fun m ↦ m + (k + 1))
          (fun t ht ↦ ?_) (fun m hm ↦ ?_) (fun t ht ↦ ?_) (fun m _ ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
        · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · rw [Finset.mem_Icc] at ht; omega
        · omega
    _ ≤ 2 * (l : ℝ) * M / lam := sum_oscillation_bound hl hlam0 hlam1 hM (n - k)

private lemma integral_finset_sum_bdd {ι : Type*} (s : Finset ι)
    (g : ι → Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (B : ℝ)
    (hg_meas : ∀ i ∈ s, Measurable (g i)) (hg_bdd : ∀ i ∈ s, ∀ ω, |g i ω| ≤ B) :
    ∫ ω, ∑ i ∈ s, g i ω ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hmeas_rest : Measurable (fun ω ↦ ∑ i ∈ s, g i ω) :=
      Finset.measurable_sum s fun i hi ↦ hg_meas i (Finset.mem_insert_of_mem hi)
    rw [integral_add
        (Integrable.of_bound (hg_meas a (Finset.mem_insert_self a s)).aestronglyMeasurable B
          (ae_of_all _ fun ω ↦ by
            simpa [Real.norm_eq_abs] using hg_bdd a (Finset.mem_insert_self a s) ω))
        (Integrable.of_bound hmeas_rest.aestronglyMeasurable ((s.card : ℝ) * B)
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs]
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              ((Finset.sum_le_sum fun i hi ↦ hg_bdd i (Finset.mem_insert_of_mem hi) ω).trans_eq
                (by simp)))),
      ih (fun i hi ↦ hg_meas i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg_bdd i (Finset.mem_insert_of_mem hi))]

private lemma futureValue_step_identity (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n k : ℕ) (x : E) :
    κ.integralOp (futureValue κ f n k) x =
      ∑ t ∈ Finset.Icc (k + 1) n, ((κ ^ (t - k)).integralOp f) x := by
  have hM : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  unfold futureValue
  rw [Kernel.integralOp_apply,
    integral_finset_sum_bdd (Finset.Icc (k + 1) n)
      (fun t y ↦ ((κ ^ (t - (k + 1))).integralOp f) y) (κ x) M
      (fun t _ ↦ (κ ^ (t - (k + 1))).measurable_integralOp hf)
      (fun t _ y ↦ (κ ^ (t - (k + 1))).abs_integralOp_le hM hf_bdd y)]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  have hsub : t - k = (t - (k + 1)) + 1 := by omega
  rw [hsub, Kernel.integralOp_pow_succ κ hf hf_bdd, Kernel.integralOp_apply]

omit mΩ in
private lemma sum_Icc_sub_futureValue_zero (κ : Kernel E E) [IsMarkovKernel κ]
    {f : E → ℝ} {M : ℝ} (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M) (X : ℕ → Ω → E)
    (n : ℕ) (ω : Ω) :
    (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
      (∑ t ∈ Finset.Icc 1 n, ((κ ^ t).integralOp f) (X 0 ω)) =
    ∑ k ∈ Finset.range n,
      (futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω)) := by
  have hterm (m k : ℕ) (hk : k ∈ Finset.range m) :
      futureValue κ f m k (X (k + 1) ω) - κ.integralOp (futureValue κ f m k) (X k ω) =
        (f (X (k + 1) ω) +
          ∑ t ∈ Finset.Icc (k + 2) m, ((κ ^ (t - (k + 1))).integralOp f) (X (k + 1) ω)) -
        ∑ t ∈ Finset.Icc (k + 1) m, ((κ ^ (t - k)).integralOp f) (X k ω) := by
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [futureValue_step_identity κ hf hf_bdd m k (X k ω)]
    congr 1
    dsimp only [futureValue]
    have hIoc : Finset.Ioc (k + 1) m = Finset.Icc (k + 2) m := by
      ext t; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
    rw [Finset.Icc_eq_cons_Ioc (by omega : k + 1 ≤ m), Finset.sum_cons,
      Nat.sub_self, Kernel.integralOp_pow_zero κ hf, hIoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_congr rfl (hterm (n + 1)), Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl (hterm n), Finset.sum_sub_distrib] at ih
    have hsplit_left :
        (∑ t ∈ Finset.Icc 1 (n + 1), f (X t ω)) =
          (∑ t ∈ Finset.Icc 1 n, f (X t ω)) + f (X (n + 1) ω) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hsplit_zero :
        (∑ t ∈ Finset.Icc 1 (n + 1), ((κ ^ t).integralOp f) (X 0 ω)) =
          (∑ t ∈ Finset.Icc 1 n, ((κ ^ t).integralOp f) (X 0 ω)) +
            ((κ ^ (n + 1)).integralOp f) (X 0 ω) := by
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    have hshift :
        (∑ k ∈ Finset.range n,
          (f (X (k + 1) ω) + ∑ t ∈ Finset.Icc (k + 2) (n + 1),
            ((κ ^ (t - (k + 1))).integralOp f) (X (k + 1) ω))) =
        (∑ k ∈ Finset.range n,
          (f (X (k + 1) ω) + ∑ t ∈ Finset.Icc (k + 2) n,
            ((κ ^ (t - (k + 1))).integralOp f) (X (k + 1) ω))) +
        ∑ k ∈ Finset.range n, ((κ ^ (n + 1 - (k + 1))).integralOp f) (X (k + 1) ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Finset.sum_Icc_succ_top (by omega : k + 2 ≤ n + 1)]
      ring
    have hshift2 :
        (∑ k ∈ Finset.range n, ∑ t ∈ Finset.Icc (k + 1) (n + 1),
          ((κ ^ (t - k)).integralOp f) (X k ω)) =
        (∑ k ∈ Finset.range n, ∑ t ∈ Finset.Icc (k + 1) n,
          ((κ ^ (t - k)).integralOp f) (X k ω)) +
        ∑ k ∈ Finset.range n, ((κ ^ (n + 1 - k)).integralOp f) (X k ω) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ n + 1)]
    have htele :
        (∑ k ∈ Finset.range n, ((κ ^ (n + 1 - (k + 1))).integralOp f) (X (k + 1) ω)) -
        ((∑ k ∈ Finset.range n, ((κ ^ (n + 1 - k)).integralOp f) (X k ω)) +
          ∑ t ∈ Finset.Icc (n + 1) (n + 1), ((κ ^ (t - n)).integralOp f) (X n ω)) =
        -((κ ^ (n + 1)).integralOp f) (X 0 ω) := by
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel_left]
      have hreidx :
          (∑ k ∈ Finset.range n, ((κ ^ (n + 1 - (k + 1))).integralOp f) (X (k + 1) ω)) =
          ∑ j ∈ Finset.Ico 1 (n + 1), ((κ ^ (n + 1 - j)).integralOp f) (X j ω) := by
        refine Finset.sum_nbij' (fun k ↦ k + 1) (fun j ↦ j - 1)
          (fun k hk ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
        · rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
        · rw [Finset.mem_Ico] at hj; omega
      have hrange_split :
          (∑ k ∈ Finset.range n, ((κ ^ (n + 1 - k)).integralOp f) (X k ω)) +
            ((κ ^ 1).integralOp f) (X n ω) =
          ∑ j ∈ Finset.range (n + 1), ((κ ^ (n + 1 - j)).integralOp f) (X j ω) := by
        rw [Finset.sum_range_succ, Nat.add_sub_cancel_left]
      rw [hreidx, hrange_split, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      simp only [Nat.sub_zero]
      ring
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hsplit_left, hsplit_zero, hshift, hshift2,
      Finset.Icc_eq_empty (by omega : ¬ n + 2 ≤ n + 1), Finset.sum_empty, add_zero]
    linarith [ih]

private lemma integral_exp_martingale_diff_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsMarkovChain ℱ X κ P) {f : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : Measurable f)
    (hf_bdd : ∀ y, |f y| ≤ M) {C : ℝ}
    (hosc : ∀ n k, k < n → ∀ x x', |futureValue κ f n k x - futureValue κ f n k x'| ≤ C)
    (n : ℕ) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ k ∈ Finset.range n,
      (futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω))) ∂P ≤
      Real.exp ((n : ℝ) * (C / 2) ^ 2 * t ^ 2 / 2) := by
  let D : ℕ → Ω → ℝ := fun k ω ↦
    futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω)
  have hD_meas (k : ℕ) : Measurable[ℱ (k + 1)] (D k) := by
    have hg := measurable_futureValue κ hf n k
    exact (hg.comp (hMC.adapted (k + 1))).sub
      (((κ.measurable_integralOp hg).comp (hMC.adapted k)).mono (ℱ.mono (Nat.le_succ k)) le_rfl)
  have hD_bdd (k : ℕ) (ω : Ω) : |D k ω| ≤ 2 * ((n : ℝ) * M) := by
    have hg_bdd := abs_futureValue_le κ hM hf_bdd n k
    calc |D k ω|
        ≤ |futureValue κ f n k (X (k + 1) ω)| + |κ.integralOp (futureValue κ f n k) (X k ω)| :=
          abs_sub _ _
      _ ≤ (n : ℝ) * M + (n : ℝ) * M :=
          add_le_add (hg_bdd _) (κ.abs_integralOp_le (by positivity) hg_bdd _)
      _ = 2 * ((n : ℝ) * M) := by ring
  suffices hrec : ∀ m ≤ n,
      ∫ ω, Real.exp (t * ∑ k ∈ Finset.range m, D k ω) ∂P ≤
        Real.exp ((m : ℝ) * (C / 2) ^ 2 * t ^ 2 / 2) from hrec n le_rfl
  intro m hm
  induction m with
  | zero => simp [probReal_univ]
  | succ m ih =>
    have hsplit : (fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range (m + 1), D k ω)) =
        fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range m, D k ω) * Real.exp (t * D m ω) := by
      ext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [hsplit]
    let A : Ω → ℝ := fun ω ↦ Real.exp (t * ∑ k ∈ Finset.range m, D k ω)
    let B : Ω → ℝ := fun ω ↦ Real.exp (t * D m ω)
    have hA_meas : StronglyMeasurable[ℱ m] A := by
      have hsum_meas : Measurable[ℱ m] (fun ω ↦ ∑ k ∈ Finset.range m, D k ω) :=
        Finset.measurable_sum _ fun k hk ↦
          (hD_meas k).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))) le_rfl
      exact (Real.continuous_exp.measurable.comp
        (measurable_const.mul hsum_meas)).stronglyMeasurable
    have hA_bdd : ∀ ω, |A ω| ≤ Real.exp (|t| * ((m : ℝ) * (2 * ((n : ℝ) * M)))) := by
      intro ω
      rw [Real.abs_exp]
      refine Real.exp_le_exp.mpr ?_
      calc t * ∑ k ∈ Finset.range m, D k ω
          ≤ |t * ∑ k ∈ Finset.range m, D k ω| := le_abs_self _
        _ = |t| * |∑ k ∈ Finset.range m, D k ω| := abs_mul _ _
        _ ≤ |t| * ∑ k ∈ Finset.range m, |D k ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t)
        _ ≤ |t| * ((m : ℝ) * (2 * ((n : ℝ) * M))) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg t)
            calc ∑ k ∈ Finset.range m, |D k ω|
                ≤ ∑ _k ∈ Finset.range m, (2 * ((n : ℝ) * M)) :=
                  Finset.sum_le_sum fun k _ ↦ hD_bdd k ω
              _ = (m : ℝ) * (2 * ((n : ℝ) * M)) := by simp
    have hB_meas : Measurable B :=
      Real.continuous_exp.measurable.comp (measurable_const.mul ((hD_meas m).mono (ℱ.le _) le_rfl))
    have hB_bdd : ∀ ω, |B ω| ≤ Real.exp (|t| * (2 * ((n : ℝ) * M))) := by
      intro ω
      rw [Real.abs_exp]
      refine Real.exp_le_exp.mpr ?_
      calc t * D m ω ≤ |t * D m ω| := le_abs_self _
        _ = |t| * |D m ω| := abs_mul _ _
        _ ≤ |t| * (2 * ((n : ℝ) * M)) := mul_le_mul_of_nonneg_left (hD_bdd m ω) (abs_nonneg t)
    have hAB_int : Integrable (fun ω ↦ A ω * B ω) P :=
      Integrable.of_bound (((hA_meas.mono (ℱ.le m)).measurable.mul hB_meas).aestronglyMeasurable)
        (Real.exp (|t| * ((m : ℝ) * (2 * ((n : ℝ) * M)))) * Real.exp (|t| * (2 * ((n : ℝ) * M))))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hA_bdd ω) (hB_bdd ω) (abs_nonneg _) (Real.exp_nonneg _))
    have hB_int : Integrable B P :=
      Integrable.of_bound hB_meas.aestronglyMeasurable (Real.exp (|t| * (2 * ((n : ℝ) * M))))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB_bdd ω)
    rw [← integral_condExp (ℱ.le m) (f := fun ω ↦ A ω * B ω)]
    have hpull : P[fun ω ↦ A ω * B ω | ℱ m] =ᵐ[P] fun ω ↦ A ω * (P[B | ℱ m]) ω :=
      condExp_mul_of_stronglyMeasurable_left hA_meas hAB_int hB_int
    let B₁ : E → ℝ := fun y ↦ Real.exp (t * futureValue κ f n m y)
    let B₂ : E → ℝ := fun x ↦ Real.exp (-(t * κ.integralOp (futureValue κ f n m) x))
    have hB_fact : B = fun ω ↦ B₂ (X m ω) * B₁ (X (m + 1) ω) := by
      ext ω
      dsimp only [B, B₁, B₂, D]
      rw [← Real.exp_add]
      congr 1
      ring
    have hB₁_meas : Measurable B₁ :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_futureValue κ hf n m))
    have hB₁_bdd : ∀ y, |B₁ y| ≤ Real.exp (|t| * ((n : ℝ) * M)) := by
      intro y
      dsimp only [B₁]
      rw [Real.abs_exp]
      refine Real.exp_le_exp.mpr ?_
      calc t * futureValue κ f n m y ≤ |t * futureValue κ f n m y| := le_abs_self _
        _ = |t| * |futureValue κ f n m y| := abs_mul _ _
        _ ≤ |t| * ((n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (abs_futureValue_le κ hM hf_bdd n m y) (abs_nonneg t)
    have hB₂_meas : StronglyMeasurable[ℱ m] (fun ω ↦ B₂ (X m ω)) :=
      (Real.continuous_exp.measurable.comp ((measurable_const.mul
        (κ.measurable_integralOp (measurable_futureValue κ hf n m))).neg)).comp
          (hMC.adapted m) |>.stronglyMeasurable
    have hB₂_bdd : ∀ x, |B₂ x| ≤ Real.exp (|t| * ((n : ℝ) * M)) := by
      intro x
      dsimp only [B₂]
      rw [Real.abs_exp]
      refine Real.exp_le_exp.mpr ?_
      have hg_bdd := abs_futureValue_le κ hM hf_bdd n m
      calc -(t * κ.integralOp (futureValue κ f n m) x)
          ≤ |t * κ.integralOp (futureValue κ f n m) x| := neg_le_abs _
        _ = |t| * |κ.integralOp (futureValue κ f n m) x| := abs_mul _ _
        _ ≤ |t| * ((n : ℝ) * M) :=
            mul_le_mul_of_nonneg_left (κ.abs_integralOp_le (by positivity) hg_bdd x) (abs_nonneg t)
    have hB₁_int : Integrable (fun ω ↦ B₁ (X (m + 1) ω)) P :=
      Integrable.of_bound (hB₁_meas.comp (hMC.adapted.measurable)).aestronglyMeasurable
        (Real.exp (|t| * ((n : ℝ) * M)))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hB₁_bdd _)
    have hB₂B₁_int : Integrable (fun ω ↦ B₂ (X m ω) * B₁ (X (m + 1) ω)) P := by
      simpa only [hB_fact] using hB_int
    have hcondB₁ : P[fun ω ↦ B₁ (X (m + 1) ω) | ℱ m] =ᵐ[P] fun ω ↦ ∫ y, B₁ y ∂κ (X m ω) :=
      hMC.condExp_eq m B₁ hB₁_meas ⟨Real.exp (|t| * ((n : ℝ) * M)), fun y ↦ by
        simpa [Real.norm_eq_abs] using hB₁_bdd y⟩
    have hcondB : P[B | ℱ m] =ᵐ[P] fun ω ↦
        ∫ y, Real.exp (t * (futureValue κ f n m y - κ.integralOp (futureValue κ f n m) (X m ω)))
          ∂κ (X m ω) := by
      have hpull₂ : P[fun ω ↦ B₂ (X m ω) * B₁ (X (m + 1) ω) | ℱ m] =ᵐ[P]
          fun ω ↦ B₂ (X m ω) * (P[fun ω ↦ B₁ (X (m + 1) ω) | ℱ m]) ω :=
        condExp_mul_of_stronglyMeasurable_left hB₂_meas hB₂B₁_int hB₁_int
      rw [hB_fact]
      filter_upwards [hpull₂, hcondB₁] with ω h1 h2
      rw [h1, h2, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [B₁, B₂]
      rw [← Real.exp_add]
      congr 1
      ring
    have hkernel_bound (x : E) :
        ∫ y, Real.exp (t * (futureValue κ f n m y - κ.integralOp (futureValue κ f n m) x)) ∂κ x ≤
          Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := by
      have hosc_m := Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le (κ x)
        (measurable_futureValue κ hf n m).aemeasurable (hosc n m (Nat.lt_of_succ_le hm)) t
      simpa only [Kernel.integralOp_apply] using hosc_m
    have hae_le : (P[fun ω ↦ A ω * B ω | ℱ m]) ≤ᵐ[P]
        fun ω ↦ A ω * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := by
      filter_upwards [hpull, hcondB] with ω h1 h2
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hkernel_bound (X m ω)) (Real.exp_nonneg _)
    have hA_int : Integrable A P :=
      Integrable.of_bound ((hA_meas.mono (ℱ.le m)).measurable).aestronglyMeasurable
        (Real.exp (|t| * ((m : ℝ) * (2 * ((n : ℝ) * M)))))
        (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hA_bdd ω)
    calc ∫ ω, (P[fun ω ↦ A ω * B ω | ℱ m]) ω ∂P
        ≤ ∫ ω, A ω * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) ∂P :=
          integral_mono_ae integrable_condExp (hA_int.mul_const _) hae_le
      _ = (∫ ω, A ω ∂P) * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp ((m : ℝ) * (C / 2) ^ 2 * t ^ 2 / 2) * Real.exp ((C / 2) ^ 2 * t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hm)) (Real.exp_nonneg _)
      _ = Real.exp (((m + 1 : ℕ) : ℝ) * (C / 2) ^ 2 * t ^ 2 / 2) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Glynn–Ormoneit Hoeffding inequality (upper tail)** for a multi-step Doeblin-minorized
Markov chain `IsMarkovChain ℱ X κ P`: for `S_n = ∑ t ∈ Finset.Icc 1 n, f (X t ω)`,
`μ_f = 2 * (l + 1) * M / lam`, and `μ_f < n * ε`,
`P.real {ω | n * ε ≤ S_n ω - ∫ ω', S_n ω' ∂P} ≤
  Real.exp (-2 * (n * ε - μ_f) ^ 2 / (n * μ_f ^ 2))`. -/
theorem IsMarkovChain.glynnOrmoneit_hoeffding_ge_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsMarkovChain ℱ X κ P) {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    P.real {ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P} ≤
      Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) := by
  intro μ_f
  have hneΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty E := ⟨X 0 (Classical.choice hneΩ)⟩
  have hlam1 : lam ≤ 1 := hD.eps_le_one
  have hμ_pos : 0 < μ_f := by positivity
  have hn_pos : 0 < (n : ℝ) := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := Nat.cast_eq_zero.mp (le_antisymm hle (Nat.cast_nonneg n))
    subst hn0; simp at hn; linarith
  let S : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 n, f (X t ω)
  let M₀ : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 n, ((κ ^ t).integralOp f) (X 0 ω)
  let W : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n,
    (futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω))
  have hS_meas : Measurable S := Finset.measurable_sum _ fun t _ ↦ hf.comp (hMC.adapted.measurable)
  have hS_bdd : ∀ ω, |S ω| ≤ (n : ℝ) * M := fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ hf_bdd (X t ω)).trans_eq (by simp))
  have hS_int : Integrable S P :=
    Integrable.of_bound hS_meas.aestronglyMeasurable ((n : ℝ) * M)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hS_bdd ω)
  have hM₀_meas : Measurable M₀ :=
    Finset.measurable_sum _ fun t _ ↦
      ((κ ^ t).measurable_integralOp hf).comp (hMC.adapted.measurable)
  have hM₀_bdd : ∀ ω, |M₀ ω| ≤ (n : ℝ) * M := fun ω ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun t _ ↦ (κ ^ t).abs_integralOp_le hM.le hf_bdd _).trans_eq (by simp))
  have hM₀_int : Integrable M₀ P :=
    Integrable.of_bound hM₀_meas.aestronglyMeasurable ((n : ℝ) * M)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hM₀_bdd ω)
  have hM₀_osc : ∀ ω ω', |M₀ ω - M₀ ω'| ≤ μ_f := by
    intro ω ω'
    rw [← Finset.sum_sub_distrib]
    calc |∑ t ∈ Finset.Icc 1 n,
          (((κ ^ t).integralOp f) (X 0 ω) - ((κ ^ t).integralOp f) (X 0 ω'))|
        ≤ ∑ t ∈ Finset.Icc 1 n,
            |((κ ^ t).integralOp f) (X 0 ω) - ((κ ^ t).integralOp f) (X 0 ω')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.Icc 1 n, 2 * M * (1 - lam) ^ (t / l) :=
          Finset.sum_le_sum fun t _ ↦
            κ.abs_integralOp_pow_sub_le_of_isDoeblinMinorized hD hM.le hf hf_bdd t _ _
      _ = ∑ m ∈ Finset.range n, 2 * M * (1 - lam) ^ ((m + 1) / l) := by
          refine Finset.sum_nbij' (fun t ↦ t - 1) (fun m ↦ m + 1)
            (fun t ht ↦ ?_) (fun m hm ↦ ?_) (fun t ht ↦ ?_) (fun _ _ ↦ rfl) (fun t ht ↦ ?_)
          · rw [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega
          · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
          · rw [Finset.mem_Icc] at ht; omega
          · rw [Finset.mem_Icc] at ht
            have h1 : t - 1 + 1 = t := by omega
            rw [h1]
      _ ≤ ∑ m ∈ Finset.range n, 2 * M * (1 - lam) ^ (m / l) := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (sub_nonneg.mpr hlam1) (sub_le_self 1 hlam0.le)
              (Nat.div_le_div_right (Nat.le_succ m))) (by positivity)
      _ ≤ 2 * (l : ℝ) * M / lam := sum_oscillation_bound hl hlam0 hlam1 hM.le n
      _ ≤ μ_f := by
          dsimp only [μ_f]
          exact div_le_div_of_nonneg_right (by linarith) hlam0.le
  have hcond_eq : ∀ t ∈ Finset.Icc 1 n,
      ∫ ω, f (X t ω) ∂P = ∫ ω, ((κ ^ t).integralOp f) (X 0 ω) ∂P := by
    intro t _
    have h0 : t = 0 + t := (Nat.zero_add t).symm
    rw [h0, ← integral_condExp (ℱ.le 0)]
    refine integral_congr_ae ?_
    filter_upwards [hMC.condExp_add 0 t hf ⟨M, fun x ↦ by simpa using hf_bdd x⟩] with ω hω
    simpa [Kernel.integralOp_apply] using hω
  have hint_eq : ∫ ω, S ω ∂P = ∫ ω, M₀ ω ∂P := by
    rw [integral_finset_sum_bdd (Finset.Icc 1 n) (fun t ω ↦ f (X t ω)) P M
        (fun t _ ↦ hf.comp (hMC.adapted.measurable)) (fun t _ ω ↦ hf_bdd (X t ω)),
      integral_finset_sum_bdd (Finset.Icc 1 n) (fun t ω ↦ ((κ ^ t).integralOp f) (X 0 ω)) P M
        (fun t _ ↦ ((κ ^ t).measurable_integralOp hf).comp (hMC.adapted.measurable))
        (fun t _ ω ↦ (κ ^ t).abs_integralOp_le hM.le hf_bdd _)]
    exact Finset.sum_congr rfl hcond_eq
  have hM₀_dev (ω : Ω) : |M₀ ω - ∫ ω', M₀ ω' ∂P| ≤ μ_f := by
    have h1 : M₀ ω - ∫ ω', M₀ ω' ∂P = ∫ ω', (M₀ ω - M₀ ω') ∂P := by
      rw [integral_sub (integrable_const _) hM₀_int, integral_const, probReal_univ, one_smul]
    rw [h1]
    calc |∫ ω', (M₀ ω - M₀ ω') ∂P|
        ≤ ∫ ω', |M₀ ω - M₀ ω'| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', μ_f ∂P :=
          integral_mono (integrable_const _ |>.sub hM₀_int |>.abs) (integrable_const _)
            (fun ω' ↦ hM₀_osc ω ω')
      _ = μ_f := by simp [probReal_univ]
  have hsubset : {ω | (n : ℝ) * ε ≤ S ω - ∫ ω', S ω' ∂P} ⊆ {ω | (n : ℝ) * ε - μ_f ≤ W ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hdecomp : S ω - M₀ ω = W ω := sum_Icc_sub_futureValue_zero κ hf hf_bdd X n ω
    have hdev := (abs_le.mp (hM₀_dev ω)).2
    rw [hint_eq] at hω
    linarith
  let u : ℝ := (n : ℝ) * ε - μ_f
  have hu_pos : 0 < u := sub_pos.mpr hn
  let t : ℝ := 4 * u / ((n : ℝ) * μ_f ^ 2)
  have ht_pos : 0 < t := by positivity
  have hW_meas : Measurable W := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hg := measurable_futureValue κ hf n k
    exact (hg.comp (hMC.adapted.measurable)).sub
      ((κ.measurable_integralOp hg).comp (hMC.adapted.measurable))
  have hW_bdd : ∀ ω, |W ω| ≤ (n : ℝ) * (2 * ((n : ℝ) * M)) := by
    intro ω
    calc |W ω|
        ≤ ∑ k ∈ Finset.range n,
            |futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (2 * ((n : ℝ) * M)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hg_bdd := abs_futureValue_le κ hM.le hf_bdd n k
          calc |futureValue κ f n k (X (k + 1) ω) - κ.integralOp (futureValue κ f n k) (X k ω)|
              ≤ |futureValue κ f n k (X (k + 1) ω)| +
                  |κ.integralOp (futureValue κ f n k) (X k ω)| :=
                abs_sub _ _
            _ ≤ (n : ℝ) * M + (n : ℝ) * M :=
                add_le_add (hg_bdd _) (κ.abs_integralOp_le (by positivity) hg_bdd _)
            _ = 2 * ((n : ℝ) * M) := by ring
      _ = (n : ℝ) * (2 * ((n : ℝ) * M)) := by simp
  have hexpW_int : Integrable (fun ω ↦ Real.exp (t * W ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.measurable.comp (measurable_const.mul hW_meas)).aestronglyMeasurable
      (Real.exp (t * ((n : ℝ) * (2 * ((n : ℝ) * M)))))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Real.abs_exp]
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW_bdd ω)) ht_pos.le))
  have hosc_mu : ∀ n k, k < n → ∀ x x', |futureValue κ f n k x - futureValue κ f n k x'| ≤ μ_f :=
    fun n k _ x x' ↦ (abs_futureValue_sub_le hD hl hlam0 hlam1 hM.le hf hf_bdd n k x x').trans
      (div_le_div_of_nonneg_right (by linarith [show μ_f = 2 * ((l : ℝ) + 1) * M / lam from rfl])
        hlam0.le)
  have hmgf := integral_exp_martingale_diff_le hMC hM.le hf hf_bdd hosc_mu n t
  have hchernoff : P.real {ω | u ≤ W ω} ≤
      Real.exp (-t * u) * ∫ ω, Real.exp (t * W ω) ∂P := by
    have hset : {ω | u ≤ W ω} = {ω | Real.exp (t * u) ≤ Real.exp (t * W ω)} := by
      ext ω; simp [Real.exp_le_exp, mul_le_mul_iff_of_pos_left ht_pos]
    rw [hset]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hexpW_int (Real.exp (t * u))
    calc P.real {ω | Real.exp (t * u) ≤ Real.exp (t * W ω)}
        = Real.exp (-t * u) * (Real.exp (t * u) *
            P.real {ω | Real.exp (t * u) ≤ Real.exp (t * W ω)}) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-t * u) * ∫ ω, Real.exp (t * W ω) ∂P :=
          mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg _)
  have hexp_simpl : -t * u + (n : ℝ) * (μ_f / 2) ^ 2 * t ^ 2 / 2 =
      -2 * u ^ 2 / ((n : ℝ) * μ_f ^ 2) := by
    change -(4 * u / ((n : ℝ) * μ_f ^ 2)) * u +
      (n : ℝ) * (μ_f / 2) ^ 2 * (4 * u / ((n : ℝ) * μ_f ^ 2)) ^ 2 / 2 =
      -2 * u ^ 2 / ((n : ℝ) * μ_f ^ 2)
    field_simp [ne_of_gt hn_pos, ne_of_gt hμ_pos]
    ring
  calc P.real {ω | (n : ℝ) * ε ≤ S ω - ∫ ω', S ω' ∂P}
      ≤ P.real {ω | u ≤ W ω} := measureReal_mono hsubset
    _ ≤ Real.exp (-t * u) * ∫ ω, Real.exp (t * W ω) ∂P := hchernoff
    _ ≤ Real.exp (-t * u) * Real.exp ((n : ℝ) * (μ_f / 2) ^ 2 * t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-2 * u ^ 2 / ((n : ℝ) * μ_f ^ 2)) := by rw [← Real.exp_add, hexp_simpl]

/-- **Glynn–Ormoneit Hoeffding inequality (lower tail)** for a multi-step Doeblin-minorized
Markov chain `IsMarkovChain ℱ X κ P`. -/
theorem IsMarkovChain.glynnOrmoneit_hoeffding_le_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsMarkovChain ℱ X κ P) {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    P.real {ω | (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P ≤ -((n : ℝ) * ε)} ≤
      Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) := by
  have hneg := IsMarkovChain.glynnOrmoneit_hoeffding_ge_le hMC hD hl hlam0 hM hf.neg
    (fun y ↦ by simpa using hf_bdd y) n hn
  have hset :
      {ω | (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P ≤ -((n : ℝ) * ε)} =
      {ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, (-f) (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, (-f) (X t ω')) ∂P} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, Finset.sum_neg_distrib, integral_neg]
    constructor <;> intro h <;> linarith
  simpa only [hset] using hneg

/-- **Glynn–Ormoneit Hoeffding inequality (two-sided)** for a multi-step Doeblin-minorized
Markov chain `IsMarkovChain ℱ X κ P`. -/
theorem IsMarkovChain.glynnOrmoneit_hoeffding_abs_ge_le {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] {P : Measure Ω} [IsProbabilityMeasure P]
    (hMC : IsMarkovChain ℱ X κ P) {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    P.real {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P|} ≤
      2 * Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) := by
  intro μ_f
  have hge := IsMarkovChain.glynnOrmoneit_hoeffding_ge_le hMC hD hl hlam0 hM hf hf_bdd n hn
  have hle := IsMarkovChain.glynnOrmoneit_hoeffding_le_le hMC hD hl hlam0 hM hf hf_bdd n hn
  have hunion : {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
      ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P|} ⊆
      {ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P} ∪
      {ω | (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P ≤ -((n : ℝ) * ε)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, mem_union] at hω ⊢
    rcases le_abs.mp hω with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (by linarith)
  calc P.real {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P|}
      ≤ P.real ({ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P} ∪
        {ω | (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P ≤ -((n : ℝ) * ε)}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P} +
        P.real {ω | (∑ t ∈ Finset.Icc 1 n, f (X t ω)) -
          ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (X t ω')) ∂P ≤ -((n : ℝ) * ε)} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) +
        Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) :=
        add_le_add hge hle
    _ = 2 * Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) := by ring

/-- **Glynn–Ormoneit Hoeffding inequality (upper tail)** on canonical Markov chain path space
`markovChainLaw ν κ`. -/
theorem Kernel.glynnOrmoneit_hoeffding_ge_le (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    (markovChainLaw ν κ).real {ω | (n : ℝ) * ε ≤ (∑ t ∈ Finset.Icc 1 n, f (ω t)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (ω' t)) ∂(markovChainLaw ν κ)} ≤
      Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) :=
  IsMarkovChain.glynnOrmoneit_hoeffding_ge_le (isMarkovChain_markovChainLaw ν κ)
    hD hl hlam0 hM hf hf_bdd n hn

/-- **Glynn–Ormoneit Hoeffding inequality (lower tail)** on canonical Markov chain path space
`markovChainLaw ν κ`. -/
theorem Kernel.glynnOrmoneit_hoeffding_le_le (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    (markovChainLaw ν κ).real {ω | (∑ t ∈ Finset.Icc 1 n, f (ω t)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (ω' t)) ∂(markovChainLaw ν κ) ≤ -((n : ℝ) * ε)} ≤
      Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) :=
  IsMarkovChain.glynnOrmoneit_hoeffding_le_le (isMarkovChain_markovChainLaw ν κ)
    hD hl hlam0 hM hf hf_bdd n hn

/-- **Glynn–Ormoneit Hoeffding inequality (two-sided)** on canonical Markov chain path space
`markovChainLaw ν κ`. -/
theorem Kernel.glynnOrmoneit_hoeffding_abs_ge_le (ν : Measure E) [IsProbabilityMeasure ν]
    (κ : Kernel E E) [IsMarkovKernel κ] {l : ℕ} {lam : ℝ} {phi : Measure E}
    (hD : IsDoeblinMinorized (κ ^ l) lam phi) (hl : 0 < l) (hlam0 : 0 < lam)
    {f : E → ℝ} {M : ℝ} (hM : 0 < M) (hf : Measurable f) (hf_bdd : ∀ y, |f y| ≤ M)
    (n : ℕ) {ε : ℝ}
    (hn : 2 * ((l : ℝ) + 1) * M / lam < (n : ℝ) * ε) :
    let μ_f := 2 * ((l : ℝ) + 1) * M / lam
    (markovChainLaw ν κ).real {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, f (ω t)) -
        ∫ ω', (∑ t ∈ Finset.Icc 1 n, f (ω' t)) ∂(markovChainLaw ν κ)|} ≤
      2 * Real.exp (-2 * ((n : ℝ) * ε - μ_f) ^ 2 / ((n : ℝ) * μ_f ^ 2)) :=
  IsMarkovChain.glynnOrmoneit_hoeffding_abs_ge_le (isMarkovChain_markovChainLaw ν κ)
    hD hl hlam0 hM hf hf_bdd n hn

end GlynnOrmoneitHoeffding

/-! ### 4. Non-Vacuity Witness on `Bool` -/

section Witness

/-- **Non-vacuity witness**: on `Bool`, the symmetric reset-mixture kernel
`resetMixtureKernel (1 / 2) uniformBool` satisfies `1`-step Doeblin minorization with `lam = 1 / 2`,
its consecutive-pair lift satisfies `2`-step Doeblin minorization, and the Glynn–Ormoneit
Hoeffding concentration bound is non-trivially instantiated with `μ_f = 8` for
`f b = if b then 1 else -1`. -/
theorem exists_nontrivial_doeblinHoeffding_bool :
    ∃ (κ : Kernel Bool Bool) (_ : IsMarkovKernel κ) (ν : Measure Bool)
      (_ : IsProbabilityMeasure ν),
      IsDoeblinMinorized (κ ^ 1) (1 / 2) ν ∧
      IsDoeblinMinorized (κ.pairLiftKernel ^ 2) (1 / 2) (ν ⊗ₘ κ) ∧
      (∀ (n : ℕ) {ε : ℝ}, 8 < (n : ℝ) * ε →
        (markovChainLaw ν κ).real
          {ω | (n : ℝ) * ε ≤ |(∑ t ∈ Finset.Icc 1 n, (if ω t then (1 : ℝ) else -1)) -
            ∫ ω', (∑ t ∈ Finset.Icc 1 n, (if ω' t then (1 : ℝ) else -1))
              ∂(markovChainLaw ν κ)|} ≤
          2 * Real.exp (-2 * ((n : ℝ) * ε - 8) ^ 2 / ((n : ℝ) * 64))) := by
  let ν : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  let κ : Kernel Bool Bool := resetMixtureKernel (1 / 2) ν
  have hκ_markov : IsMarkovKernel κ :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ν
  have hD1 : IsDoeblinMinorized (κ ^ 1) (1 / 2) ν := by
    rw [pow_one]
    exact isDoeblinMinorized_resetMixtureKernel_bool (by norm_num) ν
  have hD2 : IsDoeblinMinorized (κ.pairLiftKernel ^ 2) (1 / 2) (ν ⊗ₘ κ) := hD1.pairLiftKernel
  refine ⟨κ, hκ_markov, ν, hν_prob, hD1, hD2, fun n ε hn ↦ ?_⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton true) measurable_const measurable_const
  have hf_bdd : ∀ b : Bool, |f b| ≤ 1 := fun b ↦ by cases b <;> norm_num [f]
  have hμ : 2 * (((1 : ℕ) : ℝ) + 1) * 1 / (1 / 2 : ℝ) = 8 := by norm_num
  have h := κ.glynnOrmoneit_hoeffding_abs_ge_le ν hD1 Nat.one_pos (by norm_num) zero_lt_one
    (f := f) hf_meas hf_bdd n (ε := ε) (by linarith [hμ])
  simpa only [f, hμ, show (8 : ℝ) ^ 2 = 64 by norm_num] using h

end Witness

end ProbabilityTheory
