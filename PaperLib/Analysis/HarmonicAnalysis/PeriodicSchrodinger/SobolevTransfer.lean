/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.FractalTransfer

/-!
# Dyadic Sobolev Fractal Maximal Transfer on the Circle

Conditional dyadic Sobolev $L^4(\mathbb{T}, d\mu_\gamma)$ maximal transfer on `UnitAddCircle`
(`𝕋 = ℝ/ℤ`), following the Eceizabarrena–Lucà dyadic shell decomposition:

1. `AddCircle.sobolevNormFinset`: finite-frequency Sobolev $H^s$ norm matching
   `TauCeti.CircleSobolev.weight s n = (1 + |n|) ^ s`.
2. `AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_dyadic`: fixed-$\varepsilon$ dyadic
   transfer yielding $L^4(d\mu_\gamma)$ control from $H^s$ for every
   $s > 1/2 - \gamma/4 + \varepsilon$.
3. `AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_conjecture`: conditional transfer
   under `AddCircle.SchrodingerMaximalConjectureAt 4` for every $s > 1/2 - \gamma/4$.

## Main declarations

* `AddCircle.sobolevNormFinset`, `AddCircle.sobolevNormFinset_def`,
  `AddCircle.sobolevNormFinset_empty`, `AddCircle.sobolevNormFinset_nonneg`.
* `AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_dyadic`,
  `AddCircle.eLpNorm_periodicSchrodingerMax_fractal_of_conjecture`.

## References

* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Real

namespace AddCircle

/-- Finite-frequency Sobolev `H^s` norm of Fourier coefficients `a : ℤ → ℂ` on `S : Finset ℤ`,
matching `TauCeti.CircleSobolev.weight s n = (1 + |n|) ^ s`. -/
@[expose] def sobolevNormFinset (s : ℝ) (a : ℤ → ℂ) (S : Finset ℤ) : ℝ :=
  (∑ n ∈ S, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2) ^ ((1 : ℝ) / 2)

theorem sobolevNormFinset_def (s : ℝ) (a : ℤ → ℂ) (S : Finset ℤ) :
    sobolevNormFinset s a S = (∑ n ∈ S, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2) ^ ((1 : ℝ) / 2) := rfl

@[simp, grind =]
theorem sobolevNormFinset_empty (s : ℝ) (a : ℤ → ℂ) : sobolevNormFinset s a ∅ = 0 := by
  simp [sobolevNormFinset_def]

theorem sobolevNormFinset_nonneg (s : ℝ) (a : ℤ → ℂ) (S : Finset ℤ) :
    0 ≤ sobolevNormFinset s a S :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

private lemma l4_triangle_maxCircle {a : ℤ → ℂ} {S : Finset ℤ} {μ : Measure UnitAddCircle}
    [IsFiniteMeasure μ] (S₀ S₁ : Finset ℤ) (hS : S = S₀ ∪ S₁) (hdisj : Disjoint S₀ S₁) :
    (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a S (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
      (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a S₀ (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) +
      (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a S₁ (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) := by
  let g (U : Finset ℤ) (x : UnitAddCircle) : ℝ := periodicSchrodingerMaxCircle a U (Set.Ioo 0 1) x
  have hg_cont (U : Finset ℤ) : Continuous (g U) := by
    rw [show g U = periodicSchrodingerMaxCircle a U (Set.Icc 0 1) from
      funext (periodicSchrodingerMaxCircle_Ioo_eq_Icc a U)]
    exact continuous_periodicSchrodingerMaxCircle_Icc a U 0 1
  have hg_nn (U : Finset ℤ) (x : UnitAddCircle) : 0 ≤ g U x :=
    periodicSchrodingerMaxCircle_nonneg a U _ x
  have hpt (x : UnitAddCircle) : g S x ≤ g S₀ x + g S₁ x := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    change periodicSchrodingerMaxCircle a S _ (u : UnitAddCircle) ≤
      periodicSchrodingerMaxCircle a S₀ _ (u : UnitAddCircle) +
        periodicSchrodingerMaxCircle a S₁ _ (u : UnitAddCircle)
    rw [periodicSchrodingerMaxCircle_coe, periodicSchrodingerMaxCircle_coe,
      periodicSchrodingerMaxCircle_coe, hS]
    exact periodicSchrodingerMaxOn_union_le a hdisj (Set.Ioo 0 1) u
  have htri : eLpNorm (g S) (ENNReal.ofReal 4) μ ≤
      eLpNorm (g S₀) (ENNReal.ofReal 4) μ + eLpNorm (g S₁) (ENNReal.ofReal 4) μ := by
    have hm : eLpNorm (g S) (ENNReal.ofReal 4) μ ≤
        eLpNorm (fun x ↦ g S₀ x + g S₁ x) (ENNReal.ofReal 4) μ :=
      eLpNorm_mono_ae (p := ENNReal.ofReal 4) (μ := μ) (hg_cont S).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hg_nn S x),
            Real.norm_of_nonneg (add_nonneg (hg_nn S₀ x) (hg_nn S₁ x))]
          exact hpt x)
    exact hm.trans (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 4))
  have hconv (U : Finset ℤ) : eLpNorm (g U) (ENNReal.ofReal 4) μ =
      ENNReal.ofReal ((∫ x : UnitAddCircle, (g U x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4)) := by
    have hm : MemLp (g U) (ENNReal.ofReal 4) μ :=
      ((hg_cont U).memLp_top_of_hasCompactSupport (.of_compactSpace _) μ).mono_exponent le_top
    rw [hm.eLpNorm_eq_integral_rpow_norm (by simp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by norm_num), one_div]
    congr 2; exact integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg (· ^ (4 : ℝ)) (Real.norm_of_nonneg (hg_nn U x)))
  rw [hconv S, hconv S₀, hconv S₁, ← ENNReal.ofReal_add
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn S₀ x) 4) _)
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn S₁ x) 4) _)] at htri
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn S₀ x) 4) _)
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (hg_nn S₁ x) 4) _))).1 htri

private lemma l4_triangle_finset_maxCircle {ι : Type*} (T : Finset ι)
    (B : ι → Finset ℤ) {a : ℤ → ℂ} {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]
    (hdisj : (T : Set ι).PairwiseDisjoint B) :
    (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (T.biUnion B) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^
        ((1 : ℝ) / 4) ≤
      ∑ i ∈ T, (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle a (B i) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hz (x : UnitAddCircle) : periodicSchrodingerMaxCircle a ∅ (Set.Ioo 0 1) x = 0 := by
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change periodicSchrodingerMaxCircle a ∅ (Set.Ioo 0 1) (u : UnitAddCircle) = 0
      rw [periodicSchrodingerMaxCircle_coe, periodicSchrodingerMaxOn_def]
      simp [periodicSchrodingerSum_empty]
    simp [hz]
  | @insert i T hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hdisj_i : Disjoint (B i) (T.biUnion B) :=
      (Finset.disjoint_biUnion_right (B i) T B).mpr fun j hj ↦ hdisj (Finset.mem_insert_self i T)
        (Finset.mem_insert_of_mem hj) (fun h ↦ hi (h ▸ hj))
    linarith [l4_triangle_maxCircle (a := a) (μ := μ) (B i) (T.biUnion B) rfl hdisj_i,
      ih (hdisj.subset (Finset.subset_insert i T))]

private lemma dyadicBlock_l2_le_rpow_sobolev {s : ℝ} (hs : 0 ≤ s) (a : ℤ → ℂ) (k : ℕ) :
    (∑ n ∈ Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k) \
          Finset.Icc (-(2 ^ (k - 1) : ℤ)) (2 ^ (k - 1)), ‖a n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (1 + (2 ^ (k - 1) : ℝ)) ^ (-s) *
        sobolevNormFinset s a (Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k) \
          Finset.Icc (-(2 ^ (k - 1) : ℤ)) (2 ^ (k - 1))) := by
  let D := Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k) \ Finset.Icc (-(2 ^ (k - 1) : ℤ)) (2 ^ (k - 1))
  have hw_pos : 0 < 1 + (2 ^ (k - 1) : ℝ) := by positivity
  have hterm : ∀ n ∈ D, ‖a n‖ ^ 2 ≤
      (1 + (2 ^ (k - 1) : ℝ)) ^ (-2 * s) * ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := fun n hn ↦ by
    have hge : 1 + (2 ^ (k - 1) : ℝ) ≤ 1 + |(n : ℝ)| := by
      have hnotin := (Finset.mem_sdiff.mp hn).2
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hnotin
      have h2k_nn : (0 : ℤ) ≤ 2 ^ (k - 1) := by positivity
      have h2k : (2 ^ (k - 1) : ℤ) ≤ |n| := by
        rcases hnotin with hlo | hhi
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_nonneg (by omega)]; omega
      have h2kR : (2 ^ (k - 1) : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h2k
      linarith
    have hpow_le := Real.rpow_le_rpow hw_pos.le hge (by positivity : 0 ≤ 2 * s)
    rw [mul_pow, ← Real.rpow_natCast ((1 + |(n : ℝ)|) ^ s) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_comm s 2,
      show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hw_pos.le, ← mul_assoc,
      ← div_eq_inv_mul]
    exact le_mul_of_one_le_left (sq_nonneg _)
      ((one_le_div (Real.rpow_pos_of_pos hw_pos _)).mpr hpow_le)
  have hsum : ∑ n ∈ D, ‖a n‖ ^ 2 ≤
      (1 + (2 ^ (k - 1) : ℝ)) ^ (-2 * s) * ∑ n ∈ D, ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hw_pos.le _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.rpow_mul hw_pos.le, show (-2 * s) * ((1 : ℝ) / 2) = -s by ring]; rfl

/-- **Fixed-`ε` dyadic fractal maximal transfer**: if for `ε > 0` and `C₀ > 0` every
frequency-localized piece `b` on `|n| ≤ M` satisfies the `L^4(𝕋)` maximal bound with factor
`C₀ M^{1/4 + ε}`, then for `0 < γ ≤ 1`, `s > 1 / 2 - γ / 4 + ε`, any finite `(γ, C, ⊤)`-Frostman
measure `μ`, `N ≥ 1`, and `a : ℤ → ℂ`,
`(∫ x, (periodicSchrodingerMaxCircle a (Finset.Icc (-N) N) (Set.Ioo 0 1) x) ^ 4 ∂μ) ^ (1 / 4) ≤
  K * C.toReal ^ (1 / 4) * sobolevNormFinset s a (Finset.Icc (-N) N)`. -/
theorem eLpNorm_periodicSchrodingerMax_fractal_of_dyadic {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀)
    (hL4 : ∀ (M : ℕ) (b : ℤ → ℂ), 1 ≤ M →
      (∫ x : UnitAddCircle,
        (periodicSchrodingerMaxCircle b (Finset.Icc (-(M : ℤ)) (M : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ)
          ∂haarAddCircle) ^ ((1 : ℝ) / 4) ≤
      C₀ * (M : ℝ) ^ ((1 : ℝ) / 4 + ε) *
        (∑ n ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖b n‖ ^ 2) ^ ((1 : ℝ) / 2))
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) {s : ℝ} (hs : 1 / 2 - γ / 4 + ε < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
      (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^
            (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
        K * C.toReal ^ ((1 : ℝ) / 4) * sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
  let δ : ℝ := s - (1 / 2 - γ / 4 + ε)
  have hδ : 0 < δ := sub_pos.mpr hs
  have hs_nn : 0 ≤ s := by linarith
  let A : ℝ := (3 : ℝ) ^ ((3 : ℝ) / 4) * (25 : ℝ) ^ ((1 : ℝ) / 4) * C₀
  let K₀ : ℝ := A * (1 + (2 : ℝ) ^ s * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹)
  have h2d_lt : (2 : ℝ) ^ (-2 * δ) < 1 := by
    rw [show (-2 * δ : ℝ) = -(2 * δ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by linarith))
  have hinv_pos : 0 < (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ := inv_pos.mpr (sub_pos.mpr h2d_lt)
  refine ⟨K₀, by positivity, fun {μ C} _ hμ N a _ ↦ ?_⟩
  let aN : ℤ → ℂ := fun n ↦ if n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then a n else 0
  have hNM : (N : ℤ) ≤ (2 ^ N : ℤ) := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
  let B : ℕ → Finset ℤ := fun k ↦
    if k = 0 then Finset.Icc (-1) 1
    else Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k) \ Finset.Icc (-(2 ^ (k - 1) : ℤ)) (2 ^ (k - 1))
  have hdisj_aux : ∀ (j k : ℕ) (n : ℤ), j < k → n ∈ B j → n ∈ B k → False := by
    intro j k n hlt hnj hnk
    have hkne0 : k ≠ 0 := by omega
    simp only [B, hkne0, ↓reduceIte, Finset.mem_sdiff, Finset.mem_Icc] at hnk
    rcases eq_or_ne j 0 with rfl | hj0
    · simp only [B, ↓reduceIte, Finset.mem_Icc] at hnj
      have h1_le : (1 : ℤ) ≤ 2 ^ (k - 1) := by exact_mod_cast Nat.one_le_two_pow
      omega
    · simp only [B, hj0, ↓reduceIte, Finset.mem_sdiff, Finset.mem_Icc] at hnj
      have hpow : (2 ^ j : ℤ) ≤ 2 ^ (k - 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ k - 1)
      omega
  have hdisj : (Finset.range (N + 1) : Set ℕ).PairwiseDisjoint B := by
    intro j _ k _ hjk; rw [Function.onFun, Finset.disjoint_left]; intro n hnj hnk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · exact hdisj_aux j k n hlt hnj hnk
    · exact hdisj_aux k j n hgt hnk hnj
  have hcover_N : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆ (Finset.range (N + 1)).biUnion B := by
    intro n hn
    have h2N : n ∈ Finset.Icc (-(2 ^ N : ℤ)) (2 ^ N : ℤ) := by
      rw [Finset.mem_Icc] at hn ⊢; omega
    have hind : ∀ k : ℕ, n ∈ Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k : ℤ) →
        n ∈ (Finset.range (k + 1)).biUnion B := fun k hk ↦ by
      induction k with
      | zero => exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0),
          by simpa [B] using hk⟩
      | succ k ih =>
        by_cases hprev : n ∈ Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k : ℤ)
        · exact Finset.mem_biUnion.mpr (let ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp (ih hprev);
            ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hnj⟩)
        · exact Finset.mem_biUnion.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)), by
            simpa [B] using And.intro hk hprev⟩
    exact hind N h2N
  have hmax_N_le : periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) =
      periodicSchrodingerMaxCircle aN ((Finset.range (N + 1)).biUnion B) (Set.Ioo 0 1) := by
    ext x; simp only [periodicSchrodingerMaxCircle_def]
    congr 1; refine Set.image_congr fun t _ ↦ congrArg norm ?_
    simp only [periodicSchrodingerCircle_def]
    have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          a n * fourier n x * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) =
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          aN n * fourier n x * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) :=
      Finset.sum_congr rfl fun n hn ↦ by dsimp [aN]; rw [ite_eq_left hn]
    rw [h1]
    exact Finset.sum_subset hcover_N fun m _ hm2 ↦ by
      dsimp [aN]; rw [ite_eq_right hm2]; simp
  have hblock (k : ℕ) :
      (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle aN (B k) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
        A * C.toReal ^ ((1 : ℝ) / 4) * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
          (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    let bk : ℤ → ℂ := fun n ↦ if n ∈ B k then aN n else 0
    have hsub_k : B k ⊆ Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k : ℤ) := by
      dsimp [B]; split_ifs with hk0 <;> [subst hk0; exact Finset.sdiff_subset]; simp
    have hmax_bk (x : UnitAddCircle) :
        periodicSchrodingerMaxCircle aN (B k) (Set.Ioo 0 1) x =
          periodicSchrodingerMaxCircle bk (Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k : ℤ))
            (Set.Ioo 0 1) x := by
      simp only [periodicSchrodingerMaxCircle_def]
      congr 1; refine Set.image_congr fun t _ ↦ congrArg norm ?_
      simp only [periodicSchrodingerCircle_def]
      have h1 : ∑ n ∈ B k,
            aN n * fourier n x * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) =
          ∑ n ∈ B k,
            bk n * fourier n x * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) ^ 2 * (t : ℂ)) :=
        Finset.sum_congr rfl fun n hn ↦ by dsimp [bk]; rw [ite_eq_left hn]
      rw [h1]
      exact Finset.sum_subset hsub_k fun m _ hm2 ↦ by
        dsimp [bk]; rw [ite_eq_right hm2]; simp
    have hl2_bk : ∑ n ∈ Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k : ℤ), ‖bk n‖ ^ 2 =
        ∑ n ∈ B k, ‖aN n‖ ^ 2 := by
      have h1 : ∑ n ∈ B k, ‖aN n‖ ^ 2 = ∑ n ∈ B k, ‖bk n‖ ^ 2 :=
        Finset.sum_congr rfl fun n hn ↦ by dsimp [bk]; rw [ite_eq_left hn]
      rw [h1]
      exact (Finset.sum_subset hsub_k fun m _ hm2 ↦ by
        dsimp [bk]; rw [ite_eq_right hm2]; simp).symm
    have h1 := integral_periodicSchrodingerMaxCircle_four_le (N := 2 ^ k) Nat.one_le_two_pow
      hγ0 hγ1 hμ bk
    have h2 := hL4 (2 ^ k) bk Nat.one_le_two_pow
    have hcast : ((2 ^ k : ℕ) : ℤ) = (2 ^ k : ℤ) := by norm_cast
    rw [hcast] at h1 h2
    simp_rw [← Real.rpow_natCast, Nat.cast_ofNat] at h1
    simp_rw [← hmax_bk] at h1 h2
    rw [hl2_bk] at h2
    calc (∫ x, (periodicSchrodingerMaxCircle aN (B k) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^
            ((1 : ℝ) / 4)
        ≤ ((3 : ℝ) ^ ((3 : ℝ) / 4) * (25 : ℝ) ^ ((1 : ℝ) / 4)) * C.toReal ^ ((1 : ℝ) / 4) *
            ((2 ^ k : ℕ) : ℝ) ^ ((1 - γ) / 4) *
            (C₀ * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4 + ε) *
              (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = A * C.toReal ^ ((1 : ℝ) / 4) * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
            (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
          have hpow : ((2 ^ k : ℕ) : ℝ) ^ ((1 - γ) / 4) * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4 + ε) =
              ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          calc _ = A * C.toReal ^ ((1 : ℝ) / 4) *
                  (((2 ^ k : ℕ) : ℝ) ^ ((1 - γ) / 4) * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 4 + ε)) *
                  (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) := by dsimp [A]; ring
            _ = _ := by rw [hpow]
  have hsum_sob : ∑ k ∈ Finset.range (N + 1),
      ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) * (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
      (1 + (2 : ℝ) ^ s * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹) *
        sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
    have h0_le : ((2 ^ 0 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
          (∑ n ∈ B 0, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      simp only [pow_zero, Nat.cast_one, Real.one_rpow, one_mul]
      have hterm : ∀ n ∈ B 0, ‖aN n‖ ^ 2 ≤ ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := fun n _ ↦ by
        by_cases hn : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
        · have hw := Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg (n : ℝ))) hs_nn
          have h1 : aN n = a n := ite_eq_left hn
          rw [h1]
          exact pow_le_pow_left₀ (norm_nonneg (a n))
            (le_mul_of_one_le_left (norm_nonneg (a n)) hw) 2
        · have h0 : aN n = 0 := ite_eq_right hn
          rw [h0, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      have hB0_sub : ∑ n ∈ B 0, ‖aN n‖ ^ 2 ≤
          ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := by
        calc ∑ n ∈ B 0, ‖aN n‖ ^ 2
            = ∑ n ∈ B 0 ∩ Finset.Icc (-(N : ℤ)) (N : ℤ), ‖aN n‖ ^ 2 := by
              refine (Finset.sum_subset Finset.inter_subset_left fun n _ hn2 ↦ ?_).symm
              have hnot : n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
                fun h ↦ hn2 (Finset.mem_inter.mpr ⟨‹_›, h⟩)
              dsimp [aN]; rw [ite_eq_right hnot, norm_zero, zero_pow two_ne_zero]
          _ ≤ ∑ n ∈ B 0 ∩ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
              Finset.sum_le_sum fun n hn ↦ hterm n (Finset.mem_inter.mp hn).1
          _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                fun _ _ _ ↦ sq_nonneg _
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB0_sub (by norm_num)
    have hsucc_sum : ∑ k ∈ Finset.Icc 1 N,
        ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
          (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
        ((2 : ℝ) ^ s * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹) *
          sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
      have hterm_k : ∀ k ∈ Finset.Icc 1 N,
          ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
            (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          ((2 : ℝ) ^ s * (2 : ℝ) ^ (-δ * k)) *
            sobolevNormFinset s aN (B k) := fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hBk_eq : B k = Finset.Icc (-(2 ^ k : ℤ)) (2 ^ k) \
            Finset.Icc (-(2 ^ (k - 1) : ℤ)) (2 ^ (k - 1)) := by simp [B, Nat.ne_of_gt hk1]
        have hl2 := hBk_eq ▸ dyadicBlock_l2_le_rpow_sobolev hs_nn aN k
        have hw_le : (1 + (2 ^ (k - 1) : ℝ)) ^ (-s) ≤ (2 : ℝ) ^ (-s * ((k : ℝ) - 1)) := by
          rw [Real.rpow_neg (by positivity),
            show -s * ((k : ℝ) - 1) = -(s * ((k : ℝ) - 1)) by ring, Real.rpow_neg (by positivity)]
          refine inv_anti₀ (by positivity) ?_
          have h12 : (2 : ℝ) ^ ((k : ℝ) - 1) ≤ 1 + (2 ^ (k - 1) : ℝ) := by
            have hpow : (2 : ℝ) ^ ((k : ℝ) - 1) = (2 : ℝ) ^ (k - 1) := by
              rw [← Real.rpow_natCast 2 (k - 1), Nat.cast_sub hk1, Nat.cast_one]
            linarith
          rw [mul_comm s _, Real.rpow_mul (by norm_num)]
          exact Real.rpow_le_rpow (by positivity) h12 hs_nn
        have hpow_k : ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
              (2 : ℝ) ^ (-s * ((k : ℝ) - 1)) =
            (2 : ℝ) ^ s * (2 : ℝ) ^ (-δ * k) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 k,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; dsimp [δ]; ring
        calc ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
              (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2)
            ≤ ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
                ((1 + (2 ^ (k - 1) : ℝ)) ^ (-s) * sobolevNormFinset s aN (B k)) :=
              mul_le_mul_of_nonneg_left hl2 (by positivity)
          _ ≤ ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
                ((2 : ℝ) ^ (-s * ((k : ℝ) - 1)) * sobolevNormFinset s aN (B k)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_le
                (sobolevNormFinset_nonneg s aN (B k))) (by positivity)
          _ = ((2 : ℝ) ^ s * (2 : ℝ) ^ (-δ * k)) *
                sobolevNormFinset s aN (B k) := by rw [← mul_assoc, hpow_k]
      have hgeom : ∑ k ∈ Finset.Icc 1 N, ((2 : ℝ) ^ (-δ * k)) ^ 2 ≤ (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ := by
        have hrew (k : ℕ) : ((2 : ℝ) ^ (-δ * k)) ^ 2 = ((2 : ℝ) ^ (-2 * δ)) ^ k := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ * k)) 2, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-2 * δ)) k, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        simp_rw [hrew]
        calc ∑ k ∈ Finset.Icc 1 N, ((2 : ℝ) ^ (-2 * δ)) ^ k
            ≤ ∑ k ∈ Finset.range (N + 1), ((2 : ℝ) ^ (-2 * δ)) ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
                (by rw [Finset.mem_Icc] at hk; omega)) fun _ _ _ ↦ by positivity
          _ ≤ ∑' k : ℕ, ((2 : ℝ) ^ (-2 * δ)) ^ k :=
              (summable_geometric_of_lt_one (by positivity) h2d_lt).sum_le_tsum _
                fun _ _ ↦ by positivity
          _ = (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ := tsum_geometric_of_lt_one (by positivity) h2d_lt
      have hsob_sq : ∑ k ∈ Finset.Icc 1 N, (sobolevNormFinset s aN (B k)) ^ 2 ≤
          (sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ))) ^ 2 := by
        have h1 : ∀ k, (sobolevNormFinset s aN (B k)) ^ 2 =
            ∑ n ∈ B k, ((1 + |(n : ℝ)|) ^ s * ‖aN n‖) ^ 2 := fun k ↦ by
          dsimp [sobolevNormFinset]
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
        simp_rw [h1]
        rw [← Finset.sum_biUnion (hdisj.subset fun k hk ↦
          Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))]
        have hsum_le : ∑ n ∈ (Finset.Icc 1 N).biUnion B, ((1 + |(n : ℝ)|) ^ s * ‖aN n‖) ^ 2 ≤
            ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 := by
          calc ∑ n ∈ (Finset.Icc 1 N).biUnion B, ((1 + |(n : ℝ)|) ^ s * ‖aN n‖) ^ 2
              = ∑ n ∈ (Finset.Icc 1 N).biUnion B ∩ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  ((1 + |(n : ℝ)|) ^ s * ‖aN n‖) ^ 2 := by
                refine (Finset.sum_subset Finset.inter_subset_left fun n _ hn2 ↦ ?_).symm
                have hnot : n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
                  fun h ↦ hn2 (Finset.mem_inter.mpr ⟨‹_›, h⟩)
                dsimp [aN]; rw [ite_eq_right hnot, norm_zero, mul_zero, zero_pow two_ne_zero]
            _ = ∑ n ∈ (Finset.Icc 1 N).biUnion B ∩ Finset.Icc (-(N : ℤ)) (N : ℤ),
                  ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
                Finset.sum_congr rfl fun n hn ↦ by
                  dsimp [aN]; rw [ite_eq_left (Finset.mem_inter.mp hn).2]
            _ ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((1 + |(n : ℝ)|) ^ s * ‖a n‖) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  fun _ _ _ ↦ sq_nonneg _
        refine hsum_le.trans_eq ?_
        dsimp [sobolevNormFinset]
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, Real.rpow_one]
      have hcs_sqrt : ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-δ * k) * sobolevNormFinset s aN (B k) ≤
          (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ ^ ((1 : ℝ) / 2) *
            sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
          (fun k ↦ (2 : ℝ) ^ (-δ * k)) (fun k ↦ sobolevNormFinset s aN (B k))
        have hsqrt := Real.sqrt_le_sqrt (hcs.trans (mul_le_mul hgeom hsob_sq
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (inv_nonneg.mpr (sub_nonneg.mpr h2d_lt.le))))
        rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity)
            (sobolevNormFinset_nonneg s aN (B k))),
          Real.sqrt_mul (inv_nonneg.mpr (sub_nonneg.mpr h2d_lt.le)),
          Real.sqrt_sq (sobolevNormFinset_nonneg s a _), Real.sqrt_eq_rpow] at hsqrt
        exact hsqrt
      have hinv_le : (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ ^ ((1 : ℝ) / 2) ≤ (1 - (2 : ℝ) ^ (-2 * δ))⁻¹ :=
        Real.rpow_le_self_of_one_le (one_le_inv₀ (sub_pos.mpr h2d_lt) |>.mpr
          (by linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-2 * δ)])) (by norm_num)
      calc ∑ k ∈ Finset.Icc 1 N, ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
              (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2)
          ≤ ∑ k ∈ Finset.Icc 1 N, ((2 : ℝ) ^ s * (2 : ℝ) ^ (-δ * k)) *
              sobolevNormFinset s aN (B k) := Finset.sum_le_sum hterm_k
        _ = (2 : ℝ) ^ s *
              ∑ k ∈ Finset.Icc 1 N, (2 : ℝ) ^ (-δ * k) * sobolevNormFinset s aN (B k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 : ℝ) ^ s *
              ((1 - (2 : ℝ) ^ (-2 * δ))⁻¹ ^ ((1 : ℝ) / 2) *
                sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ))) :=
            mul_le_mul_of_nonneg_left hcs_sqrt (by positivity)
        _ ≤ ((2 : ℝ) ^ s * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹) *
              sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hinv_le (by positivity)) (sobolevNormFinset_nonneg s a _)
    rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    linarith
  calc (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^
            (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4)
      = (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle aN ((Finset.range (N + 1)).biUnion B) (Set.Ioo 0 1) x) ^
            (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) := by rw [hmax_N_le]
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          (∫ x : UnitAddCircle,
            (periodicSchrodingerMaxCircle aN (B k) (Set.Ioo 0 1) x) ^ (4 : ℝ) ∂μ) ^
            ((1 : ℝ) / 4) := l4_triangle_finset_maxCircle (Finset.range (N + 1)) B hdisj
    _ ≤ ∑ k ∈ Finset.range (N + 1),
          A * C.toReal ^ ((1 : ℝ) / 4) * ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
            (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) := Finset.sum_le_sum fun k _ ↦ hblock k
    _ = (A * C.toReal ^ ((1 : ℝ) / 4)) * ∑ k ∈ Finset.range (N + 1),
          ((2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - γ / 4 + ε) *
            (∑ n ∈ B k, ‖aN n‖ ^ 2) ^ ((1 : ℝ) / 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (A * C.toReal ^ ((1 : ℝ) / 4)) *
          ((1 + (2 : ℝ) ^ s * (1 - (2 : ℝ) ^ (-2 * δ))⁻¹) *
            sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ))) :=
        mul_le_mul_of_nonneg_left hsum_sob (by positivity)
    _ = K₀ * C.toReal ^ ((1 : ℝ) / 4) * sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        dsimp [K₀]; ring

/-- **Conditional dyadic Sobolev fractal transfer**: assuming
`AddCircle.SchrodingerMaximalConjectureAt 4`, for every `0 < γ ≤ 1` and every
`s > 1 / 2 - γ / 4`, there exists `K > 0` such that for every finite `(γ, C, ⊤)`-Frostman measure
`μ` on `UnitAddCircle`, every `N ≥ 1`, and every `a : ℤ → ℂ`,
`(∫ x, (periodicSchrodingerMaxCircle a (Finset.Icc (-N) N) (Set.Ioo 0 1) x) ^ 4 ∂μ) ^ (1 / 4) ≤
  K * C.toReal ^ (1 / 4) * sobolevNormFinset s a (Finset.Icc (-N) N)`. -/
theorem eLpNorm_periodicSchrodingerMax_fractal_of_conjecture
    (hconj : SchrodingerMaximalConjectureAt 4) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {s : ℝ} (hs : 1 / 2 - γ / 4 < s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {μ : Measure UnitAddCircle} {C : ℝ≥0∞} [IsFiniteMeasure μ],
      MeasureTheory.IsFrostmanMeasure μ γ C ⊤ → ∀ (N : ℕ) (a : ℤ → ℂ), 1 ≤ N →
      (∫ x : UnitAddCircle,
          (periodicSchrodingerMaxCircle a (Finset.Icc (-(N : ℤ)) (N : ℤ)) (Set.Ioo 0 1) x) ^
            (4 : ℝ) ∂μ) ^ ((1 : ℝ) / 4) ≤
        K * C.toReal ^ ((1 : ℝ) / 4) * sobolevNormFinset s a (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
  let ε : ℝ := (s - (1 / 2 - γ / 4)) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hs)
  obtain ⟨C₀, hC₀, hsymm⟩ :=
    (schrodingerMaximalConjectureAt_iff_symm (p := 4) (by norm_num)).1 hconj ε hε
  refine eLpNorm_periodicSchrodingerMax_fractal_of_dyadic hε hC₀ (fun M b hM ↦ ?_) hγ0 hγ1
    (by dsimp [ε]; linarith)
  have hint_eq : ∫ x : UnitAddCircle,
      (periodicSchrodingerMaxCircle b (Finset.Icc (-(M : ℤ)) (M : ℤ)) (Set.Ioo 0 1) x) ^ (4 : ℝ)
        ∂haarAddCircle =
      ∫ x in (0 : ℝ)..1,
        (periodicSchrodingerMax b (Finset.Icc (-(M : ℤ)) (M : ℤ)) x) ^ (4 : ℝ) := by
    rw [integral_haarAddCircle_eq_intervalIntegral]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [periodicSchrodingerMax_def]
  rw [hint_eq]; exact hsymm M b hM

end AddCircle
end
end
