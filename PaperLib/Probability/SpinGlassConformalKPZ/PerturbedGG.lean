module

public import PaperLib.Probability.SpinGlassConformalKPZ.PerturbedPoincare

import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Uniform Asymptotic Ghirlanda–Guerra Identities for Extended Perturbed SK

Proves that for every `n ≥ 1`, every continuous test function `Ψ`, and every continuous `f` on
`[-1, 1]`, the `L¹(pertParamMeasure N)` average of `|ghirlandaGuerraDefect n ... Ψ f|` is
uniformly `< ε` for all `N ≥ N₀`, all `m ≤ N`, and all `β_eff` with `β_eff ^ 2 ≤ β ^ 2`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped NNReal Topology ENNReal

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

section AsymptoticGG

lemma continuous_ghirlandaGuerraDefect_measure {n : ℕ}
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure OverlapArray ↦
      ghirlandaGuerraDefect n μ Ψ f) := by
  have h_eq : (fun μ : ProbabilityMeasure OverlapArray ↦
      ghirlandaGuerraDefect n μ Ψ f) =
      fun μ : ProbabilityMeasure OverlapArray ↦
        (∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray)) -
          (1 / (n : ℝ)) *
            (∫ Q, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
            (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) -
          (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) := by
    ext μ; exact ghirlandaGuerraDefect_def n μ Ψ f
  rw [h_eq]
  have hΨQ : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    Ψ.continuous.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  have hfQ (ℓ : ℕ) : Continuous (fun Q : OverlapArray ↦ f (Q (0, ℓ))) :=
    f.continuous.comp (continuous_apply (0, ℓ))
  have hint_bnd (g : C(OverlapArray, ℝ)) :
      Continuous (fun μ : ProbabilityMeasure OverlapArray ↦
        ∫ Q, g Q ∂(μ : Measure OverlapArray)) := by
    have hg : Continuous (fun Q : OverlapArray ↦ (g Q : ℝ)) := g.continuous
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hg.continuousOn
    let gb : BoundedContinuousFunction OverlapArray ℝ :=
      BoundedContinuousFunction.mkOfBound g (C + C) fun Q y ↦ by
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (add_le_add (hC Q (Set.mem_univ Q)) (hC y (Set.mem_univ y)))
    exact ProbabilityMeasure.continuous_integral gb
  have h1 := hint_bnd ⟨fun Q ↦ Ψ (overlapPrincipal n Q) * f (Q (0, n)), hΨQ.mul (hfQ n)⟩
  have h2 := hint_bnd ⟨fun Q ↦ Ψ (overlapPrincipal n Q), hΨQ⟩
  have h3 := hint_bnd ⟨fun Q ↦ f (Q (0, 1)), hfQ 1⟩
  have h4 := continuous_finsetSum (Finset.Ico 1 n) fun ℓ _ ↦
    hint_bnd ⟨fun Q ↦ Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)), hΨQ.mul (hfQ ℓ)⟩
  exact (h1.sub ((continuous_const.mul h2).mul h3)).sub (continuous_const.mul h4)

lemma ghirlandaGuerraDefect_const {n : ℕ} (hn : 1 ≤ n)
    (μ : ProbabilityMeasure OverlapArray)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ} (hΨ : Continuous Ψ) (c : ℝ) :
    ghirlandaGuerraDefect n μ Ψ (fun _ ↦ c) = 0 := by
  rw [ghirlandaGuerraDefect_def]
  have hΨQ : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    hΨ.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hΨQ.continuousOn
  have hΨ_int : Integrable (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q))
      (μ : Measure OverlapArray) :=
    Integrable.of_bound hΨQ.aestronglyMeasurable M (.of_forall fun Q ↦ hM Q (Set.mem_univ Q))
  have hmul_c :
      (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) * c ∂(μ : Measure OverlapArray)) =
        (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) * c :=
    integral_mul_const c _
  have hconst_c : (∫ _ : OverlapArray, c ∂(μ : Measure OverlapArray)) = c := by
    rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hmul_c, hconst_c, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
  rw [hn1]
  field_simp [hn_ne]
  ring

lemma ghirlandaGuerraDefect_add {n : ℕ} (μ : ProbabilityMeasure OverlapArray)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ} (hΨ : Continuous Ψ)
    {f g : Set.Icc (-1 : ℝ) 1 → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ghirlandaGuerraDefect n μ Ψ (fun x ↦ f x + g x) =
      ghirlandaGuerraDefect n μ Ψ f + ghirlandaGuerraDefect n μ Ψ g := by
  have hΨQ : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    hΨ.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  have hint_bnd {φ : OverlapArray → ℝ} (hφ : Continuous φ) :
      Integrable φ (μ : Measure OverlapArray) := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
    exact Integrable.of_bound hφ.aestronglyMeasurable C
      (.of_forall fun Q ↦ hC Q (Set.mem_univ Q))
  have hpf (ℓ : ℕ) :
      Integrable (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)))
        (μ : Measure OverlapArray) :=
    hint_bnd (hΨQ.mul (hf.comp (continuous_apply (0, ℓ))))
  have hpg (ℓ : ℕ) :
      Integrable (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * g (Q (0, ℓ)))
        (μ : Measure OverlapArray) :=
    hint_bnd (hΨQ.mul (hg.comp (continuous_apply (0, ℓ))))
  have hf1 : Integrable (fun Q : OverlapArray ↦ f (Q (0, 1))) (μ : Measure OverlapArray) :=
    hint_bnd (hf.comp (continuous_apply (0, 1)))
  have hg1 : Integrable (fun Q : OverlapArray ↦ g (Q (0, 1))) (μ : Measure OverlapArray) :=
    hint_bnd (hg.comp (continuous_apply (0, 1)))
  rw [ghirlandaGuerraDefect_def, ghirlandaGuerraDefect_def, ghirlandaGuerraDefect_def]
  have h1 :
      (∫ Q : OverlapArray,
          Ψ (overlapPrincipal n Q) * (f (Q (0, n)) + g (Q (0, n)))
            ∂(μ : Measure OverlapArray)) =
        (∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, n)) ∂(μ : Measure OverlapArray)) +
          (∫ Q, Ψ (overlapPrincipal n Q) * g (Q (0, n)) ∂(μ : Measure OverlapArray)) := by
    simp_rw [mul_add]; exact integral_add (hpf n) (hpg n)
  have h2 :
      (∫ Q : OverlapArray, (f (Q (0, 1)) + g (Q (0, 1))) ∂(μ : Measure OverlapArray)) =
        (∫ Q, f (Q (0, 1)) ∂(μ : Measure OverlapArray)) +
          (∫ Q, g (Q (0, 1)) ∂(μ : Measure OverlapArray)) := integral_add hf1 hg1
  have h3 :
      (∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) + g (Q (0, ℓ)))
              ∂(μ : Measure OverlapArray)) =
        (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray)) +
          (∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q, Ψ (overlapPrincipal n Q) * g (Q (0, ℓ)) ∂(μ : Measure OverlapArray)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp_rw [mul_add]; exact integral_add (hpf ℓ) (hpg ℓ)
  rw [h1, h2, h3]; ring

lemma ghirlandaGuerraDefect_const_mul {n : ℕ}
    (μ : ProbabilityMeasure OverlapArray)
    (Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ)
    (c : ℝ) (f : Set.Icc (-1 : ℝ) 1 → ℝ) :
    ghirlandaGuerraDefect n μ Ψ (fun x ↦ c * f x) = c * ghirlandaGuerraDefect n μ Ψ f := by
  rw [ghirlandaGuerraDefect_def, ghirlandaGuerraDefect_def]
  have h1 (ℓ : ℕ) :
      (∫ Q : OverlapArray,
          Ψ (overlapPrincipal n Q) * (c * f (Q (0, ℓ))) ∂(μ : Measure OverlapArray)) =
        c * ∫ Q : OverlapArray,
          Ψ (overlapPrincipal n Q) * f (Q (0, ℓ)) ∂(μ : Measure OverlapArray) := by
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun _ ↦ by ring)
  have h2 :
      (∫ Q : OverlapArray, c * f (Q (0, 1)) ∂(μ : Measure OverlapArray)) =
        c * ∫ Q : OverlapArray, f (Q (0, 1)) ∂(μ : Measure OverlapArray) :=
    integral_const_mul c _
  simp_rw [h1, h2, ← Finset.mul_sum]
  ring

lemma ghirlandaGuerraDefect_abs_sub_le {n : ℕ} (hn : 1 ≤ n)
    (μ : ProbabilityMeasure OverlapArray)
    {Ψ : (Fin n × Fin n → Set.Icc (-1 : ℝ) 1) → ℝ} (hΨ : Continuous Ψ) {M : ℝ}
    (hM : ∀ A, |Ψ A| ≤ M) {f g : Set.Icc (-1 : ℝ) 1 → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    {δ : ℝ} (hfg : ∀ x, |f x - g x| ≤ δ) :
    |ghirlandaGuerraDefect n μ Ψ f - ghirlandaGuerraDefect n μ Ψ g| ≤ 3 * M * δ := by
  have hsub : ghirlandaGuerraDefect n μ Ψ f - ghirlandaGuerraDefect n μ Ψ g =
      ghirlandaGuerraDefect n μ Ψ (fun x ↦ f x - g x) := by
    have hadd := ghirlandaGuerraDefect_add μ hΨ (hf.sub hg) hg
    change ghirlandaGuerraDefect n μ Ψ (fun x ↦ (f x - g x) + g x) =
      ghirlandaGuerraDefect n μ Ψ (fun x ↦ f x - g x) + ghirlandaGuerraDefect n μ Ψ g at hadd
    have hfun : (fun x ↦ (f x - g x) + g x) = f := funext fun x ↦ sub_add_cancel (f x) (g x)
    rw [hfun] at hadd
    exact (eq_sub_of_add_eq hadd.symm).symm
  rw [hsub, ghirlandaGuerraDefect_def]
  have hΨQ : Continuous (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q)) :=
    hΨ.comp (continuous_pi fun idx ↦ by
      simpa only [overlapPrincipal_apply] using continuous_apply ((idx.1 : ℕ), (idx.2 : ℕ)))
  have hint_bnd {φ : OverlapArray → ℝ} (hφ : Continuous φ) :
      Integrable φ (μ : Measure OverlapArray) := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hφ.continuousOn
    exact Integrable.of_bound hφ.aestronglyMeasurable C
      (.of_forall fun Q ↦ hC Q (Set.mem_univ Q))
  have hb_prod (ℓ : ℕ) :
      |∫ Q : OverlapArray,
          Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
            ∂(μ : Measure OverlapArray)| ≤ M * δ := by
    have hint := hint_bnd (hΨQ.mul ((hf.sub hg).comp (continuous_apply (0, ℓ))))
    have h1 :
        |∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
              ∂(μ : Measure OverlapArray)| ≤
          ∫ Q : OverlapArray,
            |Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))|
              ∂(μ : Measure OverlapArray) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ))))
    refine h1.trans ((integral_mono hint.abs (integrable_const (M * δ)) fun Q ↦ ?_).trans_eq
      (by simp [integral_const, probReal_univ]))
    change |Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))| ≤ M * δ
    rw [abs_mul]
    exact mul_le_mul (hM _) (hfg _) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hM (overlapPrincipal n Q)))
  have hb_Ψ :
      |∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)| ≤ M := by
    have hint := hint_bnd hΨQ
    have h1 : |∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)| ≤
        ∫ Q : OverlapArray, |Ψ (overlapPrincipal n Q)| ∂(μ : Measure OverlapArray) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q : OverlapArray ↦ Ψ (overlapPrincipal n Q))
    exact h1.trans ((integral_mono hint.abs (integrable_const M) fun Q ↦ hM _).trans_eq
      (by simp [integral_const, probReal_univ]))
  have hb_fg :
      |∫ Q : OverlapArray,
          (f (Q (0, 1)) - g (Q (0, 1))) ∂(μ : Measure OverlapArray)| ≤ δ := by
    have hint := hint_bnd ((hf.sub hg).comp (continuous_apply (0, 1)))
    have h1 :
        |∫ Q : OverlapArray, (f (Q (0, 1)) - g (Q (0, 1))) ∂(μ : Measure OverlapArray)| ≤
          ∫ Q : OverlapArray, |f (Q (0, 1)) - g (Q (0, 1))| ∂(μ : Measure OverlapArray) := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun Q : OverlapArray ↦ f (Q (0, 1)) - g (Q (0, 1)))
    exact h1.trans ((integral_mono hint.abs (integrable_const δ) fun Q ↦ hfg _).trans_eq
      (by simp [integral_const, probReal_univ]))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ ↦ ⟨0, by norm_num, by norm_num⟩))
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hfg ⟨0, by norm_num, by norm_num⟩)
  have hterm2 :
      |(1 / (n : ℝ)) *
          (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
          (∫ Q : OverlapArray, (f (Q (0, 1)) - g (Q (0, 1))) ∂(μ : Measure OverlapArray))| ≤
        (1 / (n : ℝ)) * (M * δ) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hb_Ψ hb_fg (abs_nonneg _) hM0) (by positivity)
  have hterm3 :
      |(1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
              ∂(μ : Measure OverlapArray)| ≤
        (1 - 1 / (n : ℝ)) * (M * δ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    have hsum_le :
        |∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q : OverlapArray,
              Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
                ∂(μ : Measure OverlapArray)| ≤
          ((n - 1 : ℕ) : ℝ) * (M * δ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun ℓ _ ↦ hb_prod ℓ).trans_eq
          (by simp [Finset.sum_const, Nat.card_Ico]))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    calc (1 / (n : ℝ)) * |∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q : OverlapArray,
              Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
                ∂(μ : Measure OverlapArray)|
        ≤ (1 / (n : ℝ)) * (((n - 1 : ℕ) : ℝ) * (M * δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1 - 1 / (n : ℝ)) * (M * δ) := by
          rw [Nat.cast_sub hn]; field_simp [hn_ne]; ring
  have hMD0 : 0 ≤ M * δ := mul_nonneg hM0 hδ0
  calc |∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, n)) - g (Q (0, n)))
              ∂(μ : Measure OverlapArray) -
          (1 / (n : ℝ)) *
            (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
            (∫ Q : OverlapArray, (f (Q (0, 1)) - g (Q (0, 1))) ∂(μ : Measure OverlapArray)) -
          (1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
            ∫ Q : OverlapArray,
              Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
                ∂(μ : Measure OverlapArray)|
      ≤ |∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, n)) - g (Q (0, n)))
              ∂(μ : Measure OverlapArray) -
          (1 / (n : ℝ)) *
            (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
            (∫ Q : OverlapArray, (f (Q (0, 1)) - g (Q (0, 1)))
              ∂(μ : Measure OverlapArray))| +
        |(1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
              ∂(μ : Measure OverlapArray)| := abs_sub _ _
    _ ≤ (|∫ Q : OverlapArray,
              Ψ (overlapPrincipal n Q) * (f (Q (0, n)) - g (Q (0, n)))
                ∂(μ : Measure OverlapArray)| +
          |(1 / (n : ℝ)) *
            (∫ Q : OverlapArray, Ψ (overlapPrincipal n Q) ∂(μ : Measure OverlapArray)) *
            (∫ Q : OverlapArray, (f (Q (0, 1)) - g (Q (0, 1)))
              ∂(μ : Measure OverlapArray))|) +
        |(1 / (n : ℝ)) * ∑ ℓ ∈ Finset.Ico 1 n,
          ∫ Q : OverlapArray,
            Ψ (overlapPrincipal n Q) * (f (Q (0, ℓ)) - g (Q (0, ℓ)))
              ∂(μ : Measure OverlapArray)| := add_le_add (abs_sub _ _) le_rfl
    _ ≤ (M * δ + (1 / (n : ℝ)) * (M * δ)) + (1 - 1 / (n : ℝ)) * (M * δ) :=
        add_le_add (add_le_add (hb_prod n) hterm2) hterm3
    _ ≤ 3 * M * δ := by linarith

lemma integral_abs_ghirlandaGuerraDefect_ext_monomial_le {N m : ℕ} (hNm : m ≤ N)
    {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {β_eff : ℝ} (hβ : β_eff ^ 2 ≤ β ^ 2) (h : ℝ)
    (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) {k : ℕ} (hk : k < N) :
    ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
        (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N ≤
      ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
        4 * Real.sqrt (β ^ 2 + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
  let fk : C(Set.Icc (-1 : ℝ) 1, ℝ) := ⟨fun x ↦ (x : ℝ) ^ (k + 1), by continuity⟩
  have hw_pos : 0 < pertWeight k := by
    change 0 < ((2 : ℝ) ^ (k + 1))⁻¹
    positivity
  let M : ℝ := ‖Ψ‖
  have hM0 : 0 ≤ M := norm_nonneg Ψ
  have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le k)) hk
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p : Fin N := ⟨k, hk⟩
  set c : ℝ := pertScale N * pertWeight k
  have hc_pos : 0 < c := mul_pos (Real.rpow_pos_of_pos hNpos _) hw_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc2n_pos : 0 < c ^ 2 * (n : ℝ) := by positivity
  have hgg_cont : Continuous (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|) :=
    ((continuous_ghirlandaGuerraDefect_measure Ψ fk).comp
      (continuous_pertExtOverlapLawAt N m β_eff h)).abs
  have hgg_bnd (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk| ≤ 3 * M := by
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
      Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
      fk.continuous (continuous_const (y := (0 : ℝ))) (δ := 1)
      fun x ↦ by
        change |(x : ℝ) ^ (k + 1) - 0| ≤ 1
        rw [sub_zero, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.property)
    rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
    linarith
  have hgg_int : Integrable (fun u ↦
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|)
      (pertParamMeasure N) :=
    Integrable.of_bound hgg_cont.aestronglyMeasurable (3 * M)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hgg_bnd u)
  let Vfun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, Real.sqrt (pertExtTermVar N m β_eff h u p q) ∂pertExtGZMeasure N m
  let Ffun : (Fin N → ℝ) → ℝ := fun u ↦
    ∫ q, |pertExtTermMean N m β_eff h u p q -
      ∫ q', pertExtTermMean N m β_eff h u p q' ∂pertExtGZMeasure N m|
      ∂pertExtGZMeasure N m
  have hpt_u : ∀ᵐ u ∂pertParamMeasure N,
      c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk| ≤
        M * (c * Vfun u + c * Ffun u) := by
    filter_upwards [ae_pertParamMeasure_mem N] with u hu
    have hu1 : 1 ≤ u p := (hu p).1
    have hmon := abs_ghirlandaGuerraDefect_ext_monomial_le hN m hn β_eff h u p
      Ψ.continuous.measurable (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
    have hcoef_nn : 0 ≤ pertScale N * pertWeight p.val * u p * (n : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pertScale_nonneg N) (pertWeight_nonneg p.val))
        (by linarith)) (Nat.cast_nonneg n)
    rw [abs_mul, abs_of_nonneg hcoef_nn] at hmon
    have hle_lhs :
        c * (n : ℝ) * |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk| ≤
          pertScale N * pertWeight p.val * u p * (n : ℝ) *
            |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk| := by
      have : c * (n : ℝ) ≤ pertScale N * pertWeight p.val * u p * (n : ℝ) := by
        change pertScale N * pertWeight k * (n : ℝ) ≤
          pertScale N * pertWeight k * u p * (n : ℝ)
        nlinarith [hc_pos, hn_pos]
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left (hle_lhs.trans hmon) hc_pos.le
    calc c ^ 2 * (n : ℝ) *
          |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|
        = c * (c * (n : ℝ) *
            |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|) := by
          ring
      _ ≤ c * (M * (Vfun u + Ffun u)) := hmul
      _ = M * (c * Vfun u + c * Ffun u) := by ring
  let B0 : ((Fin (N + m) × Fin (N + m) → ℝ) × (PertSpinIdx N N → ℝ)) → ℝ := fun q ↦
    (Real.sqrt ((N : ℝ) ^ (p.val + 1)))⁻¹ * ∑ α : Fin (p.val + 1) → Fin N, |q.2 ⟨p, α⟩|
  have hB_sq_int : Integrable (fun q ↦ B0 q ^ 2) (pertExtGZMeasure N m) :=
    integrable_pertExtFieldBound_sq N m p
  have hB0_int : Integrable B0 (pertExtGZMeasure N m) :=
    integrable_pertExtFieldBound_one N m p
  have hV_int : Integrable Vfun (pertParamMeasure N) := by
    have hcont : Continuous Vfun := continuous_of_dominated
      (F := fun u q ↦ Real.sqrt (pertExtTermVar N m β_eff h u p q))
      (fun u ↦ Real.continuous_sqrt.comp_aestronglyMeasurable
        (aesm_pertExtTermVar_slice N m β_eff h p u))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsq :
            Real.sqrt (pertExtTermVar N m β_eff h u p q) ≤
              pertExtTermVar N m β_eff h u p q / 4 + 1 := by
          nlinarith [sq_nonneg (Real.sqrt (pertExtTermVar N m β_eff h u p q) - 2),
            Real.mul_self_sqrt (pertExtTermVar_nonneg β_eff h u p q)]
        exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
          (pertExtTermVar_le_bound_sq β_eff h u p q) (by norm_num)) le_rfl))
      ((hB_sq_int.div_const 4).add (integrable_const 1))
      (.of_forall fun q ↦ (continuous_pertExtTermVar_slice N m β_eff h p q).sqrt)
    exact Integrable.of_bound hcont.aestronglyMeasurable
      (∫ q, (B0 q ^ 2 / 4 + 1) ∂pertExtGZMeasure N m) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
        refine integral_mono ?_ ((hB_sq_int.div_const 4).add (integrable_const 1)) fun q ↦ ?_
        · exact ((hB_sq_int.div_const 4).add (integrable_const 1)).mono'
            (Real.continuous_sqrt.comp_aestronglyMeasurable
              (aesm_pertExtTermVar_slice N m β_eff h p u))
            (.of_forall fun q' ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
              have hsq : Real.sqrt (pertExtTermVar N m β_eff h u p q') ≤
                  pertExtTermVar N m β_eff h u p q' / 4 + 1 := by
                nlinarith [sq_nonneg (Real.sqrt (pertExtTermVar N m β_eff h u p q') - 2),
                  Real.mul_self_sqrt (pertExtTermVar_nonneg β_eff h u p q')]
              exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
                (pertExtTermVar_le_bound_sq β_eff h u p q') (by norm_num)) le_rfl))
        · have hsq : Real.sqrt (pertExtTermVar N m β_eff h u p q) ≤
              pertExtTermVar N m β_eff h u p q / 4 + 1 := by
            nlinarith [sq_nonneg (Real.sqrt (pertExtTermVar N m β_eff h u p q) - 2),
              Real.mul_self_sqrt (pertExtTermVar_nonneg β_eff h u p q)]
          exact hsq.trans (add_le_add (div_le_div_of_nonneg_right
            (pertExtTermVar_le_bound_sq β_eff h u p q) (by norm_num)) le_rfl))
  have hF_int : Integrable Ffun (pertParamMeasure N) := by
    let E_m : (Fin N → ℝ) → ℝ :=
      fun u ↦ ∫ q', pertExtTermMean N m β_eff h u p q' ∂pertExtGZMeasure N m
    have hE_cont : Continuous E_m := continuous_of_dominated
      (F := fun u q ↦ pertExtTermMean N m β_eff h u p q)
      (aesm_pertExtTermMean_slice N m β_eff h p)
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs]; exact pertExtTermMean_abs_le_B0 β_eff h u p q)
      hB0_int (.of_forall (continuous_pertExtTermMean_slice N m β_eff h p))
    have hE_bdd (u : Fin N → ℝ) : |E_m u| ≤ ∫ q', B0 q' ∂pertExtGZMeasure N m := by
      have h1 :
          |E_m u| ≤ ∫ q', |pertExtTermMean N m β_eff h u p q'| ∂pertExtGZMeasure N m := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun q' ↦ pertExtTermMean N m β_eff h u p q')
      exact h1.trans (integral_mono (integrable_pertExtTermMean N m β_eff h u p).abs hB0_int
        (pertExtTermMean_abs_le_B0 β_eff h u p))
    have hF_cont : Continuous Ffun := continuous_of_dominated
      (F := fun u q ↦ |pertExtTermMean N m β_eff h u p q - E_m u|)
      (fun u ↦ continuous_abs.comp_aestronglyMeasurable
        ((aesm_pertExtTermMean_slice N m β_eff h p u).sub aestronglyMeasurable_const))
      (fun u ↦ .of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (add_le_add (pertExtTermMean_abs_le_B0 β_eff h u p q)
          (hE_bdd u)))
      (hB0_int.add (integrable_const _))
      (.of_forall fun q ↦ ((continuous_pertExtTermMean_slice N m β_eff h p q).sub hE_cont).abs)
    exact Integrable.of_bound hF_cont.aestronglyMeasurable
      (2 * ∫ q', B0 q' ∂pertExtGZMeasure N m)
      (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
        calc Ffun u
            ≤ ∫ q, (B0 q + ∫ q', B0 q' ∂pertExtGZMeasure N m) ∂pertExtGZMeasure N m :=
              integral_mono ((integrable_pertExtTermMean N m β_eff h u p).sub
                  (integrable_const _)).abs
                (hB0_int.add (integrable_const _)) fun q ↦
                (abs_sub _ _).trans (add_le_add (pertExtTermMean_abs_le_B0 β_eff h u p q)
                  (hE_bdd u))
          _ = 2 * ∫ q', B0 q' ∂pertExtGZMeasure N m := by
              rw [integral_add hB0_int (integrable_const _), integral_const,
                probReal_univ, one_smul]; ring)
  have hint_le := integral_mono_ae (hgg_int.const_mul (c ^ 2 * (n : ℝ)))
    (((hV_int.const_mul c).add (hF_int.const_mul c)).const_mul M) hpt_u
  dsimp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_const_mul,
    integral_add (hV_int.const_mul c) (hF_int.const_mul c),
    integral_const_mul, integral_const_mul] at hint_le
  have hV_bd : ∫ u, Vfun u ∂pertParamMeasure N ≤ 2 :=
    integral_integral_sqrt_pertExtTermVar_le hN m β_eff h p
  have hF_bd : c * ∫ u, Ffun u ∂pertParamMeasure N ≤
      4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2 :=
    integral_integral_abs_pertExtTermMean_sub_le hN hNm hβ h p
  have hcomb : c ^ 2 * (n : ℝ) *
      ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|
        ∂pertParamMeasure N ≤
      M * (2 * c + 4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) * (N : ℝ) ^ ((1 : ℝ) / 8) +
        24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) :=
    hint_le.trans (mul_le_mul_of_nonneg_left (by nlinarith [hc_pos]) hM0)
  have hsqrt_split : Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) =
      Real.sqrt (β ^ 2 + 3) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul (by positivity)]
    nth_rw 2 [Real.sqrt_eq_rpow]
  have hc_eq : c = pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8) := by
    have hs : pertScale N = (N : ℝ) ^ ((3 : ℝ) / 8) := rfl
    dsimp only [c]; rw [hs]; ring
  calc ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ fk|
          ∂pertParamMeasure N
      ≤ M * (2 * c + 4 * Real.sqrt ((β ^ 2 + 3) * (N : ℝ)) *
            (N : ℝ) ^ ((1 : ℝ) / 8) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8) * c ^ 2) / (c ^ 2 * (n : ℝ)) := by
        refine (le_div_iff₀ hc2n_pos).mpr ?_
        rw [mul_comm _ (c ^ 2 * (n : ℝ))]
        exact hcomb
    _ = M / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
          4 * Real.sqrt (β ^ 2 + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
          24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) := by
        rw [hc_eq, hsqrt_split]
        have hN38 : (N : ℝ) ^ ((3 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hN18 : (N : ℝ) ^ ((1 : ℝ) / 8) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        have hmul_pow : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 8) =
            (N : ℝ) ^ ((5 : ℝ) / 8) := by
          rw [← Real.rpow_add hNpos]; norm_num
        have hsq38 : ((N : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (N : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
        have h58_34 : (N : ℝ) ^ ((5 : ℝ) / 8) =
            (N : ℝ) ^ ((3 : ℝ) / 4) * ((N : ℝ) ^ ((1 : ℝ) / 8))⁻¹ := by
          rw [← Real.rpow_neg hNpos.le, ← Real.rpow_add hNpos]; congr 1; norm_num
        rw [mul_assoc 4, mul_assoc (Real.sqrt _), hmul_pow, h58_34, ← hsq38]
        field_simp [hw_pos.ne', hN38, hN18, hn_pos.ne']

lemma eventually_forall_integral_abs_ghirlandaGuerraDefect_monomial_lt {n : ℕ} (hn : 1 ≤ n)
    (β h : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, k < N₀ ∧
      ∀ N ≥ N₀, ∀ m ≤ N, ∀ β_eff : ℝ, β_eff ^ 2 ≤ β ^ 2 →
        ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N < ε := by
  have hw_pos : 0 < pertWeight k := by
    change 0 < ((2 : ℝ) ^ (k + 1))⁻¹
    positivity
  let rhs (N : ℕ) : ℝ :=
    ‖Ψ‖ / (n : ℝ) * (2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)) +
      4 * Real.sqrt (β ^ 2 + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)) +
      24 * (N : ℝ) ^ (-(1 : ℝ) / 8))
  have htend_rhs : Tendsto rhs atTop (𝓝 0) := by
    have hN_cast : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((3 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp hN_cast
    have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / 8)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
    have h3 : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      have h3' := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hN_cast
      exact h3'.congr fun N ↦ by simp only [Function.comp_apply, neg_div]
    have ht1 : Tendsto (fun N : ℕ ↦ 2 / (pertWeight k * (N : ℝ) ^ ((3 : ℝ) / 8)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h1.const_mul_atTop hw_pos)
    have ht2 : Tendsto (fun N : ℕ ↦
        4 * Real.sqrt (β ^ 2 + 3) / (pertWeight k ^ 2 * (N : ℝ) ^ ((1 : ℝ) / 8)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (h2.const_mul_atTop (sq_pos_of_pos hw_pos))
    have ht3 : Tendsto (fun N : ℕ ↦ 24 * (N : ℝ) ^ (-(1 : ℝ) / 8)) atTop (𝓝 0) := by
      simpa using h3.const_mul 24
    simpa [rhs] using ((ht1.add ht2).add ht3).const_mul (‖Ψ‖ / (n : ℝ))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_rhs) ε hε
  refine ⟨max N₁ (k + 1), by omega, fun N hN m hm β_eff hβ ↦ ?_⟩
  have hle := integral_abs_ghirlandaGuerraDefect_ext_monomial_le hm hn β hβ h Ψ
    (k := k) ((Nat.lt_succ_self k).trans_le ((le_max_right _ _).trans hN))
  have hlt : rhs N < ε := by
    have h0 := hN₁ N ((le_max_left _ _).trans hN)
    rw [Real.dist_eq, sub_zero] at h0
    exact (le_abs_self (rhs N)).trans_lt h0
  exact hle.trans_lt hlt

lemma eventually_forall_integral_abs_ghirlandaGuerraDefect_poly_lt {n : ℕ} (hn : 1 ≤ n)
    (β h : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ)) (P : Polynomial ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ β_eff : ℝ, β_eff ^ 2 ≤ β ^ 2 →
      ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
        (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N < ε := by
  have hP_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) :=
    P.continuous.comp continuous_subtypeVal
  have hP_eq (μ : ProbabilityMeasure OverlapArray) :
      ghirlandaGuerraDefect n μ Ψ (fun x ↦ P.eval (x : ℝ)) =
        ∑ k ∈ Finset.range P.natDegree,
          P.coeff (k + 1) * ghirlandaGuerraDefect n μ Ψ (fun x ↦ (x : ℝ) ^ (k + 1)) := by
    have hdecomp : (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) =
        fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff 0 +
          ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1) := by
      ext x
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ']
      ring
    have htail_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
        ∑ k ∈ Finset.range P.natDegree, P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
      continuous_finsetSum _ fun k _ ↦
        continuous_const.mul (continuous_subtypeVal.pow (k + 1))
    rw [hdecomp, ghirlandaGuerraDefect_add μ Ψ.continuous continuous_const htail_cont,
      ghirlandaGuerraDefect_const hn μ Ψ.continuous (P.coeff 0), zero_add]
    clear hdecomp htail_cont
    induction Finset.range P.natDegree using Finset.induction with
    | empty => simp [ghirlandaGuerraDefect_const hn μ Ψ.continuous 0]
    | @insert k s hk ih =>
      have hsum_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) :=
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_subtypeVal.pow (j + 1))
      have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦
          P.coeff (k + 1) * (x : ℝ) ^ (k + 1)) :=
        continuous_const.mul (continuous_subtypeVal.pow (k + 1))
      have hfn_eq : (fun x : Set.Icc (-1 : ℝ) 1 ↦
          ∑ j ∈ insert k s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1)) =
          fun x : Set.Icc (-1 : ℝ) 1 ↦ P.coeff (k + 1) * (x : ℝ) ^ (k + 1) +
            ∑ j ∈ s, P.coeff (j + 1) * (x : ℝ) ^ (j + 1) :=
        funext fun x ↦ Finset.sum_insert hk
      rw [hfn_eq, ghirlandaGuerraDefect_add μ Ψ.continuous hk_cont hsum_cont,
        ghirlandaGuerraDefect_const_mul, ih, Finset.sum_insert hk]
  have hpt_bound (N m : ℕ) (β_eff : ℝ) (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ P.eval (x : ℝ))| ≤
        ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k + 1)| *
            |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| := by
    rw [hP_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
      (Finset.sum_congr rfl fun k _ ↦ abs_mul _ _)
  have hint_mono (N m : ℕ) (β_eff : ℝ) :
      ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N ≤
        ∑ k ∈ Finset.range P.natDegree,
          |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N := by
    have hcont_P : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ P.eval (x : ℝ))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ ⟨fun x ↦ P.eval (x : ℝ), hP_cont⟩).comp
        (continuous_pertExtOverlapLawAt N m β_eff h)).abs
    have hcont_k (k : ℕ) : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ
        ⟨fun x ↦ (x : ℝ) ^ (k + 1), continuous_subtypeVal.pow (k + 1)⟩).comp
        (continuous_pertExtOverlapLawAt N m β_eff h)).abs
    have hbdd_P (u : Fin N → ℝ) :
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ P.eval (x : ℝ))| ≤
          3 * ‖Ψ‖ * ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ := by
      have h0 := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
        Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
        hP_cont continuous_const
        (δ := ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) fun x ↦ by
          rw [sub_zero]
          exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
      rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
      exact h0
    have hbdd_k (k : ℕ) (u : Fin N → ℝ) :
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ≤ 3 * ‖Ψ‖ := by
      have hk_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ (x : ℝ) ^ (k + 1)) :=
        continuous_subtypeVal.pow (k + 1)
      have h0 := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
        Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
        hk_cont continuous_const (δ := 1) fun x ↦ by
          rw [sub_zero, abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr x.property)
      rw [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
      linarith
    have hIntP : Integrable (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ P.eval (x : ℝ))|)
        (pertParamMeasure N) :=
      Integrable.of_bound hcont_P.aestronglyMeasurable _ (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hbdd_P u)
    have hIntk (k : ℕ) : Integrable (fun u : Fin N → ℝ ↦
        |P.coeff (k + 1)| * |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))|) (pertParamMeasure N) :=
      (Integrable.of_bound (hcont_k k).aestronglyMeasurable (3 * ‖Ψ‖) (.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]; exact hbdd_k k u)).const_mul _
    calc ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ P.eval (x : ℝ))| ∂pertParamMeasure N
        ≤ ∫ u, ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N :=
          integral_mono hIntP (integrable_finsetSum _ fun k _ ↦ hIntk k) (hpt_bound N m β_eff)
      _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N := by
          rw [integral_finsetSum _ fun k _ ↦ hIntk k]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  let δ_k (k : ℕ) : ℝ := ε / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1))
  have hδ_pos (k : ℕ) : 0 < δ_k k := by positivity
  have hNk (k : ℕ) :
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ β_eff : ℝ, β_eff ^ 2 ≤ β ^ 2 →
        ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N < δ_k k := by
    obtain ⟨N₀, _, hbd⟩ := eventually_forall_integral_abs_ghirlandaGuerraDefect_monomial_lt
      hn β h Ψ k (hδ_pos k)
    exact ⟨N₀, hbd⟩
  choose N_k hN_k using hNk
  refine ⟨(Finset.range P.natDegree).sup N_k, fun N hN m hm β_eff hβ ↦ ?_⟩
  have hsum_lt :
      ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
          ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N ≤
        ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε := by
    calc ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| *
            ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ (x : ℝ) ^ (k + 1))| ∂pertParamMeasure N
        ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff (k + 1)| * δ_k k := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hNk_le : N_k k ≤ N := (Finset.le_sup hk).trans hN
          exact (hN_k k N hNk_le m hm β_eff hβ).le
      _ ≤ ∑ _k ∈ Finset.range P.natDegree, ε / ((P.natDegree : ℝ) + 1) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          dsimp only [δ_k]
          have hdiv : |P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith) (by positivity)
          calc |P.coeff (k + 1)| *
                (ε / (((P.natDegree : ℝ) + 1) * (|P.coeff (k + 1)| + 1)))
              = (|P.coeff (k + 1)| / (|P.coeff (k + 1)| + 1)) *
                  (ε / ((P.natDegree : ℝ) + 1)) := by
                have h1 : (P.natDegree : ℝ) + 1 ≠ 0 := by positivity
                have h2 : |P.coeff (k + 1)| + 1 ≠ 0 := by positivity
                field_simp [h1, h2]
            _ ≤ 1 * (ε / ((P.natDegree : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_right hdiv (by positivity)
            _ = ε / ((P.natDegree : ℝ) + 1) := one_mul _
      _ = ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hfrac_lt : ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * ε < ε := by
    have h1 : (P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    nlinarith
  exact (hint_mono N m β_eff).trans_lt (hsum_lt.trans_lt hfrac_lt)

theorem eventually_forall_integral_abs_ghirlandaGuerraDefect_lt {n : ℕ} (hn : 1 ≤ n)
    (β h : ℝ) (Ψ : C(Fin n × Fin n → Set.Icc (-1 : ℝ) 1, ℝ))
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ m ≤ N, ∀ β_eff : ℝ, β_eff ^ 2 ≤ β ^ 2 →
      ∫ u, |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f|
        ∂pertParamMeasure N < ε := by
  have hM : 0 ≤ ‖Ψ‖ := norm_nonneg Ψ
  set δ : ℝ := ε / (6 * (‖Ψ‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_continuousMap (-1 : ℝ) 1 f δ hδ
  have hP_cont : Continuous (fun x : Set.Icc (-1 : ℝ) 1 ↦ P.eval (x : ℝ)) :=
    P.continuous.comp continuous_subtypeVal
  have hfg (x : Set.Icc (-1 : ℝ) 1) : |f x - P.eval (x : ℝ)| ≤ δ := by
    have h1 := ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) - f) x
    simpa [abs_sub_comm] using h1.trans hP.le
  obtain ⟨N₀, hN₀⟩ := eventually_forall_integral_abs_ghirlandaGuerraDefect_poly_lt
    hn β h Ψ P (half_pos hε)
  refine ⟨N₀, fun N hN m hm β_eff hβ ↦ ?_⟩
  have hpt (u : Fin N → ℝ) :
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f| ≤
        3 * ‖Ψ‖ * δ +
          |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ P.eval (x : ℝ))| := by
    have hsub := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
      Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
      f.continuous hP_cont hfg
    calc |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f|
        ≤ |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f -
            ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ P.eval (x : ℝ))| +
          |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
            (fun x ↦ P.eval (x : ℝ))| := by
          simpa using abs_add_le
            (ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f -
              ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
                (fun x ↦ P.eval (x : ℝ)))
            (ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
              (fun x ↦ P.eval (x : ℝ)))
      _ ≤ 3 * ‖Ψ‖ * δ + _ := add_le_add hsub le_rfl
  have hInt_f : Integrable (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f|)
      (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ f|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ f).comp
        (continuous_pertExtOverlapLawAt N m β_eff h)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable (3 * ‖Ψ‖ * ‖f‖)
      (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
      Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
      f.continuous continuous_const (δ := ‖f‖) fun x ↦ by
        rw [sub_zero]; exact ContinuousMap.norm_coe_le_norm f x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hInt_P : Integrable (fun u : Fin N → ℝ ↦
      |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
        (fun x ↦ P.eval (x : ℝ))|) (pertParamMeasure N) := by
    have hcont : Continuous (fun u : Fin N → ℝ ↦
        |ghirlandaGuerraDefect n (pertExtOverlapLawAt N m β_eff h u) Ψ
          (fun x ↦ P.eval (x : ℝ))|) :=
      ((continuous_ghirlandaGuerraDefect_measure Ψ ⟨fun x ↦ P.eval (x : ℝ), hP_cont⟩).comp
        (continuous_pertExtOverlapLawAt N m β_eff h)).abs
    refine Integrable.of_bound hcont.aestronglyMeasurable
      (3 * ‖Ψ‖ * ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h0 := ghirlandaGuerraDefect_abs_sub_le hn (pertExtOverlapLawAt N m β_eff h u)
      Ψ.continuous (fun A ↦ ContinuousMap.norm_coe_le_norm Ψ A)
      hP_cont continuous_const
      (δ := ‖P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖) fun x ↦ by
        rw [sub_zero]
        exact ContinuousMap.norm_coe_le_norm (P.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) x
    rwa [ghirlandaGuerraDefect_const hn _ Ψ.continuous 0, sub_zero] at h0
  have hmono := integral_mono hInt_f ((integrable_const (3 * ‖Ψ‖ * δ)).add hInt_P) hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (integrable_const _) hInt_P, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hmono
  have h3δ : 3 * ‖Ψ‖ * δ < ε / 2 := by
    have hlt : ‖Ψ‖ < ‖Ψ‖ + 1 := by linarith
    dsimp only [δ]
    calc 3 * ‖Ψ‖ * (ε / (6 * (‖Ψ‖ + 1)))
        < 3 * (‖Ψ‖ + 1) * (ε / (6 * (‖Ψ‖ + 1))) := by
          gcongr
      _ = ε / 2 := by field_simp [show (‖Ψ‖ + 1 : ℝ) ≠ 0 by linarith]; ring
  have hP_lt := hN₀ N hN m hm β_eff hβ
  linarith

end AsymptoticGG

end ProbabilityTheory
