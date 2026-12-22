module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Probability.Independence.Integration

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod

/-!
# High-Moment and Tail Bounds for Random Linear, Bilinear, and Quadratic Forms

Under standard Lean axioms, combinatorial `2p`-th moment bounds and conditioned Markov tail
inequalities for linear
forms, diagonal quadratic forms, off-diagonal quadratic forms (via Boolean-cube decoupling), and
bilinear forms of independent centered complex random variables.

## Main declarations

* `ProbabilityTheory.integral_norm_sum_pow_two_mul_le`: `2p`-th moment bound for linear forms.
* `ProbabilityTheory.integral_norm_bilinear_pow_two_mul_le`: `2p`-th moment bound for decoupled
  bilinear forms via iterated linear bounds and `L^p` Minkowski.
* `ProbabilityTheory.integral_norm_offDiag_quad_pow_two_mul_le`: `2p`-th moment bound for
  off-diagonal quadratic forms via finite Boolean-cube decoupling.
* `ProbabilityTheory.integral_norm_diag_quad_pow_two_mul_le`: `2p`-th moment bound for centered
  diagonal quadratic forms.
* `ProbabilityTheory.measureReal_linear_gt_le`,
  `ProbabilityTheory.measureReal_offDiag_quad_gt_le`,
  `ProbabilityTheory.measureReal_diag_quad_gt_le`,
  `ProbabilityTheory.measureReal_bilinear_gt_le`: Markov tail inequalities conditioned on an
  independent random matrix or vector.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Elementary moment and combinatorial helpers -/

private lemma rpow_le_one_add_pow_of_le {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    r ^ m ≤ 1 + r ^ n := by
  rcases le_or_gt r 1 with h1 | h1
  · linarith [pow_le_one₀ hr h1 (n := m), pow_nonneg hr n]
  · linarith [pow_le_pow_right₀ h1.le hmn]

private lemma sum_norm_pow_le_sum_sq_rpow {ι : Type*} [Fintype ι] (c : ι → ℂ) {m : ℕ}
    (hm : 2 ≤ m) :
    ∑ i : ι, ‖c i‖ ^ m ≤ (Real.sqrt (∑ i : ι, ‖c i‖ ^ 2)) ^ m := by
  set S : ℝ := ∑ i : ι, ‖c i‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle (i : ι) : ‖c i‖ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (norm_nonneg (c i))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j ↦ ‖c j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  calc ∑ i : ι, ‖c i‖ ^ (k + 2)
      = ∑ i : ι, ‖c i‖ ^ 2 * ‖c i‖ ^ k := Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_comm]
    _ ≤ ∑ i : ι, ‖c i‖ ^ 2 * (Real.sqrt S) ^ k := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hle i) k) (sq_nonneg _)
    _ = S * (Real.sqrt S) ^ k := by rw [← Finset.sum_mul]
    _ = (Real.sqrt S) ^ (k + 2) := by rw [pow_add, Real.sq_sqrt hS_nn, mul_comm]

private lemma finset_prod_card_fiber_ge_two {p : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℂ) (q : Fin (2 * p) → Fin (2 * p))
    (hq : ∀ j ∈ Finset.univ.image q, 2 ≤ (Finset.univ.filter fun r ↦ q r = j).card) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
        ∀ r : Fin (2 * p), f r = f (q r)),
        ∏ r : Fin (2 * p), ‖c (f r)‖) ≤ (∑ i : ι, ‖c i‖ ^ 2) ^ p := by
  let img := Finset.univ.image q
  let m : Fin (2 * p) → ℕ := fun j ↦ (Finset.univ.filter fun r ↦ q r = j).card
  have hterm (f : Fin (2 * p) → ι) (hf : ∀ r, f r = f (q r)) :
      ∏ r : Fin (2 * p), ‖c (f r)‖ = ∏ j ∈ img, ‖c (f j)‖ ^ m j := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := q)
      (fun r _ ↦ Finset.mem_image_of_mem q (Finset.mem_univ r))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    calc ∏ r ∈ Finset.univ.filter (fun r ↦ q r = j), ‖c (f r)‖
        = ∏ r ∈ Finset.univ.filter (fun r ↦ q r = j), ‖c (f j)‖ :=
          Finset.prod_congr rfl fun r hr ↦ by rw [hf r, (Finset.mem_filter.mp hr).2]
      _ = ‖c (f j)‖ ^ m j := by simp [m]
  have hsum_m : ∑ j ∈ img, m j = 2 * p := by
    simpa [m, img] using (Finset.card_eq_sum_card_image q Finset.univ).symm
  have hsum_le :
      (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r)),
          ∏ r : Fin (2 * p), ‖c (f r)‖) ≤
      ∑ h ∈ Fintype.piFinset (fun _ : img ↦ (Finset.univ : Finset ι)),
          ∏ j : img, ‖c (h j)‖ ^ m j.val := by
    let ψ : (Fin (2 * p) → ι) → (img → ι) := fun f j ↦ f j.val
    have hψ_inj : Set.InjOn ψ (Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
        ∀ r, f r = f (q r)) : Set (Fin (2 * p) → ι)) := by
      intro f₁ hf₁ f₂ hf₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hf₁ hf₂
      funext r
      rw [hf₁.2 r, hf₂.2 r]
      exact congrFun heq ⟨q r, Finset.mem_image_of_mem q (Finset.mem_univ r)⟩
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r)),
            ∏ r : Fin (2 * p), ‖c (f r)‖
        = ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r)),
            ∏ j : img, ‖c (ψ f j)‖ ^ m j.val := Finset.sum_congr rfl fun f hf ↦ by
          rw [hterm f (Finset.mem_filter.mp hf).2, ← Finset.prod_attach img]
          rfl
      _ = ∑ h ∈ (Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r))).image ψ,
            ∏ j : img, ‖c (h j)‖ ^ m j.val :=
          (Finset.sum_image (f := fun h : img → ι ↦ ∏ j : img, ‖c (h j)‖ ^ m j.val)
            (g := ψ) (fun a ha b hb hab ↦ hψ_inj ha hb hab)).symm
      _ ≤ ∑ h ∈ Fintype.piFinset (fun _ : img ↦ (Finset.univ : Finset ι)),
            ∏ j : img, ‖c (h j)‖ ^ m j.val :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun _ _ ↦ Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_univ _)
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  have hS_nn : 0 ≤ ∑ i : ι, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r)),
          ∏ r : Fin (2 * p), ‖c (f r)‖)
      ≤ ∑ h ∈ Fintype.piFinset (fun _ : img ↦ (Finset.univ : Finset ι)),
          ∏ j : img, ‖c (h j)‖ ^ m j.val := hsum_le
    _ = ∏ j : img, ∑ i : ι, ‖c i‖ ^ m j.val :=
        (Fintype.prod_sum fun (j : img) (i : ι) ↦ ‖c i‖ ^ m j.val).symm
    _ ≤ ∏ j : img, (Real.sqrt (∑ i : ι, ‖c i‖ ^ 2)) ^ m j.val :=
        Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
          fun j _ ↦ sum_norm_pow_le_sum_sq_rpow c (hq j.val j.property)
    _ = (Real.sqrt (∑ i : ι, ‖c i‖ ^ 2)) ^ (∑ j ∈ img, m j) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_coe_sort img (fun j ↦ (Real.sqrt (∑ i : ι, ‖c i‖ ^ 2)) ^ m j)
    _ = (∑ i : ι, ‖c i‖ ^ 2) ^ p := by
        rw [hsum_m, pow_mul, Real.sq_sqrt hS_nn]

/-- Canonical representative map `r ↦ min' {s | f s = f r}` for a tuple `f : Fin m → ι`. -/
private def canonicalRep {m : ℕ} {ι : Type*} [DecidableEq ι] (f : Fin m → ι) : Fin m → Fin m :=
  fun r ↦ (Finset.univ.filter fun s ↦ f s = f r).min'
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩

private lemma canonicalRep_apply_eq {m : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin m → ι) (r : Fin m) : f (canonicalRep f r) = f r :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun s ↦ f s = f r)
    ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩)).2

private lemma canonicalRep_eq_iff {m : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin m → ι) (r s : Fin m) : canonicalRep f r = canonicalRep f s ↔ f r = f s := by
  constructor
  · intro h
    rw [← canonicalRep_apply_eq f r, ← canonicalRep_apply_eq f s, h]
  · intro h
    simp only [canonicalRep, h]

private lemma card_filter_canonicalRep {m : ℕ} {ι : Type*} [DecidableEq ι]
    (f : Fin m → ι) (r : Fin m) :
    (Finset.univ.filter fun s ↦ canonicalRep f s = canonicalRep f r).card =
      (Finset.univ.filter fun s ↦ f s = f r).card := by
  congr 1; ext s; simp [canonicalRep_eq_iff]

private lemma memLp_prod_of_memLp_card {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s : Finset ι} {g : ι → Ω → ℂ} {M : ℕ} (hM : s.card ≤ M)
    (hg : ∀ i ∈ s, MemLp (g i) M P) :
    Integrable (fun ω ↦ ∏ i ∈ s, g i ω) P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∏ i ∈ s, g i ω) P :=
    Finset.aestronglyMeasurable_fun_prod s fun i hi ↦ (hg i hi).aestronglyMeasurable
  by_cases hs : s.card = 0
  · rw [Finset.card_eq_zero.mp hs]; simp
  · have hM_pos : (0 : ℝ) < M := by
      exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ hs (Nat.le_zero.mp (h ▸ hM)))
    have hdom_int : Integrable (fun ω ↦ 1 + ∑ i ∈ s, ‖g i ω‖ ^ M) P :=
      (integrable_const (1 : ℝ)).add (integrable_finsetSum s fun i hi ↦
        (hg i hi).integrable_norm_pow')
    refine hdom_int.mono' hmeas (.of_forall fun ω ↦ ?_)
    have hprod_le : ‖∏ i ∈ s, g i ω‖ ≤ (1 + ∑ i ∈ s, ‖g i ω‖ ^ M) := by
      have hmax : ∀ i ∈ s, ‖g i ω‖ ≤ (1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ ((M : ℝ)⁻¹) := fun i hi ↦ by
        have h1 : ‖g i ω‖ ^ M ≤ 1 + ∑ j ∈ s, ‖g j ω‖ ^ M := by
          linarith [Finset.single_le_sum (f := fun j ↦ ‖g j ω‖ ^ M)
            (fun j _ ↦ pow_nonneg (norm_nonneg _) M) hi]
        calc ‖g i ω‖ = (‖g i ω‖ ^ (M : ℝ)) ^ ((M : ℝ)⁻¹) := by
              rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hM_pos.ne', Real.rpow_one]
          _ ≤ (1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ ((M : ℝ)⁻¹) := by
              rw [Real.rpow_natCast]
              exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) _) h1 (by positivity)
      calc ‖∏ i ∈ s, g i ω‖ = ∏ i ∈ s, ‖g i ω‖ := norm_prod s _
        _ ≤ ∏ _i ∈ s, (1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ ((M : ℝ)⁻¹) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hmax
        _ = ((1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ ((M : ℝ)⁻¹)) ^ s.card := by simp
        _ = (1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ ((s.card : ℝ) / M) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (add_nonneg zero_le_one
              (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) M)), inv_mul_eq_div]
        _ ≤ (1 + ∑ j ∈ s, ‖g j ω‖ ^ M) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le
              (by linarith [Finset.sum_nonneg (s := s) fun j _ ↦
                pow_nonneg (norm_nonneg (g j ω)) M])
              ((div_le_one hM_pos).mpr (by exact_mod_cast hM))
        _ = 1 + ∑ j ∈ s, ‖g j ω‖ ^ M := Real.rpow_one _
    exact hprod_le

/-! ### Linear-form `2p`-th moment bound -/

/-- **Combinatorial `2p`-th moment bound for linear forms** of independent centered complex
random variables. -/
theorem integral_norm_sum_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {p : ℕ}
    {X : ι → Ω → ℂ} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K) (c : ι → ℂ) :
    ∫ ω, ‖∑ i : ι, c i * X i ω‖ ^ (2 * p) ∂P ≤
      ((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p * (∑ i : ι, ‖c i‖ ^ 2) ^ p := by
  classical
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  let a : ι → Fin (2 * p) → ℂ := fun i r ↦ if r.val < p then c i else star (c i)
  let Y : ι → Fin (2 * p) → Ω → ℂ := fun i r ω ↦ if r.val < p then X i ω else star (X i ω)
  have hY_norm (i : ι) (r : Fin (2 * p)) (ω : Ω) : ‖Y i r ω‖ = ‖X i ω‖ := by
    dsimp only [Y]; split_ifs <;> simp
  have ha_norm (i : ι) (r : Fin (2 * p)) : ‖a i r‖ = ‖c i‖ := by
    dsimp only [a]; split_ifs <;> simp
  have hexpand (ω : Ω) :
      ((‖∑ i : ι, c i * X i ω‖ ^ (2 * p) : ℝ) : ℂ) =
      ∑ f : Fin (2 * p) → ι, (∏ r : Fin (2 * p), a (f r) r) * (∏ r : Fin (2 * p), Y (f r) r ω) := by
    have hsq : ((‖∑ i : ι, c i * X i ω‖ ^ 2 : ℝ) : ℂ) =
        (∑ i : ι, c i * X i ω) * (∑ i : ι, star (c i) * star (X i ω)) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hpow : ((‖∑ i : ι, c i * X i ω‖ ^ (2 * p) : ℝ) : ℂ) =
        (∑ i : ι, c i * X i ω) ^ p * (∑ i : ι, star (c i) * star (X i ω)) ^ p := by
      rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow]
    rw [hpow]
    have hprod_fin :
        (∑ i : ι, c i * X i ω) ^ p * (∑ i : ι, star (c i) * star (X i ω)) ^ p =
        ∏ r : Fin (2 * p), ∑ i : ι, a i r * Y i r ω := by
      let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
        (finSumFinEquiv (m := p) (n := p)).trans (finCongr (by omega))
      rw [← Fintype.prod_equiv e (fun s ↦ ∑ i : ι, a i (e s) * Y i (e s) ω) _ (fun _ ↦ rfl),
        Fintype.prod_sum_type]
      congr 1
      · calc (∑ i : ι, c i * X i ω) ^ p = ∏ _j : Fin p, ∑ i : ι, c i * X i ω := by simp
          _ = ∏ j : Fin p, ∑ i : ι, a i (e (Sum.inl j)) * Y i (e (Sum.inl j)) ω :=
              Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                have hlt : (e (Sum.inl j)).val < p := by simp [e, finSumFinEquiv]
                simp [a, Y, hlt]
      · calc (∑ i : ι, star (c i) * star (X i ω)) ^ p
            = ∏ _j : Fin p, ∑ i : ι, star (c i) * star (X i ω) := by simp
          _ = ∏ j : Fin p, ∑ i : ι, a i (e (Sum.inr j)) * Y i (e (Sum.inr j)) ω :=
              Finset.prod_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
                have hge : ¬ (e (Sum.inr j)).val < p := by simp [e, finSumFinEquiv]
                simp [a, Y, hge]
    rw [hprod_fin, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [Finset.prod_mul_distrib]
  have hint_f (f : Fin (2 * p) → ι) :
      Integrable (fun ω ↦ (∏ r : Fin (2 * p), a (f r) r) * (∏ r : Fin (2 * p), Y (f r) r ω)) P := by
    refine Integrable.const_mul ?_ _
    refine memLp_prod_of_memLp_card (M := 2 * p) (by simp) fun r _ ↦ ?_
    dsimp only [Y]; split_ifs
    · exact hX_mem (f r)
    · exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hX_mem (f r))
  have hfactor (f : Fin (2 * p) → ι) :
      ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P =
        ∏ i ∈ Finset.univ.image f,
          ∫ ω, (∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Y i r ω) ∂P := by
    have hsplit (ω : Ω) :
        ∏ r : Fin (2 * p), Y (f r) r ω =
        ∏ i : ι, if i ∈ Finset.univ.image f then
          ∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Y i r ω else 1 := by
      rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.prod_fiberwise_of_maps_to (g := f)
          (fun r _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ r))]
      exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r hr ↦ by
        rw [(Finset.mem_filter.mp hr).2]
    simp_rw [hsplit]
    let g : ι → ℂ → ℂ := fun i z ↦
      if i ∈ Finset.univ.image f then
        ∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), (if r.val < p then z else star z)
      else 1
    have hg_eq (i : ι) (ω : Ω) :
        g i (X i ω) = if i ∈ Finset.univ.image f then
          ∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Y i r ω else 1 := by
      dsimp only [g, Y]
    have hg_meas (i : ι) : Measurable (g i) := by
      dsimp only [g]; split_ifs
      · exact Finset.measurable_prod _ fun r _ ↦ by
          split_ifs
          · exact measurable_id
          · exact Complex.continuous_conj.measurable
      · exact measurable_const
    simp_rw [← hg_eq]
    rw [hX_indep.integral_fun_prod_comp (fun i ↦ (hX_meas i).aemeasurable)
      (fun i ↦ (hg_meas i).aestronglyMeasurable)]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ Finset.univ.image f)]
    have hone : ∏ i ∈ Finset.univ.filter (· ∉ Finset.univ.image f), ∫ ω, g i (X i ω) ∂P = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hni : i ∉ Finset.univ.image f := (Finset.mem_filter.mp hi).2
      simp only [g, hni, ↓reduceIte, integral_const, probReal_univ, one_smul]
    rw [hone, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.prod_congr rfl fun i hi ↦ by simp only [hg_eq, hi, ↓reduceIte]
  have hzero_of_single (f : Fin (2 * p) → ι)
      (h1 : ∃ i ∈ Finset.univ.image f, (Finset.univ.filter fun r ↦ f r = i).card = 1) :
      ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P = 0 := by
    rw [hfactor f]
    obtain ⟨i, hi_mem, hi_card⟩ := h1
    refine Finset.prod_eq_zero hi_mem ?_
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hi_card
    simp_rw [hr₀, Finset.prod_singleton]
    dsimp only [Y]; split_ifs
    · exact hX_mean i
    · simpa [Complex.star_def, integral_conj] using congrArg star (hX_mean i)
  have hbound_ge_two (f : Fin (2 * p) → ι)
      (h2 : ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card) :
      ‖∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P‖ ≤ (1 + K) ^ p := by
    rw [hfactor f, norm_prod]
    have hcard_le : (Finset.univ.image f).card ≤ p := by
      have hsum : 2 * (Finset.univ.image f).card ≤ 2 * p := by
        calc 2 * (Finset.univ.image f).card
            = ∑ _i ∈ Finset.univ.image f, 2 := by simp [mul_comm]
          _ ≤ ∑ i ∈ Finset.univ.image f, (Finset.univ.filter fun r ↦ f r = i).card :=
              Finset.sum_le_sum h2
          _ = 2 * p := by
              simpa using (Finset.card_eq_sum_card_image f Finset.univ).symm
      omega
    have hfac_le (i : ι) (_hi : i ∈ Finset.univ.image f) :
        ‖∫ ω, (∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Y i r ω) ∂P‖ ≤ 1 + K := by
      set s := Finset.univ.filter fun r : Fin (2 * p) ↦ f r = i
      have hs_le : s.card ≤ 2 * p := by simpa using Finset.card_le_univ s
      calc ‖∫ ω, (∏ r ∈ s, Y i r ω) ∂P‖
          ≤ ∫ ω, ‖∏ r ∈ s, Y i r ω‖ ∂P := norm_integral_le_integral_norm _
        _ = ∫ ω, ‖X i ω‖ ^ s.card ∂P := integral_congr_ae (.of_forall fun ω ↦ by
            dsimp only; rw [norm_prod]; simp [hY_norm])
        _ ≤ ∫ ω, (1 + ‖X i ω‖ ^ (2 * p)) ∂P := integral_mono
            (by
              have hint1 : Integrable (fun ω ↦ (1 : ℝ) + ‖X i ω‖ ^ (2 * p)) P :=
                (integrable_const 1).add (hX_mem i).integrable_norm_pow'
              exact hint1.mono' ((hX_meas i).norm.pow_const s.card).aestronglyMeasurable
                (.of_forall fun ω ↦ by
                  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
                  exact rpow_le_one_add_pow_of_le (norm_nonneg _) hs_le))
            ((integrable_const 1).add (hX_mem i).integrable_norm_pow')
            (fun ω ↦ rpow_le_one_add_pow_of_le (norm_nonneg _) hs_le)
        _ = 1 + ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P := by
            rw [integral_add (integrable_const 1) (hX_mem i).integrable_norm_pow',
              integral_const, probReal_univ, one_smul]
        _ ≤ 1 + K := by linarith [hX_mom i]
    calc ∏ i ∈ Finset.univ.image f,
            ‖∫ ω, (∏ r ∈ Finset.univ.filter (fun r ↦ f r = i), Y i r ω) ∂P‖
        ≤ ∏ _i ∈ Finset.univ.image f, (1 + K) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac_le
      _ = (1 + K) ^ (Finset.univ.image f).card := by simp
      _ ≤ (1 + K) ^ p := pow_le_pow_right₀ (by linarith) hcard_le
  have hmain_eq :
      ((∫ ω, ‖∑ i : ι, c i * X i ω‖ ^ (2 * p) ∂P : ℝ) : ℂ) =
      ∑ f : Fin (2 * p) → ι, (∏ r : Fin (2 * p), a (f r) r) *
        ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P := by
    rw [← integral_complex_ofReal]
    simp_rw [hexpand]
    rw [integral_finsetSum _ fun f _ ↦ hint_f f]
    exact Finset.sum_congr rfl fun f _ ↦ integral_const_mul _ _
  have hgood_filter :
      let good := Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
        ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card)
      ∫ ω, ‖∑ i : ι, c i * X i ω‖ ^ (2 * p) ∂P ≤
        (1 + K) ^ p * ∑ f ∈ good, ∏ r : Fin (2 * p), ‖c (f r)‖ := by
    intro good
    have hnn : 0 ≤ ∫ ω, ‖∑ i : ι, c i * X i ω‖ ^ (2 * p) ∂P :=
      integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _
    rw [← abs_of_nonneg hnn, ← Real.norm_eq_abs, ← Complex.norm_real, hmain_eq]
    have hsum_good :
        ∑ f : Fin (2 * p) → ι, (∏ r : Fin (2 * p), a (f r) r) *
          ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P =
        ∑ f ∈ good, (∏ r : Fin (2 * p), a (f r) r) *
          ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P := by
      refine (Finset.sum_subset (Finset.subset_univ good) fun f _ hf ↦ ?_).symm
      rw [Finset.mem_filter] at hf; push Not at hf
      obtain ⟨i, hi_mem, hi_lt⟩ := hf (Finset.mem_univ f)
      have hi_pos : 0 < (Finset.univ.filter fun r ↦ f r = i).card := by
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hi_mem
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩⟩
      rw [hzero_of_single f ⟨i, hi_mem, by omega⟩, mul_zero]
    rw [hsum_good]
    calc ‖∑ f ∈ good, (∏ r : Fin (2 * p), a (f r) r) *
            ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P‖
        ≤ ∑ f ∈ good, ‖(∏ r : Fin (2 * p), a (f r) r) *
            ∫ ω, (∏ r : Fin (2 * p), Y (f r) r ω) ∂P‖ := norm_sum_le _ _
      _ ≤ ∑ f ∈ good, (∏ r : Fin (2 * p), ‖c (f r)‖) * (1 + K) ^ p :=
          Finset.sum_le_sum fun f hf ↦ by
            rw [norm_mul, norm_prod]
            simp_rw [ha_norm]
            exact mul_le_mul_of_nonneg_left (hbound_ge_two f (Finset.mem_filter.mp hf).2)
              (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ = (1 + K) ^ p * ∑ f ∈ good, ∏ r : Fin (2 * p), ‖c (f r)‖ := by
          rw [← Finset.sum_mul, mul_comm]
  let goodQ := Finset.univ.filter (fun q : Fin (2 * p) → Fin (2 * p) ↦
    ∀ j ∈ Finset.univ.image q, 2 ≤ (Finset.univ.filter fun r ↦ q r = j).card)
  have hgood_sum_le :
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
          ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card),
        ∏ r : Fin (2 * p), ‖c (f r)‖ ≤
      ((2 * p : ℝ) ^ (2 * p)) * (∑ i : ι, ‖c i‖ ^ 2) ^ p := by
    have hmap : ∀ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
        ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card),
        canonicalRep f ∈ goodQ := fun f hf ↦ by
      rw [Finset.mem_filter] at hf ⊢
      refine ⟨Finset.mem_univ _, fun j hj ↦ ?_⟩
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hj
      rw [card_filter_canonicalRep]
      exact hf.2 (f r) (Finset.mem_image_of_mem f (Finset.mem_univ r))
    calc ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
            ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card),
          ∏ r : Fin (2 * p), ‖c (f r)‖
        = ∑ q ∈ goodQ, ∑ f ∈ (Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
            ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card)).filter
              (fun f ↦ canonicalRep f = q), ∏ r : Fin (2 * p), ‖c (f r)‖ :=
          (Finset.sum_fiberwise_of_maps_to hmap _).symm
      _ ≤ ∑ q ∈ goodQ, ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦ ∀ r, f r = f (q r)),
            ∏ r : Fin (2 * p), ‖c (f r)‖ := Finset.sum_le_sum fun q _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun f hf ↦ by
              rw [Finset.mem_filter] at hf ⊢
              refine ⟨Finset.mem_univ _, fun r ↦ ?_⟩
              rw [← hf.2, canonicalRep_apply_eq f r])
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      _ ≤ ∑ _q ∈ goodQ, (∑ i : ι, ‖c i‖ ^ 2) ^ p :=
          Finset.sum_le_sum fun q hq ↦ finset_prod_card_fiber_ge_two c q (Finset.mem_filter.mp hq).2
      _ = (goodQ.card : ℝ) * (∑ i : ι, ‖c i‖ ^ 2) ^ p := by simp
      _ ≤ ((2 * p : ℝ) ^ (2 * p)) * (∑ i : ι, ‖c i‖ ^ 2) ^ p := by
          refine mul_le_mul_of_nonneg_right ?_
            (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
          have hcard : goodQ.card ≤ (2 * p) ^ (2 * p) := by
            simpa [Fintype.card_fun, Fintype.card_fin] using Finset.card_le_univ goodQ
          exact_mod_cast hcard
  calc ∫ ω, ‖∑ i : ι, c i * X i ω‖ ^ (2 * p) ∂P
      ≤ (1 + K) ^ p * ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * p) → ι ↦
          ∀ i ∈ Finset.univ.image f, 2 ≤ (Finset.univ.filter fun r ↦ f r = i).card),
          ∏ r : Fin (2 * p), ‖c (f r)‖ := hgood_filter
    _ ≤ (1 + K) ^ p * (((2 * p : ℝ) ^ (2 * p)) * (∑ i : ι, ‖c i‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left hgood_sum_le (pow_nonneg (by linarith) _)
    _ = ((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p * (∑ i : ι, ‖c i‖ ^ 2) ^ p := by ring

/-! ### Bilinear-form `2p`-th moment bound via Fubini and `L^p` Minkowski -/

private lemma integral_sum_nonneg_pow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [Fintype ι] {p : ℕ} (hp : 1 ≤ p) {f : ι → Ω → ℝ}
    (hf_nn : ∀ i ω, 0 ≤ f i ω) (hf_mem : ∀ i, MemLp (f i) p P) :
    ∫ ω, (∑ i : ι, f i ω) ^ p ∂P ≤
      (∑ i : ι, (∫ ω, (f i ω) ^ p ∂P) ^ ((p : ℝ)⁻¹)) ^ p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  have h1p : (1 : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have htri := MeasureTheory.eLpNorm_sum_le (μ := P) (p := (p : ℝ≥0∞)) (s := Finset.univ)
    (f := f) h1p
  have hrhs_fin : ∑ i : ι, eLpNorm (f i) p P ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i _ ↦ (hf_mem i).eLpNorm_lt_top).ne
  have hreal : (eLpNorm (∑ i : ι, f i) p P).toReal ≤ ∑ i : ι, (eLpNorm (f i) p P).toReal := by
    rw [← ENNReal.toReal_sum fun i _ ↦ (hf_mem i).eLpNorm_lt_top.ne]
    exact ENNReal.toReal_mono hrhs_fin htri
  have heq_lp {g : Ω → ℝ} (hg_nn : ∀ ω, 0 ≤ g ω) (hg_mem : MemLp g p P) :
      (eLpNorm g p P).toReal = (∫ ω, (g ω) ^ p ∂P) ^ ((p : ℝ)⁻¹) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hg_mem.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, one_div]
    have hlint : ∫⁻ ω, ‖g ω‖ₑ ^ (p : ℝ) ∂P = ENNReal.ofReal (∫ ω, (g ω) ^ p ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hg_mem.integrable_norm_pow' |>.congr
        (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hg_nn ω)]))
        (.of_forall fun ω ↦ pow_nonneg (hg_nn ω) p)]
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal (hg_nn ω), ENNReal.ofReal_rpow_of_nonneg (hg_nn ω) hp_pos.le,
        Real.rpow_natCast]
    rw [hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ pow_nonneg (hg_nn ω) p)]
  have hsum_nn (ω : Ω) : 0 ≤ (∑ i : ι, f i) ω := by
    simpa only [Finset.sum_apply] using Finset.sum_nonneg fun i _ ↦ hf_nn i ω
  have hsum_eq : (eLpNorm (∑ i : ι, f i) p P).toReal =
      (∫ ω, (∑ i : ι, f i ω) ^ p ∂P) ^ ((p : ℝ)⁻¹) := by
    simpa only [Finset.sum_apply] using
      heq_lp hsum_nn (memLp_finsetSum' Finset.univ fun i _ ↦ hf_mem i)
  rw [hsum_eq] at hreal
  simp_rw [heq_lp (hf_nn _) (hf_mem _)] at hreal
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun ω ↦
    pow_nonneg (Finset.sum_nonneg fun i _ ↦ hf_nn i ω) p) _) hreal p
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun ω ↦
      pow_nonneg (Finset.sum_nonneg fun i _ ↦ hf_nn i ω) p),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hpow

private lemma memLp_sq_of_memLp_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℕ} (hp : 1 ≤ p) {g : Ω → ℂ} (hg : MemLp g ((2 * p : ℕ) : ℝ≥0∞) P) :
    MemLp (fun ω ↦ ‖g ω‖ ^ 2) p P := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hp_top : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp_ne hp_top
    (show AEStronglyMeasurable (fun ω ↦ ‖g ω‖ ^ 2) P from (hg.aestronglyMeasurable.norm).pow 2)]
  have h2p := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (show ((2 * p : ℕ) : ℝ≥0∞) ≠ 0 by exact_mod_cast (by omega : 2 * p ≠ 0))
    (ENNReal.natCast_ne_top (2 * p)) hg.aestronglyMeasurable).mp hg.eLpNorm_lt_top
  refine lt_of_eq_of_lt ?_ h2p
  refine lintegral_congr fun ω ↦ ?_
  simp only [ENNReal.toReal_natCast, Real.eNorm_eq_ofReal (sq_nonneg ‖g ω‖), ← ofReal_norm,
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) hp_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity : (0 : ℝ) ≤ (2 * p : ℕ))]
  congr 1
  rw [Real.rpow_natCast, Real.rpow_natCast, ← pow_mul]

private lemma memLp_mul_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {f g : Ω → ℂ} (hfg : IndepFun f g P)
    (hf : MemLp f (q : ℝ≥0∞) P) (hg : MemLp g (q : ℝ≥0∞) P) :
    MemLp (fun ω ↦ f ω * g ω) (q : ℝ≥0∞) P := by
  have hq_ne : (q : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq_top : (q : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top q
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hq_ne hq_top
    (show AEStronglyMeasurable (fun ω ↦ f ω * g ω) P from
      hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne hq_top
    hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq_ne hq_top
    hg.aestronglyMeasurable).mp hg.eLpNorm_lt_top
  have heq : (∫⁻ ω, ‖f ω * g ω‖ₑ ^ ((q : ℝ≥0∞).toReal) ∂P) =
      (∫⁻ ω, ‖f ω‖ₑ ^ ((q : ℝ≥0∞).toReal) ∂P) * (∫⁻ ω, ‖g ω‖ₑ ^ ((q : ℝ≥0∞).toReal) ∂P) := by
    simp_rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      (hf.aestronglyMeasurable.eNorm.pow_const _)
      (hg.aestronglyMeasurable.eNorm.pow_const _)
      (hfg.comp (measurable_eNorm.pow_const _) (measurable_eNorm.pow_const _))
  rw [heq]
  exact ENNReal.mul_lt_top h1 h2

private lemma iIndepFun_coord_map {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ι] {X : ι → Ω → ℂ} (hX_indep : iIndepFun X P)
    (hX_meas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i (x : ι → ℂ) ↦ x i) (P.map (fun ω i ↦ X i ω)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have _ : IsProbabilityMeasure (P.map (fun ω i ↦ X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i).aemeasurable)]
  have hmap_id : (P.map (fun ω i ↦ X i ω)).map (fun x : ι → ℂ ↦ x) = P.map (fun ω i ↦ X i ω) :=
    Measure.map_id
  have hmap_eval (i : ι) : (P.map (fun ω i ↦ X i ω)).map (fun x : ι → ℂ ↦ x i) = P.map (X i) := by
    rw [Measure.map_map (measurable_pi_apply i) hmX]; rfl
  simpa only [hmap_id, hmap_eval] using
    (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_indep

/-- **Decoupled bilinear-form `2p`-th moment bound** for two mutually independent `iIndepFun`
families `X` and `Y`. -/
theorem integral_norm_bilinear_pow_two_mul_le {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι₁] [Fintype ι₂] {p : ℕ} (hp : 1 ≤ p)
    {X : ι₁ → Ω → ℂ} {Y : ι₂ → Ω → ℂ}
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hY_mem : ∀ j, MemLp (Y j) ((2 * p : ℕ) : ℝ≥0∞) P) (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K)
    (hY_mom : ∀ j, ∫ ω, ‖Y j ω‖ ^ (2 * p) ∂P ≤ K) (B : ι₁ → ι₂ → ℂ) :
    ∫ ω, ‖∑ i : ι₁, ∑ j : ι₂, star (X i ω) * B i j * Y j ω‖ ^ (2 * p) ∂P ≤
      (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2 * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p := by
  let μX : Measure (ι₁ → ℂ) := P.map (fun ω i ↦ X i ω)
  let μY : Measure (ι₂ → ℂ) := P.map (fun ω j ↦ Y j ω)
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hmY : Measurable (fun ω j ↦ Y j ω) := Measurable.of_eval hY_meas
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hmY.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hXY
  have hcoordX_indep : iIndepFun (fun i (x : ι₁ → ℂ) ↦ star (x i)) μX :=
    (iIndepFun_coord_map hX_indep hX_meas).comp (fun _ ↦ star)
      (fun _ ↦ Complex.continuous_conj.measurable)
  have hcoordY_indep : iIndepFun (fun j (y : ι₂ → ℂ) ↦ y j) μY :=
    iIndepFun_coord_map hY_indep hY_meas
  have hcoordX_mem (i : ι₁) : MemLp (fun x : ι₁ → ℂ ↦ star (x i)) ((2 * p : ℕ) : ℝ≥0∞) μX := by
    have hm : Measurable (fun x : ι₁ → ℂ ↦ star (x i)) :=
      Complex.continuous_conj.measurable.comp (measurable_pi_apply i)
    exact (memLp_map_measure_iff hm.aestronglyMeasurable hmX.aemeasurable).mpr
      (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hX_mem i))
  have hcoordX_mean (i : ι₁) : ∫ x : ι₁ → ℂ, star (x i) ∂μX = 0 := by
    have hm : Measurable (fun x : ι₁ → ℂ ↦ star (x i)) :=
      Complex.continuous_conj.measurable.comp (measurable_pi_apply i)
    rw [integral_map hmX.aemeasurable hm.aestronglyMeasurable]
    simpa [Complex.star_def, integral_conj] using congrArg star (hX_mean i)
  have hcoordX_mom (i : ι₁) : ∫ x : ι₁ → ℂ, ‖star (x i)‖ ^ (2 * p) ∂μX ≤ K := by
    have hm : Measurable (fun x : ι₁ → ℂ ↦ ‖star (x i)‖ ^ (2 * p)) :=
      ((Complex.continuous_conj.measurable.comp (measurable_pi_apply i)).norm).pow_const (2 * p)
    rw [integral_map hmX.aemeasurable hm.aestronglyMeasurable]
    simpa only [norm_star] using hX_mom i
  have hcoordY_mem (j : ι₂) : MemLp (fun y : ι₂ → ℂ ↦ y j) ((2 * p : ℕ) : ℝ≥0∞) μY :=
    (memLp_map_measure_iff (measurable_pi_apply j).aestronglyMeasurable hmY.aemeasurable).mpr
      (hY_mem j)
  have hcoordY_mean (j : ι₂) : ∫ y : ι₂ → ℂ, y j ∂μY = 0 := by
    rw [integral_map hmY.aemeasurable (measurable_pi_apply j).aestronglyMeasurable]
    exact hY_mean j
  have hcoordY_mom (j : ι₂) : ∫ y : ι₂ → ℂ, ‖y j‖ ^ (2 * p) ∂μY ≤ K := by
    have hm : Measurable (fun y : ι₂ → ℂ ↦ ‖y j‖ ^ (2 * p)) :=
      ((measurable_pi_apply j).norm).pow_const (2 * p)
    rw [integral_map hmY.aemeasurable hm.aestronglyMeasurable]
    exact hY_mom j
  let F : (ι₁ → ℂ) × (ι₂ → ℂ) → ℝ := fun pxy ↦
    ‖∑ i : ι₁, ∑ j : ι₂, star (pxy.1 i) * B i j * pxy.2 j‖ ^ (2 * p)
  have hF_meas : Measurable F := by
    dsimp only [F]
    exact ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        measurable_const).mul ((measurable_pi_apply j).comp measurable_snd)).norm).pow_const (2 * p)
  have hF_nn (pxy : (ι₁ → ℂ) × (ι₂ → ℂ)) : 0 ≤ F pxy := pow_nonneg (norm_nonneg _) _
  have hF_int_x (y : ι₂ → ℂ) :
      ∫ x : ι₁ → ℂ, F (x, y) ∂μX ≤
        ((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p * (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p := by
    have heq (x : ι₁ → ℂ) :
        F (x, y) = ‖∑ i : ι₁, (∑ j : ι₂, B i j * y j) * star (x i)‖ ^ (2 * p) := by
      dsimp only [F]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq]
    exact integral_norm_sum_pow_two_mul_le hcoordX_indep
      (fun i ↦ Complex.continuous_conj.measurable.comp (measurable_pi_apply i))
      hcoordX_mem hcoordX_mean hK hcoordX_mom (fun i ↦ ∑ j : ι₂, B i j * y j)
  set C : ℝ := ((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p
  have hC_nn : 0 ≤ C := by positivity
  have hlinY_mem (i : ι₁) :
      MemLp (fun y : ι₂ → ℂ ↦ ∑ j : ι₂, B i j * y j) ((2 * p : ℕ) : ℝ≥0∞) μY :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hcoordY_mem j).const_mul (B i j)
  have hsqY_mem (i : ι₁) : MemLp (fun y : ι₂ → ℂ ↦ ‖∑ j : ι₂, B i j * y j‖ ^ 2) p μY :=
    memLp_sq_of_memLp_two_mul hp (hlinY_mem i)
  have hboundY_int : Integrable (fun y : ι₂ → ℂ ↦
      C * (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p) μY := by
    have hsum_mem : MemLp (fun y : ι₂ → ℂ ↦ ∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) p μY :=
      memLp_finsetSum Finset.univ fun i _ ↦ hsqY_mem i
    exact (hsum_mem.integrable_norm_pow' |>.congr (.of_forall fun y ↦ by
      dsimp only; rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)])).const_mul C
  have hF_int_prod : Integrable F (μX.prod μY) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
    refine ⟨.of_forall fun y ↦ ?_, ?_⟩
    · have hlinX : MemLp (fun x : ι₁ → ℂ ↦
          ∑ i : ι₁, (∑ j : ι₂, B i j * y j) * star (x i)) ((2 * p : ℕ) : ℝ≥0∞) μX :=
        memLp_finsetSum Finset.univ fun i _ ↦ (hcoordX_mem i).const_mul _
      exact hlinX.integrable_norm_pow'.congr (.of_forall fun x ↦ by
        dsimp only [F]; congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring)
    · refine hboundY_int.mono'
        (hF_meas.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable)
        (.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
      calc ∫ x, ‖F (x, y)‖ ∂μX = ∫ x, F (x, y) ∂μX :=
            integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (hF_nn (x, y)))
        _ ≤ C * (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p := hF_int_x y
  have hP_eq : ∫ ω, ‖∑ i : ι₁, ∑ j : ι₂, star (X i ω) * B i j * Y j ω‖ ^ (2 * p) ∂P =
      ∫ y : ι₂ → ℂ, ∫ x : ι₁ → ℂ, F (x, y) ∂μX ∂μY := by
    calc ∫ ω, ‖∑ i : ι₁, ∑ j : ι₂, star (X i ω) * B i j * Y j ω‖ ^ (2 * p) ∂P
        = ∫ pxy, F pxy ∂(P.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω))) :=
          (integral_map (hmX.prodMk hmY).aemeasurable hF_meas.aestronglyMeasurable).symm
      _ = ∫ pxy, F pxy ∂(μX.prod μY) := by rw [hprod]
      _ = ∫ y : ι₂ → ℂ, ∫ x : ι₁ → ℂ, F (x, y) ∂μX ∂μY := integral_prod_symm F hF_int_prod
  rw [hP_eq]
  have hstep1 :
      ∫ y : ι₂ → ℂ, ∫ x : ι₁ → ℂ, F (x, y) ∂μX ∂μY ≤
      C * ∫ y : ι₂ → ℂ, (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p ∂μY := by
    rw [← integral_const_mul]
    exact integral_mono (hF_int_prod.swap.integral_prod_left) hboundY_int hF_int_x
  have hstep2 :
      ∫ y : ι₂ → ℂ, (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p ∂μY ≤
      (∑ i : ι₁, (∫ y : ι₂ → ℂ, ‖∑ j : ι₂, B i j * y j‖ ^ (2 * p) ∂μY) ^ ((p : ℝ)⁻¹)) ^ p := by
    simpa only [← pow_mul, mul_comm 2 p] using
      integral_sum_nonneg_pow_le (P := μY) hp (fun i y ↦ sq_nonneg _) hsqY_mem
  have hstep3 (i : ι₁) :
      (∫ y : ι₂ → ℂ, ‖∑ j : ι₂, B i j * y j‖ ^ (2 * p) ∂μY) ^ ((p : ℝ)⁻¹) ≤
      C ^ ((p : ℝ)⁻¹) * ∑ j : ι₂, ‖B i j‖ ^ 2 := by
    have hbi := integral_norm_sum_pow_two_mul_le hcoordY_indep (fun j ↦ measurable_pi_apply j)
      hcoordY_mem hcoordY_mean hK hcoordY_mom (fun j ↦ B i j)
    have hS_nn : 0 ≤ ∑ j : ι₂, ‖B i j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    calc (∫ y : ι₂ → ℂ, ‖∑ j : ι₂, B i j * y j‖ ^ (2 * p) ∂μY) ^ ((p : ℝ)⁻¹)
        ≤ (C * (∑ j : ι₂, ‖B i j‖ ^ 2) ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) hbi
            (by positivity)
      _ = C ^ ((p : ℝ)⁻¹) * ((∑ j : ι₂, ‖B i j‖ ^ 2) ^ p) ^ ((p : ℝ)⁻¹) :=
          Real.mul_rpow hC_nn (pow_nonneg hS_nn p)
      _ = C ^ ((p : ℝ)⁻¹) * ∑ j : ι₂, ‖B i j‖ ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hS_nn, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  have hstep4 :
      (∑ i : ι₁, (∫ y : ι₂ → ℂ, ‖∑ j : ι₂, B i j * y j‖ ^ (2 * p) ∂μY) ^ ((p : ℝ)⁻¹)) ^ p ≤
      C * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    calc (∑ i : ι₁, (∫ y : ι₂ → ℂ, ‖∑ j : ι₂, B i j * y j‖ ^ (2 * p) ∂μY) ^ ((p : ℝ)⁻¹)) ^ p
        ≤ (∑ i : ι₁, C ^ ((p : ℝ)⁻¹) * ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _) _)
            (Finset.sum_le_sum fun i _ ↦ hstep3 i) p
      _ = (C ^ ((p : ℝ)⁻¹)) ^ p * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p := by
          rw [← Finset.mul_sum, mul_pow]
      _ = C * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hC_nn, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  calc ∫ y : ι₂ → ℂ, ∫ x : ι₁ → ℂ, F (x, y) ∂μX ∂μY
      ≤ C * ∫ y : ι₂ → ℂ, (∑ i : ι₁, ‖∑ j : ι₂, B i j * y j‖ ^ 2) ^ p ∂μY := hstep1
    _ ≤ C * (C * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hstep4) hC_nn
    _ = C ^ 2 * (∑ i : ι₁, ∑ j : ι₂, ‖B i j‖ ^ 2) ^ p := by ring

/-! ### Off-diagonal quadratic form `2p`-th moment bound via Boolean-cube decoupling -/

private lemma card_bool_pair_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    4 * (Finset.univ.filter fun ξ : ι → Bool ↦ ξ i = true ∧ ξ j = false).card =
      Fintype.card (ι → Bool) := by
  let S : Finset ι := {i, j}
  let e : (ι → Bool) ≃ (S → Bool) × ({k : ι // k ∉ S} → Bool) :=
    (Equiv.piCongrLeft' (fun _ ↦ Bool) (Equiv.sumCompl (· ∈ S))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ Bool)
  have hcard_filter :
      (Finset.univ.filter fun ξ : ι → Bool ↦ ξ i = true ∧ ξ j = false).card =
      Fintype.card ({k : ι // k ∉ S} → Bool) := by
    let φ : ({k : ι // k ∉ S} → Bool) → (ι → Bool) :=
      fun g k ↦ if hk : k = i then true else if hk' : k = j then false else
        g ⟨k, by simp [S, hk, hk']⟩
    refine Finset.card_bij (fun (ξ : ι → Bool) _ ↦ fun k : {k : ι // k ∉ S} ↦ ξ k.val)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
      rw [Finset.mem_filter] at hξ₁ hξ₂
      funext k
      by_cases hki : k = i
      · subst hki; rw [hξ₁.2.1, hξ₂.2.1]
      · by_cases hkj : k = j
        · subst hkj; rw [hξ₁.2.2, hξ₂.2.2]
        · exact congrFun heq ⟨k, by simp [S, hki, hkj]⟩
    · intro g _
      refine ⟨φ g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [φ]
      · simp [φ, hij.symm]
      · funext ⟨k, hk⟩
        have hki : k ≠ i := fun h ↦ hk (by simp [S, h])
        have hkj : k ≠ j := fun h ↦ hk (by simp [S, h])
        simp [φ, hki, hkj]
  have hS_card : Fintype.card (S → Bool) = 4 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_pair hij]; norm_num
  rw [hcard_filter, Fintype.card_congr e, Fintype.card_prod, hS_card]

/-- **Off-diagonal quadratic-form `2p`-th moment bound** via finite Boolean-cube decoupling. -/
theorem integral_norm_offDiag_quad_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    {X : ι → Ω → ℂ} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K) (B : ι → ι → ℂ) :
    ∫ ω, ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω‖ ^ (2 * p) ∂P ≤
      (4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2 *
        (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ p := by
  let M : ℕ := Fintype.card (ι → Bool)
  have hM_pos : (0 : ℝ) < M := by positivity
  let Q : (ι → Bool) → Ω → ℂ := fun ξ ω ↦
    ∑ i ∈ Finset.univ.filter (fun k ↦ ξ k = true),
      ∑ j ∈ Finset.univ.filter (fun k ↦ ξ k = false),
        star (X i ω) * B i j * X j ω
  have hdecouple (ω : Ω) :
      ∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω =
        ((4 : ℂ) / (M : ℂ)) * ∑ ξ : ι → Bool, Q ξ ω := by
    have hswap :
        ∑ ξ : ι → Bool, Q ξ ω =
        ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
          ((Finset.univ.filter fun ξ : ι → Bool ↦ ξ i = true ∧ ξ j = false).card : ℂ) *
            (star (X i ω) * B i j * X j ω) := by
      simp_rw [Q, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hite (ξ : ι → Bool) :
          (if ξ i = true then ∑ j : ι, if ξ j = false then star (X i ω) * B i j * X j ω else 0
            else 0) =
          ∑ j : ι, if ξ i = true then
            (if ξ j = false then star (X i ω) * B i j * X j ω else 0) else 0 := by
        split_ifs <;> simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ ∑ ξ : ι → Bool,
          if ξ i = true then if ξ j = false then star (X i ω) * B i j * X j ω else 0 else 0)
        (Finset.mem_univ i)]
      have hdiag : ∑ ξ : ι → Bool, (if ξ i = true then
          if ξ i = false then star (X i ω) * B i i * X i ω else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun ξ _ ↦ by cases ξ i <;> simp
      rw [hdiag, zero_add]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.sum_const,
        nsmul_eq_mul]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have h4 : (4 : ℂ) *
        ((Finset.univ.filter fun ξ : ι → Bool ↦ ξ i = true ∧ ξ j = false).card : ℂ) =
        (M : ℂ) := by exact_mod_cast card_bool_pair_eq hij
    rw [← mul_assoc, div_mul_eq_mul_div, h4, div_self (by exact_mod_cast hM_pos.ne'), one_mul]
  have hpt (ω : Ω) :
      ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω‖ ^ (2 * p) ≤
        (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ‖Q ξ ω‖ ^ (2 * p)) := by
    rw [hdecouple ω, norm_mul, mul_pow,
      show ‖(4 : ℂ) / (M : ℂ)‖ = 4 * (M : ℝ)⁻¹ by
        rw [norm_div, div_eq_mul_inv]; simp]
    rw [mul_pow, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hconv := (convexOn_pow (2 * p)).map_sum_le (t := Finset.univ)
      (w := fun _ : ι → Bool ↦ (M : ℝ)⁻¹)
      (p := fun ξ : ι → Bool ↦ ‖Q ξ ω‖)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hM_pos.ne')
      (fun _ _ ↦ norm_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    calc ((M : ℝ)⁻¹) ^ (2 * p) * ‖∑ ξ : ι → Bool, Q ξ ω‖ ^ (2 * p)
        = ((M : ℝ)⁻¹ * ‖∑ ξ : ι → Bool, Q ξ ω‖) ^ (2 * p) := (mul_pow _ _ _).symm
      _ ≤ ((M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ‖Q ξ ω‖) ^ (2 * p) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) (2 * p)
      _ ≤ (M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ‖Q ξ ω‖ ^ (2 * p) := hconv
  have hslice (ξ : ι → Bool) :
      ∫ ω, ‖Q ξ ω‖ ^ (2 * p) ∂P ≤
        (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2 *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ p := by
    let S := Finset.univ.filter fun k : ι ↦ ξ k = true
    let T := Finset.univ.filter fun k : ι ↦ ξ k = false
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun k hkS hkT ↦ by
      rw [Finset.mem_filter] at hkS hkT; rw [hkS.2] at hkT; exact Bool.noConfusion hkT.2
    have hST_indep : IndepFun (fun ω (i : S) ↦ X i.val ω) (fun ω (j : T) ↦ X j.val ω) P :=
      hX_indep.indepFun_finset S T hdisj hX_meas
    have hS_indep : iIndepFun (fun (i : S) ω ↦ X i.val ω) P :=
      hX_indep.precomp Subtype.val_injective
    have hT_indep : iIndepFun (fun (j : T) ω ↦ X j.val ω) P :=
      hX_indep.precomp Subtype.val_injective
    have hQ_eq (ω : Ω) :
        Q ξ ω = ∑ i : S, ∑ j : T, star (X i.val ω) * B i.val j.val * X j.val ω := by
      dsimp only [Q, S, T]
      rw [← Finset.sum_coe_sort (Finset.univ.filter fun k : ι ↦ ξ k = true)]
      exact Finset.sum_congr rfl fun i _ ↦
        (Finset.sum_coe_sort (Finset.univ.filter fun k : ι ↦ ξ k = false) _).symm
    simp_rw [hQ_eq]
    have hbil := integral_norm_bilinear_pow_two_mul_le hp hST_indep
      hS_indep (fun i ↦ hX_meas i.val) (fun i ↦ hX_mem i.val) (fun i ↦ hX_mean i.val)
      hT_indep (fun j ↦ hX_meas j.val) (fun j ↦ hX_mem j.val) (fun j ↦ hX_mean j.val)
      hK (fun i ↦ hX_mom i.val) (fun j ↦ hX_mom j.val) (fun (i : S) (j : T) ↦ B i.val j.val)
    refine hbil.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ?_ p) (sq_nonneg _))
    calc ∑ i : S, ∑ j : T, ‖B i.val j.val‖ ^ 2
        = ∑ i ∈ S, ∑ j ∈ T, ‖B i j‖ ^ 2 := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_coe_sort T (fun j ↦ ‖B i.val j‖ ^ 2)
      _ ≤ ∑ i ∈ S, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 := Finset.sum_le_sum fun i hi ↦
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_erase.mpr
              ⟨fun hji ↦ Finset.disjoint_left.mp hdisj hi (hji ▸ hj), Finset.mem_univ j⟩)
            (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hint_Q (ξ : ι → Bool) : Integrable (fun ω ↦ ‖Q ξ ω‖ ^ (2 * p)) P := by
    let S := Finset.univ.filter fun k : ι ↦ ξ k = true
    let T := Finset.univ.filter fun k : ι ↦ ξ k = false
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun k hkS hkT ↦ by
      rw [Finset.mem_filter] at hkS hkT; rw [hkS.2] at hkT; exact Bool.noConfusion hkT.2
    have hmem_ij (i : S) (j : T) :
        MemLp (fun ω ↦ star (X i.val ω) * B i.val j.val * X j.val ω) ((2 * p : ℕ) : ℝ≥0∞) P := by
      have hij : i.val ≠ j.val := fun h ↦ Finset.disjoint_left.mp hdisj i.property (h ▸ j.property)
      refine memLp_mul_of_indepFun (by omega)
        ((hX_indep.indepFun hij).comp
          (Complex.continuous_conj.measurable.mul measurable_const) measurable_id)
        ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hX_mem i.val)).mul_const
            (B i.val j.val))
        (hX_mem j.val)
    have hQ_mem : MemLp (Q ξ) ((2 * p : ℕ) : ℝ≥0∞) P := by
      have hQ_eq : Q ξ = fun ω ↦ ∑ i : S, ∑ j : T, star (X i.val ω) * B i.val j.val * X j.val ω :=
        funext fun ω ↦ by
          dsimp only [Q, S, T]
          rw [← Finset.sum_coe_sort (Finset.univ.filter fun k : ι ↦ ξ k = true)]
          exact Finset.sum_congr rfl fun i _ ↦
            (Finset.sum_coe_sort (Finset.univ.filter fun k : ι ↦ ξ k = false) _).symm
      rw [hQ_eq]
      exact memLp_finsetSum Finset.univ fun i _ ↦ memLp_finsetSum Finset.univ fun j _ ↦ hmem_ij i j
    exact hQ_mem.integrable_norm_pow'
  have hint_rhs : Integrable (fun ω ↦
      (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ‖Q ξ ω‖ ^ (2 * p))) P :=
    ((integrable_finsetSum Finset.univ fun ξ _ ↦ hint_Q ξ).const_mul _).const_mul _
  have hint_lhs : Integrable (fun ω ↦
      ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω‖ ^ (2 * p)) P := by
    refine hint_rhs.mono' ?_ (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt ω)
    exact ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((Complex.continuous_conj.measurable.comp (hX_meas i)).mul measurable_const).mul
        (hX_meas j)).norm.pow_const (2 * p)).aestronglyMeasurable
  calc ∫ ω, ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B i j * X j ω‖ ^ (2 * p) ∂P
      ≤ ∫ ω, (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ‖Q ξ ω‖ ^ (2 * p)) ∂P :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ∑ ξ : ι → Bool, ∫ ω, ‖Q ξ ω‖ ^ (2 * p) ∂P) := by
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun ξ _ ↦ hint_Q ξ]
    _ ≤ (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ∑ _ξ : ι → Bool,
          (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2 *
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ξ _ ↦ hslice ξ) (by positivity)) (by positivity)
    _ = (4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2 *
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B i j‖ ^ 2) ^ p := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (4 : ℝ) ^ (2 * p) * ((M : ℝ)⁻¹ * ((M : ℝ) * _)) = _
        rw [← mul_assoc ((M : ℝ)⁻¹), inv_mul_cancel₀ hM_pos.ne', one_mul, mul_assoc]

/-! ### Centered diagonal quadratic form `2p`-th moment bound -/

/-- **Diagonal quadratic-form `2p`-th moment bound** for centered squared norms
`|X_i|² - E[|X_i|²]`. -/
theorem integral_norm_diag_quad_pow_two_mul_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] {p : ℕ} (hp : 1 ≤ p)
    {X : ι → Ω → ℂ} (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((4 * p : ℕ) : ℝ≥0∞) P)
    {K₄ : ℝ} (hK₄ : 0 ≤ K₄) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (4 * p) ∂P ≤ K₄) (d : ι → ℂ) :
    ∫ ω, ‖∑ i : ι, d i * ((‖X i ω‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖ ^ (2 * p) ∂P ≤
      ((2 * p : ℝ) ^ (2 * p)) * (1 + (2 : ℝ) ^ (2 * p + 1) * (1 + K₄)) ^ p *
        (∑ i : ι, ‖d i‖ ^ 2) ^ p := by
  let Z : ι → Ω → ℂ := fun i ω ↦ ((‖X i ω‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)
  have hZ_indep : iIndepFun Z P :=
    hX_indep.comp (fun i z ↦ ((‖z‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ))
      (fun _ ↦ Complex.measurable_ofReal.comp
        ((continuous_norm.pow 2).measurable.sub measurable_const))
  have hZ_meas (i : ι) : Measurable (Z i) :=
    Complex.measurable_ofReal.comp (((hX_meas i).norm.pow_const 2).sub measurable_const)
  have hsq_mem (i : ι) : MemLp (fun ω ↦ ‖X i ω‖ ^ 2) ((2 * p : ℕ) : ℝ≥0∞) P :=
    memLp_sq_of_memLp_two_mul (p := 2 * p) (by omega)
      (by simpa only [show 2 * (2 * p) = 4 * p by omega] using hX_mem i)
  have hZ_mem (i : ι) : MemLp (Z i) ((2 * p : ℕ) : ℝ≥0∞) P :=
    Complex.ofRealCLM.comp_memLp' ((hsq_mem i).sub (memLp_const _))
  have hsq_int (i : ι) : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
    (hsq_mem i).integrable (by exact_mod_cast (by omega : 1 ≤ 2 * p))
  have hZ_mean (i : ι) : ∫ ω, Z i ω ∂P = 0 := by
    dsimp only [Z]
    rw [integral_complex_ofReal, integral_sub (hsq_int i) (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, Complex.ofReal_zero]
  have hZ_mom (i : ι) : ∫ ω, ‖Z i ω‖ ^ (2 * p) ∂P ≤ (2 : ℝ) ^ (2 * p + 1) * (1 + K₄) := by
    set μi : ℝ := ∫ ω', ‖X i ω'‖ ^ 2 ∂P
    have hμi_nn : 0 ≤ μi := integral_nonneg fun _ ↦ sq_nonneg _
    have hμi_pow : μi ^ (2 * p) ≤ 1 + K₄ := by
      have hconv := ConvexOn.map_integral_le (convexOn_pow (2 * p))
        (continuous_pow (2 * p)).continuousOn isClosed_Ici (.of_forall fun _ ↦ sq_nonneg _)
        (hsq_int i)
        ((hsq_mem i).integrable_norm_pow'.congr (.of_forall fun ω ↦ by
          dsimp only; rw [Real.norm_of_nonneg (sq_nonneg _)]; rfl))
      have h4p : ∫ ω, (‖X i ω‖ ^ 2) ^ (2 * p) ∂P ≤ K₄ := by
        simpa only [← pow_mul, show 2 * (2 * p) = 4 * p by omega] using hX_mom i
      linarith
    have hpt (ω : Ω) :
        ‖Z i ω‖ ^ (2 * p) ≤ (2 : ℝ) ^ (2 * p) * (‖X i ω‖ ^ (4 * p) + μi ^ (2 * p)) := by
      have h1 : ‖Z i ω‖ ≤ ‖X i ω‖ ^ 2 + μi := by
        dsimp only [Z]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hμi_nn])
      have h2 : (‖X i ω‖ ^ 2 + μi) ^ (2 * p) ≤
          (2 : ℝ) ^ (2 * p) * ((‖X i ω‖ ^ 2) ^ (2 * p) + μi ^ (2 * p)) := by
        rcases le_total (‖X i ω‖ ^ 2) μi with hle | hle
        · calc (‖X i ω‖ ^ 2 + μi) ^ (2 * p) ≤ (2 * μi) ^ (2 * p) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ = (2 : ℝ) ^ (2 * p) * μi ^ (2 * p) := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (2 * p) * ((‖X i ω‖ ^ 2) ^ (2 * p) + μi ^ (2 * p)) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [pow_nonneg (sq_nonneg ‖X i ω‖) (2 * p)]) (by positivity)
        · calc (‖X i ω‖ ^ 2 + μi) ^ (2 * p) ≤ (2 * ‖X i ω‖ ^ 2) ^ (2 * p) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
            _ = (2 : ℝ) ^ (2 * p) * (‖X i ω‖ ^ 2) ^ (2 * p) := mul_pow _ _ _
            _ ≤ (2 : ℝ) ^ (2 * p) * ((‖X i ω‖ ^ 2) ^ (2 * p) + μi ^ (2 * p)) :=
                mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hμi_nn (2 * p)]) (by positivity)
      calc ‖Z i ω‖ ^ (2 * p) ≤ (‖X i ω‖ ^ 2 + μi) ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) h1 _
        _ ≤ (2 : ℝ) ^ (2 * p) * ((‖X i ω‖ ^ 2) ^ (2 * p) + μi ^ (2 * p)) := h2
        _ = (2 : ℝ) ^ (2 * p) * (‖X i ω‖ ^ (4 * p) + μi ^ (2 * p)) := by
            rw [← pow_mul, show 2 * (2 * p) = 4 * p by omega]
    have hint_rhs : Integrable (fun ω ↦
        (2 : ℝ) ^ (2 * p) * (‖X i ω‖ ^ (4 * p) + μi ^ (2 * p))) P :=
      ((hX_mem i).integrable_norm_pow'.add (integrable_const _)).const_mul _
    calc ∫ ω, ‖Z i ω‖ ^ (2 * p) ∂P
        ≤ ∫ ω, (2 : ℝ) ^ (2 * p) * (‖X i ω‖ ^ (4 * p) + μi ^ (2 * p)) ∂P :=
          integral_mono (hZ_mem i).integrable_norm_pow' hint_rhs hpt
      _ = (2 : ℝ) ^ (2 * p) * ((∫ ω, ‖X i ω‖ ^ (4 * p) ∂P) + μi ^ (2 * p)) := by
          rw [integral_const_mul, integral_add (hX_mem i).integrable_norm_pow' (integrable_const _),
            integral_const, probReal_univ, one_smul]
      _ ≤ (2 : ℝ) ^ (2 * p) * (K₄ + (1 + K₄)) :=
          mul_le_mul_of_nonneg_left (add_le_add (hX_mom i) hμi_pow) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * p + 1) * (1 + K₄) := by
          rw [pow_succ]; nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (2 * p)]
  exact integral_norm_sum_pow_two_mul_le hZ_indep hZ_meas hZ_mem hZ_mean (by positivity) hZ_mom d

/-! ### Conditioned Markov tail bounds against an independent random matrix -/

private lemma measureReal_gt_mul_of_fubini_moment {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y)
    (hXY : IndepFun X Y P) {f : α → β → ℝ} {s : β → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hs_meas : Measurable s) (hf_nn : ∀ a b, 0 ≤ f a b) (hs_nn : ∀ b, 0 ≤ s b)
    (hzero : ∀ a b, s b = 0 → f a b = 0) {p : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hint_slice : ∀ b : β, Integrable (fun a ↦ (f a b) ^ (2 * p)) (P.map X))
    (hmom : ∀ b : β, ∫ a, (f a b) ^ (2 * p) ∂(P.map X) ≤ C * (s b) ^ (2 * p))
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * s (Y ω) < f (X ω) (Y ω)} ≤ C / t ^ (2 * p) := by
  let μX := P.map X
  let μY := P.map Y
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure μY :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (X ω, Y ω)) = μX.prod μY :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable).mp hXY
  let g : α × β → ℝ := fun q ↦ if s q.2 = 0 then 0 else (f q.1 q.2 / s q.2) ^ (2 * p)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_eq_fun (hs_meas.comp measurable_snd) measurable_const)
      measurable_const ((hf_meas.div (hs_meas.comp measurable_snd)).pow_const (2 * p))
  have hg_nn (q : α × β) : 0 ≤ g q := by
    dsimp only [g]; split_ifs
    · exact le_rfl
    · exact pow_nonneg (div_nonneg (hf_nn _ _) (hs_nn _)) _
  have hg_slice (b : β) : ∫⁻ a, ENNReal.ofReal (g (a, b)) ∂μX ≤ ENNReal.ofReal C := by
    by_cases hsb : s b = 0
    · simp [g, hsb]
    · have hsb_pos : 0 < s b := lt_of_le_of_ne (hs_nn b) (Ne.symm hsb)
      have hdiv : ∀ a, g (a, b) = (f a b) ^ (2 * p) / (s b) ^ (2 * p) := fun a ↦ by
        simp [g, hsb, div_pow]
      have hg_int : Integrable (fun a ↦ g (a, b)) μX := by
        simpa only [hdiv] using (hint_slice b).div_const ((s b) ^ (2 * p))
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int (.of_forall fun a ↦ hg_nn (a, b))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hdiv]
      rw [integral_div, div_le_iff₀ (pow_pos hsb_pos (2 * p))]
      exact hmom b
  have hlint_prod : ∫⁻ q, ENNReal.ofReal (g q) ∂(μX.prod μY) ≤ ENNReal.ofReal C := by
    have hgm : Measurable (fun q : α × β ↦ ENNReal.ofReal (g q)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    rw [lintegral_prod_symm _ hgm.aemeasurable]
    calc ∫⁻ b, ∫⁻ a, ENNReal.ofReal (g (a, b)) ∂μX ∂μY
        ≤ ∫⁻ _b, ENNReal.ofReal C ∂μY := lintegral_mono hg_slice
      _ = ENNReal.ofReal C := by simp
  have hlint_P : ∫⁻ ω, ENNReal.ofReal (g (X ω, Y ω)) ∂P ≤ ENNReal.ofReal C := by
    have hgm : Measurable (fun q : α × β ↦ ENNReal.ofReal (g q)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hmap := lintegral_map (μ := P) hgm (hX.prodMk hY)
    rw [← hmap, hprod]
    exact hlint_prod
  have hsub : {ω | t * s (Y ω) < f (X ω) (Y ω)} ⊆
      {ω | ENNReal.ofReal (t ^ (2 * p)) ≤ ENNReal.ofReal (g (X ω, Y ω))} := by
    intro ω hω
    refine ENNReal.ofReal_le_ofReal ?_
    have hsb_ne : s (Y ω) ≠ 0 := by
      intro h0
      have hf0 := hzero (X ω) (Y ω) h0
      change t * s (Y ω) < f (X ω) (Y ω) at hω
      rw [h0, mul_zero, hf0] at hω
      exact lt_irrefl 0 hω
    have hsb_pos : 0 < s (Y ω) := lt_of_le_of_ne (hs_nn (Y ω)) (Ne.symm hsb_ne)
    have hlt : t < f (X ω) (Y ω) / s (Y ω) := (lt_div_iff₀ hsb_pos).mpr hω
    simp only [g, hsb_ne, ↓reduceIte]
    exact pow_le_pow_left₀ ht.le hlt.le (2 * p)
  have hmarkov :
      ENNReal.ofReal (t ^ (2 * p)) * P {ω | t * s (Y ω) < f (X ω) (Y ω)} ≤ ENNReal.ofReal C := by
    calc ENNReal.ofReal (t ^ (2 * p)) * P {ω | t * s (Y ω) < f (X ω) (Y ω)}
        ≤ ENNReal.ofReal (t ^ (2 * p)) *
            P {ω | ENNReal.ofReal (t ^ (2 * p)) ≤ ENNReal.ofReal (g (X ω, Y ω))} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ ∫⁻ ω, ENNReal.ofReal (g (X ω, Y ω)) ∂P :=
          mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp
            (hg_meas.comp (hX.prodMk hY))).aemeasurable _
      _ ≤ ENNReal.ofReal C := hlint_P
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le _),
    ENNReal.toReal_ofReal hC] at hreal
  exact (le_div_iff₀' (pow_pos ht (2 * p))).mpr hreal

private lemma memLp_coord_map {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX_meas : ∀ i, Measurable (X i)) {q : ℝ≥0∞}
    (hX_mem : ∀ i, MemLp (X i) q P) (i : ι) :
    MemLp (fun x : ι → ℂ ↦ x i) q (P.map fun ω i ↦ X i ω) :=
  (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
    (Measurable.of_eval hX_meas).aemeasurable).mpr (hX_mem i)

private lemma integral_coord_map_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX_meas : ∀ i, Measurable (X i)) (i : ι) :
    ∫ x : ι → ℂ, x i ∂(P.map fun ω i ↦ X i ω) = ∫ ω, X i ω ∂P :=
  integral_map (Measurable.of_eval hX_meas).aemeasurable
    (measurable_pi_apply i).aestronglyMeasurable

private lemma integral_norm_pow_coord_map_eq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX_meas : ∀ i, Measurable (X i)) (k : ℕ) (i : ι) :
    ∫ x : ι → ℂ, ‖x i‖ ^ k ∂(P.map fun ω i ↦ X i ω) = ∫ ω, ‖X i ω‖ ^ k ∂P :=
  integral_map (Measurable.of_eval hX_meas).aemeasurable
    (((measurable_pi_apply i).norm).pow_const k).aestronglyMeasurable

/-- **Conditioned linear-form Markov tail bound** against an independent random coefficient
vector `c`. -/
theorem measureReal_linear_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {p : ℕ}
    {X : ι → Ω → ℂ} {c : Ω → ι → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K)
    (hc_meas : Measurable c) (hXc : IndepFun (fun ω i ↦ X i ω) c P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * Real.sqrt (∑ i : ι, ‖c ω i‖ ^ 2) < ‖∑ i : ι, c ω i * X i ω‖} ≤
      (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) / t ^ (2 * p) := by
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  refine measureReal_gt_mul_of_fubini_moment hmX hc_meas hXc
    (f := fun (x : ι → ℂ) (v : ι → ℂ) ↦ ‖∑ i : ι, v i * x i‖)
    (s := fun (v : ι → ℂ) ↦ Real.sqrt (∑ i : ι, ‖v i‖ ^ 2))
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)).norm
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const 2).sqrt)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun x v hv ↦ by
      have hsum0 : ∑ i : ι, ‖v i‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hv
      have hv0 (i : ι) : v i = 0 := by
        have hi : ‖v i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      simp [hv0])
    (by positivity)
    (fun v ↦ (memLp_finsetSum Finset.univ fun i _ ↦
      (memLp_coord_map hX_meas hX_mem i).const_mul (v i)).integrable_norm_pow')
    (fun v ↦ by
      have hsq : (Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)) ^ (2 * p) = (∑ i : ι, ‖v i‖ ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hsq]
      exact integral_norm_sum_pow_two_mul_le (iIndepFun_coord_map hX_indep hX_meas)
        (fun i ↦ measurable_pi_apply i) (memLp_coord_map hX_meas hX_mem)
        (fun i ↦ (integral_coord_map_eq hX_meas i).trans (hX_mean i)) hK
        (fun i ↦ (integral_norm_pow_coord_map_eq hX_meas (2 * p) i).le.trans (hX_mom i)) v)
    ht

/-- **Conditioned off-diagonal quadratic-form Markov tail bound** against an independent random
matrix `B`. -/
theorem measureReal_offDiag_quad_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {p : ℕ} (hp : 1 ≤ p)
    {X : ι → Ω → ℂ} {B : Ω → ι → ι → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K)
    (hB_meas : Measurable B) (hXB : IndepFun (fun ω i ↦ X i ω) B P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖B ω i j‖ ^ 2) <
        ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (X i ω) * B ω i j * X j ω‖} ≤
      ((4 : ℝ) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2) / t ^ (2 * p) := by
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have _ : IsProbabilityMeasure (P.map fun ω i ↦ X i ω) :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have hcoord_indep := iIndepFun_coord_map hX_indep hX_meas
  have hmem_pair (M : ι → ι → ℂ) (i j : ι) (hij : i ≠ j) :
      MemLp (fun x : ι → ℂ ↦ star (x i) * M i j * x j) ((2 * p : ℕ) : ℝ≥0∞)
        (P.map fun ω i ↦ X i ω) :=
    memLp_mul_of_indepFun (by omega)
      ((hcoord_indep.indepFun hij).comp
        (Complex.continuous_conj.measurable.mul measurable_const) measurable_id)
      ((Complex.conjCLE.toContinuousLinearMap.comp_memLp'
        (memLp_coord_map hX_meas hX_mem i)).mul_const (M i j))
      (memLp_coord_map hX_meas hX_mem j)
  refine measureReal_gt_mul_of_fubini_moment hmX hB_meas hXB
    (f := fun (x : ι → ℂ) (M : ι → ι → ℂ) ↦
      ‖∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (x i) * M i j * x j‖)
    (s := fun (M : ι → ι → ℂ) ↦
      Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2))
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp measurable_fst)).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))).mul
        ((measurable_pi_apply j).comp measurable_fst)).norm
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).norm.pow_const 2).sqrt)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun x M hM ↦ by
      have hsum0 : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hM
      have hM0 (i : ι) (j : ι) (hj : j ∈ Finset.univ.erase i) : M i j = 0 := by
        have hi : ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        have hj0 : ‖M i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j hj
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      have hzero_sum : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, star (x i) * M i j * x j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ by simp [hM0 i j hj]
      rw [hzero_sum, norm_zero])
    (by positivity)
    (fun M ↦ (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_finsetSum (Finset.univ.erase i) fun j hj ↦
        hmem_pair M i j (Finset.ne_of_mem_erase hj).symm).integrable_norm_pow')
    (fun M ↦ by
      have hsq : (Real.sqrt (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2)) ^ (2 * p) =
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, ‖M i j‖ ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hsq]
      exact integral_norm_offDiag_quad_pow_two_mul_le hp hcoord_indep
        (fun i ↦ measurable_pi_apply i) (memLp_coord_map hX_meas hX_mem)
        (fun i ↦ (integral_coord_map_eq hX_meas i).trans (hX_mean i)) hK
        (fun i ↦ (integral_norm_pow_coord_map_eq hX_meas (2 * p) i).le.trans (hX_mom i)) M)
    ht

/-- **Conditioned centered diagonal quadratic-form Markov tail bound** against an independent
random vector `d`. -/
theorem measureReal_diag_quad_gt_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {p : ℕ} (hp : 1 ≤ p)
    {X : ι → Ω → ℂ} {d : Ω → ι → ℂ}
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((4 * p : ℕ) : ℝ≥0∞) P)
    {K₄ : ℝ} (hK₄ : 0 ≤ K₄) (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (4 * p) ∂P ≤ K₄)
    (hd_meas : Measurable d) (hXd : IndepFun (fun ω i ↦ X i ω) d P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * Real.sqrt (∑ i : ι, ‖d ω i‖ ^ 2) <
        ‖∑ i : ι, d ω i * ((‖X i ω‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖} ≤
      (((2 * p : ℝ) ^ (2 * p)) * (1 + (2 : ℝ) ^ (2 * p + 1) * (1 + K₄)) ^ p) / t ^ (2 * p) := by
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  let μX := P.map (fun ω i ↦ X i ω)
  have _ : IsProbabilityMeasure μX :=
    (Measure.isProbabilityMeasure_map_iff hmX.aemeasurable).mpr inferInstance
  have hcoord_indep := iIndepFun_coord_map hX_indep hX_meas
  have hcoord_mem := memLp_coord_map hX_meas hX_mem
  have hcoord_mom (i : ι) : ∫ x : ι → ℂ, ‖x i‖ ^ (4 * p) ∂μX ≤ K₄ :=
    (integral_norm_pow_coord_map_eq hX_meas (4 * p) i).le.trans (hX_mom i)
  have hZ_mem (i : ι) : MemLp (fun x : ι → ℂ ↦
      ((‖x i‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)) ((2 * p : ℕ) : ℝ≥0∞) μX := by
    have hsq : MemLp (fun x : ι → ℂ ↦ ‖x i‖ ^ 2) ((2 * p : ℕ) : ℝ≥0∞) μX :=
      memLp_sq_of_memLp_two_mul (p := 2 * p) (by omega)
        (by simpa only [show 2 * (2 * p) = 4 * p by omega] using hcoord_mem i)
    exact Complex.ofRealCLM.comp_memLp' (hsq.sub (memLp_const _))
  refine measureReal_gt_mul_of_fubini_moment hmX hd_meas hXd
    (f := fun (x : ι → ℂ) (v : ι → ℂ) ↦
      ‖∑ i : ι, v i * ((‖x i‖ ^ 2 - ∫ ω', ‖X i ω'‖ ^ 2 ∂P : ℝ) : ℂ)‖)
    (s := fun (v : ι → ℂ) ↦ Real.sqrt (∑ i : ι, ‖v i‖ ^ 2))
    (Finset.measurable_sum _ fun i _ ↦
      ((measurable_pi_apply i).comp measurable_snd).mul
        (Complex.measurable_ofReal.comp
          ((((measurable_pi_apply i).comp measurable_fst).norm.pow_const 2).sub
            measurable_const))).norm
    ((Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).norm.pow_const 2).sqrt)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun x v hv ↦ by
      have hsum0 : ∑ i : ι, ‖v i‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hv
      have hv0 (i : ι) : v i = 0 := by
        have hi : ‖v i‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
      simp [hv0])
    (by positivity)
    (fun v ↦ (memLp_finsetSum Finset.univ fun i _ ↦
      (hZ_mem i).const_mul (v i)).integrable_norm_pow')
    (fun v ↦ by
      have hsq : (Real.sqrt (∑ i : ι, ‖v i‖ ^ 2)) ^ (2 * p) = (∑ i : ι, ‖v i‖ ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hsq]
      simpa only [integral_norm_pow_coord_map_eq hX_meas 2] using
        integral_norm_diag_quad_pow_two_mul_le hp hcoord_indep (fun i ↦ measurable_pi_apply i)
          hcoord_mem hK₄ hcoord_mom v)
    ht

/-- **Conditioned decoupled bilinear-form Markov tail bound** against an independent random
matrix `B`. -/
theorem measureReal_bilinear_gt_le {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι₁] [Fintype ι₂]
    {p : ℕ} (hp : 1 ≤ p) {X : ι₁ → Ω → ℂ} {Y : ι₂ → Ω → ℂ} {B : Ω → ι₁ → ι₂ → ℂ}
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hX_indep : iIndepFun X P) (hX_meas : ∀ i, Measurable (X i))
    (hX_mem : ∀ i, MemLp (X i) ((2 * p : ℕ) : ℝ≥0∞) P) (hX_mean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hY_indep : iIndepFun Y P) (hY_meas : ∀ j, Measurable (Y j))
    (hY_mem : ∀ j, MemLp (Y j) ((2 * p : ℕ) : ℝ≥0∞) P) (hY_mean : ∀ j, ∫ ω, Y j ω ∂P = 0)
    {K : ℝ} (hK : 0 ≤ K)
    (hX_mom : ∀ i, ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P ≤ K)
    (hY_mom : ∀ j, ∫ ω, ‖Y j ω‖ ^ (2 * p) ∂P ≤ K)
    (hB_meas : Measurable B)
    (hXYB : IndepFun (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) B P)
    {t : ℝ} (ht : 0 < t) :
    P.real {ω | t * Real.sqrt (∑ i : ι₁, ∑ j : ι₂, ‖B ω i j‖ ^ 2) <
        ‖∑ i : ι₁, ∑ j : ι₂, star (X i ω) * B ω i j * Y j ω‖} ≤
      ((((2 * p : ℝ) ^ (2 * p)) * (1 + K) ^ p) ^ 2) / t ^ (2 * p) := by
  have hmX : Measurable (fun ω i ↦ X i ω) := Measurable.of_eval hX_meas
  have hmY : Measurable (fun ω j ↦ Y j ω) := Measurable.of_eval hY_meas
  have hmXY : Measurable (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) := hmX.prodMk hmY
  let μXY := P.map (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω))
  have _ : IsProbabilityMeasure μXY :=
    (Measure.isProbabilityMeasure_map_iff hmXY.aemeasurable).mpr inferInstance
  have hXY_coord : IndepFun (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.1)
      (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.2) μXY := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    have h1 : μXY.map (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ (q.1, q.2)) = μXY := Measure.map_id
    have h2 : μXY.map Prod.fst = P.map (fun ω i ↦ X i ω) := by
      rw [Measure.map_map measurable_fst hmXY]; rfl
    have h3 : μXY.map Prod.snd = P.map (fun ω j ↦ Y j ω) := by
      rw [Measure.map_map measurable_snd hmXY]; rfl
    rw [h1, h2, h3]
    exact (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hXY
  have hm_fst (i : ι₁) : Measurable (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hm_snd (j : ι₂) : Measurable (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hX_coord_indep : iIndepFun (fun i (q : (ι₁ → ℂ) × (ι₂ → ℂ)) ↦ q.1 i) μXY := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hm_fst i).aemeasurable)]
    have hmap1 : μXY.map (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ fun i ↦ q.1 i) =
        P.map (fun ω i ↦ X i ω) := by
      rw [Measure.map_map measurable_fst hmXY]; rfl
    have hmap2 (i : ι₁) : μXY.map (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.1 i) = P.map (X i) := by
      rw [Measure.map_map (hm_fst i) hmXY]; rfl
    simpa only [hmap1, hmap2] using
      (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_meas i).aemeasurable)).mp hX_indep
  have hY_coord_indep : iIndepFun (fun j (q : (ι₁ → ℂ) × (ι₂ → ℂ)) ↦ q.2 j) μXY := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hm_snd j).aemeasurable)]
    have hmap1 : μXY.map (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ fun j ↦ q.2 j) =
        P.map (fun ω j ↦ Y j ω) := by
      rw [Measure.map_map measurable_snd hmXY]; rfl
    have hmap2 (j : ι₂) : μXY.map (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.2 j) = P.map (Y j) := by
      rw [Measure.map_map (hm_snd j) hmXY]; rfl
    simpa only [hmap1, hmap2] using
      (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hY_meas j).aemeasurable)).mp hY_indep
  have hX_coord_mem (i : ι₁) :
      MemLp (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.1 i) ((2 * p : ℕ) : ℝ≥0∞) μXY :=
    (memLp_map_measure_iff (hm_fst i).aestronglyMeasurable hmXY.aemeasurable).mpr (hX_mem i)
  have hY_coord_mem (j : ι₂) :
      MemLp (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.2 j) ((2 * p : ℕ) : ℝ≥0∞) μXY :=
    (memLp_map_measure_iff (hm_snd j).aestronglyMeasurable hmXY.aemeasurable).mpr (hY_mem j)
  have hX_coord_mean (i : ι₁) : ∫ q : (ι₁ → ℂ) × (ι₂ → ℂ), q.1 i ∂μXY = 0 := by
    rw [integral_map hmXY.aemeasurable (hm_fst i).aestronglyMeasurable]
    exact hX_mean i
  have hY_coord_mean (j : ι₂) : ∫ q : (ι₁ → ℂ) × (ι₂ → ℂ), q.2 j ∂μXY = 0 := by
    rw [integral_map hmXY.aemeasurable (hm_snd j).aestronglyMeasurable]
    exact hY_mean j
  have hX_coord_mom (i : ι₁) : ∫ q : (ι₁ → ℂ) × (ι₂ → ℂ), ‖q.1 i‖ ^ (2 * p) ∂μXY ≤ K := by
    have hm : Measurable (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ ‖q.1 i‖ ^ (2 * p)) :=
      ((hm_fst i).norm).pow_const (2 * p)
    rw [integral_map hmXY.aemeasurable hm.aestronglyMeasurable]
    exact hX_mom i
  have hY_coord_mom (j : ι₂) : ∫ q : (ι₁ → ℂ) × (ι₂ → ℂ), ‖q.2 j‖ ^ (2 * p) ∂μXY ≤ K := by
    have hm : Measurable (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ ‖q.2 j‖ ^ (2 * p)) :=
      ((hm_snd j).norm).pow_const (2 * p)
    rw [integral_map hmXY.aemeasurable hm.aestronglyMeasurable]
    exact hY_mom j
  have hmem_pair (M : ι₁ → ι₂ → ℂ) (i : ι₁) (j : ι₂) :
      MemLp (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ star (q.1 i) * M i j * q.2 j)
        ((2 * p : ℕ) : ℝ≥0∞) μXY := by
    have hind : IndepFun (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ star (q.1 i) * M i j)
        (fun q : (ι₁ → ℂ) × (ι₂ → ℂ) ↦ q.2 j) μXY :=
      hXY_coord.comp (φ := fun x : ι₁ → ℂ ↦ star (x i) * M i j) (ψ := fun y : ι₂ → ℂ ↦ y j)
        ((Complex.continuous_conj.measurable.comp (measurable_pi_apply i)).mul measurable_const)
        (measurable_pi_apply j)
    exact memLp_mul_of_indepFun (by omega) hind
      ((Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hX_coord_mem i)).mul_const (M i j))
      (hY_coord_mem j)
  refine measureReal_gt_mul_of_fubini_moment hmXY hB_meas hXYB
    (f := fun (q : (ι₁ → ℂ) × (ι₂ → ℂ)) (M : ι₁ → ι₂ → ℂ) ↦
      ‖∑ i : ι₁, ∑ j : ι₂, star (q.1 i) * M i j * q.2 j‖)
    (s := fun (M : ι₁ → ι₂ → ℂ) ↦ Real.sqrt (∑ i : ι₁, ∑ j : ι₂, ‖M i j‖ ^ 2))
    (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((Complex.continuous_conj.measurable.comp
          ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))).mul
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd))).mul
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))).norm
    ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_pi_apply i)).norm.pow_const 2).sqrt)
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ Real.sqrt_nonneg _)
    (fun q M hM ↦ by
      have hsum0 : ∑ i : ι₁, ∑ j : ι₂, ‖M i j‖ ^ 2 = 0 :=
        (Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hM
      have hM0 (i : ι₁) (j : ι₂) : M i j = 0 := by
        have hi : ∑ j : ι₂, ‖M i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
        have hj0 : ‖M i j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
      have hzero_sum : ∑ i : ι₁, ∑ j : ι₂, star (q.1 i) * M i j * q.2 j = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hM0 i j]
      rw [hzero_sum, norm_zero])
    (by positivity)
    (fun M ↦ (memLp_finsetSum Finset.univ fun i _ ↦
      memLp_finsetSum Finset.univ fun j _ ↦ hmem_pair M i j).integrable_norm_pow')
    (fun M ↦ by
      have hsq : (Real.sqrt (∑ i : ι₁, ∑ j : ι₂, ‖M i j‖ ^ 2)) ^ (2 * p) =
          (∑ i : ι₁, ∑ j : ι₂, ‖M i j‖ ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hsq]
      exact integral_norm_bilinear_pow_two_mul_le hp hXY_coord hX_coord_indep
        hm_fst hX_coord_mem hX_coord_mean
        hY_coord_indep hm_snd hY_coord_mem hY_coord_mean hK hX_coord_mom hY_coord_mom M)
    ht

end ProbabilityTheory
