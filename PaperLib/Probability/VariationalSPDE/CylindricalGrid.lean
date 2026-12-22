module

public import PaperLib.Probability.VariationalSPDE.Solution

import TauCeti.Data.Finset.Sort

/-!
# Cylindrical Elementary Integrand Grid Refinement and Martingale Structure

This module provides countable Hilbert-basis utilities, finite-rank Hilbert–Schmidt algebra,
common grid refinement, exact difference Itô isometry, and continuous-time martingale structure
for elementary cylindrical integrands.

## Main declarations

* `ProbabilityTheory.countable_of_hilbertBasis`, `ProbabilityTheory.exists_finset_exhaustion`,
  `ProbabilityTheory.clm_eq_of_hilbertBasis`, `ProbabilityTheory.finiteRank_apply_hilbertBasis`,
  `ProbabilityTheory.isHilbertSchmidt_finiteRank`,
  `ProbabilityTheory.isHilbertSchmidt_hsStepApprox`,
  `ProbabilityTheory.hilbertSchmidtNorm_sq_sub_le_two_mul`:
  countable Hilbert-basis and finite-rank Hilbert–Schmidt helpers.
* `ProbabilityTheory.exists_refined_cylindricalElem`,
  `ProbabilityTheory.integral_norm_sq_cylindricalElemIntegral_sub_eq`,
  `ProbabilityTheory.memLp_cylindricalElemIntegral_min`,
  `ProbabilityTheory.martingale_cylindricalElemIntegral_min`:
  common grid refinement, exact difference Itô isometry, and martingale property for elementary
  cylindrical integrals.
* `ProbabilityTheory.hs_norm_sq_isStronglyProgressiveOn`:
  strong progressiveness of the squared Hilbert–Schmidt norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Countable Hilbert basis helpers and finite-rank Hilbert–Schmidt algebra -/

section BasisHelpers

variable {κ U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace U] in
/-- Any Hilbert basis of a separable real inner product space has a countable index type. -/
theorem countable_of_hilbertBasis [TopologicalSpace.SeparableSpace U]
    (e : HilbertBasis κ ℝ U) : Countable κ :=
  Pairwise.countable_of_isOpen_disjoint (s := fun k : κ ↦ Metric.ball (e k) (1 / 2))
    (fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
      have hsq : ‖e i - e j‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]; ring
      have hlt : ‖e i - e j‖ < 1 := by
        rw [← dist_eq_norm]
        linarith [dist_triangle_left (e i) (e j) x, Metric.mem_ball.mp hxi, Metric.mem_ball.mp hxj]
      nlinarith [norm_nonneg (e i - e j)])
    (fun _ ↦ Metric.isOpen_ball) (fun _ ↦ Metric.nonempty_ball.mpr (by norm_num))

/-- Any countable type admits a monotone exhaustion by finite subsets. -/
theorem exists_finset_exhaustion (α : Type*) [Countable α] :
    ∃ F : ℕ → Finset α, Monotone F ∧ ∀ a : α, ∃ m : ℕ, a ∈ F m := by
  classical
  by_cases hne : Nonempty α
  · obtain ⟨f, hf⟩ := exists_surjective_nat α
    refine ⟨fun m ↦ (Finset.range m).image f, fun m n hmn ↦
      Finset.image_subset_image (Finset.range_mono hmn), fun a ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hf a
    exact ⟨k + 1, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩
  · refine ⟨fun _ ↦ ∅, monotone_const, fun a ↦ absurd ⟨a⟩ hne⟩

omit [CompleteSpace U] [CompleteSpace H] in
/-- Two bounded linear operators agreeing on every element of a Hilbert basis are equal. -/
theorem clm_eq_of_hilbertBasis (e : HilbertBasis κ ℝ U) {S T : U →L[ℝ] H}
    (h : ∀ k : κ, S (e k) = T (e k)) : S = T := by
  ext u
  have hS : HasSum (fun k ↦ e.repr u k • S (e k)) (S u) := by
    simpa [map_smul] using (e.hasSum_repr u).mapL S
  have hT : HasSum (fun k ↦ e.repr u k • T (e k)) (T u) := by
    simpa [map_smul] using (e.hasSum_repr u).mapL T
  exact hS.unique (by simpa [h] using hT)

omit [CompleteSpace U] [CompleteSpace H] in
/-- Evaluation of a finite-rank operator built from a Hilbert basis on a basis vector. -/
theorem finiteRank_apply_hilbertBasis [DecidableEq κ] (e : HilbertBasis κ ℝ U)
    (F : Finset κ) (v : κ → H) (j : κ) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)) (e j) = if j ∈ F then v j else 0 := by
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have horth (k : κ) : ⟪e k, e j⟫_ℝ = if k = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal k j
  simp_rw [horth]
  by_cases hj : j ∈ F
  · rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (fun h ↦ absurd hj h)]; simp [hj]
  · rw [Finset.sum_eq_zero fun k hk ↦ by simp [show k ≠ j from fun h ↦ hj (h ▸ hk)]]; simp [hj]

/-- Every finite-rank operator built from a Hilbert basis is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_finiteRank (e : HilbertBasis κ ℝ U) (F : Finset κ) (v : κ → H) :
    (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)).IsHilbertSchmidt := by
  let _ := ‹CompleteSpace H›
  classical
  let T : U →L[ℝ] H := ∑ k ∈ F, (innerSL ℝ (e k)).smulRight (v k)
  rw [T.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top e,
    ContinuousLinearMap.hilbertSchmidtEnergy_def]
  have hTe (j : κ) : T (e j) = if j ∈ F then v j else 0 := finiteRank_apply_hilbertBasis e F v j
  have htsum : (∑' j : κ, ‖T (e j)‖ₑ ^ 2) = ∑ j ∈ F, ‖v j‖ₑ ^ 2 := by
    rw [tsum_eq_sum (s := F) fun j hj ↦ by simp [hTe j, hj]]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [hTe j, hj]
  rw [htsum]
  exact ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top

/-- Every elementary step approximation `hsStepApprox` takes Hilbert–Schmidt values. -/
theorem isHilbertSchmidt_hsStepApprox {Ω : Type*} (e : HilbertBasis κ ℝ U) (F : Finset κ)
    (τ : ℕ → ℝ≥0) (Ψ : ℕ → Ω → (U →L[ℝ] H)) (n : ℕ) (s : ℝ) (ω : Ω) :
    (hsStepApprox e F τ Ψ n s ω).IsHilbertSchmidt := by
  rw [hsStepApprox_def]
  refine ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun i _ ↦ ?_
  by_cases hs : s ∈ Set.Ioc (τ i : ℝ) (τ (i + 1) : ℝ)
  · rw [Set.indicator_of_mem hs]
    exact isHilbertSchmidt_finiteRank e F (fun k ↦ Ψ i ω (e k))
  · rw [Set.indicator_of_notMem hs]
    exact ContinuousLinearMap.isHilbertSchmidt_zero

/-- Triangle-squared inequality for the Hilbert–Schmidt norm of a difference. -/
theorem hilbertSchmidtNorm_sq_sub_le_two_mul {S T : U →L[ℝ] H}
    (hS : S.IsHilbertSchmidt) (hT : T.IsHilbertSchmidt) :
    (S - T).hilbertSchmidtNorm ^ 2 ≤
      2 * S.hilbertSchmidtNorm ^ 2 + 2 * T.hilbertSchmidtNorm ^ 2 := by
  let _ := ‹CompleteSpace H›
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ U
  rw [← (hS.sub hT).tsum_norm_sq_apply b, ← hS.tsum_norm_sq_apply b, ← hT.tsum_norm_sq_apply b,
    ← tsum_mul_left, ← tsum_mul_left,
    ← ((hS.summable_norm_sq_apply b).mul_left 2).tsum_add
      ((hT.summable_norm_sq_apply b).mul_left 2)]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ((hS.sub hT).summable_norm_sq_apply b)
    (((hS.summable_norm_sq_apply b).mul_left 2).add ((hT.summable_norm_sq_apply b).mul_left 2))
  simp only [sub_apply]
  have := norm_sub_le (S (b k)) (T (b k))
  nlinarith [norm_nonneg (S (b k) - T (b k)), sq_nonneg (‖S (b k)‖ - ‖T (b k)‖)]

end BasisHelpers

/-! ### Common grid refinement and exact difference Itô isometry for elementary integrands -/

section ElementaryRefinement

variable {Ω κ U H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}

omit [CompleteSpace U] [CompleteSpace H] in
/-- Re-express an elementary cylindrical integrand on a finer strictly increasing time grid
and larger finite basis subset without changing either `hsStepApprox` or
`cylindricalElemIntegral`. -/
theorem exists_refined_cylindricalElem (e : HilbertBasis κ ℝ U)
    {n₁ : ℕ} {F₁ F : Finset κ} {τ₁ : ℕ → ℝ≥0} {Ψ₁ : ℕ → Ω → (U →L[ℝ] H)}
    (hF : F₁ ⊆ F) (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁))
    (hΨm : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    {n : ℕ} {τ : ℕ → ℝ≥0} (hτ : StrictMonoOn τ (Set.Iic n))
    (hsub : ∀ i ≤ n₁, ∃ j ≤ n, τ j = τ₁ i) :
    ∃ Ψ' : ℕ → Ω → (U →L[ℝ] H),
      (∀ j < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ j)] (fun ω ↦ Ψ' j ω (e k))) ∧
      (∀ j < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ' j ω (e k)) 2 P) ∧
      (∀ s ω, hsStepApprox e F τ Ψ' n s ω = hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω) ∧
      (∀ t ω, cylindricalElemIntegral e β (fun j ↦ min (τ j) t) Ψ' F n ω =
        cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω) := by
  classical
  let proj (i : ℕ) (ω : Ω) : U →L[ℝ] H :=
    ∑ k ∈ F₁, (innerSL ℝ (e k)).smulRight (Ψ₁ i ω (e k))
  let Ψ' (j : ℕ) (ω : Ω) : U →L[ℝ] H :=
    ∑ i ∈ Finset.range n₁, if τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1) then proj i ω else 0
  have hΨ'_eval (j : ℕ) (ω : Ω) (k : κ) :
      Ψ' j ω (e k) = ∑ i ∈ Finset.range n₁,
        if τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1) then (if k ∈ F₁ then Ψ₁ i ω (e k) else 0)
        else 0 := by
    simp only [Ψ', FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)
    · simp only [h, and_self, ↓reduceIte, proj]
      exact finiteRank_apply_hilbertBasis e F₁ (fun l ↦ Ψ₁ i ω (e l)) k
    · simp only [h, ↓reduceIte, zero_apply]
  refine ⟨Ψ', ?_, ?_, ?_, ?_⟩
  · intro j _ k _
    simp_rw [hΨ'_eval]
    refine Finset.stronglyMeasurable_fun_sum (Finset.range n₁) fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hcond : τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)
    · by_cases hk : k ∈ F₁
      · simp only [hcond, and_self, ↓reduceIte, hk]
        exact (hΨm i hi' k hk).mono (ℱ.mono hcond.1)
      · simp only [hcond, and_self, ↓reduceIte, hk]
        exact stronglyMeasurable_zero
    · simp only [hcond, ↓reduceIte]
      exact stronglyMeasurable_zero
  · intro j _ k _
    simp_rw [hΨ'_eval]
    refine memLp_finsetSum (Finset.range n₁) fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hcond : τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)
    · by_cases hk : k ∈ F₁
      · simp only [hcond, and_self, ↓reduceIte, hk]
        exact hΨ₂ i hi' k hk
      · simp only [hcond, and_self, ↓reduceIte, hk]
        exact MemLp.zero
    · simp only [hcond, ↓reduceIte]
      exact MemLp.zero
  · intro s ω
    have hproj_eq (j : ℕ) :
        (∑ k ∈ F, (innerSL ℝ (e k)).smulRight (Ψ' j ω (e k))) = Ψ' j ω := by
      refine clm_eq_of_hilbertBasis e fun k ↦ ?_
      rw [finiteRank_apply_hilbertBasis, hΨ'_eval]
      by_cases hk : k ∈ F
      · simp only [hk, ↓reduceIte]
      · have hk1 : k ∉ F₁ := fun h ↦ hk (hF h)
        simp only [hk, hk1, ↓reduceIte, ite_self, Finset.sum_const_zero]
    rw [hsStepApprox_def, hsStepApprox_def]
    simp_rw [hproj_eq]
    have hdisj_Ioc (j : ℕ) (hj : j < n) (hs : s ∈ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ))
        (i : ℕ) (hi : i < n₁) :
        (τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)) ↔ s ∈ Set.Ioc (τ₁ i : ℝ) (τ₁ (i + 1) : ℝ) := by
      obtain ⟨a, ha, hτa⟩ := hsub i hi.le
      obtain ⟨b, hb, hτb⟩ := hsub (i + 1) (Nat.succ_le_of_lt hi)
      rw [← hτa, ← hτb]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(NNReal.coe_le_coe.mpr h1).trans_lt hs.1, hs.2.trans (NNReal.coe_le_coe.mpr h2)⟩
      · rintro ⟨h1, h2⟩
        have haj : a ≤ j := by
          by_contra hlt
          have hja : j + 1 ≤ a := by omega
          have hle : τ (j + 1) ≤ τ a := hτ.monotoneOn (Nat.succ_le_of_lt hj) ha hja
          exact h1.not_ge (hs.2.trans (NNReal.coe_le_coe.mpr hle))
        have hjb : j + 1 ≤ b := by
          by_contra hlt
          have hbj : b ≤ j := by omega
          have hle : τ b ≤ τ j := hτ.monotoneOn hb hj.le hbj
          exact hs.1.not_ge ((NNReal.coe_le_coe.mpr hle).trans' h2)
        exact ⟨hτ.monotoneOn ha hj.le haj, hτ.monotoneOn (Nat.succ_le_of_lt hj) hb hjb⟩
    by_cases hmem : ∃ j ∈ Finset.range n, s ∈ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ)
    · obtain ⟨j₀, hj₀, hsj₀⟩ := hmem
      have hj₀' := Finset.mem_range.mp hj₀
      have huniq : ∀ j ∈ Finset.range n, j ≠ j₀ →
          s ∉ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ) := fun j hj hne hsj ↦ by
        have hj' := Finset.mem_range.mp hj
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hle : τ (j + 1) ≤ τ j₀ :=
            hτ.monotoneOn (Nat.succ_le_of_lt hj') hj₀'.le (Nat.succ_le_of_lt hlt)
          exact hsj₀.1.not_ge (hsj.2.trans (NNReal.coe_le_coe.mpr hle))
        · have hle : τ (j₀ + 1) ≤ τ j :=
            hτ.monotoneOn (Nat.succ_le_of_lt hj₀') hj'.le (Nat.succ_le_of_lt hlt)
          exact hsj.1.not_ge (hsj₀.2.trans (NNReal.coe_le_coe.mpr hle))
      rw [Finset.sum_eq_single j₀
        (fun j hj hne ↦ Set.indicator_of_notMem (huniq j hj hne) _)
        (fun h ↦ absurd hj₀ h), Set.indicator_of_mem hsj₀]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_range.mp hi
      by_cases hsi : s ∈ Set.Ioc (τ₁ i : ℝ) (τ₁ (i + 1) : ℝ)
      · have hcond := (hdisj_Ioc j₀ hj₀' hsj₀ i hi').mpr hsi
        simp only [Set.indicator_of_mem hsi, hcond, and_self, ↓reduceIte, proj]
      · have hcond : ¬ (τ₁ i ≤ τ j₀ ∧ τ (j₀ + 1) ≤ τ₁ (i + 1)) :=
          mt (hdisj_Ioc j₀ hj₀' hsj₀ i hi').mp hsi
        simp only [Set.indicator_of_notMem hsi, hcond, ↓reduceIte]
    · push Not at hmem
      rw [Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hmem j hj) _]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (fun hsi ↦ ?_) _
      have hi' := Finset.mem_range.mp hi
      obtain ⟨a, ha, hτa⟩ := hsub i hi'.le
      obtain ⟨b, hb, hτb⟩ := hsub (i + 1) (Nat.succ_le_of_lt hi')
      rw [← hτa, ← hτb] at hsi
      have h0 : τ 0 ≤ τ a := hτ.monotoneOn (Nat.zero_le n) ha (Nat.zero_le a)
      have hn : τ b ≤ τ n := hτ.monotoneOn hb Set.self_mem_Iic hb
      have hmem_tot : s ∈ Set.Ioc (τ 0 : ℝ) (τ n : ℝ) :=
        ⟨(NNReal.coe_le_coe.mpr h0).trans_lt hsi.1, hsi.2.trans (NNReal.coe_le_coe.mpr hn)⟩
      have hex : ∃ j < n, s ∈ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ) := by
        have hstep : ∀ m ≤ n, s ∈ Set.Ioc (τ 0 : ℝ) (τ m : ℝ) →
            ∃ j < m, s ∈ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ) := by
          intro m
          induction m with
          | zero => intro _ h; exact absurd (h.1.trans_le h.2) (lt_irrefl _)
          | succ m ih =>
            intro hm hsm
            by_cases hle : s ≤ (τ m : ℝ)
            · obtain ⟨j, hjm, hj⟩ := ih (Nat.le_of_succ_le hm) ⟨hsm.1, hle⟩
              exact ⟨j, hjm.trans (Nat.lt_succ_self m), hj⟩
            · exact ⟨m, Nat.lt_succ_self m, lt_of_not_ge hle, hsm.2⟩
        exact hstep n le_rfl hmem_tot
      obtain ⟨j, hj, hsj⟩ := hex
      exact hmem j (Finset.mem_range.mpr hj) hsj
  · intro t ω
    simp only [cylindricalElemIntegral_apply]
    have hstep_sum (j : ℕ) :
        ∑ k ∈ F, (β k (min (τ (j + 1)) t) ω - β k (min (τ j) t) ω) • Ψ' j ω (e k) =
          ∑ i ∈ Finset.range n₁,
            if τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1) then
              ∑ k ∈ F₁, (β k (min (τ (j + 1)) t) ω - β k (min (τ j) t) ω) • Ψ₁ i ω (e k)
            else 0 := by
      simp_rw [hΨ'_eval, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hcond : τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)
      · simp only [hcond, and_self, ↓reduceIte]
        rw [← Finset.sum_subset hF fun k _ hk ↦ by simp [hk]]
        exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
      · simp [hcond]
    simp_rw [hstep_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    obtain ⟨a, ha, hτa⟩ := hsub i hi'.le
    obtain ⟨b, hb, hτb⟩ := hsub (i + 1) (Nat.succ_le_of_lt hi')
    have hab : a ≤ b := by
      by_contra hlt
      have hba : b < a := Nat.lt_of_not_ge hlt
      have hstrict : τ b < τ a := hτ hb ha hba
      have hmono : τ₁ i ≤ τ₁ (i + 1) :=
        hτ₁ (Set.mem_Iic.mpr hi'.le) (Set.mem_Iic.mpr (Nat.succ_le_of_lt hi')) (Nat.le_succ i)
      exact hstrict.not_ge (by rwa [hτa, hτb])
    have hcond_iff (j : ℕ) (hj : j < n) :
        (τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1)) ↔ a ≤ j ∧ j < b := by
      rw [← hτa, ← hτb]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hτ.le_iff_le ha hj.le).mp h1,
          Nat.lt_of_succ_le ((hτ.le_iff_le (Nat.succ_le_of_lt hj) hb).mp h2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hτ.monotoneOn ha hj.le h1,
          hτ.monotoneOn (Nat.succ_le_of_lt hj) hb (Nat.succ_le_of_lt h2)⟩
    have hfilter :
        (∑ j ∈ Finset.range n,
          if τ₁ i ≤ τ j ∧ τ (j + 1) ≤ τ₁ (i + 1) then
            ∑ k ∈ F₁, (β k (min (τ (j + 1)) t) ω - β k (min (τ j) t) ω) • Ψ₁ i ω (e k)
          else 0) =
          ∑ j ∈ Finset.Ico a b,
            ∑ k ∈ F₁, (β k (min (τ (j + 1)) t) ω - β k (min (τ j) t) ω) • Ψ₁ i ω (e k) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hj, hcond⟩; exact (hcond_iff j hj).mp hcond
      · rintro ⟨haj, hjb⟩
        have hj : j < n := lt_of_lt_of_le hjb hb
        exact ⟨hj, (hcond_iff j hj).mpr ⟨haj, hjb⟩⟩
    rw [hfilter, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_smul, Finset.sum_Ico_sub (fun j ↦ β k (min (τ j) t) ω) hab, hτa, hτb]

/-- Exact $L^2$ Itô isometry for the difference of two elementary cylindrical integrals on
arbitrary grids and finite basis subsets. -/
theorem integral_norm_sq_cylindricalElemIntegral_sub_eq
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {n₁ n₂ : ℕ} {F₁ F₂ : Finset κ} {τ₁ τ₂ : ℕ → ℝ≥0}
    {Ψ₁ Ψ₂ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ₁ : MonotoneOn τ₁ (Set.Iic n₁)) (hτ₂ : MonotoneOn τ₂ (Set.Iic n₂))
    (hΨ₁m : ∀ i < n₁, ∀ k ∈ F₁, StronglyMeasurable[ℱ (τ₁ i)] (fun ω ↦ Ψ₁ i ω (e k)))
    (hΨ₁₂ : ∀ i < n₁, ∀ k ∈ F₁, MemLp (fun ω ↦ Ψ₁ i ω (e k)) 2 P)
    (hΨ₂m : ∀ i < n₂, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)))
    (hΨ₂₂ : ∀ i < n₂, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P)
    (t : ℝ≥0) :
    ∫ ω, ‖cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω -
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω‖ ^ 2 ∂P =
      ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2)
        ∂P := by
  classical
  let d : Finset ℝ≥0 :=
    insert 0 (((Finset.range (n₁ + 1)).image τ₁) ∪ ((Finset.range (n₂ + 1)).image τ₂))
  obtain ⟨τ, -, hτ, -, himg, -, -⟩ :=
    d.exists_strictMonoOn_Iic_surj ⟨0, Finset.mem_insert_self _ _⟩
  let n : ℕ := d.card - 1
  let F : Finset κ := F₁ ∪ F₂
  have hsub₁ (i : ℕ) (hi : i ≤ n₁) : ∃ j ≤ n, τ j = τ₁ i := by
    have hmem : τ₁ i ∈ τ '' Set.Iic n := by
      rw [himg]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image_of_mem τ₁ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))))
    obtain ⟨j, hj, heq⟩ := hmem
    exact ⟨j, hj, heq⟩
  have hsub₂ (i : ℕ) (hi : i ≤ n₂) : ∃ j ≤ n, τ j = τ₂ i := by
    have hmem : τ₂ i ∈ τ '' Set.Iic n := by
      rw [himg]
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image_of_mem τ₂ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))))
    obtain ⟨j, hj, heq⟩ := hmem
    exact ⟨j, hj, heq⟩
  obtain ⟨Ψ₁', hΨ₁'m, hΨ₁'₂, hstep₁, helem₁⟩ :=
    exists_refined_cylindricalElem (ℱ := ℱ) (P := P) (β := β) e Finset.subset_union_left
      hτ₁ hΨ₁m hΨ₁₂ hτ hsub₁
  obtain ⟨Ψ₂', hΨ₂'m, hΨ₂'₂, hstep₂, helem₂⟩ :=
    exists_refined_cylindricalElem (ℱ := ℱ) (P := P) (β := β) e Finset.subset_union_right
      hτ₂ hΨ₂m hΨ₂₂ hτ hsub₂
  let Ψd : ℕ → Ω → (U →L[ℝ] H) := fun j ω ↦ Ψ₁' j ω - Ψ₂' j ω
  have hΨdm (j : ℕ) (hj : j < n) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ j)] (fun ω ↦ Ψd j ω (e k)) :=
    (hΨ₁'m j hj k hk).sub (hΨ₂'m j hj k hk)
  have hΨd₂ (j : ℕ) (hj : j < n) (k : κ) (hk : k ∈ F) :
      MemLp (fun ω ↦ Ψd j ω (e k)) 2 P :=
    (hΨ₁'₂ j hj k hk).sub (hΨ₂'₂ j hj k hk)
  have hstep_sub (s : ℝ) (ω : Ω) :
      hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω =
        hsStepApprox e F τ Ψd n s ω := by
    rw [← hstep₁, ← hstep₂, hsStepApprox_def, hsStepApprox_def, hsStepApprox_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hs : s ∈ Set.Ioc (τ j : ℝ) (τ (j + 1) : ℝ)
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, Set.indicator_of_mem hs,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext u; simp [Ψd, smul_sub]
    · simp [Set.indicator_of_notMem hs]
  have helem_sub (ω : Ω) :
      cylindricalElemIntegral e β (fun i ↦ min (τ₁ i) t) Ψ₁ F₁ n₁ ω -
        cylindricalElemIntegral e β (fun i ↦ min (τ₂ i) t) Ψ₂ F₂ n₂ ω =
        cylindricalElemIntegral e β (fun j ↦ min (τ j) t) Ψd F n ω := by
    rw [← helem₁, ← helem₂]
    exact (congrFun (cylindricalElemIntegral_sub (e := e) (β := β) (τ := fun j ↦ min (τ j) t)
      Ψ₁' Ψ₂' F n) ω).symm
  have hrhs_eq :
      (∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2)
        ∂P) =
      ∫ ω, (∑ j ∈ Finset.range n,
          ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) * ∑ k ∈ F, ‖Ψd j ω (e k)‖ ^ 2) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    have h1 : (∫ s in Set.Icc (0 : ℝ) t,
        (hsStepApprox e F₁ τ₁ Ψ₁ n₁ s ω - hsStepApprox e F₂ τ₂ Ψ₂ n₂ s ω).hilbertSchmidtNorm ^ 2) =
        ∫ s in Set.Icc (0 : ℝ) t, (hsStepApprox e F τ Ψd n s ω).hilbertSchmidtNorm ^ 2 := by
      simp_rw [hstep_sub]
    exact h1.trans (integral_hilbertSchmidtNorm_sq_hsStepApprox e F hτ.monotoneOn Ψd t ω)
  rw [hrhs_eq]
  simp_rw [helem_sub]
  let τ' (j : ℕ) : ℝ≥0 := min (τ j) t
  let Ψ' (j : ℕ) (ω : Ω) : U →L[ℝ] H := if τ j ≤ t then Ψd j ω else 0
  have hτ' : MonotoneOn τ' (Set.Iic n) :=
    fun i hi j hj hij ↦ min_le_min_right t (hτ.monotoneOn hi hj hij)
  have hτ'_gt {j : ℕ} (hj : j < n) (hle : ¬ τ j ≤ t) : τ' j = t ∧ τ' (j + 1) = t := by
    have hgt : t ≤ τ j := le_of_not_ge hle
    exact ⟨min_eq_right hgt, min_eq_right (hgt.trans (hτ.monotoneOn hj.le
      (Nat.succ_le_of_lt hj) (Nat.le_succ j)))⟩
  have hΨ'm (j : ℕ) (hj : j < n) (k : κ) (hk : k ∈ F) :
      StronglyMeasurable[ℱ (τ' j)] (fun ω ↦ Ψ' j ω (e k)) := by
    by_cases hle : τ j ≤ t
    · rw [show τ' j = τ j from min_eq_left hle]; simpa [Ψ', hle] using hΨdm j hj k hk
    · simp only [Ψ', hle, ↓reduceIte, zero_apply]
      exact stronglyMeasurable_zero
  have hΨ'₂ (j : ℕ) (hj : j < n) (k : κ) (hk : k ∈ F) : MemLp (fun ω ↦ Ψ' j ω (e k)) 2 P := by
    by_cases hle : τ j ≤ t
    · simpa [Ψ', hle] using hΨd₂ j hj k hk
    · simp [Ψ', hle]
  have heq_elem (ω : Ω) :
      cylindricalElemIntegral e β τ' Ψd F n ω = cylindricalElemIntegral e β τ' Ψ' F n ω := by
    simp only [cylindricalElemIntegral_apply]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : τ j ≤ t
    · simp [Ψ', hle]
    · obtain ⟨h0, h1⟩ := hτ'_gt (Finset.mem_range.mp hj) hle; simp [h0, h1]
  have hint_sum :
      ∫ ω, (∑ j ∈ Finset.range n,
          ((min (τ (j + 1)) t : ℝ) - (min (τ j) t : ℝ)) * ∑ k ∈ F, ‖Ψd j ω (e k)‖ ^ 2) ∂P =
        ∑ j ∈ Finset.range n,
          ((τ' (j + 1) : ℝ) - (τ' j : ℝ)) * ∫ ω, (∑ k ∈ F, ‖Ψ' j ω (e k)‖ ^ 2) ∂P := by
    rw [integral_finsetSum (Finset.range n) fun j hj ↦
      (integrable_finsetSum F fun k hk ↦
        (hΨd₂ j (Finset.mem_range.mp hj) k hk).norm.integrable_sq).const_mul _]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_const_mul]
    by_cases hle : τ j ≤ t
    · simp [Ψ', τ', hle]
    · obtain ⟨h0, h1⟩ := hτ'_gt (Finset.mem_range.mp hj) hle
      rw [← NNReal.coe_min, ← NNReal.coe_min]
      change ((τ' (j + 1) : ℝ) - (τ' j : ℝ)) * _ = _
      simp [h0, h1]
  rw [hint_sum, ← hβ.integral_norm_sq_cylindricalElemIntegral e hτ' hΨ'm hΨ'₂]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [heq_elem ω])

omit [CompleteSpace U] [CompleteSpace H] in
/-- Each stopped elementary cylindrical integral belongs to `L²(P)`. -/
theorem memLp_cylindricalElemIntegral_min
    (hβ : IsCylindricalPreBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) (t : ℝ≥0) :
    MemLp (fun ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) 2 P := by
  let τ' (i : ℕ) : ℝ≥0 := min (τ i) t
  let Ψ' (i : ℕ) (ω : Ω) : U →L[ℝ] H := if τ i ≤ t then Ψ i ω else 0
  have hτ' : MonotoneOn τ' (Set.Iic n) := fun i hi j hj hij ↦ min_le_min_right t (hτ hi hj hij)
  have hmem := hβ.memLp_cylindricalElemIntegral e hτ' (F := F) (Φ := Ψ')
    (fun i hi k hk ↦ by
      by_cases hle : τ i ≤ t
      · rw [show τ' i = τ i from min_eq_left hle]; simpa [Ψ', hle] using hΨm i hi k hk
      · simp only [Ψ', hle, ↓reduceIte, zero_apply]
        exact stronglyMeasurable_zero)
    (fun i hi k hk ↦ by
      by_cases hle : τ i ≤ t
      · simpa [Ψ', hle] using hΨ₂ i hi k hk
      · simp [Ψ', hle])
  have heq : (fun ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) =
      cylindricalElemIntegral e β τ' Ψ' F n := by
    ext ω; simp only [cylindricalElemIntegral_apply]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hle : τ i ≤ t
    · simp [Ψ', τ', hle]
    · have hgt : t ≤ τ i := le_of_not_ge hle
      have hgt1 : t ≤ τ (i + 1) :=
        hgt.trans (hτ hi'.le (Nat.succ_le_of_lt hi') (Nat.le_succ i))
      simp [τ', min_eq_right hgt, min_eq_right hgt1]
  exact heq ▸ hmem

omit [CompleteSpace U] in
/-- The time-indexed elementary cylindrical integral process is an `ℱ`-martingale. -/
theorem martingale_cylindricalElemIntegral_min
    (hβ : IsNormalCylindricalBrownian ℱ β P) (e : HilbertBasis κ ℝ U)
    {n : ℕ} {F : Finset κ} {τ : ℕ → ℝ≥0} {Ψ : ℕ → Ω → (U →L[ℝ] H)}
    (hτ : MonotoneOn τ (Set.Iic n))
    (hΨm : ∀ i < n, ∀ k ∈ F, StronglyMeasurable[ℱ (τ i)] (fun ω ↦ Ψ i ω (e k)))
    (hΨ₂ : ∀ i < n, ∀ k ∈ F, MemLp (fun ω ↦ Ψ i ω (e k)) 2 P) :
    Martingale (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) ℱ P := by
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hadapt : StronglyAdapted ℱ
      (fun t ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) := fun t ↦ by
    simp only [cylindricalElemIntegral_def]
    refine Finset.stronglyMeasurable_fun_sum (Finset.range n) fun i hi ↦
      Finset.stronglyMeasurable_fun_sum F fun k hk ↦ ?_
    have hi' := Finset.mem_range.mp hi
    by_cases hle : τ i ≤ t
    · have hmβ : StronglyMeasurable[ℱ t]
          (fun ω ↦ β k (min (τ (i + 1)) t) ω - β k (min (τ i) t) ω) :=
        ((hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono
          (ℱ.mono (min_le_right _ _))).sub
          ((hβ.isCylindricalPreBrownian.stronglyAdapted k _).mono (ℱ.mono (min_le_right _ _)))
      exact hmβ.smul ((hΨm i hi' k hk).mono (ℱ.mono hle))
    · have hgt : t ≤ τ i := le_of_not_ge hle
      have hgt1 : t ≤ τ (i + 1) :=
        hgt.trans (hτ hi'.le (Nat.succ_le_of_lt hi') (Nat.le_succ i))
      simp only [min_eq_right hgt, min_eq_right hgt1, sub_self, zero_smul]
      exact stronglyMeasurable_zero
  refine ⟨hadapt, fun {s t} hst ↦ ?_⟩
  have hint_t : Integrable (fun ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω) P :=
    (memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e hτ hΨm hΨ₂ t).integrable
      one_le_two
  have hint_s : Integrable (fun ω ↦ cylindricalElemIntegral e β (fun i ↦ min (τ i) s) Ψ F n ω) P :=
    (memLp_cylindricalElemIntegral_min hβ.isCylindricalPreBrownian e hτ hΨm hΨ₂ s).integrable
      one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) hint_t
    (fun A _ _ ↦ hint_s.integrableOn) ?_ (hadapt s).aestronglyMeasurable).symm
  intro A hAs _
  have hdiff_zero : ∫ ω in A,
      (cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω -
        cylindricalElemIntegral e β (fun i ↦ min (τ i) s) Ψ F n ω) ∂P = 0 := by
    have hrewrite (ω : Ω) :
        cylindricalElemIntegral e β (fun i ↦ min (τ i) t) Ψ F n ω -
          cylindricalElemIntegral e β (fun i ↦ min (τ i) s) Ψ F n ω =
          ∑ i ∈ Finset.range n, ∑ k ∈ F,
            (β k (max s (min (τ (i + 1)) t)) ω - β k (max s (min (τ i) t)) ω) • Ψ i ω (e k) := by
      simp only [cylindricalElemIntegral_apply, ← Finset.sum_sub_distrib, ← sub_smul]
      refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hi' := Finset.mem_range.mp hi
      have hstep : τ i ≤ τ (i + 1) := hτ hi'.le (Nat.succ_le_of_lt hi') (Nat.le_succ i)
      congr 1
      rcases le_total (τ (i + 1)) s with h1 | h1
      · have h0 : τ i ≤ s := hstep.trans h1
        simp [min_eq_left (h1.trans hst), min_eq_left (h0.trans hst),
          min_eq_left h1, min_eq_left h0, max_eq_left h1, max_eq_left h0]
      · rcases le_total (τ i) s with h0 | h0
        · simp [min_eq_left (h0.trans hst), min_eq_left h0, min_eq_right h1,
            max_eq_left h0, max_eq_right (le_min h1 hst)]
        · simp [min_eq_right h0, min_eq_right h1,
            max_eq_right (le_min h0 hst), max_eq_right (le_min h1 hst)]
    simp_rw [hrewrite]
    have hterm_int (i : ℕ) (hi : i < n) (k : κ) (hk : k ∈ F) :
        Integrable (fun ω ↦ (β k (max s (min (τ (i + 1)) t)) ω -
            β k (max s (min (τ i) t)) ω) • Ψ i ω (e k)) P := by
      have hstep : τ i ≤ τ (i + 1) := hτ hi.le (Nat.succ_le_of_lt hi) (Nat.le_succ i)
      by_cases hle : τ i ≤ t
      · have hle' : τ i ≤ max s (min (τ i) t) :=
          (min_eq_left hle).symm.trans_le (le_max_right s _)
        exact (hβ.isCylindricalPreBrownian.memLp_smul_sub k
          (max_le_max_left s (min_le_min_right t hstep))
          ((hΨm i hi k hk).mono (ℱ.mono hle')) (hΨ₂ i hi k hk)).integrable one_le_two
      · have hgt : t ≤ τ i := le_of_not_ge hle
        have hgt1 : t ≤ τ (i + 1) := hgt.trans hstep
        simp [min_eq_right hgt, min_eq_right hgt1]
    rw [integral_finsetSum (Finset.range n) fun i hi ↦
      integrable_finsetSum F fun k hk ↦ (hterm_int i (Finset.mem_range.mp hi) k hk).integrableOn]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    rw [integral_finsetSum F fun k hk ↦ (hterm_int i hi' k hk).integrableOn]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hstep : τ i ≤ τ (i + 1) := hτ hi'.le (Nat.succ_le_of_lt hi') (Nat.le_succ i)
    by_cases hle : τ i ≤ t
    · have hle' : τ i ≤ max s (min (τ i) t) :=
        (min_eq_left hle).symm.trans_le (le_max_right s _)
      exact hβ.isCylindricalPreBrownian.setIntegral_smul_sub_eq_zero k
        (max_le_max_left s (min_le_min_right t hstep))
        ((hΨm i hi' k hk).mono (ℱ.mono hle')) (hΨ₂ i hi' k hk)
        (ℱ.mono (le_max_left s _) _ hAs)
    · have hgt : t ≤ τ i := le_of_not_ge hle
      have hgt1 : t ≤ τ (i + 1) := hgt.trans hstep
      simp [min_eq_right hgt, min_eq_right hgt1]
  rw [integral_sub hint_t.integrableOn hint_s.integrableOn] at hdiff_zero
  exact (sub_eq_zero.mp hdiff_zero).symm

/-- Strong progressiveness of the squared Hilbert–Schmidt norm of a strongly progressive
Hilbert–Schmidt operator-valued process. -/
theorem hs_norm_sq_isStronglyProgressiveOn
    [TopologicalSpace.SeparableSpace U]
    (e : HilbertBasis κ ℝ U) {T : ℝ≥0} {Φ : ℝ≥0 → Ω → (U →L[ℝ] H)}
    (hΦ : IsStronglyProgressiveOn ℱ T Φ) (hΦ_hs : ∀ t ≤ T, ∀ ω, (Φ t ω).IsHilbertSchmidt) :
    IsStronglyProgressiveOn ℱ T (fun t ω ↦ (Φ t ω).hilbertSchmidtNorm ^ 2) := by
  let _ := ‹CompleteSpace H›
  have : Countable κ := countable_of_hilbertBasis e
  intro t ht
  let m : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  have hsum : ∀ s : Finset κ, StronglyMeasurable[m]
      (fun p : Set.Iic t × Ω ↦ ∑ k ∈ s, ‖Φ p.1 p.2 (e k)‖ ^ 2) := fun s ↦
    Finset.stronglyMeasurable_fun_sum s fun k _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        ((ContinuousLinearMap.apply ℝ H (e k)).continuous.comp_stronglyMeasurable (hΦ t ht))
  refine @stronglyMeasurable_of_tendsto (Set.Iic t × Ω) ℝ (Finset κ) m _ _ atTop _ _
    (fun s p ↦ ∑ k ∈ s, ‖Φ p.1 p.2 (e k)‖ ^ 2) _ hsum ?_
  rw [tendsto_pi_nhds]
  intro p
  have hhs := hΦ_hs p.1 (p.1.property.trans ht) p.2
  dsimp only
  rw [← hhs.tsum_norm_sq_apply e]
  exact (hhs.summable_norm_sq_apply e).hasSum

end ElementaryRefinement

end ProbabilityTheory
