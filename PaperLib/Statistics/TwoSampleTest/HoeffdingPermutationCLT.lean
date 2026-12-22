module

public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Statistics.TwoSampleTest.BernoulliHoeffdingCLT
public import PaperLib.Statistics.TwoSampleTest.CoupledDiscrepancyMoments
public import PaperLib.Statistics.TwoSampleTest.DoubleCenteredTransfer

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Hoeffding Combinatorial Central Limit Theorem for Permutation Graph Statistics

Combinatorial central limit theorem for linear-plus-quadratic two-sample permutation statistics
with double-centered symmetric hollow graph weight matrices, proved under standard Lean axioms via
de-Poissonization coupling to `ProbabilityTheory.tendstoInDistribution_bernoulliHoeffdingStat`:

1. **Exact coupled sample-vs-Bernoulli discrepancy identities**:
   - `hoeffdingSampleLinearDiff_eq`: expresses the difference between the sample-$X$ linear sum
     and its centered Bernoulli counterpart as `coupledDiscrepancySign N m b` times the linear sum
     over `coupledDiscrepancySet N m b σ`.
   - `hoeffdingSampleQuadDiff_eq`: expresses the difference between `graphStatX m W' σ` (for
     `W' = graphDoubleCenteredMatrix W`) and its centered Bernoulli quadratic form via the linear
     discrepancy sum of `W' *ᵥ (bernoulliCentered p ∘ b)` and the quadratic discrepancy sum over
     `coupledDiscrepancySet N m b σ`.
2. **Permutation Hoeffding central limit theorem (`tendstoInDistribution_hoeffdingPermStat`)**:
   under `m k / N k → p ∈ (0, 1)`, total variance convergence to `v : ℝ≥0`, bounded Frobenius norm,
   row-fourth-moment decay `O(1 / N k)`, linear third-moment decay, vanishing maximum absolute row
   sum, vanishing weighted two-path hub sum, and vanishing four-cycle sum, the standardized
   linear-plus-quadratic permutation statistic under `Equiv.Perm.uniformMeasure (Fin (N k))`
   converges in distribution to `gaussianReal 0 v`.

## Main declarations (in `ProbabilityTheory`)

- `hoeffdingSampleLinearDiff_eq`,
  `hoeffdingSampleQuadDiff_eq`,
  `tendstoInDistribution_hoeffdingPermStat`.

## References

* Zexi Cai, Wenbo Fei, Doudou Zhou, *MATES: Multi-view Aggregated Two-Sample Test*,
  arXiv:2412.16684 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Finset Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Exact Coupled Sample-vs-Bernoulli Discrepancy Identities -/

section SampleDiscrepancyIdentities

private lemma sum_mul_ite_mem_eq {N : ℕ} (S : Finset (Fin N)) (f : Fin N → ℝ) :
    (∑ u : Fin N, f u * if u ∈ S then (1 : ℝ) else 0) = ∑ u ∈ S, f u := by
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_mul_bernoulliCentered_eq_of_sum_eq_zero {N : ℕ} (p : ℝ)
    {f : Fin N → ℝ} (hf : (∑ u : Fin N, f u) = 0) (b : Fin N → Bool) :
    (∑ u : Fin N, f u * bernoulliCentered p (b u)) = ∑ u ∈ bernoulliTrueFinset b, f u := by
  have hpt (u : Fin N) : f u * bernoulliCentered p (b u) =
      (f u * if u ∈ bernoulliTrueFinset b then (1 : ℝ) else 0) - p * f u := by
    rw [bernoulliCentered_apply]
    by_cases hb : b u = true
    · have hu : u ∈ bernoulliTrueFinset b := mem_bernoulliTrueFinset_iff.mpr hb
      simp [hb, hu]; ring
    · have hu : u ∉ bernoulliTrueFinset b := fun h ↦ hb (mem_bernoulliTrueFinset_iff.mp h)
      simp [hb, hu]; ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hf, mul_zero, sub_zero]
  exact sum_mul_ite_mem_eq (bernoulliTrueFinset b) f

/-- Exact discrepancy formula for a zero-sum linear statistic under the Bernoulli-permutation
coupling `coupledPermSet N m b`. -/
theorem hoeffdingSampleLinearDiff_eq {N m : ℕ} (p : ℝ) {g : Fin N → ℝ}
    (hg : (∑ u : Fin N, g u) = 0) {b : Fin N → Bool} {σ : Equiv.Perm (Fin N)}
    (hσ : σ ∈ coupledPermSet N m b) :
    (∑ i ∈ graphSampleX N m, g (σ i)) -
        (∑ u : Fin N, g u * bernoulliCentered p (b u)) =
      coupledDiscrepancySign N m b * ∑ u ∈ coupledDiscrepancySet N m b σ, g u := by
  have hS : (∑ i ∈ graphSampleX N m, g (σ i)) =
      ∑ u : Fin N, g u * if u ∈ (graphSampleX N m).image σ then (1 : ℝ) else 0 := by
    rw [sum_mul_ite_mem_eq, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
  have hB : (∑ u : Fin N, g u * bernoulliCentered p (b u)) =
      ∑ u : Fin N, g u * if b u = true then (1 : ℝ) else 0 := by
    have hpt (u : Fin N) : g u * bernoulliCentered p (b u) =
        g u * (if b u = true then (1 : ℝ) else 0) - p * g u := by
      rw [bernoulliCentered_apply]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hg, mul_zero, sub_zero]
  have hD : coupledDiscrepancySign N m b * ∑ u ∈ coupledDiscrepancySet N m b σ, g u =
      ∑ u : Fin N, g u * (coupledDiscrepancySign N m b *
        if u ∈ coupledDiscrepancySet N m b σ then (1 : ℝ) else 0) := by
    rw [← sum_mul_ite_mem_eq (coupledDiscrepancySet N m b σ) g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hS, hB, hD, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub, indicator_sampleX_sub_bernoulli_eq hσ u]

/-- Exact discrepancy formula for `graphStatX m (graphDoubleCenteredMatrix W) σ` relative to the
double-centered Bernoulli quadratic form under `coupledPermSet N m b`. -/
theorem hoeffdingSampleQuadDiff_eq {N m : ℕ} (hN : 3 ≤ N) (p : ℝ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW_hollow : IsHollowMatrix W)
    {b : Fin N → Bool} {σ : Equiv.Perm (Fin N)} (hσ : σ ∈ coupledPermSet N m b) :
    graphStatX m (graphDoubleCenteredMatrix W) σ -
        (∑ u : Fin N, ∑ v : Fin N,
          graphDoubleCenteredMatrix W u v * bernoulliCentered p (b u) *
            bernoulliCentered p (b v)) =
      2 * coupledDiscrepancySign N m b *
          (∑ u ∈ coupledDiscrepancySet N m b σ,
            (graphDoubleCenteredMatrix W *ᵥ fun v ↦ bernoulliCentered p (b v)) u) +
        ∑ u ∈ coupledDiscrepancySet N m b σ, ∑ v ∈ coupledDiscrepancySet N m b σ,
          graphDoubleCenteredMatrix W u v := by
  let W' := graphDoubleCenteredMatrix W
  let s := coupledDiscrepancySign N m b
  let D := coupledDiscrepancySet N m b σ
  let S := (graphSampleX N m).image σ
  let α : Fin N → ℝ := fun u ↦ if u ∈ S then 1 else 0
  let β : Fin N → ℝ := fun u ↦ bernoulliCentered p (b u)
  let γ : Fin N → ℝ := fun u ↦ if u ∈ D then 1 else 0
  have hW'_symm : W'.IsSymm := isSymm_graphDoubleCenteredMatrix hW_symm
  have hrow (u : Fin N) : ∑ v : Fin N, W' u v = 0 := by
    rw [← graphRowSum_apply]
    exact graphRowSum_graphDoubleCenteredMatrix_eq_zero hN hW_hollow u
  have hcol (v : Fin N) : ∑ u : Fin N, W' u v = 0 :=
    sum_col_graphDoubleCenteredMatrix_eq_zero hN hW_symm hW_hollow v
  have hstat : graphStatX m W' σ = ∑ u : Fin N, ∑ v : Fin N, W' u v * α u * α v := by
    rw [graphStatX_def]
    have himg : (∑ i ∈ graphSampleX N m, ∑ j ∈ graphSampleX N m, W' (σ i) (σ j)) =
        ∑ u ∈ S, ∑ v ∈ S, W' u v := by
      symm
      rw [Finset.sum_image (f := fun u ↦ ∑ v ∈ S, W' u v) (fun _ _ _ _ h ↦ σ.injective h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact Finset.sum_image (f := fun v ↦ W' (σ i) v) (fun _ _ _ _ h ↦ σ.injective h)
    rw [himg, ← sum_mul_ite_mem_eq S (fun u ↦ ∑ v ∈ S, W' u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_mul_ite_mem_eq S (fun v ↦ W' u v), Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [α]; ring
  have hα (u : Fin N) : α u = (β u + s * γ u) + p := by
    have h := indicator_sampleX_sub_bernoulli_eq hσ u
    have hβ : β u = (if b u = true then (1 : ℝ) else 0) - p := bernoulliCentered_apply p (b u)
    dsimp only [α, s, γ, D, S] at *; linarith
  have hshift_r (x y : Fin N → ℝ) :
      (∑ u : Fin N, ∑ v : Fin N, W' u v * x u * (y v + p)) =
        ∑ u : Fin N, ∑ v : Fin N, W' u v * x u * y v := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpt (v : Fin N) :
        W' u v * x u * (y v + p) = W' u v * x u * y v + (p * x u) * W' u v := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hrow u, mul_zero, add_zero]
  have hshift_l (x y : Fin N → ℝ) :
      (∑ u : Fin N, ∑ v : Fin N, W' u v * (x u + p) * y v) =
        ∑ u : Fin N, ∑ v : Fin N, W' u v * x u * y v := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun u v ↦ W' u v * x u * y v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hpt (u : Fin N) :
        W' u v * (x u + p) * y v = W' u v * x u * y v + (p * y v) * W' u v := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hcol v, mul_zero, add_zero]
  have hstat_shifted : graphStatX m W' σ =
      ∑ u : Fin N, ∑ v : Fin N, W' u v * (β u + s * γ u) * (β v + s * γ v) := by
    rw [hstat]; simp_rw [hα]; rw [hshift_r, hshift_l]
  have hs2 : s ^ 2 = 1 := by
    dsimp only [s]; rw [coupledDiscrepancySign_def]; split_ifs <;> norm_num
  have hexpand :
      (∑ u : Fin N, ∑ v : Fin N, W' u v * (β u + s * γ u) * (β v + s * γ v)) =
        (∑ u : Fin N, ∑ v : Fin N, W' u v * β u * β v) +
          s * (∑ u : Fin N, ∑ v : Fin N, γ u * (W' u v * β v)) +
          s * (∑ u : Fin N, ∑ v : Fin N, γ v * (W' u v * β u)) +
          s ^ 2 * (∑ u : Fin N, ∑ v : Fin N, W' u v * γ u * γ v) := by
    have hpt (u v : Fin N) :
        W' u v * (β u + s * γ u) * (β v + s * γ v) =
          W' u v * β u * β v + s * (γ u * (W' u v * β v)) +
            s * (γ v * (W' u v * β u)) + s ^ 2 * (W' u v * γ u * γ v) := by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hcross_eq :
      (∑ u : Fin N, ∑ v : Fin N, γ v * (W' u v * β u)) =
        ∑ u : Fin N, ∑ v : Fin N, γ u * (W' u v * β v) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
      rw [hW'_symm.apply u v]
  have hcross_mulVec :
      (∑ u : Fin N, ∑ v : Fin N, γ u * (W' u v * β v)) = ∑ u ∈ D, (W' *ᵥ β) u := by
    rw [← sum_mul_ite_mem_eq D (fun u ↦ (W' *ᵥ β) u)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum]
    change γ u * (W' *ᵥ β) u = (W' *ᵥ β) u * γ u
    ring
  have hquad_D :
      (∑ u : Fin N, ∑ v : Fin N, W' u v * γ u * γ v) = ∑ u ∈ D, ∑ v ∈ D, W' u v := by
    rw [← sum_mul_ite_mem_eq D (fun u ↦ ∑ v ∈ D, W' u v)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← sum_mul_ite_mem_eq D (fun v ↦ W' u v), Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [γ]; ring
  rw [hstat_shifted, hexpand, hcross_eq, hcross_mulVec, hquad_D, hs2, one_mul]
  change (∑ u : Fin N, ∑ v : Fin N, W' u v * β u * β v) +
      s * (∑ u ∈ D, (W' *ᵥ β) u) + s * (∑ u ∈ D, (W' *ᵥ β) u) +
      (∑ u ∈ D, ∑ v ∈ D, W' u v) - (∑ u : Fin N, ∑ v : Fin N, W' u v * β u * β v) =
    2 * s * (∑ u ∈ D, (W' *ᵥ β) u) + ∑ u ∈ D, ∑ v ∈ D, W' u v
  ring

private lemma sum_coupledActiveSet_eq_ite_mul_sum_bernoulliCentered {N m : ℕ} (p : ℝ)
    {f : Fin N → ℝ} (hf : (∑ u : Fin N, f u) = 0) (b : Fin N → Bool) :
    (∑ u ∈ coupledActiveSet N m b, f u) =
      (if m ≤ #(bernoulliTrueFinset b) then (1 : ℝ) else -1) *
        ∑ u : Fin N, f u * bernoulliCentered p (b u) := by
  rw [sum_mul_bernoulliCentered_eq_of_sum_eq_zero p hf b, coupledActiveSet_def]
  split_ifs with hmb
  · simp
  · linarith [Finset.sum_add_sum_compl (bernoulliTrueFinset b) f]

private lemma sq_sum_coupledActiveSet_eq_of_sum_eq_zero {N m : ℕ} (p : ℝ)
    {f : Fin N → ℝ} (hf : (∑ u : Fin N, f u) = 0) (b : Fin N → Bool) :
    (∑ u ∈ coupledActiveSet N m b, f u) ^ 2 =
      (∑ u : Fin N, f u * bernoulliCentered p (b u)) ^ 2 := by
  rw [sum_coupledActiveSet_eq_ite_mul_sum_bernoulliCentered p hf b, mul_pow]
  have h1 : (if m ≤ #(bernoulliTrueFinset b) then (1 : ℝ) else -1) ^ 2 = 1 := by
    split_ifs <;> norm_num
  rw [h1, one_mul]

private lemma sum_sum_coupledActiveSet_eq_of_row_col_zero {N m : ℕ} (p : ℝ)
    {M : Matrix (Fin N) (Fin N) ℝ} (hrow : ∀ u : Fin N, ∑ v : Fin N, M u v = 0)
    (hcol : ∀ v : Fin N, ∑ u : Fin N, M u v = 0) (b : Fin N → Bool) :
    (∑ u ∈ coupledActiveSet N m b, ∑ v ∈ coupledActiveSet N m b, M u v) =
      ∑ u : Fin N, ∑ v : Fin N,
        M u v * bernoulliCentered p (b u) * bernoulliCentered p (b v) := by
  have hquad_I₁ :
      (∑ u : Fin N, ∑ v : Fin N, M u v * bernoulliCentered p (b u) * bernoulliCentered p (b v)) =
        ∑ u ∈ bernoulliTrueFinset b, ∑ v ∈ bernoulliTrueFinset b, M u v := by
    calc (∑ u : Fin N, ∑ v : Fin N,
          M u v * bernoulliCentered p (b u) * bernoulliCentered p (b v))
        = ∑ u : Fin N, (∑ v ∈ bernoulliTrueFinset b, M u v) * bernoulliCentered p (b u) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← sum_mul_bernoulliCentered_eq_of_sum_eq_zero p (hrow u) b, Finset.sum_mul]
            exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = ∑ v ∈ bernoulliTrueFinset b, ∑ u : Fin N, M u v * bernoulliCentered p (b u) := by
            simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      _ = ∑ v ∈ bernoulliTrueFinset b, ∑ u ∈ bernoulliTrueFinset b, M u v := by
            refine Finset.sum_congr rfl fun v _ ↦
              sum_mul_bernoulliCentered_eq_of_sum_eq_zero p (hcol v) b
      _ = ∑ u ∈ bernoulliTrueFinset b, ∑ v ∈ bernoulliTrueFinset b, M u v := Finset.sum_comm
  rw [hquad_I₁, coupledActiveSet_def]
  split_ifs with hmb
  · rfl
  · have hrc (u : Fin N) :
        (∑ v ∈ (bernoulliTrueFinset b)ᶜ, M u v) = -∑ v ∈ bernoulliTrueFinset b, M u v := by
      linarith [Finset.sum_add_sum_compl (bernoulliTrueFinset b) (fun v ↦ M u v), hrow u]
    have hcc (v : Fin N) :
        (∑ u ∈ (bernoulliTrueFinset b)ᶜ, M u v) = -∑ u ∈ bernoulliTrueFinset b, M u v := by
      linarith [Finset.sum_add_sum_compl (bernoulliTrueFinset b) (fun u ↦ M u v), hcol v]
    calc ∑ u ∈ (bernoulliTrueFinset b)ᶜ, ∑ v ∈ (bernoulliTrueFinset b)ᶜ, M u v
        = ∑ u ∈ (bernoulliTrueFinset b)ᶜ, -∑ v ∈ bernoulliTrueFinset b, M u v :=
            Finset.sum_congr rfl fun u _ ↦ hrc u
      _ = -∑ v ∈ bernoulliTrueFinset b, ∑ u ∈ (bernoulliTrueFinset b)ᶜ, M u v := by
            rw [Finset.sum_neg_distrib, Finset.sum_comm]
      _ = -∑ v ∈ bernoulliTrueFinset b, -∑ u ∈ bernoulliTrueFinset b, M u v := by
            congr 1; exact Finset.sum_congr rfl fun v _ ↦ hcc v
      _ = ∑ u ∈ bernoulliTrueFinset b, ∑ v ∈ bernoulliTrueFinset b, M u v := by
            rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]

end SampleDiscrepancyIdentities

/-! ### 2. Coupling Marginals, Scale Convergence, and Discrepancy $L^2$ Negligibility -/

section CouplingAsymptoticHelpers

private lemma tendstoInDistribution_comp_of_map_eq
    {ι Ω' E : Type*} {Ω₁ Ω₂ : ι → Type*}
    [∀ i, MeasurableSpace (Ω₁ i)] [∀ i, MeasurableSpace (Ω₂ i)] [MeasurableSpace Ω']
    {P₁ : (i : ι) → Measure (Ω₁ i)} {P₂ : (i : ι) → Measure (Ω₂ i)}
    [∀ i, IsProbabilityMeasure (P₁ i)] [∀ i, IsProbabilityMeasure (P₂ i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {φ : (i : ι) → Ω₁ i → Ω₂ i} (hφ : ∀ i, Measurable (φ i))
    (hmap : ∀ i, (P₁ i).map (φ i) = P₂ i)
    {f : (i : ι) → Ω₂ i → E} (hf : ∀ i, Measurable (f i)) {Z : Ω' → E}
    (h : TendstoInDistribution f l Z P₂ P') :
    TendstoInDistribution (fun i ω ↦ f i (φ i ω)) l Z P₁ P' := by
  refine ⟨fun i ↦ ((hf i).comp (hφ i)).aemeasurable, h.aemeasurable_limit, ?_⟩
  have : ∀ i, IsProbabilityMeasure ((P₁ i).map (fun ω ↦ f i (φ i ω))) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff ((hf i).comp (hφ i)).aemeasurable).mpr inferInstance
  have : ∀ i, IsProbabilityMeasure ((P₂ i).map (f i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hf i).aemeasurable).mpr inferInstance
  have hlaw : (fun i ↦ ((P₁ i).map (fun ω ↦ f i (φ i ω))).toProbabilityMeasure) =
      fun i ↦ ((P₂ i).map (f i)).toProbabilityMeasure := by
    ext i : 1
    rw [Measure.toProbabilityMeasure_inj]
    change (P₁ i).map (f i ∘ φ i) = (P₂ i).map (f i)
    rw [← Measure.map_map (hf i) (hφ i), hmap i]
  rw [hlaw]
  exact h.tendsto

private lemma eventually_bound_of_tendsto {f : ℕ → ℝ} {L : ℝ} (hL : Tendsto f atTop (𝓝 L)) :
    ∃ C : ℝ, 0 < C ∧ ∀ k, f k ≤ C := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hL.eventually (gt_mem_nhds (by linarith : L < L + 1)))
  let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ f
  refine ⟨max 1 (max (L + 1) M), by positivity, fun k ↦ ?_⟩
  rcases le_or_gt K k with hk | hk
  · exact (hK k hk).le.trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (Finset.le_sup' f (Finset.mem_range.mpr (by omega))).trans
      ((le_max_right _ _).trans (le_max_right _ _))

private lemma tendsto_permLinearScale {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k) (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun k ↦ (√((m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1))))⁻¹)
      atTop (𝓝 (√(p * (1 - p)))⁻¹) := by
  have hinvN : Tendsto (fun k ↦ ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_top)
  have hq : Tendsto (fun k ↦ ((m k : ℝ) / (N k : ℝ)) * (1 - (m k : ℝ) / (N k : ℝ)) /
      (1 - ((N k : ℝ))⁻¹)) atTop (𝓝 (p * (1 - p) / (1 - 0))) :=
    (hp_lim.mul (tendsto_const_nhds.sub hp_lim)).div
      (tendsto_const_nhds.sub hinvN) (by norm_num)
  rw [sub_zero, div_one] at hq
  have hrad : Tendsto (fun k ↦ (m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1)))
      atTop (𝓝 (p * (1 - p))) := by
    refine hq.congr' ?_
    filter_upwards [hN_top.eventually_ge_atTop 2] with k hk
    have hNpos : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn : (n k : ℝ) = (N k : ℝ) - (m k : ℝ) := by
      have hcast : (m k : ℝ) + (n k : ℝ) = (N k : ℝ) := by exact_mod_cast hmn k
      linarith
    rw [hn]; field_simp [hNpos]
  have hlim_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  exact ((Real.continuous_sqrt.tendsto _).comp hrad).inv₀ (Real.sqrt_pos.mpr hlim_pos).ne'

private lemma tendsto_permQuadScale {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k) (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun k ↦
      (√(2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
        ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3))))⁻¹)
      atTop (𝓝 (√(2 * (p * (1 - p)) ^ 2))⁻¹) := by
  have hinvN : Tendsto (fun k ↦ ((N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN_top)
  have hn_lim : Tendsto (fun k ↦ 1 - (m k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 - p)) :=
    tendsto_const_nhds.sub hp_lim
  have hnum : Tendsto (fun k ↦ 2 * ((m k : ℝ) / (N k : ℝ)) * (1 - (m k : ℝ) / (N k : ℝ)) *
      ((m k : ℝ) / (N k : ℝ) - ((N k : ℝ))⁻¹) *
      (1 - (m k : ℝ) / (N k : ℝ) - ((N k : ℝ))⁻¹))
      atTop (𝓝 (2 * p * (1 - p) * (p - 0) * (1 - p - 0))) :=
    (((tendsto_const_nhds.mul hp_lim).mul hn_lim).mul (hp_lim.sub hinvN)).mul
      (hn_lim.sub hinvN)
  have hden : Tendsto (fun k ↦ (1 - ((N k : ℝ))⁻¹) * (1 - 2 * ((N k : ℝ))⁻¹) *
      (1 - 3 * ((N k : ℝ))⁻¹)) atTop (𝓝 ((1 - 0) * (1 - 2 * 0) * (1 - 3 * 0))) :=
    ((tendsto_const_nhds.sub hinvN).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinvN))).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinvN))
  have hdiv := hnum.div hden (by norm_num)
  have hlim_eq : 2 * p * (1 - p) * (p - 0) * (1 - p - 0) /
      ((1 - 0) * (1 - 2 * 0) * (1 - 3 * 0)) = 2 * (p * (1 - p)) ^ 2 := by ring
  rw [hlim_eq] at hdiv
  have hrad : Tendsto (fun k ↦ 2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
      ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3)))
      atTop (𝓝 (2 * (p * (1 - p)) ^ 2)) := by
    refine hdiv.congr' ?_
    filter_upwards [hN_top.eventually_ge_atTop 4] with k hk
    have h4 : (4 : ℝ) ≤ (N k : ℝ) := by exact_mod_cast hk
    have hn : (n k : ℝ) = (N k : ℝ) - (m k : ℝ) := by
      have : (m k : ℝ) + (n k : ℝ) = (N k : ℝ) := by exact_mod_cast hmn k
      linarith
    rw [hn]; simp only [Pi.div_apply]
    field_simp [show (N k : ℝ) ≠ 0 by linarith, show (N k : ℝ) - 1 ≠ 0 by linarith,
      show (N k : ℝ) - 2 ≠ 0 by linarith, show (N k : ℝ) - 3 ≠ 0 by linarith]
  have hlim_pos : 0 < 2 * (p * (1 - p)) ^ 2 := by
    have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
    positivity
  exact ((Real.continuous_sqrt.tendsto _).comp hrad).inv₀ (Real.sqrt_pos.mpr hlim_pos).ne'

private lemma min_le_card_coupledActiveSet {N m n : ℕ} (hmn : m + n = N) (b : Fin N → Bool) :
    min m n ≤ #(coupledActiveSet N m b) := by
  rw [card_coupledActiveSet]
  split_ifs with hmb
  · exact (min_le_left m n).trans hmb
  · have hlt : #(bernoulliTrueFinset b) < m := lt_of_not_ge hmb
    exact (min_le_right m n).trans (by omega)

private lemma tendsto_goodEvent_compl_bernoulli {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    (hN_top : Tendsto N atTop atTop) :
    Tendsto (fun k ↦
      ∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) ((m k : ℝ) / (N k : ℝ)) b *
        if ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
        then (1 : ℝ) else 0) atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun k ↦ (√(N k : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN_top))
  refine squeeze_zero' (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun b _ ↦ ?_) ?_ hinv_sqrt
  · have hp0 : 0 ≤ (m k : ℝ) / (N k : ℝ) := by positivity
    have hp1 : (m k : ℝ) / (N k : ℝ) ≤ 1 := by
      rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
      · simp [h0]
      · exact div_le_one_of_le₀ (by exact_mod_cast (by have := hmn k; omega : m k ≤ N k))
          (by positivity)
    exact mul_nonneg (bernoulliProdWeight_nonneg hp0 hp1 b) (by split_ifs <;> norm_num)
  · filter_upwards [hN_top.eventually_ge_atTop 1] with k hk
    have hp0 : 0 ≤ (m k : ℝ) / (N k : ℝ) := by positivity
    have hp1 : (m k : ℝ) / (N k : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by have := hmn k; omega : m k ≤ N k)) (by positivity)
    let pk := (m k : ℝ) / (N k : ℝ)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast hk
    have hsqrt_pos : 0 < √(N k : ℝ) := Real.sqrt_pos.mpr hN_pos
    have hden_pos : 0 < (N k : ℝ) * √(N k : ℝ) := mul_pos hN_pos hsqrt_pos
    have hvar_id :
        (∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) pk b *
          (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2) = (N k : ℝ) * pk * (1 - pk) := by
      have hterm (b : Fin (N k) → Bool) :
          (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 =
            ((#(bernoulliTrueFinset b) : ℝ) - (N k : ℝ) * pk) ^ 2 := by
        have hNp : (N k : ℝ) * pk = (m k : ℝ) := by dsimp only [pk]; field_simp [hN_pos.ne']
        rw [hNp, coupledDiscrepancyCount_def]
        split_ifs with hmb
        · rw [Nat.cast_sub hmb]
        · rw [Nat.cast_sub (lt_of_not_ge hmb).le]; ring
      simp_rw [hterm]
      rw [← integral_bernoulliHomMeasure hp0 hp1,
        integral_bernoulliTrueFinset_card_sub_sq (N k) hp0 hp1]
    have hmarkov :
        ((N k : ℝ) * √(N k : ℝ)) *
          (∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) pk b *
            if ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
            then (1 : ℝ) else 0) ≤ (N k : ℝ) * pk * (1 - pk) := by
      rw [Finset.mul_sum, ← hvar_id]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      have hw := bernoulliProdWeight_nonneg hp0 hp1 b
      by_cases hbad : ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hbad), mul_one]
        have hlt := lt_of_not_ge hbad; nlinarith
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbad h), mul_zero, mul_zero]
        exact mul_nonneg hw (sq_nonneg _)
    have hdiv :
        (∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) pk b *
          if ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
          then (1 : ℝ) else 0) ≤ ((N k : ℝ) * pk * (1 - pk)) / ((N k : ℝ) * √(N k : ℝ)) :=
      (le_div_iff₀ hden_pos).mpr (by linarith)
    refine hdiv.trans ?_
    have hq1 : pk * (1 - pk) ≤ 1 := by nlinarith
    rw [show ((N k : ℝ) * pk * (1 - pk)) / ((N k : ℝ) * √(N k : ℝ)) =
        (pk * (1 - pk)) * (√(N k : ℝ))⁻¹ by field_simp [hN_pos.ne', hsqrt_pos.ne']]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hsqrt_pos.le) hq1

private lemma avg_coupled_goodEvent_diff_sq_le
    {N m : ℕ} (hN3 : 3 ≤ N) (hm : m ≤ N)
    {p c₁p c₂p c₁b c₂b K₁ K₂ δ : ℝ}
    (hc₁p : c₁p ^ 2 ≤ K₁) (hc₂p : c₂p ^ 2 ≤ K₂) (hδ : 0 ≤ δ)
    {g : Fin N → ℝ} (hg_zero : (∑ i : Fin N, g i) = 0)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW_hollow : IsHollowMatrix W)
    (b : Fin N → Bool)
    (hratio : (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ) →
      (coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ) ≤ δ) :
    let W' := graphDoubleCenteredMatrix W
    let L := ∑ u : Fin N, g u * bernoulliCentered p (b u)
    let Q := ∑ u : Fin N, ∑ v : Fin N,
      W' u v * bernoulliCentered p (b u) * bernoulliCentered p (b v)
    let hvec := W' *ᵥ fun v ↦ bernoulliCentered p (b v)
    (#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b,
        (if (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ) then
          ((c₁p * (∑ i ∈ graphSampleX N m, g (σ i)) + c₂p * graphStatX m W' σ) -
            bernoulliHoeffdingStat N p c₁b c₂b g W' b) ^ 2
        else 0) ≤
      5 * (((c₁p - c₁b) * L) ^ 2 + ((c₂p - c₂b) * Q) ^ 2 +
        K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * L ^ 2) +
        4 * K₂ * (δ * (∑ u : Fin N, hvec u ^ 2) + δ ^ 2 * Q ^ 2) +
        K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, hvec u ^ 2) + Q ^ 2))) := by
  intro W' L Q hvec
  have hK₁_nn : 0 ≤ K₁ := (sq_nonneg c₁p).trans hc₁p
  have hK₂_nn : 0 ≤ K₂ := (sq_nonneg c₂p).trans hc₂p
  by_cases hb : (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ)
  · simp only [hb, ↓reduceIte]
    have hratio_le : (coupledDiscrepancyCount N m b : ℝ) /
        (#(coupledActiveSet N m b) : ℝ) ≤ δ := hratio hb
    have hratio_sq : ((coupledDiscrepancyCount N m b : ℝ) /
        (#(coupledActiveSet N m b) : ℝ)) ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio_le 2
    have hs_sq : (coupledDiscrepancySign N m b) ^ 2 = 1 := by
      rw [coupledDiscrepancySign_def]; split_ifs <;> norm_num
    let T₁ : ℝ := (c₁p - c₁b) * L
    let T₂ : ℝ := (c₂p - c₂b) * Q
    let T₃ (σ : Equiv.Perm (Fin N)) : ℝ :=
      c₁p * coupledDiscrepancySign N m b * ∑ u ∈ coupledDiscrepancySet N m b σ, g u
    let T₄ (σ : Equiv.Perm (Fin N)) : ℝ :=
      2 * c₂p * coupledDiscrepancySign N m b * ∑ u ∈ coupledDiscrepancySet N m b σ, hvec u
    let T₅ (σ : Equiv.Perm (Fin N)) : ℝ :=
      c₂p * ∑ u ∈ coupledDiscrepancySet N m b σ, ∑ v ∈ coupledDiscrepancySet N m b σ, W' u v
    have hsum_pt :
        ∑ σ ∈ coupledPermSet N m b,
          ((c₁p * (∑ i ∈ graphSampleX N m, g (σ i)) + c₂p * graphStatX m W' σ) -
            bernoulliHoeffdingStat N p c₁b c₂b g W' b) ^ 2 ≤
        ∑ σ ∈ coupledPermSet N m b,
          5 * (T₁ ^ 2 + T₂ ^ 2 + (T₃ σ) ^ 2 + (T₄ σ) ^ 2 + (T₅ σ) ^ 2) := by
      refine Finset.sum_le_sum fun σ hσ ↦ ?_
      have hlin := hoeffdingSampleLinearDiff_eq p hg_zero hσ
      have hquad := hoeffdingSampleQuadDiff_eq hN3 p hW_symm hW_hollow hσ
      have hdiff :
          (c₁p * (∑ i ∈ graphSampleX N m, g (σ i)) + c₂p * graphStatX m W' σ) -
            bernoulliHoeffdingStat N p c₁b c₂b g W' b =
            T₁ + T₂ + T₃ σ + T₄ σ + T₅ σ := by
        rw [bernoulliHoeffdingStat_apply]
        have hl : (∑ i ∈ graphSampleX N m, g (σ i)) =
            L + coupledDiscrepancySign N m b * ∑ u ∈ coupledDiscrepancySet N m b σ, g u := by
          dsimp only [L]; linarith
        have hq : graphStatX m W' σ =
            Q + 2 * coupledDiscrepancySign N m b * (∑ u ∈ coupledDiscrepancySet N m b σ, hvec u) +
              ∑ u ∈ coupledDiscrepancySet N m b σ,
                ∑ v ∈ coupledDiscrepancySet N m b σ, W' u v := by
          dsimp only [Q, hvec, W']; linarith
        rw [hl, hq]; dsimp only [T₁, T₂, T₃, T₄, T₅, L, Q]; ring
      rw [hdiff]
      nlinarith [sq_nonneg (T₁ - T₂), sq_nonneg (T₁ - T₃ σ), sq_nonneg (T₁ - T₄ σ),
        sq_nonneg (T₁ - T₅ σ), sq_nonneg (T₂ - T₃ σ), sq_nonneg (T₂ - T₄ σ),
        sq_nonneg (T₂ - T₅ σ), sq_nonneg (T₃ σ - T₄ σ), sq_nonneg (T₃ σ - T₅ σ),
        sq_nonneg (T₄ σ - T₅ σ)]
    have havg_le := mul_le_mul_of_nonneg_left hsum_pt
      (inv_nonneg.mpr (Nat.cast_nonneg #(coupledPermSet N m b)))
    have havg5 (f₁ f₂ f₃ f₄ f₅ : Equiv.Perm (Fin N) → ℝ) :
        (#(coupledPermSet N m b) : ℝ)⁻¹ *
          ∑ σ ∈ coupledPermSet N m b, 5 * (f₁ σ + f₂ σ + f₃ σ + f₄ σ + f₅ σ) =
          5 * ((#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f₁ σ +
            (#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f₂ σ +
            (#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f₃ σ +
            (#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f₄ σ +
            (#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b, f₅ σ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hcard_pos : (#(coupledPermSet N m b) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_coupledPermSet_pos hm b).ne'
    have hconst (c : ℝ) : (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ _σ ∈ coupledPermSet N m b, c = c := by
      rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_pos]
    have hT₃ : (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b, (T₃ σ) ^ 2 ≤
        K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * L ^ 2) := by
      have hpt (σ : Equiv.Perm (Fin N)) : (T₃ σ) ^ 2 =
          c₁p ^ 2 * (∑ u ∈ coupledDiscrepancySet N m b σ, g u) ^ 2 := by
        dsimp only [T₃]; rw [mul_pow, mul_pow, hs_sq, mul_one]
      simp_rw [hpt, ← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul hc₁p ?_ (by positivity) hK₁_nn
      refine (avg_sum_discrepancy_sq_le hm b g).trans ?_
      have h1 := mul_le_mul hratio_le
        (Finset.sum_le_univ_sum_of_nonneg (s := coupledActiveSet N m b) (f := fun i ↦ g i ^ 2)
          fun _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ
      have h2 : ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) ^ 2 *
          (∑ u ∈ coupledActiveSet N m b, g u) ^ 2 ≤ δ ^ 2 * L ^ 2 := by
        rw [sq_sum_coupledActiveSet_eq_of_sum_eq_zero p hg_zero b]
        exact mul_le_mul_of_nonneg_right hratio_sq (sq_nonneg _)
      exact add_le_add h1 h2
    have hT₄ : (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b, (T₄ σ) ^ 2 ≤
        4 * K₂ * (δ * (∑ u : Fin N, hvec u ^ 2) + δ ^ 2 * Q ^ 2) := by
      have hpt (σ : Equiv.Perm (Fin N)) : (T₄ σ) ^ 2 =
          4 * c₂p ^ 2 * (∑ u ∈ coupledDiscrepancySet N m b σ, hvec u) ^ 2 := by
        dsimp only [T₄]; rw [mul_pow, mul_pow, mul_pow, hs_sq]; ring
      simp_rw [hpt, ← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul (by linarith) ?_ (by positivity) (by linarith)
      refine (avg_sum_discrepancy_sq_le hm b hvec).trans ?_
      have hhvec_zero : (∑ u : Fin N, hvec u) = 0 := by
        simp only [hvec, Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        rw [← Finset.sum_mul, sum_col_graphDoubleCenteredMatrix_eq_zero hN3 hW_symm hW_hollow v,
          zero_mul]
      have hsum_hvec : (∑ u : Fin N, hvec u * bernoulliCentered p (b u)) = Q := by
        dsimp only [hvec, Q]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ ↦ by ring
      have h1 := mul_le_mul hratio_le
        (Finset.sum_le_univ_sum_of_nonneg (s := coupledActiveSet N m b)
          (f := fun u ↦ hvec u ^ 2) fun _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hδ
      have h2 : ((coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ)) ^ 2 *
          (∑ u ∈ coupledActiveSet N m b, hvec u) ^ 2 ≤ δ ^ 2 * Q ^ 2 := by
        rw [sq_sum_coupledActiveSet_eq_of_sum_eq_zero p hhvec_zero b, hsum_hvec]
        exact mul_le_mul_of_nonneg_right hratio_sq (sq_nonneg _)
      exact add_le_add h1 h2
    have hT₅ : (#(coupledPermSet N m b) : ℝ)⁻¹ *
        ∑ σ ∈ coupledPermSet N m b, (T₅ σ) ^ 2 ≤
        K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, hvec u ^ 2) + Q ^ 2)) := by
      have hpt (σ : Equiv.Perm (Fin N)) : (T₅ σ) ^ 2 = c₂p ^ 2 *
          (∑ u ∈ coupledDiscrepancySet N m b σ,
            ∑ v ∈ coupledDiscrepancySet N m b σ, W' u v) ^ 2 := by
        dsimp only [T₅]; rw [mul_pow]
      simp_rw [hpt, ← Finset.mul_sum, mul_left_comm]
      refine mul_le_mul hc₂p ?_ (by positivity) hK₂_nn
      refine (avg_sum_sum_discrepancy_sq_le hm b (isSymm_graphDoubleCenteredMatrix hW_symm)
        (isHollowMatrix_graphDoubleCenteredMatrix W)).trans ?_
      have hQ₂ : (∑ u ∈ coupledActiveSet N m b, ∑ v ∈ coupledActiveSet N m b, W' u v ^ 2) ≤
          graphWeightSum2 W' W' := by
        rw [graphWeightSum2_def]
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦
          sq_nonneg _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
        exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq
          (Finset.sum_congr rfl fun v _ ↦ by ring)
      have hQ₁ : (∑ u ∈ coupledActiveSet N m b,
          (∑ v ∈ coupledActiveSet N m b, W' u v) ^ 2) ≤ ∑ u : Fin N, hvec u ^ 2 := by
        refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans_eq ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have hru : (∑ v : Fin N, W' u v) = 0 := by
          rw [← graphRowSum_apply]
          exact graphRowSum_graphDoubleCenteredMatrix_eq_zero hN3 hW_hollow u
        rw [sq_sum_coupledActiveSet_eq_of_sum_eq_zero p hru b]
        rfl
      have hQ₀ : (∑ u ∈ coupledActiveSet N m b,
          ∑ v ∈ coupledActiveSet N m b, W' u v) ^ 2 = Q ^ 2 := by
        rw [sum_sum_coupledActiveSet_eq_of_row_col_zero p
          (fun u ↦ by rw [← graphRowSum_apply]
                      exact graphRowSum_graphDoubleCenteredMatrix_eq_zero hN3 hW_hollow u)
          (fun v ↦ sum_col_graphDoubleCenteredMatrix_eq_zero hN3 hW_symm hW_hollow v) b]
      rw [hQ₀]
      exact mul_le_mul hratio_sq (by linarith) (by positivity) (sq_nonneg _)
    refine havg_le.trans ?_
    rw [havg5, hconst, hconst]
    exact mul_le_mul_of_nonneg_left (by linarith [hT₃, hT₄, hT₅]) (by norm_num)
  · simp only [hb, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    rw [graphWeightSum2_def]
    have hW2_nn : 0 ≤ ∑ i, ∑ j, W' i j * W' i j :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    positivity

private lemma sum_coupled_goodEvent_diff_sq_le
    {N m : ℕ} (hN3 : 3 ≤ N) (hm : m ≤ N)
    {p c₁p c₂p c₁b c₂b K₁ K₂ δ Cg : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hc₁p : c₁p ^ 2 ≤ K₁) (hc₂p : c₂p ^ 2 ≤ K₂) (hδ : 0 ≤ δ) (hCg : 0 ≤ Cg)
    {g : Fin N → ℝ} (hg_zero : (∑ i : Fin N, g i) = 0)
    (hg_bdd : (∑ i : Fin N, g i ^ 2) ≤ Cg)
    {W : Matrix (Fin N) (Fin N) ℝ} (hW_symm : W.IsSymm) (hW_hollow : IsHollowMatrix W)
    (hW'2_bdd : graphWeightSum2 (graphDoubleCenteredMatrix W)
      (graphDoubleCenteredMatrix W) ≤ Cg)
    (hratio : ∀ b : Fin N → Bool,
      (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ) →
      (coupledDiscrepancyCount N m b : ℝ) / (#(coupledActiveSet N m b) : ℝ) ≤ δ) :
    let W' := graphDoubleCenteredMatrix W
    (∑ b : Fin N → Bool, bernoulliProdWeight N p b *
      ((#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b,
        if (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ) then
          ((c₁p * (∑ i ∈ graphSampleX N m, g (σ i)) + c₂p * graphStatX m W' σ) -
            bernoulliHoeffdingStat N p c₁b c₂b g W' b) ^ 2
        else 0)) ≤
      5 * ((c₁p - c₁b) ^ 2 * Cg + (c₂p - c₂b) ^ 2 * (2 * Cg) +
        K₁ * (δ * Cg + δ ^ 2 * Cg) + 4 * K₂ * (δ * Cg + δ ^ 2 * (2 * Cg)) +
        K₂ * (δ ^ 2 * (10 * Cg))) := by
  intro W'
  let w : (Fin N → Bool) → ℝ := bernoulliProdWeight N p
  let L : (Fin N → Bool) → ℝ := fun b ↦ ∑ u : Fin N, g u * bernoulliCentered p (b u)
  let Q : (Fin N → Bool) → ℝ := fun b ↦
    ∑ u : Fin N, ∑ v : Fin N, W' u v * bernoulliCentered p (b u) * bernoulliCentered p (b v)
  let hvec : (Fin N → Bool) → Fin N → ℝ := fun b ↦ W' *ᵥ fun v ↦ bernoulliCentered p (b v)
  have houter :
      (∑ b : Fin N → Bool, w b * ((#(coupledPermSet N m b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet N m b,
        if (coupledDiscrepancyCount N m b : ℝ) ^ 2 ≤ (N : ℝ) * √(N : ℝ) then
          ((c₁p * (∑ i ∈ graphSampleX N m, g (σ i)) + c₂p * graphStatX m W' σ) -
            bernoulliHoeffdingStat N p c₁b c₂b g W' b) ^ 2
        else 0)) ≤
      ∑ b : Fin N → Bool, w b * (5 * (((c₁p - c₁b) * L b) ^ 2 + ((c₂p - c₂b) * Q b) ^ 2 +
        K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * (L b) ^ 2) +
        4 * K₂ * (δ * (∑ u : Fin N, (hvec b u) ^ 2) + δ ^ 2 * (Q b) ^ 2) +
        K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, (hvec b u) ^ 2) +
          (Q b) ^ 2)))) :=
    Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
      (avg_coupled_goodEvent_diff_sq_le hN3 hm hc₁p hc₂p hδ hg_zero hW_symm hW_hollow b
        (hratio b)) (bernoulliProdWeight_nonneg hp0 hp1 b)
  refine houter.trans ?_
  have hq1 : p * (1 - p) ≤ 1 := by nlinarith
  have hW2_sq : graphWeightSum2 W' W' = ∑ i : Fin N, ∑ j : Fin N, W' i j ^ 2 := by
    rw [graphWeightSum2_def]; simp_rw [sq]
  have hW2_nn : 0 ≤ graphWeightSum2 W' W' := by
    rw [hW2_sq]; exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hL2 : (∑ b : Fin N → Bool, w b * (L b) ^ 2) ≤ Cg := by
    rw [← integral_bernoulliHomMeasure hp0 hp1, integral_sum_mul_bernoulliCentered_sq hp0 hp1 g]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hq1).trans hg_bdd
  have hQ2 : (∑ b : Fin N → Bool, w b * (Q b) ^ 2) ≤ 2 * Cg := by
    rw [← integral_bernoulliHomMeasure hp0 hp1,
      integral_quadratic_bernoulliCentered_sq hp0 hp1
        (isSymm_graphDoubleCenteredMatrix hW_symm) (isHollowMatrix_graphDoubleCenteredMatrix W),
      ← hW2_sq]
    have hsq_le : (p * (1 - p)) ^ 2 ≤ 1 :=
      pow_le_one₀ (mul_nonneg hp0 (sub_nonneg.mpr hp1)) hq1
    nlinarith
  have hh2 : (∑ b : Fin N → Bool, w b * ∑ u : Fin N, (hvec b u) ^ 2) ≤ Cg := by
    rw [← integral_bernoulliHomMeasure hp0 hp1,
      integral_sum_sq_mulVec_bernoulliCentered hp0 hp1 W', ← hW2_sq]
    exact (mul_le_of_le_one_left hW2_nn hq1).trans hW'2_bdd
  have hw_sum : (∑ b : Fin N → Bool, w b) = 1 := sum_bernoulliProdWeight N p
  have hK₁_nn : 0 ≤ K₁ := (sq_nonneg c₁p).trans hc₁p
  have hK₂_nn : 0 ≤ K₂ := (sq_nonneg c₂p).trans hc₂p
  let S₁ := ∑ b : Fin N → Bool, w b * ((c₁p - c₁b) * L b) ^ 2
  let S₂ := ∑ b : Fin N → Bool, w b * ((c₂p - c₂b) * Q b) ^ 2
  let S₃ := ∑ b : Fin N → Bool, w b * (K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * (L b) ^ 2))
  let S₄ := ∑ b : Fin N → Bool,
    w b * (4 * K₂ * (δ * (∑ u : Fin N, (hvec b u) ^ 2) + δ ^ 2 * (Q b) ^ 2))
  let S₅ := ∑ b : Fin N → Bool,
    w b * (K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, (hvec b u) ^ 2) +
      (Q b) ^ 2)))
  have hS₁ : S₁ ≤ (c₁p - c₁b) ^ 2 * Cg := by
    dsimp only [S₁]
    simp_rw [show ∀ b, w b * ((c₁p - c₁b) * L b) ^ 2 = (c₁p - c₁b) ^ 2 * (w b * (L b) ^ 2)
      from fun _ ↦ by ring, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)
  have hS₂ : S₂ ≤ (c₂p - c₂b) ^ 2 * (2 * Cg) := by
    dsimp only [S₂]
    simp_rw [show ∀ b, w b * ((c₂p - c₂b) * Q b) ^ 2 = (c₂p - c₂b) ^ 2 * (w b * (Q b) ^ 2)
      from fun _ ↦ by ring, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hQ2 (sq_nonneg _)
  have hS₃ : S₃ ≤ K₁ * (δ * Cg + δ ^ 2 * Cg) := by
    have hpt (b : Fin N → Bool) :
        w b * (K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * (L b) ^ 2)) =
          (K₁ * (δ * ∑ i : Fin N, g i ^ 2)) * w b + (K₁ * δ ^ 2) * (w b * (L b) ^ 2) := by ring
    dsimp only [S₃]; simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_one]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg_bdd hδ) hK₁_nn)
      (mul_le_mul_of_nonneg_left hL2 (mul_nonneg hK₁_nn (sq_nonneg δ)))).trans_eq (by ring)
  have hS₄ : S₄ ≤ 4 * K₂ * (δ * Cg + δ ^ 2 * (2 * Cg)) := by
    have hpt (b : Fin N → Bool) :
        w b * (4 * K₂ * (δ * (∑ u : Fin N, (hvec b u) ^ 2) + δ ^ 2 * (Q b) ^ 2)) =
          (4 * K₂ * δ) * (w b * ∑ u : Fin N, (hvec b u) ^ 2) +
            (4 * K₂ * δ ^ 2) * (w b * (Q b) ^ 2) := by ring
    dsimp only [S₄]; simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hh2 (by positivity))
      (mul_le_mul_of_nonneg_left hQ2 (by positivity))).trans_eq (by ring)
  have hS₅ : S₅ ≤ K₂ * (δ ^ 2 * (10 * Cg)) := by
    have hpt (b : Fin N → Bool) :
        w b * (K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, (hvec b u) ^ 2) +
          (Q b) ^ 2))) =
          (K₂ * δ ^ 2 * (4 * graphWeightSum2 W' W')) * w b +
            (K₂ * δ ^ 2 * 4) * (w b * ∑ u : Fin N, (hvec b u) ^ 2) +
            (K₂ * δ ^ 2) * (w b * (Q b) ^ 2) := by ring
    dsimp only [S₅]; simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum, mul_one]
    exact (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW'2_bdd (by norm_num))
          (mul_nonneg hK₂_nn (sq_nonneg δ)))
        (mul_le_mul_of_nonneg_left hh2 (by positivity)))
      (mul_le_mul_of_nonneg_left hQ2 (mul_nonneg hK₂_nn (sq_nonneg δ)))).trans_eq (by ring)
  have hcomb :
      (∑ b : Fin N → Bool, w b * (5 * (((c₁p - c₁b) * L b) ^ 2 + ((c₂p - c₂b) * Q b) ^ 2 +
        K₁ * (δ * (∑ i : Fin N, g i ^ 2) + δ ^ 2 * (L b) ^ 2) +
        4 * K₂ * (δ * (∑ u : Fin N, (hvec b u) ^ 2) + δ ^ 2 * (Q b) ^ 2) +
        K₂ * (δ ^ 2 * (4 * graphWeightSum2 W' W' + 4 * (∑ u : Fin N, (hvec b u) ^ 2) +
          (Q b) ^ 2))))) = 5 * (S₁ + S₂ + S₃ + S₄ + S₅) := by
    have hpull (f : (Fin N → Bool) → ℝ) : (∑ b : Fin N → Bool, w b * (5 * f b)) =
        5 * ∑ b : Fin N → Bool, w b * f b := by
      simp_rw [show ∀ b, w b * (5 * f b) = 5 * (w b * f b) from fun _ ↦ by ring,
        ← Finset.mul_sum]
    have hsplit5 (f₁ f₂ f₃ f₄ f₅ : (Fin N → Bool) → ℝ) :
        (∑ b : Fin N → Bool, w b * (f₁ b + f₂ b + f₃ b + f₄ b + f₅ b)) =
          (∑ b : Fin N → Bool, w b * f₁ b) + (∑ b : Fin N → Bool, w b * f₂ b) +
          (∑ b : Fin N → Bool, w b * f₃ b) + (∑ b : Fin N → Bool, w b * f₄ b) +
          (∑ b : Fin N → Bool, w b * f₅ b) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hpull, hsplit5]
  rw [hcomb]
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

private lemma coupled_goodEvent_diff_sq_tendsto_zero
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (g : (k : ℕ) → Fin (N k) → ℝ)
    (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hg_zero : ∀ k, (∑ i : Fin (N k), g k i) = 0)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    {Cg : ℝ} (hCg_pos : 0 < Cg)
    (hg_bdd : ∀ k, (∑ i : Fin (N k), (g k i) ^ 2) ≤ Cg)
    (hW'2_bdd : ∀ k, graphWeightSum2 (graphDoubleCenteredMatrix (W k))
      (graphDoubleCenteredMatrix (W k)) ≤ Cg) :
    let p_k := fun k ↦ (m k : ℝ) / (N k : ℝ)
    let W' := fun k ↦ graphDoubleCenteredMatrix (W k)
    let c₁_bern := fun k ↦ (√(p_k k * (1 - p_k k)))⁻¹
    let c₂_bern := fun k ↦ (√(2 * (p_k k * (1 - p_k k)) ^ 2))⁻¹
    let c₁_perm := fun k ↦ (√((m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1))))⁻¹
    let c₂_perm := fun k ↦ (√(2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
      ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3))))⁻¹
    Tendsto (fun k ↦
      ∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) (p_k k) b *
        ((#(coupledPermSet (N k) (m k) b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet (N k) (m k) b,
          if (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ) then
            ((c₁_perm k * (∑ i ∈ graphSampleX (N k) (m k), g k (σ i)) +
                c₂_perm k * graphStatX (m k) (W' k) σ) -
              bernoulliHoeffdingStat (N k) (p_k k) (c₁_bern k) (c₂_bern k) (g k) (W' k) b) ^ 2
          else 0)) atTop (𝓝 0) := by
  intro p_k W' c₁_bern c₂_bern c₁_perm c₂_perm
  have hp_k0 (k : ℕ) : 0 ≤ p_k k := by dsimp only [p_k]; positivity
  have hp_k1 (k : ℕ) : p_k k ≤ 1 := by
    dsimp only [p_k]
    rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
    · simp [h0]
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m k ≤ N k by have := hmn k; omega))
        (by positivity)
  have hm_le (k : ℕ) : m k ≤ N k := by have := hmn k; omega
  have hq_lim : Tendsto (fun k ↦ p_k k * (1 - p_k k)) atTop (𝓝 (p * (1 - p))) :=
    hp_lim.mul (tendsto_const_nhds.sub hp_lim)
  have hq_pos : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hc₁_bern_lim : Tendsto c₁_bern atTop (𝓝 (√(p * (1 - p)))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp hq_lim).inv₀ (Real.sqrt_pos.mpr hq_pos).ne'
  have hc₂_bern_lim : Tendsto c₂_bern atTop (𝓝 (√(2 * (p * (1 - p)) ^ 2))⁻¹) :=
    ((Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.mul (hq_lim.pow 2))).inv₀ (by positivity)
  have hc₁_perm_lim := tendsto_permLinearScale hp0 hp1 hmn hN_top hp_lim
  have hc₂_perm_lim := tendsto_permQuadScale hp0 hp1 hmn hN_top hp_lim
  obtain ⟨K₁, _, hK₁_bdd⟩ := eventually_bound_of_tendsto (hc₁_perm_lim.pow 2)
  obtain ⟨K₂, _, hK₂_bdd⟩ := eventually_bound_of_tendsto (hc₂_perm_lim.pow 2)
  let c_p : ℝ := min p (1 - p) / 2
  have hc_p_pos : 0 < c_p := by dsimp only [c_p]; positivity
  have hm_ev : ∀ᶠ k in atTop, c_p * (N k : ℝ) ≤ (m k : ℝ) := by
    filter_upwards [hp_lim.eventually (lt_mem_nhds (show c_p < p by
      dsimp only [c_p]; linarith [min_le_left p (1 - p)]))] with k hk
    rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
    · simp [h0]
    · exact (le_div_iff₀ (by exact_mod_cast hpos)).mp hk.le
  have hn_ev : ∀ᶠ k in atTop, c_p * (N k : ℝ) ≤ (n k : ℝ) := by
    have hn_lim : Tendsto (fun k ↦ (n k : ℝ) / (N k : ℝ)) atTop (𝓝 (1 - p)) := by
      refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).congr' ?_
      filter_upwards [hN_top.eventually_ge_atTop 1] with k hk
      have hNpos : (N k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn : (n k : ℝ) = (N k : ℝ) - (m k : ℝ) := by
        have : (m k : ℝ) + (n k : ℝ) = (N k : ℝ) := by exact_mod_cast hmn k
        linarith
      rw [hn]; field_simp [hNpos]
    filter_upwards [hn_lim.eventually (lt_mem_nhds (show c_p < 1 - p by
      dsimp only [c_p]; linarith [min_le_right p (1 - p)]))] with k hk
    rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
    · simp [h0]
    · exact (le_div_iff₀ (by exact_mod_cast hpos)).mp hk.le
  let δ : ℕ → ℝ := fun k ↦ √((c_p ^ 2 * √(N k : ℝ))⁻¹)
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun k ↦ c_p ^ 2 * √(N k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (sq_pos_of_pos hc_p_pos)
        (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hN_top))
    have h := (Real.continuous_sqrt.tendsto 0).comp (tendsto_inv_atTop_zero.comp hden)
    rwa [Real.sqrt_zero] at h
  let B : ℕ → ℝ := fun k ↦
    5 * ((c₁_perm k - c₁_bern k) ^ 2 * Cg + (c₂_perm k - c₂_bern k) ^ 2 * (2 * Cg) +
      K₁ * (δ k * Cg + (δ k) ^ 2 * Cg) + 4 * K₂ * (δ k * Cg + (δ k) ^ 2 * (2 * Cg)) +
      K₂ * ((δ k) ^ 2 * (10 * Cg)))
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (c₁_perm k - c₁_bern k) ^ 2 * Cg) atTop (𝓝 0) := by
      simpa using (((hc₁_perm_lim.sub hc₁_bern_lim).pow 2).mul tendsto_const_nhds :
        Tendsto (fun k ↦ (c₁_perm k - c₁_bern k) ^ 2 * Cg) atTop (𝓝 ((_ - _) ^ 2 * Cg)))
    have h2 : Tendsto (fun k ↦ (c₂_perm k - c₂_bern k) ^ 2 * (2 * Cg)) atTop (𝓝 0) := by
      simpa using (((hc₂_perm_lim.sub hc₂_bern_lim).pow 2).mul tendsto_const_nhds :
        Tendsto (fun k ↦ (c₂_perm k - c₂_bern k) ^ 2 * (2 * Cg)) atTop (𝓝 ((_ - _) ^ 2 * _)))
    have h3 : Tendsto (fun k ↦ K₁ * (δ k * Cg + (δ k) ^ 2 * Cg)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((hδ_lim.mul tendsto_const_nhds).add ((hδ_lim.pow 2).mul tendsto_const_nhds))
    have h4 : Tendsto (fun k ↦ 4 * K₂ * (δ k * Cg + (δ k) ^ 2 * (2 * Cg))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((hδ_lim.mul tendsto_const_nhds).add ((hδ_lim.pow 2).mul tendsto_const_nhds))
    have h5 : Tendsto (fun k ↦ K₂ * ((δ k) ^ 2 * (10 * Cg))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((hδ_lim.pow 2).mul tendsto_const_nhds)
    simpa [B] using tendsto_const_nhds.mul ((((h1.add h2).add h3).add h4).add h5)
  refine squeeze_zero' (Eventually.of_forall fun k ↦ Finset.sum_nonneg fun b _ ↦ ?_) ?_ hB_lim
  · exact mul_nonneg (bernoulliProdWeight_nonneg (hp_k0 k) (hp_k1 k) b)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity))
  · filter_upwards [hN_top.eventually_ge_atTop 3, hm_ev, hn_ev] with k hk3 hmk hnk
    have hNpos : (0 : ℝ) < (N k : ℝ) := by exact_mod_cast (by omega : 0 < N k)
    have hsqrtN_pos : 0 < √(N k : ℝ) := Real.sqrt_pos.mpr hNpos
    have hratio (b : Fin (N k) → Bool)
        (hb : (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)) :
        (coupledDiscrepancyCount (N k) (m k) b : ℝ) / (#(coupledActiveSet (N k) (m k) b) : ℝ) ≤
          δ k := by
      have hmin : (min (m k) (n k) : ℝ) ≤ (#(coupledActiveSet (N k) (m k) b) : ℝ) := by
        exact_mod_cast min_le_card_coupledActiveSet (hmn k) b
      have hAb : c_p * (N k : ℝ) ≤ (#(coupledActiveSet (N k) (m k) b) : ℝ) :=
        (le_min hmk hnk).trans (by simpa [Nat.cast_min] using hmin)
      have hA_pos : 0 < c_p * (N k : ℝ) := mul_pos hc_p_pos hNpos
      have hdiv_le : ((coupledDiscrepancyCount (N k) (m k) b : ℝ) /
            (#(coupledActiveSet (N k) (m k) b) : ℝ)) ^ 2 ≤
          ((N k : ℝ) * √(N k : ℝ)) / (c_p * (N k : ℝ)) ^ 2 := by
        rw [div_pow]
        exact div_le_div₀ (by positivity) hb (pow_pos hA_pos 2)
          (pow_le_pow_left₀ hA_pos.le hAb 2)
      have hsq : ((coupledDiscrepancyCount (N k) (m k) b : ℝ) /
          (#(coupledActiveSet (N k) (m k) b) : ℝ)) ^ 2 ≤ (δ k) ^ 2 := by
        refine hdiv_le.trans_eq ?_
        have heq : ((N k : ℝ) * √(N k : ℝ)) / (c_p * (N k : ℝ)) ^ 2 =
            (c_p ^ 2 * √(N k : ℝ))⁻¹ := by
          field_simp [hNpos.ne', hc_p_pos.ne', hsqrtN_pos.ne']
          rw [Real.sq_sqrt hNpos.le]
        rw [heq]; dsimp only [δ]; rw [Real.sq_sqrt (by positivity)]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    exact sum_coupled_goodEvent_diff_sq_le hk3 (hm_le k) (hp_k0 k) (hp_k1 k)
      (hK₁_bdd k) (hK₂_bdd k) (Real.sqrt_nonneg _) hCg_pos.le (hg_zero k) (hg_bdd k)
      (hW_symm k) (hW_hollow k) (hW'2_bdd k) hratio

end CouplingAsymptoticHelpers

/-! ### 3. Hoeffding Permutation Central Limit Theorem -/

section PermCLT

/-- **Hoeffding combinatorial central limit theorem for linear-plus-quadratic permutation graph
statistics**: under `m k / N k → p ∈ (0, 1)`, variance convergence to `v : ℝ≥0`, bounded
Frobenius norm, row-fourth-moment decay `O(1 / N k)`, linear third-moment decay, vanishing
maximum absolute row sum, vanishing weighted two-path hub sum, and vanishing four-cycle sum,
the standardized linear-plus-quadratic permutation statistic under
`Equiv.Perm.uniformMeasure (Fin (N k))` converges in distribution to `gaussianReal 0 v`. -/
theorem tendstoInDistribution_hoeffdingPermStat
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {v : ℝ≥0}
    {m n N : ℕ → ℕ} (hmn : ∀ k, m k + n k = N k)
    [∀ k, MeasurableSpace (Equiv.Perm (Fin (N k)))]
    [∀ k, MeasurableSingletonClass (Equiv.Perm (Fin (N k)))]
    (hN_top : Tendsto N atTop atTop)
    (hp_lim : Tendsto (fun k ↦ (m k : ℝ) / (N k : ℝ)) atTop (𝓝 p))
    (g : (k : ℕ) → Fin (N k) → ℝ)
    (W : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ)
    (hg_zero : ∀ k, (∑ i : Fin (N k), g k i) = 0)
    (hW_symm : ∀ k, (W k).IsSymm) (hW_hollow : ∀ k, IsHollowMatrix (W k))
    (hvar : Tendsto
      (fun k ↦ (∑ i : Fin (N k), (g k i) ^ 2) +
        graphWeightSum2 (graphDoubleCenteredMatrix (W k)) (graphDoubleCenteredMatrix (W k)))
      atTop (𝓝 (v : ℝ)))
    (hW2_bdd : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k, graphWeightSum2 (W k) (W k) ≤ C₀)
    (hCond1 : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ k,
      graphEdgeFourthMomentSum (W k) ≤ C₁ / (N k : ℝ))
    (hCond2 : Tendsto (fun k ↦ ∑ i : Fin (N k), |g k i| ^ 3) atTop (𝓝 0))
    (hCond3 : Tendsto (fun k ↦ graphMaxAbsRowSum (W k)) atTop (𝓝 0))
    (hCond4 : Tendsto (fun k ↦ ∑ l : Fin (N k), ∑ i : Fin (N k),
      ∑ j ∈ Finset.univ.erase i, |W k i l * W k j l| * |g k i| * |g k j|) atTop (𝓝 0))
    (hCond5 : Tendsto (fun k ↦ graphFourCycleSum (W k)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun k σ ↦
        (√((m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1))))⁻¹ *
            (∑ i ∈ graphSampleX (N k) (m k), g k (σ i)) +
          (√(2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
            ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3))))⁻¹ *
            graphStatX (m k) (graphDoubleCenteredMatrix (W k)) σ)
      atTop (id : ℝ → ℝ)
      (fun k ↦ Equiv.Perm.uniformMeasure (Fin (N k)))
      (gaussianReal 0 v) := by
  let p_k : ℕ → ℝ := fun k ↦ (m k : ℝ) / (N k : ℝ)
  let W' : (k : ℕ) → Matrix (Fin (N k)) (Fin (N k)) ℝ := fun k ↦ graphDoubleCenteredMatrix (W k)
  let c₁_bern : ℕ → ℝ := fun k ↦ (√(p_k k * (1 - p_k k)))⁻¹
  let c₂_bern : ℕ → ℝ := fun k ↦ (√(2 * (p_k k * (1 - p_k k)) ^ 2))⁻¹
  let c₁_perm : ℕ → ℝ := fun k ↦
    (√((m k : ℝ) * (n k : ℝ) / ((N k : ℝ) * ((N k : ℝ) - 1))))⁻¹
  let c₂_perm : ℕ → ℝ := fun k ↦
    (√(2 * (m k : ℝ) * (n k : ℝ) * ((m k : ℝ) - 1) * ((n k : ℝ) - 1) /
      ((N k : ℝ) * ((N k : ℝ) - 1) * ((N k : ℝ) - 2) * ((N k : ℝ) - 3))))⁻¹
  have hp_k0 (k : ℕ) : 0 ≤ p_k k := by dsimp only [p_k]; positivity
  have hp_k1 (k : ℕ) : p_k k ≤ 1 := by
    dsimp only [p_k]
    rcases Nat.eq_zero_or_pos (N k) with h0 | hpos
    · simp [h0]
    · exact div_le_one_of_le₀ (by exact_mod_cast (show m k ≤ N k by have := hmn k; omega))
        (by positivity)
  have hm_le (k : ℕ) : m k ≤ N k := by have := hmn k; omega
  have hCond1W : Tendsto (fun k ↦ graphEdgeFourthMomentSum (W k)) atTop (𝓝 0) := by
    rcases hCond1 with ⟨C₁, _, hC₁⟩
    have hlim : Tendsto (fun k ↦ C₁ / (N k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_const_nhds.mul
        (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hN_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ graphEdgeFourthMomentSum_nonneg (W k)) hC₁
  have hCond1W' : Tendsto (fun k ↦ graphEdgeFourthMomentSum (W' k)) atTop (𝓝 0) :=
    tendsto_graphEdgeFourthMomentSum_doubleCentered hN_top hW_hollow hCond1W hCond3
  obtain ⟨Cg, hCg_pos, hvar_bdd⟩ := eventually_bound_of_tendsto hvar
  have hg_bdd : ∀ k, (∑ i : Fin (N k), (g k i) ^ 2) ≤ Cg := fun k ↦ by
    have hW2_nn : 0 ≤ graphWeightSum2 (W' k) (W' k) := by
      rw [graphWeightSum2_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith [hvar_bdd k]
  have hW'2_bdd : ∀ k, graphWeightSum2 (W' k) (W' k) ≤ Cg := fun k ↦ by
    have hg_nn : 0 ≤ ∑ i : Fin (N k), (g k i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith [hvar_bdd k]
  have hCond4W' := tendsto_twoPath_doubleCentered hN_top hW_hollow ⟨Cg, hCg_pos, hg_bdd⟩
    hW2_bdd hCond3 hCond4
  have hTriW' :
      Tendsto (fun k ↦ ∑ u₁ : Fin (N k), ∑ u₂ : Fin (N k),
        (∑ j : Fin (N k),
          if u₁.val < j.val ∧ u₂.val < j.val then W' k u₁ j * W' k u₂ j else 0) ^ 2)
        atTop (𝓝 0) :=
    (tendsto_upperTri_mul_transpose_doubleCentered hN_top hW_symm hW_hollow
      hW2_bdd hCond1W hCond3 hCond5).congr fun k ↦ by
        rw [graphWeightSum2_def]
        exact Finset.sum_congr rfl fun u₁ _ ↦ Finset.sum_congr rfl fun u₂ _ ↦ by
          rw [graphUpperTri_mul_transpose_apply, sq]
  have hBern := tendstoInDistribution_bernoulliHoeffdingStat hp0 hp1 hp_k0 hp_k1 hp_lim
    (fun k ↦ isSymm_graphDoubleCenteredMatrix (hW_symm k))
    (fun k ↦ isHollowMatrix_graphDoubleCenteredMatrix (W k))
    hvar hCond2 hCond1W' hCond4W' hTriW'
  let μ_k : (k : ℕ) → Measure ((Fin (N k) → Bool) × Equiv.Perm (Fin (N k))) :=
    fun k ↦ coupledPermMeasure (N k) (m k) (p_k k)
  have hprob : ∀ k, IsProbabilityMeasure (μ_k k) :=
    fun k ↦ isProbabilityMeasure_coupledPermMeasure (hm_le k) (hp_k0 k) (hp_k1 k)
  let X_k : (k : ℕ) → ((Fin (N k) → Bool) × Equiv.Perm (Fin (N k))) → ℝ :=
    fun k ω ↦ bernoulliHoeffdingStat (N k) (p_k k) (c₁_bern k) (c₂_bern k) (g k) (W' k) ω.1
  let Y_perm : (k : ℕ) → Equiv.Perm (Fin (N k)) → ℝ := fun k σ ↦
    c₁_perm k * (∑ i ∈ graphSampleX (N k) (m k), g k (σ i)) +
      c₂_perm k * graphStatX (m k) (W' k) σ
  let Y_k : (k : ℕ) → ((Fin (N k) → Bool) × Equiv.Perm (Fin (N k))) → ℝ :=
    fun k ω ↦ Y_perm k ω.2
  have hX_clt : TendstoInDistribution X_k atTop (id : ℝ → ℝ) μ_k (gaussianReal 0 v) :=
    tendstoInDistribution_comp_of_map_eq (fun _ ↦ measurable_fst)
      (fun k ↦ coupledPermMeasure_map_fst (hm_le k) (hp_k0 k) (hp_k1 k))
      (fun _ ↦ Measurable.of_discrete) hBern
  have hY_clt : TendstoInDistribution Y_k atTop (id : ℝ → ℝ) μ_k (gaussianReal 0 v) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt
      (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ ?_
    have htail := tendsto_goodEvent_compl_bernoulli hmn hN_top
    have hdiff := coupled_goodEvent_diff_sq_tendsto_zero hp0 hp1 hmn hN_top hp_lim g W
      hg_zero hW_symm hW_hollow hCg_pos hg_bdd hW'2_bdd
    have hsum_lim :
        Tendsto (fun k ↦
          (∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) (p_k k) b *
            if ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
            then (1 : ℝ) else 0) +
          ε⁻¹ ^ 2 *
          (∑ b : Fin (N k) → Bool, bernoulliProdWeight (N k) (p_k k) b *
            ((#(coupledPermSet (N k) (m k) b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet (N k) (m k) b,
              if (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ) then
                (Y_perm k σ - bernoulliHoeffdingStat (N k) (p_k k) (c₁_bern k) (c₂_bern k)
                  (g k) (W' k) b) ^ 2
              else 0))) atTop (𝓝 0) := by
      have hadd := htail.add ((tendsto_const_nhds (x := ε⁻¹ ^ 2)).mul hdiff)
      rwa [show (0 : ℝ) + ε⁻¹ ^ 2 * 0 = 0 by ring] at hadd
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_) hsum_lim
    have hmeas_int :
        (μ_k k).real {ω | ε ≤ dist (Y_k k ω) (X_k k ω)} =
          ∫ ω, {ω | ε ≤ dist (Y_k k ω) (X_k k ω)}.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ_k k :=
      (integral_indicator_one MeasurableSet.of_discrete).symm
    rw [hmeas_int]
    let f_ind : (Fin (N k) → Bool) → Equiv.Perm (Fin (N k)) → ℝ := fun b σ ↦
      {ω : (Fin (N k) → Bool) × Equiv.Perm (Fin (N k)) |
        ε ≤ dist (Y_k k ω) (X_k k ω)}.indicator (fun _ ↦ (1 : ℝ)) (b, σ)
    change ∫ ω, f_ind ω.1 ω.2 ∂coupledPermMeasure (N k) (m k) (p_k k) ≤ _
    rw [integral_coupledPermMeasure_cond (hp_k0 k) (hp_k1 k)]
    dsimp only [f_ind]
    have hpt (b : Fin (N k) → Bool) :
        (#(coupledPermSet (N k) (m k) b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet (N k) (m k) b,
            ({ω | ε ≤ dist (Y_k k ω) (X_k k ω)}.indicator (fun _ ↦ (1 : ℝ)) (b, σ)) ≤
          (if ¬ (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
            then (1 : ℝ) else 0) +
          ε⁻¹ ^ 2 *
            ((#(coupledPermSet (N k) (m k) b) : ℝ)⁻¹ * ∑ σ ∈ coupledPermSet (N k) (m k) b,
              if (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ) then
                (Y_perm k σ - bernoulliHoeffdingStat (N k) (p_k k) (c₁_bern k) (c₂_bern k)
                  (g k) (W' k) b) ^ 2
              else 0) := by
      have hcard_pos : (#(coupledPermSet (N k) (m k) b) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (card_coupledPermSet_pos (hm_le k) b).ne'
      by_cases hb : (coupledDiscrepancyCount (N k) (m k) b : ℝ) ^ 2 ≤ (N k : ℝ) * √(N k : ℝ)
      · simp only [hb, not_true_eq_false, ↓reduceIte, zero_add]
        rw [mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        by_cases hdist : ε ≤ dist (Y_k k (b, σ)) (X_k k (b, σ))
        · have hmem : (b, σ) ∈ {ω | ε ≤ dist (Y_k k ω) (X_k k ω)} := hdist
          rw [Set.indicator_of_mem hmem]
          have hsq : ε ^ 2 ≤ (Y_perm k σ - bernoulliHoeffdingStat (N k) (p_k k)
              (c₁_bern k) (c₂_bern k) (g k) (W' k) b) ^ 2 := by
            rw [← sq_abs (Y_perm k σ - _), ← Real.dist_eq]
            exact pow_le_pow_left₀ hε.le hdist 2
          rw [inv_pow]; exact (one_le_inv_mul₀ (sq_pos_of_pos hε)).mpr hsq
        · have hnmem : (b, σ) ∉ {ω | ε ≤ dist (Y_k k ω) (X_k k ω)} := hdist
          rw [Set.indicator_of_notMem hnmem]; positivity
      · simp only [hb, not_false_eq_true, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
        have hsum_le : ∑ σ ∈ coupledPermSet (N k) (m k) b,
            ({ω | ε ≤ dist (Y_k k ω) (X_k k ω)}.indicator (fun _ ↦ (1 : ℝ)) (b, σ)) ≤
            ∑ _σ ∈ coupledPermSet (N k) (m k) b, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> norm_num
        refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard_pos]
    refine (Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hpt b)
      (bernoulliProdWeight_nonneg (hp_k0 k) (hp_k1 k) b)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  refine ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, hY_clt.aemeasurable_limit, ?_⟩
  have : ∀ k, IsProbabilityMeasure ((Equiv.Perm.uniformMeasure (Fin (N k))).map (Y_perm k)) :=
    fun k ↦ (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr
      inferInstance
  have : ∀ k, IsProbabilityMeasure ((μ_k k).map (Y_k k)) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr (hprob k)
  have hlaw :
      (fun k ↦ ((Equiv.Perm.uniformMeasure (Fin (N k))).map (Y_perm k)).toProbabilityMeasure) =
      fun k ↦ ((μ_k k).map (Y_k k)).toProbabilityMeasure := by
    ext k : 1
    rw [Measure.toProbabilityMeasure_inj]
    change (Equiv.Perm.uniformMeasure (Fin (N k))).map (Y_perm k) =
      (μ_k k).map (Y_perm k ∘ Prod.snd)
    rw [← coupledPermMeasure_map_snd (hm_le k) (hp_k0 k) (hp_k1 k),
      Measure.map_map Measurable.of_discrete measurable_snd]
  rw [hlaw]
  exact hY_clt.tendsto

end PermCLT

end ProbabilityTheory

end
