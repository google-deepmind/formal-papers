module

public import PaperLib.Probability.ConvexOrder.Coupling

import PaperLib.Probability.ConvexOrder.Increasing
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# One-Dimensional Strassen Martingale Coupling Theorem

This module proves Strassen's martingale coupling theorem on `ℝ`: two Borel probability measures
`μ` and `ν` on `ℝ` stand in convex stochastic order (`ProbabilityTheory.ConvexOrder μ ν`) if and
only if there exists a transport-plan one-step martingale coupling
(`ProbabilityTheory.IsMartingaleCouplingMeasure π μ ν`), and extends the four-way equivalence
`ProbabilityTheory.tfae_convexOrder_real` to a five-way `List.TFAE` characterization.

The proof proceeds in three stages:
1. **Finite uniform Strassen theorem**: for equal-weight finite empirical measures on `Fin N`
   (`N ≠ 0`) ordered by all convex functions, geometric Hahn–Banach separation on the compact
   convex simplex of column-stochastic matrices yields an atomic martingale coupling plan.
2. **Dyadic survival-quantile approximation**: for any `ConvexOrder μ ν` on `ℝ`, averaging
   `survivalQuantile μ` and `survivalQuantile ν` over the `2 ^ n` dyadic cells of `(0, 1)` produces
   antitone finite empirical sequences that preserve convex order (via right-derivative
   subgradients and summation by parts), converge weakly to `μ` and `ν` (by continuity of
   antitone functions away from countably many points and dominated convergence), and obey uniform
   Jensen first-moment and tail bounds.
3. **Prokhorov weak-limit passage**: relative compactness of transport plans with tight moving
   marginals (`TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet`) extracts a limiting
   coupling `π` of `μ` and `ν`, and uniform tail truncation lifts the martingale identity
   `∫ p, h p.1 * (p.2 - p.1) ∂π = 0` to equality of finite Borel measures on `ℝ`.

## Main declarations

* `ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder_real`: Strassen's
  existence theorem on `ℝ`, constructing a transport-plan martingale coupling `π` from
  `ConvexOrder μ ν`.
* `ProbabilityTheory.exists_isMartingaleCouplingMeasure_iff_convexOrder_real`: Strassen's
  characterization on `ℝ`, proving
  `(∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν) ↔ ConvexOrder μ ν` for Borel
  probability measures `μ` and `ν`.
* `ProbabilityTheory.tfae_convexOrder_martingaleCoupling_real`: five-way `List.TFAE` equivalence on
  `ℝ` extending `ProbabilityTheory.tfae_convexOrder_real` with existence of a transport-plan
  martingale coupling.
* `ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_isCallConvexOrder`: corollary
  producing a martingale coupling directly from call-option order `IsCallConvexOrder μ ν`.
* `ProbabilityTheory.exists_ne_isMartingaleCouplingMeasure_of_convexOrder`,
  `ProbabilityTheory.not_exists_isMartingaleCouplingMeasure_dirac_of_ne`: positive and negative
  non-vacuity / sharpness witnesses on `ℝ`.

## References

* Joshua Habiger, Pratyaydipta Rudra, *Minimally Discrete and Minimally Randomized p-Values*,
  arXiv:2602.18656 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

namespace ProbabilityTheory

/-! ### Stage 1: Finite uniform Strassen theorem via Hahn–Banach separation -/

section FiniteUniformStrassen

private def unifColStochSet (N : ℕ) : Set (Fin N × Fin N → ℝ) :=
  {A | (∀ p, 0 ≤ A p) ∧ ∀ j : Fin N, ∑ i : Fin N, A (i, j) = (N : ℝ)⁻¹}

private lemma convex_unifColStochSet (N : ℕ) : Convex ℝ (unifColStochSet N) := by
  intro A hA B hB a b ha hb hab
  refine ⟨fun p ↦ add_nonneg (mul_nonneg ha (hA.1 p)) (mul_nonneg hb (hB.1 p)), fun j ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hA.2 j, hB.2 j]
  rw [← add_mul, hab, one_mul]

private lemma isCompact_unifColStochSet (N : ℕ) : IsCompact (unifColStochSet N) := by
  have h1 : IsClosed {A : Fin N × Fin N → ℝ | ∀ p, 0 ≤ A p} := by
    rw [show {A : Fin N × Fin N → ℝ | ∀ p, 0 ≤ A p} = ⋂ p, {A | 0 ≤ A p} by ext; simp]
    exact isClosed_iInter fun p ↦ isClosed_le continuous_const (continuous_apply p)
  have h2 : IsClosed {A : Fin N × Fin N → ℝ | ∀ j : Fin N, ∑ i, A (i, j) = (N : ℝ)⁻¹} := by
    rw [show {A : Fin N × Fin N → ℝ | ∀ j, ∑ i, A (i, j) = (N : ℝ)⁻¹} =
        ⋂ j, {A | ∑ i, A (i, j) = (N : ℝ)⁻¹} by ext; simp]
    exact isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨h1.inter h2,
    Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨(N : ℝ)⁻¹, fun A hA ↦ ?_⟩⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro p
  rw [Real.norm_eq_abs, abs_of_nonneg (hA.1 p)]
  exact (Finset.single_le_sum (f := fun i ↦ A (i, p.2)) (fun i _ ↦ hA.1 (i, p.2))
    (Finset.mem_univ p.1)).trans_eq (hA.2 p.2)

private noncomputable def rowBaryMap {N : ℕ} (y : Fin N → ℝ) :
    (Fin N × Fin N → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (fun i ↦ ∑ j : Fin N, A (i, j), fun i ↦ ∑ j : Fin N, A (i, j) * y j)
      map_add' := fun A B ↦ by ext i <;> simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c A ↦ by ext i <;> simp [Finset.mul_sum, mul_assoc] }

private lemma exists_martingaleMatrix {N : ℕ} [NeZero N] (x y : Fin N → ℝ)
    (hcx : ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g → ∑ i : Fin N, g (x i) ≤ ∑ j : Fin N, g (y j)) :
    ∃ A ∈ unifColStochSet N,
      (∀ i : Fin N, ∑ j : Fin N, A (i, j) = (N : ℝ)⁻¹) ∧
      (∀ i : Fin N, ∑ j : Fin N, A (i, j) * y j = (N : ℝ)⁻¹ * x i) := by
  let L := rowBaryMap y
  let w : (Fin N → ℝ) × (Fin N → ℝ) := (fun _ ↦ (N : ℝ)⁻¹, fun i ↦ (N : ℝ)⁻¹ * x i)
  have hmem : w ∈ L '' unifColStochSet N := by
    by_contra hnot
    obtain ⟨Φ, u₀, hΦ_lt, hu₀_lt⟩ := geometric_hahn_banach_closed_point
      ((convex_unifColStochSet N).linear_image L.toLinearMap)
      ((isCompact_unifColStochSet N).image L.continuous).isClosed hnot
    let u : Fin N → ℝ := fun i ↦ Φ (Pi.single i 1, 0)
    let v : Fin N → ℝ := fun i ↦ Φ (0, Pi.single i 1)
    have hΦ_eq : ∀ a b : Fin N → ℝ, Φ (a, b) = ∑ i : Fin N, (u i * a i + v i * b i) := fun a b ↦ by
      have hdecomp : (a, b) = ∑ i : Fin N, (a i • (Pi.single i (1 : ℝ), (0 : Fin N → ℝ)) +
          b i • ((0 : Fin N → ℝ), Pi.single i (1 : ℝ))) := by
        ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp only [u, v]; ring
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
    let g : ℝ → ℝ := fun z ↦ Finset.univ.sup' hne (fun i : Fin N ↦ u i + v i * z)
    have hg_conv : ConvexOn ℝ Set.univ g :=
      convexOn_finset_sup'_affine Finset.univ hne u (fun i ↦ v i • ContinuousLinearMap.id ℝ ℝ)
    choose i₀ hi₀ using fun j : Fin N ↦
      Finset.exists_mem_eq_sup' hne (fun i : Fin N ↦ u i + v i * y j)
    classical
    let A : Fin N × Fin N → ℝ := fun p ↦ if p.1 = i₀ p.2 then (N : ℝ)⁻¹ else 0
    have hA_mem : A ∈ unifColStochSet N :=
      ⟨fun p ↦ by dsimp only [A]; split_ifs <;> positivity, fun j ↦ by simp [A]⟩
    have hΦ_LA : Φ (L A) = (N : ℝ)⁻¹ * ∑ j : Fin N, g (y j) := by
      change Φ (fun i ↦ ∑ j : Fin N, A (i, j), fun i ↦ ∑ j : Fin N, A (i, j) * y j) = _
      rw [hΦ_eq]
      calc ∑ i : Fin N, (u i * ∑ j : Fin N, A (i, j) + v i * ∑ j : Fin N, A (i, j) * y j)
          = ∑ i : Fin N, ∑ j : Fin N, A (i, j) * (u i + v i * y j) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin N, ∑ i : Fin N, A (i, j) * (u i + v i * y j) := Finset.sum_comm
        _ = ∑ j : Fin N, (N : ℝ)⁻¹ * (u (i₀ j) + v (i₀ j) * y j) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [A]
        _ = (N : ℝ)⁻¹ * ∑ j : Fin N, g (y j) := by
            rw [← Finset.mul_sum]
            exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ (hi₀ j).2.symm)
    have hΦ_w : Φ w ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i) := by
      rw [hΦ_eq]
      calc ∑ i : Fin N, (u i * (N : ℝ)⁻¹ + v i * ((N : ℝ)⁻¹ * x i))
          = (N : ℝ)⁻¹ * ∑ i : Fin N, (u i + v i * x i) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
              Finset.le_sup' (fun k : Fin N ↦ u k + v k * x i) (Finset.mem_univ i)) (by positivity)
    have hstrict : (N : ℝ)⁻¹ * ∑ j : Fin N, g (y j) < (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i) :=
      calc (N : ℝ)⁻¹ * ∑ j : Fin N, g (y j) = Φ (L A) := hΦ_LA.symm
        _ < u₀ := hΦ_lt _ ⟨A, hA_mem, rfl⟩
        _ < Φ w := hu₀_lt
        _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, g (x i) := hΦ_w
    linarith [mul_le_mul_of_nonneg_left (hcx g hg_conv) (inv_nonneg.mpr hNpos.le)]
  obtain ⟨A, hA_mem, hLA⟩ := hmem
  exact ⟨A, hA_mem, fun i ↦ congrFun (congrArg Prod.fst hLA) i,
    fun i ↦ congrFun (congrArg Prod.snd hLA) i⟩

private noncomputable def unifEmpMeasure {N : ℕ} (x : Fin N → ℝ) : Measure ℝ :=
  finiteAtomicMeasure (fun _ : Fin N ↦ (N : ℝ)⁻¹) x

private lemma isProbabilityMeasure_unifEmpMeasure {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    IsProbabilityMeasure (unifEmpMeasure x) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine (hasFiniteFirstMoment_finiteAtomicMeasure (fun _ ↦ by positivity) ?_ x
    ).isProbabilityMeasure
  simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hNpos.ne']

private lemma exists_isMartingaleCouplingMeasure_unifEmpMeasure {N : ℕ} [NeZero N]
    (x y : Fin N → ℝ)
    (hcx : ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g → ∑ i : Fin N, g (x i) ≤ ∑ j : Fin N, g (y j)) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π (unifEmpMeasure x) (unifEmpMeasure y) := by
  obtain ⟨A, hA_mem, hrow, hbary⟩ := exists_martingaleMatrix x y hcx
  let π : Measure (ℝ × ℝ) := finiteAtomicMeasure A (fun p : Fin N × Fin N ↦ (x p.1, y p.2))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum_A : ∑ p : Fin N × Fin N, A p = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hNpos.ne']
  have : IsProbabilityMeasure π :=
    (hasFiniteFirstMoment_finiteAtomicMeasure hA_mem.1 hsum_A _).isProbabilityMeasure
  have : IsProbabilityMeasure (unifEmpMeasure x) := isProbabilityMeasure_unifEmpMeasure x
  have : IsProbabilityMeasure (unifEmpMeasure y) := isProbabilityMeasure_unifEmpMeasure y
  have hfst : π.map Prod.fst = unifEmpMeasure x := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply measurable_fst hs, finiteAtomicMeasure_apply A _ (measurable_fst hs),
      unifEmpMeasure, finiteAtomicMeasure_apply _ x hs, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hind : ∀ j : Fin N, (Prod.fst ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x i, y j) =
        s.indicator 1 (x i) := fun _ ↦ by by_cases hxi : x i ∈ s <;> simp [hxi]
    simp_rw [hind, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hA_mem.1 (i, j)), hrow i]
  have hsnd : π.map Prod.snd = unifEmpMeasure y := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply measurable_snd hs, finiteAtomicMeasure_apply A _ (measurable_snd hs),
      unifEmpMeasure, finiteAtomicMeasure_apply _ y hs, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hind : ∀ i : Fin N, (Prod.snd ⁻¹' s).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x i, y j) =
        s.indicator 1 (y j) := fun _ ↦ by by_cases hyj : y j ∈ s <;> simp [hyj]
    simp_rw [hind, ← Finset.sum_mul,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hA_mem.1 (i, j)), hA_mem.2 j]
  refine ⟨π, isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨⟨hfst, hsnd⟩, inferInstance, integrable_finiteAtomicMeasure _ _ id,
      integrable_finiteAtomicMeasure _ _ id, fun s hs ↦ ?_⟩⟩
  rw [← integral_indicator (hs.prod MeasurableSet.univ), ← integral_indicator hs,
    integral_finiteAtomicMeasure hA_mem.1 (fun p : Fin N × Fin N ↦ (x p.1, y p.2))
      ((s ×ˢ Set.univ).indicator Prod.snd), unifEmpMeasure,
    integral_finiteAtomicMeasure (fun _ ↦ by positivity) x (s.indicator fun t ↦ t),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i ∈ s
  · have hmem : ∀ j : Fin N, (x i, y j) ∈ s ×ˢ (Set.univ : Set ℝ) := fun j ↦ ⟨hxi, mem_univ _⟩
    simp_rw [Set.indicator_of_mem (hmem _), Set.indicator_of_mem hxi, smul_eq_mul]
    exact hbary i
  · have hnot : ∀ j : Fin N, (x i, y j) ∉ s ×ˢ (Set.univ : Set ℝ) := fun j h ↦ hxi h.1
    simp_rw [Set.indicator_of_notMem (hnot _), Set.indicator_of_notMem hxi, smul_zero,
      Finset.sum_const_zero]

end FiniteUniformStrassen

/-! ### Stage 2: Dyadic survival-quantile cell averages -/

section DyadicApproximation

private noncomputable def dyadicCell (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ioo ((k : ℝ) / (2 ^ n : ℝ)) (((k : ℝ) + 1) / (2 ^ n : ℝ))

private lemma dyadicCell_subset_Ioo (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicCell n k ⊆ Set.Ioo (0 : ℝ) 1 := by
  intro u hu
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hk_lt : (k : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg k.val) h2pos.le).trans_lt hu.1,
    hu.2.trans_le ((div_le_one h2pos).mpr hk_lt)⟩

private lemma volume_real_dyadicCell (n : ℕ) (k : Fin (2 ^ n)) :
    volume.real (dyadicCell n k) = ((2 ^ n : ℝ))⁻¹ := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hle : (k : ℝ) / (2 ^ n : ℝ) ≤ ((k : ℝ) + 1) / (2 ^ n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) h2pos.le
  rw [dyadicCell, Real.volume_real_Ioo_of_le hle, ← sub_div, add_sub_cancel_left, one_div]

private lemma setIntegral_dyadic_eq_sum (n : ℕ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) {m : ℕ} (hm : m ≤ 2 ^ n) :
    ∫ u in Set.Ioo (0 : ℝ) ((m : ℝ) / (2 ^ n : ℝ)), g u =
      ∑ k : Fin (2 ^ n) with k.val < m, ∫ u in dyadicCell n k, g u := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  induction m with
  | zero => simp
  | succ r ih =>
    have hr_lt : r < 2 ^ n := Nat.lt_of_succ_le hm
    let kr : Fin (2 ^ n) := ⟨r, hr_lt⟩
    have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦ k.val < r + 1) =
        insert kr (Finset.univ.filter fun k : Fin (2 ^ n) ↦ k.val < r) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kr]; omega
    have hnm : kr ∉ Finset.univ.filter fun k : Fin (2 ^ n) ↦ k.val < r := by simp [kr]
    rw [hfilt, Finset.sum_insert hnm, ← ih hr_lt.le]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp [dyadicCell, kr]
    · have ha : (0 : ℝ) < (r : ℝ) / (2 ^ n : ℝ) := by positivity
      have hb : (r : ℝ) / (2 ^ n : ℝ) ≤ ((r : ℝ) + 1) / (2 ^ n : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2pos.le
      have hdisj : Disjoint (Set.Ioo (0 : ℝ) ((r : ℝ) / (2 ^ n : ℝ)))
          (Set.Ico ((r : ℝ) / (2 ^ n : ℝ)) (((r : ℝ) + 1) / (2 ^ n : ℝ))) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
      have hsub1 : Set.Ioo (0 : ℝ) ((r : ℝ) / (2 ^ n : ℝ)) ⊆ Set.Ioo 0 1 :=
        Set.Ioo_subset_Ioo_right ((div_le_one h2pos).mpr (by exact_mod_cast hr_lt.le))
      have hsub2 : Set.Ico ((r : ℝ) / (2 ^ n : ℝ)) (((r : ℝ) + 1) / (2 ^ n : ℝ)) ⊆
          Set.Ioo 0 1 := fun u hu ↦
        ⟨ha.trans_le hu.1, hu.2.trans_le ((div_le_one h2pos).mpr (by exact_mod_cast hm))⟩
      rw [Nat.cast_succ, ← Set.Ioo_union_Ico_eq_Ioo ha hb,
        setIntegral_union hdisj measurableSet_Ico (hg.mono_set hsub1) (hg.mono_set hsub2),
        integral_Ico_eq_integral_Ioo, add_comm]
      rfl

private lemma setIntegral_Ioo_zero_one_eq_sum_dyadicCell (n : ℕ) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioo (0 : ℝ) 1)) :
    ∫ u in Set.Ioo (0 : ℝ) 1, g u = ∑ k : Fin (2 ^ n), ∫ u in dyadicCell n k, g u := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hfull := setIntegral_dyadic_eq_sum n hg le_rfl
  have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦ k.val < 2 ^ n) = Finset.univ := by
    ext k; simp
  have hcast : ((2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) = 1 := by push_cast; exact div_self h2pos.ne'
  rwa [hcast, hfilt] at hfull

private noncomputable def dyadicQuantileAvg (μ : Measure ℝ) (n : ℕ) (k : Fin (2 ^ n)) : ℝ :=
  (2 ^ n : ℝ) * ∫ u in dyadicCell n k, survivalQuantile μ u

private lemma antitone_dyadicQuantileAvg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (n : ℕ) : Antitone (dyadicQuantileAvg μ n) := by
  have hq_int := (integrableOn_survivalQuantile_iff μ).mpr hμ
  intro j k hjk
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_rfl
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let m : ℝ := (((j : ℝ) + 1) / (2 ^ n : ℝ))
  have hm_mem : m ∈ Set.Ioo (0 : ℝ) 1 := by
    have hj1 : (j : ℝ) + 1 < (2 ^ n : ℝ) := by
      have : j.val + 1 ≤ k.val := hlt
      exact_mod_cast lt_of_le_of_lt this k.isLt
    exact ⟨by positivity, (div_lt_one h2pos).mpr hj1⟩
  have hle_j : ∀ u ∈ dyadicCell n j, survivalQuantile μ m ≤ survivalQuantile μ u := fun u hu ↦
    antitoneOn_survivalQuantile μ (dyadicCell_subset_Ioo n j hu) hm_mem hu.2.le
  have hle_k : ∀ u ∈ dyadicCell n k, survivalQuantile μ u ≤ survivalQuantile μ m := fun u hu ↦ by
    have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    exact antitoneOn_survivalQuantile μ hm_mem (dyadicCell_subset_Ioo n k hu)
      ((div_le_div_of_nonneg_right hjk' h2pos.le).trans hu.1.le)
  have h1 : (2 ^ n : ℝ)⁻¹ * survivalQuantile μ m ≤ ∫ u in dyadicCell n j, survivalQuantile μ u := by
    calc (2 ^ n : ℝ)⁻¹ * survivalQuantile μ m
        = ∫ _ in dyadicCell n j, survivalQuantile μ m := by
          rw [setIntegral_const, smul_eq_mul, volume_real_dyadicCell]
      _ ≤ ∫ u in dyadicCell n j, survivalQuantile μ u :=
          setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            (hq_int.mono_set (dyadicCell_subset_Ioo n j)) measurableSet_Ioo hle_j
  have h2 : ∫ u in dyadicCell n k, survivalQuantile μ u ≤ (2 ^ n : ℝ)⁻¹ * survivalQuantile μ m := by
    calc ∫ u in dyadicCell n k, survivalQuantile μ u
        ≤ ∫ _ in dyadicCell n k, survivalQuantile μ m :=
          setIntegral_mono_on (hq_int.mono_set (dyadicCell_subset_Ioo n k))
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hle_k
      _ = (2 ^ n : ℝ)⁻¹ * survivalQuantile μ m := by
          rw [setIntegral_const, smul_eq_mul, volume_real_dyadicCell]
  exact mul_le_mul_of_nonneg_left (h2.trans h1) h2pos.le

private lemma setIntegral_Ioo_dyadic_eq_sum {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (n : ℕ) {m : ℕ} (hm : m ≤ 2 ^ n) :
    ∫ u in Set.Ioo (0 : ℝ) ((m : ℝ) / (2 ^ n : ℝ)), survivalQuantile μ u =
      (2 ^ n : ℝ)⁻¹ * ∑ k : Fin (2 ^ n) with k.val < m, dyadicQuantileAvg μ n k := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  rw [setIntegral_dyadic_eq_sum n ((integrableOn_survivalQuantile_iff μ).mpr hμ) hm,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [dyadicQuantileAvg]
  rw [inv_mul_cancel_left₀ h2pos.ne']

private lemma convexOn_subgradient_rightDeriv {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (a b : ℝ) :
    derivWithin g (Set.Ioi a) a * (b - a) ≤ g b - g a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hslope := hg.rightDeriv_le_slope_of_mem_interior
      (by rw [interior_univ]; exact mem_univ a) (mem_univ b) hab
    rwa [slope_def_field, le_div_iff₀ (sub_pos.mpr hab)] at hslope
  · simp
  · have hle := (hg.slope_le_leftDeriv_of_mem_interior (mem_univ b)
      (by rw [interior_univ]; exact mem_univ a) hba).trans
      (hg.leftDeriv_le_rightDeriv_of_mem_interior (by rw [interior_univ]; exact mem_univ a))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at hle
    linarith

private lemma sum_convexOn_le_of_prefix_sum_le {N : ℕ} [NeZero N] {x y : Fin N → ℝ}
    (hx : Antitone x)
    (hpref : ∀ m : ℕ, m ≤ N →
      ∑ k : Fin N with k.val < m, x k ≤ ∑ k : Fin N with k.val < m, y k)
    (htot : ∑ k : Fin N, x k = ∑ k : Fin N, y k)
    {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) :
    ∑ k : Fin N, g (x k) ≤ ∑ k : Fin N, g (y k) := by
  let d : Fin N → ℝ := fun k ↦ derivWithin g (Set.Ioi (x k)) (x k)
  have hd_anti : Antitone d := fun i j hij ↦
    hg.monotoneOn_rightDeriv (by rw [interior_univ]; exact mem_univ _)
      (by rw [interior_univ]; exact mem_univ _) (hx hij)
  let S : ℕ → ℝ := fun m ↦ ∑ k : Fin N with k.val < m, (y k - x k)
  have hS_nonneg : ∀ m : ℕ, m ≤ N → 0 ≤ S m := fun m hm ↦ by
    dsimp only [S]; rw [Finset.sum_sub_distrib, sub_nonneg]; exact hpref m hm
  have hS_zero : S 0 = 0 := by simp [S]
  have hS_N : S N = 0 := by
    dsimp only [S]
    have hfilt : (Finset.univ.filter fun k : Fin N ↦ k.val < N) = Finset.univ := by ext k; simp
    rw [hfilt, Finset.sum_sub_distrib, htot, sub_self]
  have hS_step : ∀ k : Fin N, S (k.val + 1) - S k.val = y k - x k := fun k ↦ by
    dsimp only [S]
    have hfilt : (Finset.univ.filter fun j : Fin N ↦ j.val < k.val + 1) =
        insert k (Finset.univ.filter fun j : Fin N ↦ j.val < k.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), add_sub_cancel_right]
  have hNpos : 0 < N := NeZero.pos N
  let dNat : ℕ → ℝ := fun r ↦ if hr : r < N then d ⟨r, hr⟩ else 0
  have hreidx : ∑ k : Fin N, d k * (y k - x k) =
      ∑ r ∈ Finset.range (N - 1 + 1), dNat r * (S (r + 1) - S r) := by
    rw [Nat.sub_add_cancel hNpos, ← Fin.sum_univ_eq_sum_range (fun r ↦ dNat r * (S (r + 1) - S r))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [dNat, k.isLt, hS_step k]
  have htele : ∀ m : ℕ,
      ∑ r ∈ Finset.range (m + 1), dNat r * (S (r + 1) - S r) =
        dNat m * S (m + 1) - dNat 0 * S 0 +
          ∑ r ∈ Finset.range m, (dNat r - dNat (r + 1)) * S (r + 1) := by
    intro m; induction m with
    | zero => simp [mul_sub]
    | succ t ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have hsum_nonneg : 0 ≤ ∑ k : Fin N, d k * (y k - x k) := by
    rw [hreidx, htele (N - 1), Nat.sub_add_cancel hNpos, hS_N, hS_zero,
      mul_zero, mul_zero, sub_zero, zero_add]
    refine Finset.sum_nonneg fun r hr ↦ ?_
    have hr' : r < N - 1 := Finset.mem_range.mp hr
    have hr0 : r < N := by omega
    have hr1 : r + 1 < N := by omega
    refine mul_nonneg ?_ (hS_nonneg (r + 1) hr1.le)
    simp only [dNat, hr0, hr1, dite_true, sub_nonneg]
    exact hd_anti (Nat.le_succ r)
  have hsubg : ∑ k : Fin N, d k * (y k - x k) ≤ ∑ k : Fin N, (g (y k) - g (x k)) :=
    Finset.sum_le_sum fun k _ ↦ convexOn_subgradient_rightDeriv hg (x k) (y k)
  rw [Finset.sum_sub_distrib] at hsubg
  linarith

private lemma convexOrder_dyadicQuantileAvg {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ConvexOrder μ ν) (n : ℕ) :
    ∀ g : ℝ → ℝ, ConvexOn ℝ Set.univ g →
      ∑ k : Fin (2 ^ n), g (dyadicQuantileAvg μ n k) ≤
        ∑ k : Fin (2 ^ n), g (dyadicQuantileAvg ν n k) := by
  have hμ := h.hasFiniteFirstMoment_left.integrable_id
  have hν := h.hasFiniteFirstMoment_right.integrable_id
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hq_le : ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∫ u in Set.Ioo 0 p, survivalQuantile μ u ≤ ∫ u in Set.Ioo 0 p, survivalQuantile ν u :=
    ((tfae_isIncreasingConvexOrder_real hμ hν).out 1 5).mp h.isIncreasingConvexOrder
  have hpref : ∀ m : ℕ, m ≤ 2 ^ n →
      ∑ k : Fin (2 ^ n) with k.val < m, dyadicQuantileAvg μ n k ≤
        ∑ k : Fin (2 ^ n) with k.val < m, dyadicQuantileAvg ν n k := fun m hm ↦ by
    have hscale : ∀ {a b : ℝ}, (2 ^ n : ℝ)⁻¹ * a ≤ (2 ^ n : ℝ)⁻¹ * b → a ≤ b := fun hab ↦ by
      have := mul_le_mul_of_nonneg_left hab h2pos.le
      rwa [mul_inv_cancel_left₀ h2pos.ne', mul_inv_cancel_left₀ h2pos.ne'] at this
    refine hscale ?_
    rw [← setIntegral_Ioo_dyadic_eq_sum hμ n hm, ← setIntegral_Ioo_dyadic_eq_sum hν n hm]
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp
    · rcases eq_or_lt_of_le hm with rfl | hm_lt
      · have hcast : ((2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) = 1 := by push_cast; exact div_self h2pos.ne'
        rw [hcast, setIntegral_survivalQuantile_eq_integral μ,
          setIntegral_survivalQuantile_eq_integral ν, h.integral_id_eq]
      · exact hq_le ((m : ℝ) / (2 ^ n : ℝ))
          ⟨by positivity, (div_lt_one h2pos).mpr (by exact_mod_cast hm_lt)⟩
  have htot : ∑ k : Fin (2 ^ n), dyadicQuantileAvg μ n k =
      ∑ k : Fin (2 ^ n), dyadicQuantileAvg ν n k := by
    have hfilt : (Finset.univ.filter fun k : Fin (2 ^ n) ↦ k.val < 2 ^ n) = Finset.univ := by
      ext k; simp
    have hcast : ((2 ^ n : ℕ) : ℝ) / (2 ^ n : ℝ) = 1 := by push_cast; exact div_self h2pos.ne'
    have h1 := setIntegral_Ioo_dyadic_eq_sum hμ n (le_refl (2 ^ n))
    have h2 := setIntegral_Ioo_dyadic_eq_sum hν n (le_refl (2 ^ n))
    rw [hcast, setIntegral_survivalQuantile_eq_integral μ, hfilt] at h1
    rw [hcast, setIntegral_survivalQuantile_eq_integral ν, hfilt] at h2
    exact mul_left_cancel₀ (inv_ne_zero h2pos.ne') (by rw [← h1, ← h2, h.integral_id_eq])
  exact fun _ hg ↦ sum_convexOn_le_of_prefix_sum_le (antitone_dyadicQuantileAvg hμ n) hpref htot hg

private lemma integral_unifEmpMeasure_dyadic_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (n : ℕ) {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    (hφc : Continuous φ) (hφμ : Integrable φ μ) :
    ∫ z, φ z ∂(unifEmpMeasure (dyadicQuantileAvg μ n)) ≤ ∫ z, φ z ∂μ := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hq_int := (integrableOn_survivalQuantile_iff μ).mpr hμ
  have hφq_int : IntegrableOn (fun u ↦ φ (survivalQuantile μ u)) (Set.Ioo (0 : ℝ) 1) :=
    (measurePreserving_survivalQuantile μ).integrable_comp_of_integrable hφμ
  have hcell_jensen : ∀ k : Fin (2 ^ n),
      (2 ^ n : ℝ)⁻¹ * φ (dyadicQuantileAvg μ n k) ≤
        ∫ u in dyadicCell n k, φ (survivalQuantile μ u) := fun k ↦ by
    let ρ : Measure ℝ := ENNReal.ofReal (2 ^ n : ℝ) • volume.restrict (dyadicCell n k)
    have : IsProbabilityMeasure ρ := by
      refine ⟨?_⟩
      simp only [ρ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      have hne_top : volume (dyadicCell n k) ≠ ⊤ := by
        dsimp only [dyadicCell]; exact measure_Ioo_lt_top.ne
      have hvol : volume (dyadicCell n k) = ENNReal.ofReal ((2 ^ n : ℝ)⁻¹) := by
        rw [← ENNReal.ofReal_toReal hne_top, ← measureReal_def, volume_real_dyadicCell]
      rw [hvol, ← ENNReal.ofReal_mul h2pos.le, mul_inv_cancel₀ h2pos.ne', ENNReal.ofReal_one]
    have hj := hφ.map_integral_le hφc.continuousOn isClosed_univ
      (ae_of_all ρ fun _ ↦ mem_univ _)
      ((hq_int.mono_set (dyadicCell_subset_Ioo n k)).smul_measure ENNReal.ofReal_ne_top)
      ((hφq_int.mono_set (dyadicCell_subset_Ioo n k)).smul_measure ENNReal.ofReal_ne_top)
    simp only [ρ, integral_smul_measure, ENNReal.toReal_ofReal h2pos.le, smul_eq_mul] at hj
    change φ (dyadicQuantileAvg μ n k) ≤
      (2 ^ n : ℝ) * ∫ u in dyadicCell n k, φ (survivalQuantile μ u) at hj
    have := mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr h2pos.le)
    rwa [inv_mul_cancel_left₀ h2pos.ne'] at this
  rw [unifEmpMeasure, integral_finiteAtomicMeasure (fun _ ↦ by positivity)]
  simp only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc ∑ k : Fin (2 ^ n), (2 ^ n : ℝ)⁻¹ * φ (dyadicQuantileAvg μ n k)
      ≤ ∑ k : Fin (2 ^ n), ∫ u in dyadicCell n k, φ (survivalQuantile μ u) :=
        Finset.sum_le_sum fun k _ ↦ hcell_jensen k
    _ = ∫ u in Set.Ioo (0 : ℝ) 1, φ (survivalQuantile μ u) :=
        (setIntegral_Ioo_zero_one_eq_sum_dyadicCell n hφq_int).symm
    _ = ∫ z, φ z ∂μ := by
        rw [← integral_map (measurable_survivalQuantile μ).aemeasurable hφc.aestronglyMeasurable,
          map_survivalQuantile_volume_Ioo]

private noncomputable def dyadicStepFun (μ : Measure ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  if h : 0 < u ∧ u < 1 then
    dyadicQuantileAvg μ n ⟨Nat.floor ((2 ^ n : ℝ) * u), by
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hlt : (2 ^ n : ℝ) * u < ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith [h.2]
      exact (Nat.floor_lt (mul_nonneg h2pos.le h.1.le)).mpr hlt⟩
  else 0

private lemma measurable_dyadicStepFun (μ : Measure ℝ) (n : ℕ) :
    Measurable (dyadicStepFun μ n) := by
  have hfl_meas : Measurable (fun u : ℝ ↦ Nat.floor ((2 ^ n : ℝ) * u)) :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  let g : ℕ → ℝ := fun k ↦ if hk : k < 2 ^ n then dyadicQuantileAvg μ n ⟨k, hk⟩ else 0
  have hEq : dyadicStepFun μ n =
      Set.indicator (Set.Ioo (0 : ℝ) 1) (fun u ↦ g (Nat.floor ((2 ^ n : ℝ) * u))) := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hlt : (2 ^ n : ℝ) * u < ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith [hu.2]
      have hfl_lt : Nat.floor ((2 ^ n : ℝ) * u) < 2 ^ n :=
        (Nat.floor_lt (mul_nonneg h2pos.le hu.1.le)).mpr hlt
      simp [dyadicStepFun, hu.1, hu.2, g, hfl_lt]
    · simp [dyadicStepFun, (show ¬ (0 < u ∧ u < 1) from hu), hu]
  rw [hEq]
  exact ((measurable_from_nat (f := g)).comp hfl_meas).indicator measurableSet_Ioo

private lemma integral_unifEmpMeasure_dyadic_eq_setIntegral {μ : Measure ℝ} (n : ℕ) (f : ℝ →ᵇ ℝ) :
    ∫ z, f z ∂(unifEmpMeasure (dyadicQuantileAvg μ n)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, f (dyadicStepFun μ n u) := by
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hstep_on_cell : ∀ (k : Fin (2 ^ n)) (u : ℝ), u ∈ dyadicCell n k →
      dyadicStepFun μ n u = dyadicQuantileAvg μ n k := fun k u hu ↦ by
    have hu01 := dyadicCell_subset_Ioo n k hu
    have hfl : Nat.floor ((2 ^ n : ℝ) * u) = k.val :=
      (Nat.floor_eq_iff (mul_nonneg h2pos.le hu01.1.le)).mpr
        ⟨(div_le_iff₀' h2pos).mp hu.1.le, (lt_div_iff₀' h2pos).mp hu.2⟩
    simp only [dyadicStepFun, hu01.1, hu01.2, and_self, dite_true]
    exact congrArg _ (Fin.ext hfl)
  have hint_full : IntegrableOn (fun u ↦ f (dyadicStepFun μ n u)) (Set.Ioo (0 : ℝ) 1) :=
    Integrable.of_bound
      (f.continuous.measurable.comp (measurable_dyadicStepFun μ n)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun u ↦ f.norm_coe_le_norm _)
  rw [setIntegral_Ioo_zero_one_eq_sum_dyadicCell n hint_full, unifEmpMeasure,
    integral_finiteAtomicMeasure (fun _ ↦ by positivity)]
  simp only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (2 ^ n : ℝ)⁻¹ * f (dyadicQuantileAvg μ n k)
      = ∫ _ in dyadicCell n k, f (dyadicQuantileAvg μ n k) := by
        rw [setIntegral_const, smul_eq_mul, volume_real_dyadicCell]
    _ = ∫ u in dyadicCell n k, f (dyadicStepFun μ n u) :=
        setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [hstep_on_cell k u hu]

private lemma tendsto_unifEmpMeasure_dyadic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) :
    Tendsto
      (fun n ↦ @Measure.toProbabilityMeasure ℝ _ (unifEmpMeasure (dyadicQuantileAvg μ n))
        (isProbabilityMeasure_unifEmpMeasure _))
      atTop (𝓝 μ.toProbabilityMeasure) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  change Tendsto (fun n ↦ ∫ z, f z ∂(unifEmpMeasure (dyadicQuantileAvg μ n))) atTop
    (𝓝 (∫ z, f z ∂μ))
  simp_rw [integral_unifEmpMeasure_dyadic_eq_setIntegral]
  have hrhs : ∫ z, f z ∂μ = ∫ u in Set.Ioo (0 : ℝ) 1, f (survivalQuantile μ u) := by
    conv_lhs => rw [← map_survivalQuantile_volume_Ioo μ]
    exact integral_map (measurable_survivalQuantile μ).aemeasurable
      f.continuous.aestronglyMeasurable
  rw [hrhs]
  have hq_int := (integrableOn_survivalQuantile_iff μ).mpr hμ
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp (measurable_dyadicStepFun μ n)).aestronglyMeasurable)
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    (fun _ ↦ ae_of_all _ fun u ↦ f.norm_coe_le_norm _) ?_
  have hdisc := (antitoneOn_survivalQuantile μ).countable_not_continuousWithinAt
  have hae_cont : ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      u ∈ Set.Ioo (0 : ℝ) 1 ∧ ContinuousAt (survivalQuantile μ) u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      compl_mem_ae_iff.mpr (hdisc.measure_zero _)] with u hu hnot
    exact ⟨hu, (ContinuousWithinAt.continuousAt
      (by by_contra hc; exact hnot ⟨hu, hc⟩) (isOpen_Ioo.mem_nhds hu))⟩
  filter_upwards [hae_cont] with u ⟨hu, hcont⟩
  refine (f.continuous.tendsto _).comp (Metric.tendsto_atTop.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  let δ' : ℝ := min δ (min u (1 - u))
  have hδ'_pos : 0 < δ' := lt_min hδ (lt_min hu.1 (sub_pos.mpr hu.2))
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ')
  refine ⟨N, fun n hn ↦ ?_⟩
  have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have h2_gt : (n : ℝ) < (2 ^ n : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have hinv_lt : (2 ^ n : ℝ)⁻¹ < δ' :=
    (inv_lt_comm₀ h2pos hδ'_pos).mpr ((one_div δ' ▸ hN).trans_le
      ((Nat.cast_le.mpr hn).trans h2_gt.le))
  have hlt_cast : (2 ^ n : ℝ) * u < ((2 ^ n : ℕ) : ℝ) := by push_cast; nlinarith [hu.2]
  let k : Fin (2 ^ n) :=
    ⟨Nat.floor ((2 ^ n : ℝ) * u), (Nat.floor_lt (mul_nonneg h2pos.le hu.1.le)).mpr hlt_cast⟩
  have hk_lo : (k : ℝ) / (2 ^ n : ℝ) ≤ u :=
    (div_le_iff₀' h2pos).mpr (Nat.floor_le (mul_nonneg h2pos.le hu.1.le))
  have hk_hi : u < ((k : ℝ) + 1) / (2 ^ n : ℝ) :=
    (lt_div_iff₀' h2pos).mpr (Nat.lt_floor_add_one _)
  rw [show dyadicStepFun μ n u = dyadicQuantileAvg μ n k by simp [dyadicStepFun, hu.1, hu.2, k],
    Real.dist_eq]
  have hdiff_eq : dyadicQuantileAvg μ n k - survivalQuantile μ u =
      (2 ^ n : ℝ) * ∫ t in dyadicCell n k, (survivalQuantile μ t - survivalQuantile μ u) := by
    rw [integral_sub (hq_int.mono_set (dyadicCell_subset_Ioo n k))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)),
      setIntegral_const, smul_eq_mul, volume_real_dyadicCell, mul_sub,
      mul_inv_cancel_left₀ h2pos.ne']
    rfl
  rw [hdiff_eq, abs_mul, abs_of_pos h2pos]
  have hcell_bound : ∀ t ∈ dyadicCell n k,
      |survivalQuantile μ t - survivalQuantile μ u| ≤ ε / 2 := fun t ht ↦ by
    refine (hball ?_).le
    rw [Real.dist_eq, abs_lt]
    have hlen : ((k : ℝ) + 1) / (2 ^ n : ℝ) - (k : ℝ) / (2 ^ n : ℝ) = (2 ^ n : ℝ)⁻¹ := by
      rw [← sub_div, add_sub_cancel_left, one_div]
    constructor <;> linarith [ht.1, ht.2, min_le_left δ (min u (1 - u))]
  have hint_abs : |∫ t in dyadicCell n k, (survivalQuantile μ t - survivalQuantile μ u)| ≤
      (2 ^ n : ℝ)⁻¹ * (ε / 2) :=
    calc |∫ t in dyadicCell n k, (survivalQuantile μ t - survivalQuantile μ u)|
        ≤ ∫ t in dyadicCell n k, |survivalQuantile μ t - survivalQuantile μ u| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in dyadicCell n k, (ε / 2) :=
          setIntegral_mono_on
            ((hq_int.mono_set (dyadicCell_subset_Ioo n k)).sub
              (integrableOn_const (hs := measure_Ioo_lt_top.ne))).norm
            (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hcell_bound
      _ = (2 ^ n : ℝ)⁻¹ * (ε / 2) := by
          rw [setIntegral_const, smul_eq_mul, volume_real_dyadicCell]
  calc (2 ^ n : ℝ) * |∫ t in dyadicCell n k, (survivalQuantile μ t - survivalQuantile μ u)|
      ≤ (2 ^ n : ℝ) * ((2 ^ n : ℝ)⁻¹ * (ε / 2)) := mul_le_mul_of_nonneg_left hint_abs h2pos.le
    _ = ε / 2 := mul_inv_cancel_left₀ h2pos.ne' _
    _ < ε := half_lt_self hε

end DyadicApproximation

/-! ### Stage 3: Prokhorov weak-limit passage and Strassen's theorem on `ℝ` -/

section StrassenProof

private lemma convexOn_tailHinge (M : ℝ) : ConvexOn ℝ Set.univ (fun z : ℝ ↦ max (|z| - M) 0) :=
  (((convexOn_abs_sub_right (0 : ℝ)).congr fun z _ ↦ by simp only [sub_zero] :
    ConvexOn ℝ Set.univ (fun z : ℝ ↦ |z|)).sub
    (concaveOn_const M convex_univ)).sup (convexOn_const 0 convex_univ)

private def clampReal (M z : ℝ) : ℝ := max (-M) (min M z)

private lemma continuous_clampReal (M : ℝ) : Continuous (clampReal M) := by
  unfold clampReal; fun_prop

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (z : ℝ) : |clampReal M z| ≤ M := by
  rw [clampReal, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clampReal_eq {M : ℝ} (hM : 0 ≤ M) (z : ℝ) :
    |z - clampReal M z| = max (|z| - M) 0 := by
  dsimp only [clampReal]
  rcases lt_trichotomy z (-M) with hz1 | rfl | hz2
  · rw [min_eq_right (by linarith), max_eq_left hz1.le, abs_of_neg (by linarith),
      abs_of_neg (by linarith), max_eq_left (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_self, sub_self, abs_zero, abs_neg, abs_of_nonneg hM,
      sub_self, max_self]
  · rcases le_or_gt z M with hz3 | hz4
    · rw [min_eq_right hz3, max_eq_right hz2.le, sub_self, abs_zero]
      exact (max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hz2.le, hz3⟩))).symm
    · rw [min_eq_left hz4.le, max_eq_right (by linarith), abs_of_pos (sub_pos.mpr hz4),
        abs_of_pos (hM.trans_lt hz4), max_eq_left (by linarith)]

private lemma integrable_tailHinge {ξ : Measure ℝ} [IsFiniteMeasure ξ] (hξ : Integrable id ξ)
    (M : ℝ) : Integrable (fun z : ℝ ↦ max (|z| - M) 0) ξ := by
  have hcont : Continuous (fun z : ℝ ↦ max (|z| - M) 0) := by fun_prop
  refine (hξ.norm.add (integrable_const |M|)).mono' hcont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_)
  change ‖max (|z| - M) 0‖ ≤ ‖z‖ + |M|
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (|z| - M) 0), Real.norm_eq_abs]
  exact max_le (by linarith [neg_le_abs M]) (add_nonneg (abs_nonneg z) (abs_nonneg M))

private lemma tendsto_integral_tailHinge {μ : Measure ℝ} (hμ : Integrable id μ) :
    Tendsto (fun M : ℕ ↦ ∫ z, max (|z| - (M : ℝ)) 0 ∂μ) atTop (𝓝 0) := by
  have hbound : ∀ (M : ℕ) (z : ℝ), ‖max (|z| - (M : ℝ)) 0‖ ≤ ‖z‖ := fun M z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (abs_nonneg z)
  have hlim : ∀ z : ℝ, Tendsto (fun M : ℕ ↦ max (|z| - (M : ℝ)) 0) atTop (𝓝 0) := fun z ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |z|
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM ↦ ?_⟩)
    exact (max_eq_right (sub_nonpos.mpr (hN.trans (Nat.cast_le.mpr hM)))).symm
  simpa using tendsto_integral_of_dominated_convergence (fun z ↦ ‖z‖)
    (fun M ↦ (by fun_prop : Continuous fun z : ℝ ↦ max (|z| - (M : ℝ)) 0).aestronglyMeasurable)
    hμ.norm (fun M ↦ ae_of_all _ (hbound M)) (ae_of_all _ hlim)

private lemma integrable_boundedContinuous_mul_sub {π : Measure (ℝ × ℝ)}
    (hfst : Integrable (Prod.fst : ℝ × ℝ → ℝ) π) (hsnd : Integrable (Prod.snd : ℝ × ℝ → ℝ) π)
    (htest : ℝ →ᵇ ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ htest p.1 * (p.2 - p.1)) π :=
  ((hsnd.sub hfst).bdd_mul (htest.continuous.comp continuous_fst).aestronglyMeasurable
    (ae_of_all _ fun p ↦ htest.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)

private lemma abs_clampSub_le (htest : ℝ →ᵇ ℝ) (M : ℕ) (r : ℝ × ℝ) :
    |htest r.1 * (clampReal M r.2 - clampReal M r.1)| ≤ ‖htest‖ * (2 * (M : ℝ)) := by
  rw [abs_mul]
  refine mul_le_mul (htest.norm_coe_le_norm r.1) ?_ (abs_nonneg _) (norm_nonneg _)
  calc |clampReal M r.2 - clampReal M r.1| ≤ |clampReal M r.2| + |clampReal M r.1| := abs_sub _ _
    _ ≤ M + M := add_le_add (abs_clampReal_le (Nat.cast_nonneg M) r.2)
        (abs_clampReal_le (Nat.cast_nonneg M) r.1)
    _ = 2 * M := by ring

private lemma integrable_boundedContinuous_mul_clampSub {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π]
    (htest : ℝ →ᵇ ℝ) (M : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ htest p.1 * (clampReal M p.2 - clampReal M p.1)) π :=
  Integrable.of_bound
    ((htest.continuous.comp continuous_fst).mul
      ((continuous_clampReal M).comp continuous_snd |>.sub
        ((continuous_clampReal M).comp continuous_fst))).aestronglyMeasurable
    (‖htest‖ * (2 * M))
    (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).trans_le (abs_clampSub_le htest M p))

private lemma abs_integral_sub_clamp_le {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    [IsProbabilityMeasure π] (hcoupl : TauCeti.IsCoupling π μ ν)
    (hμ : Integrable id μ) (hν : Integrable id ν) (htest : ℝ →ᵇ ℝ) (M : ℕ) :
    |∫ p, htest p.1 * (p.2 - p.1) ∂π -
      ∫ p, htest p.1 * (clampReal M p.2 - clampReal M p.1) ∂π| ≤
      ‖htest‖ * (∫ z, max (|z| - (M : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M : ℝ)) 0 ∂ν) := by
  have : IsProbabilityMeasure μ := hcoupl.fst_eq ▸ inferInstance
  have : IsProbabilityMeasure ν := hcoupl.snd_eq ▸ inferInstance
  have hf1 := integrable_boundedContinuous_mul_sub (hcoupl.integrable_comp_fst hμ)
    (hcoupl.integrable_comp_snd hν) htest
  have hf2 := integrable_boundedContinuous_mul_clampSub (π := π) htest M
  have htail_cont : Continuous (fun z : ℝ ↦ max (|z| - (M : ℝ)) 0) := by fun_prop
  have htail_fst : Integrable (fun p : ℝ × ℝ ↦ max (|p.1| - (M : ℝ)) 0) π :=
    hcoupl.integrable_comp_fst (integrable_tailHinge hμ M)
  have htail_snd : Integrable (fun p : ℝ × ℝ ↦ max (|p.2| - (M : ℝ)) 0) π :=
    hcoupl.integrable_comp_snd (integrable_tailHinge hν M)
  rw [← integral_sub hf1 hf2]
  calc |∫ p, (htest p.1 * (p.2 - p.1) - htest p.1 * (clampReal M p.2 - clampReal M p.1)) ∂π|
      ≤ ∫ p, |htest p.1 * (p.2 - p.1) - htest p.1 * (clampReal M p.2 - clampReal M p.1)| ∂π :=
        abs_integral_le_integral_abs
    _ ≤ ∫ p, ‖htest‖ * (max (|p.1| - (M : ℝ)) 0 + max (|p.2| - (M : ℝ)) 0) ∂π := by
        refine integral_mono (hf1.sub hf2).abs ((htail_fst.add htail_snd).const_mul _) fun p ↦ ?_
        rw [show htest p.1 * (p.2 - p.1) - htest p.1 * (clampReal M p.2 - clampReal M p.1) =
            htest p.1 * ((p.2 - clampReal M p.2) - (p.1 - clampReal M p.1)) by ring, abs_mul]
        refine mul_le_mul (htest.norm_coe_le_norm p.1) ?_ (abs_nonneg _) (norm_nonneg _)
        calc |(p.2 - clampReal M p.2) - (p.1 - clampReal M p.1)|
            ≤ |p.2 - clampReal M p.2| + |p.1 - clampReal M p.1| := abs_sub _ _
          _ = max (|p.1| - (M : ℝ)) 0 + max (|p.2| - (M : ℝ)) 0 := by
              rw [abs_sub_clampReal_eq (Nat.cast_nonneg M),
                abs_sub_clampReal_eq (Nat.cast_nonneg M), add_comm]
    _ = ‖htest‖ * (∫ z, max (|z| - (M : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M : ℝ)) 0 ∂ν) := by
        rw [integral_const_mul, integral_add htail_fst htail_snd,
          hcoupl.integral_comp_fst htail_cont.aestronglyMeasurable,
          hcoupl.integral_comp_snd htail_cont.aestronglyMeasurable]

private lemma integral_boundedContinuous_mul_sub_eq_zero {π : Measure (ℝ × ℝ)} {μ ν : Measure ℝ}
    (hπ : IsMartingaleCouplingMeasure π μ ν) (htest : ℝ →ᵇ ℝ) :
    ∫ p, htest p.1 * (p.2 - p.1) ∂π = 0 := by
  have : IsFiniteMeasure π := hπ.isFiniteMeasure
  let m_fst := MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) Real.measurableSpace
  have hht_sm : StronglyMeasurable[m_fst] (fun p : ℝ × ℝ ↦ htest p.1) :=
    htest.continuous.measurable.stronglyMeasurable.comp_measurable
      (@comap_measurable (ℝ × ℝ) ℝ Real.measurableSpace Prod.fst)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ htest p.1 * p.2) π :=
    (hπ.integrable_snd.bdd_mul (htest.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ htest.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hprod_fst_int : Integrable (fun p : ℝ × ℝ ↦ htest p.1 * p.1) π :=
    (hπ.integrable_fst.bdd_mul (htest.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ htest.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
  have hint_eq : ∫ p, htest p.1 * p.2 ∂π = ∫ p, htest p.1 * p.1 ∂π :=
    (integral_condExp (m := m_fst) measurable_fst.comap_le).symm.trans <|
      integral_congr_ae <|
        (condExp_mul_of_stronglyMeasurable_left hht_sm hprod_int hπ.integrable_snd).trans
          (hπ.condExp_snd_ae_eq.mono fun p hp ↦ by
            simp only [Pi.mul_apply]; exact congrArg (htest p.1 * ·) hp)
  rw [show (fun p : ℝ × ℝ ↦ htest p.1 * (p.2 - p.1)) =
      fun p ↦ htest p.1 * p.2 - htest p.1 * p.1 by ext p; ring,
    integral_sub hprod_int hprod_fst_int, hint_eq, sub_self]

private lemma setIntegral_fst_eq_snd_of_forall_boundedContinuous_mul_eq_zero
    {π : Measure (ℝ × ℝ)} (hfst_int : Integrable (Prod.fst : ℝ × ℝ → ℝ) π)
    (hsnd_int : Integrable (Prod.snd : ℝ × ℝ → ℝ) π)
    (hmart : ∀ h : ℝ →ᵇ ℝ, ∫ p, h p.1 * (p.2 - p.1) ∂π = 0)
    {s : Set ℝ} (hs : MeasurableSet s) :
    ∫ p in s ×ˢ Set.univ, p.2 ∂π = ∫ p in s ×ˢ Set.univ, p.1 ∂π := by
  let posPart : ℝ × ℝ → ℝ := fun p ↦ max (p.2 - p.1) 0
  let negPart : ℝ × ℝ → ℝ := fun p ↦ max (p.1 - p.2) 0
  have hdiff_int : Integrable (fun p : ℝ × ℝ ↦ p.2 - p.1) π := hsnd_int.sub hfst_int
  have hpos_int : Integrable posPart π := hdiff_int.pos_part
  have hneg_int : Integrable negPart π := hdiff_int.neg.pos_part.congr
    (ae_of_all _ fun p ↦ by dsimp only [negPart, Pi.neg_apply]; rw [neg_sub])
  let ν₁ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)).map Prod.fst
  let ν₂ : Measure ℝ := (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)).map Prod.fst
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (posPart p)) :=
    isFiniteMeasure_withDensity_ofReal hpos_int.hasFiniteIntegral
  have : IsFiniteMeasure (π.withDensity fun p ↦ ENNReal.ofReal (negPart p)) :=
    isFiniteMeasure_withDensity_ofReal hneg_int.hasFiniteIntegral
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ Prod.fst
  have : IsFiniteMeasure ν₂ := Measure.isFiniteMeasure_map _ Prod.fst
  have h_wd_int : ∀ (g : ℝ × ℝ → ℝ) (hg_cont : Continuous g) (hg_nn : ∀ p, 0 ≤ g p) (h : ℝ →ᵇ ℝ),
      ∫ x, h x ∂((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) =
        ∫ p, h p.1 * g p ∂π := fun g hg_cont hg_nn h ↦ by
    rw [integral_map measurable_fst.aemeasurable h.continuous.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hg_cont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nn p), smul_eq_mul, mul_comm])
  have hsplit : (fun p : ℝ × ℝ ↦ p.2 - p.1) = fun p ↦ posPart p - negPart p := by
    ext p; dsimp only [posPart, negPart]
    rcases le_total p.1 p.2 with h12 | h21
    · rw [max_eq_left (sub_nonneg.mpr h12), max_eq_right (sub_nonpos.mpr h12)]; ring
    · rw [max_eq_right (sub_nonpos.mpr h21), max_eq_left (sub_nonneg.mpr h21)]; ring
  have hν_eq : ν₁ = ν₂ := ext_of_forall_integral_eq_of_IsFiniteMeasure fun h ↦ by
    have hmul_pos : Integrable (fun p : ℝ × ℝ ↦ h p.1 * posPart p) π :=
      (hpos_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    have hmul_neg : Integrable (fun p : ℝ × ℝ ↦ h p.1 * negPart p) π :=
      (hneg_int.bdd_mul (h.continuous.comp continuous_fst).aestronglyMeasurable
        (ae_of_all _ fun p ↦ h.norm_coe_le_norm p.1)).congr (ae_of_all _ fun _ ↦ rfl)
    rw [h_wd_int posPart (by dsimp only [posPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      h_wd_int negPart (by dsimp only [negPart]; fun_prop) (fun _ ↦ le_max_right _ _) h,
      ← sub_eq_zero, ← integral_sub hmul_pos hmul_neg, ← hmart h]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by
      simpa only [mul_sub] using congrArg (h p.1 * ·) (congrFun hsplit p).symm)
  have hset_eq : ν₁ s = ν₂ s := congrArg (fun m : Measure ℝ ↦ m s) hν_eq
  have hlint_eq : ∀ (g : ℝ × ℝ → ℝ) (hg_nn : ∀ p, 0 ≤ g p) (hg_int : Integrable g π),
      ((π.withDensity fun p ↦ ENNReal.ofReal (g p)).map Prod.fst) s =
        ENNReal.ofReal (∫ p in s ×ˢ Set.univ, g p ∂π) := fun g hg_nn hg_int ↦ by
    rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
      ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ fun _ ↦ hg_nn _),
      ← Set.prod_univ]
  rw [hlint_eq posPart (fun _ ↦ le_max_right _ _) hpos_int,
    hlint_eq negPart (fun _ ↦ le_max_right _ _) hneg_int] at hset_eq
  have heq_real := congrArg ENNReal.toReal hset_eq
  have hs_prod : MeasurableSet (s ×ˢ (Set.univ : Set ℝ)) := hs.prod MeasurableSet.univ
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs_prod fun _ _ ↦ le_max_right _ _)] at heq_real
  have hsub_eq : ∫ p in s ×ˢ Set.univ, (p.2 - p.1) ∂π = 0 := by
    rw [hsplit, integral_sub hpos_int.integrableOn hneg_int.integrableOn, heq_real, sub_self]
  rw [integral_sub hsnd_int.integrableOn hfst_int.integrableOn] at hsub_eq
  exact sub_eq_zero.mp hsub_eq

/-- **Strassen's 1D martingale coupling theorem (existence)**: if two Borel probability measures
`μ` and `ν` on `ℝ` satisfy `ConvexOrder μ ν`, then there exists a transport-plan one-step
martingale coupling `π` on `ℝ × ℝ` between `μ` and `ν`. -/
theorem exists_isMartingaleCouplingMeasure_of_convexOrder_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ConvexOrder μ ν) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν := by
  have hμ := h.hasFiniteFirstMoment_left.integrable_id
  have hν := h.hasFiniteFirstMoment_right.integrable_id
  let μp : ℕ → ProbabilityMeasure ℝ := fun n ↦
    @Measure.toProbabilityMeasure ℝ _ (unifEmpMeasure (dyadicQuantileAvg μ n))
      (isProbabilityMeasure_unifEmpMeasure _)
  let νp : ℕ → ProbabilityMeasure ℝ := fun n ↦
    @Measure.toProbabilityMeasure ℝ _ (unifEmpMeasure (dyadicQuantileAvg ν n))
      (isProbabilityMeasure_unifEmpMeasure _)
  choose πn hπn using fun n : ℕ ↦
    exists_isMartingaleCouplingMeasure_unifEmpMeasure _ _ (convexOrder_dyadicQuantileAvg h n)
  have hπn_prob : ∀ n : ℕ, IsProbabilityMeasure (πn n) := fun n ↦ by
    have := isProbabilityMeasure_unifEmpMeasure (dyadicQuantileAvg μ n)
    exact (hπn n).isCoupling.isProbabilityMeasure
  let πp : ℕ → ProbabilityMeasure (ℝ × ℝ) :=
    fun n ↦ @Measure.toProbabilityMeasure (ℝ × ℝ) _ (πn n) (hπn_prob n)
  have hμ_tend : Tendsto μp atTop (𝓝 μ.toProbabilityMeasure) := tendsto_unifEmpMeasure_dyadic hμ
  have hν_tend : Tendsto νp atTop (𝓝 ν.toProbabilityMeasure) := tendsto_unifEmpMeasure_dyadic hν
  have htight_of_tend : ∀ {ξs : ℕ → ProbabilityMeasure ℝ} {ξ : ProbabilityMeasure ℝ},
      Tendsto ξs atTop (𝓝 ξ) →
      ∃ s ∈ (atTop : Filter ℕ), IsTightMeasureSet ((fun i ↦ (ξs i).toMeasure) '' s) := fun ht ↦ by
    refine ⟨Set.univ, Filter.univ_mem, (isTightMeasureSet_of_isCompact_closure
      (ht.isCompact_insert_range.of_isClosed_subset isClosed_closure
        (closure_minimal (Set.subset_insert _ _) ht.isCompact_insert_range.isClosed))).subset ?_⟩
    rintro - ⟨i, -, rfl⟩; exact ⟨_, Set.mem_range_self i, rfl⟩
  obtain ⟨l', π₀, hl'_ne, _, hπ_tend, hcoupl₀⟩ :=
    TauCeti.exists_isCoupling_tendsto_of_isTightMeasureSet
      (htight_of_tend hμ_tend) (htight_of_tend hν_tend) hμ_tend hν_tend
      (Eventually.of_forall fun n ↦ (hπn n).isCoupling) (πs := πp)
  let π : Measure (ℝ × ℝ) := π₀.toMeasure
  have : IsProbabilityMeasure π := π₀.prop
  have hcoupl : TauCeti.IsCoupling π μ ν := hcoupl₀
  have hmart : ∀ htest : ℝ →ᵇ ℝ, ∫ p, htest p.1 * (p.2 - p.1) ∂π = 0 := fun htest ↦ by
    have hclamp_bound : ∀ M : ℕ,
        |∫ p, htest p.1 * (clampReal (M : ℝ) p.2 - clampReal (M : ℝ) p.1) ∂π| ≤
          ‖htest‖ * (∫ z, max (|z| - (M : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M : ℝ)) 0 ∂ν) := fun M ↦ by
      let F_M : (ℝ × ℝ) →ᵇ ℝ :=
        { toFun := fun p ↦ htest p.1 * (clampReal (M : ℝ) p.2 - clampReal (M : ℝ) p.1)
          continuous_toFun := (htest.continuous.comp continuous_fst).mul
            ((continuous_clampReal M).comp continuous_snd |>.sub
              ((continuous_clampReal M).comp continuous_fst))
          map_bounded' := ⟨2 * (‖htest‖ * (2 * (M : ℝ))), fun p q ↦ by
            rw [Real.dist_eq]
            exact (abs_sub _ _).trans
              (by linarith [abs_clampSub_le htest M p, abs_clampSub_le htest M q])⟩ }
      refine le_of_tendsto
        (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ_tend) F_M).abs)
        (Eventually.of_forall fun n ↦ ?_)
      have := hπn_prob n
      have htail_conv := convexOn_tailHinge (M : ℝ)
      have htail_cont : Continuous (fun z : ℝ ↦ max (|z| - (M : ℝ)) 0) := by fun_prop
      have h0 := (abs_integral_sub_clamp_le (hπn n).isCoupling (hπn n).integrable_id_left
        (hπn n).integrable_id_right htest M).trans
        (mul_le_mul_of_nonneg_left
          (add_le_add
            (integral_unifEmpMeasure_dyadic_le hμ n htail_conv htail_cont
              (integrable_tailHinge hμ M))
            (integral_unifEmpMeasure_dyadic_le hν n htail_conv htail_cont
              (integrable_tailHinge hν M)))
          (norm_nonneg _))
      rwa [integral_boundedContinuous_mul_sub_eq_zero (hπn n) htest, zero_sub, abs_neg] at h0
    have hrhs_tend : Tendsto (fun M : ℕ ↦
        2 * (‖htest‖ * (∫ z, max (|z| - (M : ℝ)) 0 ∂μ + ∫ z, max (|z| - (M : ℝ)) 0 ∂ν)))
        atTop (𝓝 0) := by
      simpa using (((tendsto_integral_tailHinge hμ).add
        (tendsto_integral_tailHinge hν)).const_mul ‖htest‖).const_mul 2
    refine abs_eq_zero.mp (le_antisymm (ge_of_tendsto hrhs_tend (Eventually.of_forall fun M ↦ ?_))
      (abs_nonneg _))
    have h1 := abs_integral_sub_clamp_le hcoupl hμ hν htest M
    have h2 := hclamp_bound M
    have htri := abs_add_le
      (∫ p, htest p.1 * (p.2 - p.1) ∂π -
        ∫ p, htest p.1 * (clampReal (M : ℝ) p.2 - clampReal (M : ℝ) p.1) ∂π)
      (∫ p, htest p.1 * (clampReal (M : ℝ) p.2 - clampReal (M : ℝ) p.1) ∂π)
    rw [sub_add_cancel] at htri
    exact htri.trans (by linarith)
  refine ⟨π, isMartingaleCouplingMeasure_iff_forall_setIntegral_eq.mpr
    ⟨hcoupl, inferInstance, hμ, hν, fun s hs ↦ ?_⟩⟩
  rw [setIntegral_fst_eq_snd_of_forall_boundedContinuous_mul_eq_zero
      (hcoupl.integrable_comp_fst hμ) (hcoupl.integrable_comp_snd hν) hmart hs,
    Set.prod_univ]
  have hμ' : AEStronglyMeasurable (fun x : ℝ ↦ x) (π.map Prod.fst) := by
    rw [hcoupl.measurePreserving_fst.map_eq]; exact hμ.aestronglyMeasurable
  rw [← setIntegral_map hs hμ' measurable_fst.aemeasurable, hcoupl.measurePreserving_fst.map_eq]

/-- **Strassen's 1D martingale coupling theorem**: for Borel probability measures `μ` and `ν` on
`ℝ`, there exists a transport-plan one-step martingale coupling `π` between `μ` and `ν` if and
only if `ConvexOrder μ ν`. -/
theorem exists_isMartingaleCouplingMeasure_iff_convexOrder_real {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν) ↔ ConvexOrder μ ν :=
  ⟨fun ⟨_, hπ⟩ ↦ hπ.convexOrder, exists_isMartingaleCouplingMeasure_of_convexOrder_real⟩

/-- Five-way equivalence (`List.TFAE`) for Borel probability measures `μ` and `ν` on `ℝ`, extending
`ProbabilityTheory.tfae_convexOrder_real` with existence of a transport-plan one-step martingale
coupling `∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν`. -/
theorem tfae_convexOrder_martingaleCoupling_real (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    List.TFAE [
      ConvexOrder μ ν,
      IsConvexOrderLe μ ν,
      IsCallConvexOrder μ ν,
      Integrable id μ ∧ Integrable id ν ∧ (∫ y, y ∂μ = ∫ y, y ∂ν) ∧
        ∀ x : ℝ, measurePotential μ x ≤ measurePotential ν x,
      ∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν] := by
  have h4 := tfae_convexOrder_real μ ν
  tfae_have 1 → 2 := (h4.out 1 2).mp
  tfae_have 2 → 3 := (h4.out 2 3).mp
  tfae_have 3 → 4 := (h4.out 3 4).mp
  tfae_have 4 → 1 := (h4.out 4 1).mp
  tfae_have 1 → 5 := exists_isMartingaleCouplingMeasure_of_convexOrder_real
  tfae_have 5 → 1 := fun ⟨_, hπ⟩ ↦ hπ.convexOrder
  tfae_finish

/-- Corollary: any pair of Borel probability measures `μ` and `ν` on `ℝ` satisfying the
call-option order `IsCallConvexOrder μ ν` admits a transport-plan martingale coupling. -/
theorem exists_isMartingaleCouplingMeasure_of_isCallConvexOrder {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsCallConvexOrder μ ν) :
    ∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π μ ν :=
  exists_isMartingaleCouplingMeasure_of_convexOrder_real h.convexOrder

/-! ### Non-vacuity and sharpness witnesses -/

/-- Strict non-vacuity witness: `Measure.dirac 0` and `barycentricBalayageMeasure (-1) 0 1` are
distinct probability measures on `ℝ` satisfying `ConvexOrder` and hence admitting a martingale
coupling plan via Strassen's theorem. -/
theorem exists_ne_isMartingaleCouplingMeasure_of_convexOrder :
    ∃ (π : Measure (ℝ × ℝ)) (μ ν : Measure ℝ),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ ≠ ν ∧
        ConvexOrder μ ν ∧ IsMartingaleCouplingMeasure π μ ν := by
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := barycentricBalayageMeasure (-1) 0 1
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  have hcx : ConvexOrder μ ν :=
    convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨π, hπ⟩ := exists_isMartingaleCouplingMeasure_of_convexOrder_real hcx
  have hne : μ ≠ ν := by
    intro heq
    have hval := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
    rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
      Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)), Pi.one_apply,
      barycentricBalayageMeasure_zero_singleton] at hval
    exact one_ne_zero hval
  exact ⟨π, μ, ν, inferInstance, hν_prob, hne, hcx, hπ⟩

/-- Sharpness / non-tautology witness: distinct Dirac masses on `ℝ` admit no transport-plan
martingale coupling. -/
theorem not_exists_isMartingaleCouplingMeasure_dirac_of_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ ∃ π : Measure (ℝ × ℝ), IsMartingaleCouplingMeasure π (Measure.dirac a) (Measure.dirac b) := by
  rw [exists_isMartingaleCouplingMeasure_iff_convexOrder_real]
  exact not_convexOrder_dirac_of_ne hab

end StrassenProof

end ProbabilityTheory
