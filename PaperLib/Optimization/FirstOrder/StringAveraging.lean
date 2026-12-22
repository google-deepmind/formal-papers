module

public import PaperLib.Optimization.FirstOrder.PerturbationResilience
public import PaperLib.Optimization.FirstOrder.StringProjection

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Canonical String Schemes and Dynamic String-Averaging Projection Convergence

This module instantiates Censor and Zaslavski's Dynamic String-Averaging Projection (DSAP)
framework on canonical parallel Cimmino and cyclic Kaczmarz schemes and proves strong norm
convergence and bounded perturbation resilience in real Hilbert spaces:

- **Canonical parallel Cimmino and cyclic Kaczmarz schemes** (`namespace Optimization`):
  simultaneous singleton-string sets `Optimization.parallelStringSet` with uniform weights
  `Optimization.uniformStringWeight`, full-sweep cyclic strings `Optimization.cyclicString`, and
  membership in the uniform string-weight class `Optimization.boundedStringPairs`.
- **Uniform additive quasi-Fejér Cauchy criterion** (`namespace Optimization`): boundedness, tail
  oscillation, and strong norm convergence to closed target sets under uniform additive
  quasi-Fejér inequalities with vanishing set distance.
- **Strong convergence and perturbation resilience of DSAP** (`namespace Optimization`): strong
  norm convergence of perturbed and unperturbed DSAP algorithms under Bauschke–Borwein bounded
  regularity (`Optimization.dsap_perturbed_tendsto`, `Optimization.dsap_tendsto`), stationary
  iterate convergence and bounded perturbation resilience of `stringAvgProj`, and unconditional
  proper-space and finite-dimensional specializations (including parallel Cimmino and cyclic
  Kaczmarz schemes).

## Main declarations

- `Optimization.parallelStringSet`, `Optimization.parallelStringSet_def`,
  `Optimization.mem_parallelStringSet_iff`, `Optimization.card_parallelStringSet`,
  `Optimization.uniformStringWeight`, `Optimization.uniformStringWeight_def`,
  `Optimization.uniformStringWeight_apply`, `Optimization.stringAvgProj_parallelStringSet`,
  `Optimization.parallelStringSet_mem_boundedStringPairs`,
  `Optimization.boundedStringPairs_nonempty`.
- `Optimization.cyclicString`, `Optimization.cyclicString_def`,
  `Optimization.length_cyclicString`, `Optimization.mem_cyclicString`,
  `Optimization.stringAvgProj_cyclicString`, `Optimization.cyclicString_mem_boundedStringPairs`.
- `Optimization.isBounded_range_of_norm_sub_le_add`,
  `Optimization.norm_sub_le_two_mul_infDist_add_tsum`,
  `Optimization.exists_mem_and_tendsto_of_norm_sub_le_add_of_tendsto_infDist_zero`.
- `Optimization.dsap_perturbed_tendsto`, `Optimization.dsap_additive_perturbed_tendsto`,
  `Optimization.dsap_tendsto`, `Optimization.tendsto_iterate_stringAvgProj`,
  `Optimization.isBoundedPerturbationResilient_stringAvgProj`,
  `Optimization.dsap_perturbed_tendsto_properSpace`,
  `Optimization.dsap_additive_perturbed_tendsto_properSpace`,
  `Optimization.dsap_perturbed_tendsto_finiteDimensional`,
  `Optimization.dsap_additive_perturbed_tendsto_finiteDimensional`,
  `Optimization.isBoundedPerturbationResilient_cimmino_properSpace`,
  `Optimization.isBoundedPerturbationResilient_cyclicString_properSpace`,
  `Optimization.dsapHalfspaceFamilyFin2`, `Optimization.dsap_halfspace_fin2_witness`.

## References

* Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz, *A necessary condition
  for the guarantee of the superiorization method*, arXiv:2502.03867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Optimization

/-! ### Canonical Parallel Cimmino and Cyclic Kaczmarz String Schemes -/

section CanonicalSchemes

/-- The parallel (Cimmino) string set `Ω_par = {[i] | i : ι}` consisting of all singleton index
strings over a finite index type `ι`. -/
def parallelStringSet (ι : Type*) [Fintype ι] : Finset (List ι) :=
  Finset.univ.map ⟨fun i : ι ↦ [i], fun _ _ h ↦ List.singleton_injective h⟩

/-- Definitional equality for `Optimization.parallelStringSet`. -/
theorem parallelStringSet_def (ι : Type*) [Fintype ι] :
    parallelStringSet ι =
      Finset.univ.map ⟨fun i : ι ↦ [i], fun _ _ h ↦ List.singleton_injective h⟩ :=
  rfl

@[simp, grind =]
theorem mem_parallelStringSet_iff {ι : Type*} [Fintype ι] {t : List ι} :
    t ∈ parallelStringSet ι ↔ ∃ i : ι, [i] = t := by
  rw [parallelStringSet_def, Finset.mem_map]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

@[simp, grind =]
theorem card_parallelStringSet (ι : Type*) [Fintype ι] :
    (parallelStringSet ι).card = Fintype.card ι := by
  simp [parallelStringSet_def]

/-- The uniform weight `w(t) = (Ω.card : ℝ)⁻¹` on a finite string set `Ω`. -/
noncomputable def uniformStringWeight {ι : Type*} (Ω : Finset (List ι)) : List ι → ℝ :=
  fun _ ↦ (Ω.card : ℝ)⁻¹

/-- Definitional equality for `Optimization.uniformStringWeight`. -/
theorem uniformStringWeight_def {ι : Type*} (Ω : Finset (List ι)) :
    uniformStringWeight Ω = fun _ ↦ (Ω.card : ℝ)⁻¹ :=
  rfl

@[simp, grind =]
theorem uniformStringWeight_apply {ι : Type*} (Ω : Finset (List ι)) (t : List ι) :
    uniformStringWeight Ω t = (Ω.card : ℝ)⁻¹ :=
  rfl

/-- On `(parallelStringSet ι, uniformStringWeight (parallelStringSet ι))`, `stringAvgProj`
reduces to Cimmino's simultaneous averaged projection
`(Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Metric.nearestPointProj (Cfam i) x`. -/
theorem stringAvgProj_parallelStringSet {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X]
    [Module ℝ X] {ι : Type*} [Fintype ι] (Cfam : ι → Set X) (x : X) :
    stringAvgProj Cfam (parallelStringSet ι) (uniformStringWeight (parallelStringSet ι)) x =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Metric.nearestPointProj (Cfam i) x := by
  simp only [stringAvgProj_def, uniformStringWeight_apply, card_parallelStringSet,
    ← Finset.smul_sum]
  rw [parallelStringSet_def, Finset.sum_map]
  rfl

/-- Over a finite nonempty index type `ι`, the parallel Cimmino pair
`(parallelStringSet ι, uniformStringWeight (parallelStringSet ι))` belongs to
`boundedStringPairs ι Δ qBar` whenever `Δ ≤ 1 / (Fintype.card ι : ℝ)` and `1 ≤ qBar`. -/
theorem parallelStringSet_mem_boundedStringPairs {ι : Type*} [Fintype ι] [Nonempty ι]
    {Δ : ℝ} {qBar : ℕ} (hΔ : Δ ≤ 1 / (Fintype.card ι : ℝ)) (hq : 1 ≤ qBar) :
    (parallelStringSet ι, uniformStringWeight (parallelStringSet ι)) ∈
      boundedStringPairs ι Δ qBar := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [mem_boundedStringPairs_iff, isBoundedStringWeights_iff, isAdmissibleStringWeights_iff,
    isFitStringSet_iff]
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨i, rfl⟩ := mem_parallelStringSet_iff.mp ht
    exact List.cons_ne_nil i []
  · intro i
    exact ⟨[i], mem_parallelStringSet_iff.mpr ⟨i, rfl⟩, List.mem_singleton_self i⟩
  · intro t _
    rw [uniformStringWeight_apply, card_parallelStringSet]
    exact inv_pos.mpr hcard_pos
  · simp only [uniformStringWeight_apply, card_parallelStringSet, Finset.sum_const,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ hcard_pos.ne'
  · intro t ht
    obtain ⟨i, rfl⟩ := mem_parallelStringSet_iff.mp ht
    refine ⟨hq, ?_⟩
    rw [uniformStringWeight_apply, card_parallelStringSet, ← one_div]
    exact hΔ

/-- Over a finite nonempty index type `ι`, `boundedStringPairs ι Δ qBar` is nonempty whenever
`Δ ≤ 1 / (Fintype.card ι : ℝ)` and `1 ≤ qBar`. -/
theorem boundedStringPairs_nonempty {ι : Type*} [Fintype ι] [Nonempty ι] {Δ : ℝ} {qBar : ℕ}
    (hΔ : Δ ≤ 1 / (Fintype.card ι : ℝ)) (hq : 1 ≤ qBar) :
    (boundedStringPairs ι Δ qBar).Nonempty :=
  ⟨(parallelStringSet ι, uniformStringWeight (parallelStringSet ι)),
    parallelStringSet_mem_boundedStringPairs hΔ hq⟩

/-- The cyclic (Kaczmarz) full-sweep string `(e 0, ..., e (n - 1))` associated with an enumeration
`e : Fin n ≃ ι`. -/
def cyclicString {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) : List ι :=
  (List.finRange n).map e

/-- Definitional equality for `Optimization.cyclicString`. -/
theorem cyclicString_def {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) :
    cyclicString e = (List.finRange n).map e :=
  rfl

@[simp, grind =]
theorem length_cyclicString {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) :
    (cyclicString e).length = n := by
  simp [cyclicString_def]

/-- Every index `i : ι` appears in `cyclicString e` for any equivalence `e : Fin n ≃ ι`. -/
@[simp]
theorem mem_cyclicString {ι : Type*} {n : ℕ} (e : Fin n ≃ ι) (i : ι) :
    i ∈ cyclicString e := by
  rw [cyclicString_def, List.mem_map]
  exact ⟨e.symm i, List.mem_finRange (e.symm i), e.apply_symm_apply i⟩

/-- On the singleton cyclic string set `{cyclicString e}` with unit weight `1`, `stringAvgProj`
coincides with the sequential Kaczmarz sweep `stringProj Cfam (cyclicString e)`. -/
@[grind =]
theorem stringAvgProj_cyclicString {X : Type*} [PseudoMetricSpace X] [AddCommMonoid X]
    [Module ℝ X] {ι : Type*} {n : ℕ} (Cfam : ι → Set X) (e : Fin n ≃ ι) (x : X) :
    stringAvgProj Cfam {cyclicString e} (fun _ ↦ (1 : ℝ)) x =
      stringProj Cfam (cyclicString e) x := by
  simp

/-- Over a nonempty index type `ι`, for any enumeration `e : Fin n ≃ ι`, the cyclic Kaczmarz pair
`({cyclicString e}, fun _ ↦ 1)` belongs to `boundedStringPairs ι Δ qBar` whenever `Δ ≤ 1` and
`n ≤ qBar`. -/
theorem cyclicString_mem_boundedStringPairs {ι : Type*} [Nonempty ι] {n : ℕ} (e : Fin n ≃ ι)
    {Δ : ℝ} {qBar : ℕ} (hΔ : Δ ≤ 1) (hq : n ≤ qBar) :
    ({cyclicString e}, fun _ : List ι ↦ (1 : ℝ)) ∈ boundedStringPairs ι Δ qBar := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [mem_boundedStringPairs_iff, isBoundedStringWeights_iff, isAdmissibleStringWeights_iff,
    isFitStringSet_iff]
  dsimp only
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact List.ne_nil_of_mem (mem_cyclicString e i₀)
  · intro i
    exact ⟨cyclicString e, Finset.mem_singleton_self _, mem_cyclicString e i⟩
  · intro _ _
    exact zero_lt_one
  · simp
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst ht
    exact ⟨by simpa using hq, hΔ⟩

end CanonicalSchemes

/-! ### Uniform Additive Quasi-Fejér Cauchy Criterion and Strong DSAP Convergence -/

section QuasiFejerCauchy

private lemma norm_sub_add_le_add_sum_range {X : Type*} [SeminormedAddCommGroup X] {C : Set X}
    {y : ℕ → X} {e : ℕ → ℝ} (hfejer : ∀ k, ∀ z ∈ C, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k)
    {z : X} (hz : z ∈ C) (k d : ℕ) :
    ‖y (k + d) - z‖ ≤ ‖y k - z‖ + ∑ j ∈ Finset.range d, e (k + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_range_succ]
    linarith [hfejer (k + d) z hz]

private lemma norm_sub_le_add_tsum_shift {X : Type*} [SeminormedAddCommGroup X] {C : Set X}
    {y : ℕ → X} {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hfejer : ∀ k, ∀ z ∈ C, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k) {z : X} (hz : z ∈ C)
    {k m : ℕ} (hkm : k ≤ m) :
    ‖y m - z‖ ≤ ‖y k - z‖ + ∑' j : ℕ, e (k + j) := by
  have hm : m = k + (m - k) := (Nat.add_sub_of_le hkm).symm
  rw [hm]
  have hshift : Summable (fun j ↦ e (k + j)) := he_sum.comp_injective (add_right_injective k)
  exact (norm_sub_add_le_add_sum_range hfejer hz k (m - k)).trans <|
    add_le_add_right (hshift.sum_le_tsum (Finset.range (m - k)) fun j _ ↦ he_nn (k + j)) _

/-- Any sequence `y : ℕ → X` satisfying a uniform additive quasi-Fejér inequality
`‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k` with respect to a nonempty set `C` and nonnegative summable
errors `e` is norm-bounded. -/
theorem isBounded_range_of_norm_sub_le_add {X : Type*} [SeminormedAddCommGroup X] {C : Set X}
    (hC_ne : C.Nonempty) {y : ℕ → X} {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hfejer : ∀ k, ∀ z ∈ C, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k) :
    Bornology.IsBounded (Set.range y) := by
  obtain ⟨z₀, hz₀⟩ := hC_ne
  rw [isBounded_iff_forall_norm_le]
  refine ⟨‖z₀‖ + ‖y 0 - z₀‖ + ∑' j : ℕ, e j, ?_⟩
  rintro _ ⟨m, rfl⟩
  have hstep := norm_sub_le_add_tsum_shift he_nn he_sum hfejer hz₀ (Nat.zero_le m)
  simp only [zero_add] at hstep
  have htri : ‖y m‖ ≤ ‖z₀‖ + ‖y m - z₀‖ := by
    simpa [add_comm] using norm_add_le z₀ (y m - z₀)
  linarith

/-- Tail oscillation bound under a uniform additive quasi-Fejér inequality: for all `k ≤ m`,
`‖y m - y k‖ ≤ 2 * Metric.infDist (y k) C + ∑' j : ℕ, e (k + j)`. -/
theorem norm_sub_le_two_mul_infDist_add_tsum {X : Type*} [SeminormedAddCommGroup X] {C : Set X}
    (hC_ne : C.Nonempty) {y : ℕ → X} {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k) (he_sum : Summable e)
    (hfejer : ∀ k, ∀ z ∈ C, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k) {k m : ℕ} (hkm : k ≤ m) :
    ‖y m - y k‖ ≤ 2 * Metric.infDist (y k) C + ∑' j : ℕ, e (k + j) := by
  have hle_inf :
      (‖y m - y k‖ - ∑' j : ℕ, e (k + j)) / 2 ≤ Metric.infDist (y k) C := by
    refine (Metric.le_infDist hC_ne).mpr fun z hz ↦ ?_
    have hstep := norm_sub_le_add_tsum_shift he_nn he_sum hfejer hz hkm
    have htri : ‖y m - y k‖ ≤ ‖y m - z‖ + ‖y k - z‖ := by
      simpa [norm_sub_rev z (y k)] using norm_sub_le_norm_sub_add_norm_sub (y m) z (y k)
    rw [dist_eq_norm]
    linarith
  linarith

/-- **Uniform additive quasi-Fejér Cauchy criterion**: in a complete normed additive commutative
group, if `C` is nonempty and closed, `e : ℕ → ℝ` is nonnegative and summable,
`‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k` for all `k` and `z ∈ C`, and `Metric.infDist (y k) C → 0`,
then `y` converges in norm to some `yStar ∈ C`. -/
theorem exists_mem_and_tendsto_of_norm_sub_le_add_of_tendsto_infDist_zero {X : Type*}
    [NormedAddCommGroup X] [CompleteSpace X] {C : Set X} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) {y : ℕ → X} {e : ℕ → ℝ} (he_nn : ∀ k, 0 ≤ e k)
    (he_sum : Summable e) (hfejer : ∀ k, ∀ z ∈ C, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k)
    (hdist : Filter.Tendsto (fun k ↦ Metric.infDist (y k) C) Filter.atTop (nhds 0)) :
    ∃ yStar ∈ C, Filter.Tendsto y Filter.atTop (nhds yStar) := by
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.mp hdist).2 (ε / 4) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp he_sum.hasSum.tendsto_sum_nat.cauchySeq
      (ε / 4) (by positivity)
    have htail_le : ∀ k ≥ N₂, ∑' j : ℕ, e (k + j) ≤ ε / 4 := fun k hk ↦ by
      have hshift : Summable (fun j ↦ e (k + j)) := he_sum.comp_injective (add_right_injective k)
      refine hshift.tsum_le_of_sum_range_le fun d ↦ ?_
      have hd := hN₂ (k + d) (hk.trans (Nat.le_add_right k d)) k hk
      have hsum_eq :
          (∑ i ∈ Finset.range (k + d), e i) - ∑ i ∈ Finset.range k, e i =
            ∑ j ∈ Finset.range d, e (k + j) := by
        rw [Finset.sum_range_add, add_sub_cancel_left]
      rw [Real.dist_eq, hsum_eq,
        abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ he_nn (k + j))] at hd
      exact hd.le
    refine ⟨max N₁ N₂, fun p hp q hq ↦ ?_⟩
    rcases le_total p q with hpq | hqp
    · have hp₁ : N₁ ≤ p := (le_max_left N₁ N₂).trans hp
      have hp₂ : N₂ ≤ p := (le_max_right N₁ N₂).trans hp
      have hosc := norm_sub_le_two_mul_infDist_add_tsum hC_ne he_nn he_sum hfejer hpq
      rw [dist_comm, dist_eq_norm]
      linarith [hN₁ p hp₁, htail_le p hp₂]
    · have hq₁ : N₁ ≤ q := (le_max_left N₁ N₂).trans hq
      have hq₂ : N₂ ≤ q := (le_max_right N₁ N₂).trans hq
      have hosc := norm_sub_le_two_mul_infDist_add_tsum hC_ne he_nn he_sum hfejer hqp
      rw [dist_eq_norm]
      linarith [hN₁ q hq₁, htail_le q hq₂]
  obtain ⟨yStar, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨yStar, ((hC_closed).mem_iff_infDist_zero hC_ne).mpr ?_, hy_lim⟩
  have hcont :
      Tendsto (fun k ↦ Metric.infDist (y k) C) atTop (𝓝 (Metric.infDist yStar C)) :=
    ((Metric.continuous_infDist_pt C).tendsto yStar).comp hy_lim
  exact tendsto_nhds_unique hcont hdist

end QuasiFejerCauchy

section DSAPConvergence

/-- **Strong convergence of perturbed Dynamic String-Averaging Projections (DSAP)**: in a complete
real inner product space, for a finite nonempty boundedly regular family `Cfam : ι → Set X` of
nonempty closed convex sets with nonempty intersection `⋂ i, Cfam i`, lower weight bound `0 < Δ`,
string-weight sequence `(Ω k, w k) ∈ boundedStringPairs ι Δ qBar`, and bounded perturbation
`(β, v)`, every sequence satisfying `y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)`
converges strongly (in norm) to a point `yStar ∈ ⋂ i, Cfam i`. -/
theorem dsap_perturbed_tendsto {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {ι : Type*} [Finite ι] [Nonempty ι] {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {β : ℕ → ℝ} {v y : ℕ → X} (hPert : IsBoundedPerturbation β v)
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) := by
  set u : ℕ → X := fun k ↦ y k + β k • v k
  set e : ℕ → ℝ := fun k ↦ ‖β k • v k‖
  have he_nn : ∀ k, 0 ≤ e k := fun _ ↦ norm_nonneg _
  have he_sum : Summable e := hPert.summable_norm_smul
  have hw : ∀ k, IsBoundedStringWeights Δ qBar (Ω k) (w k) :=
    fun k ↦ mem_boundedStringPairs_iff.mp (hMstar k)
  have hfejer : ∀ k, ∀ z ∈ ⋂ i, Cfam i, ‖y (k + 1) - z‖ ≤ ‖y k - z‖ + e k := fun k z hz ↦ by
    have hproj_z : stringAvgProj Cfam (Ω k) (w k) z = z :=
      (hw k).isAdmissibleStringWeights.stringAvgProj_eq_self_of_mem_iInter hz
    have hnonexp : ‖y (k + 1) - z‖ ≤ ‖u k - z‖ :=
      calc ‖y (k + 1) - z‖
          = ‖stringAvgProj Cfam (Ω k) (w k) (u k) - stringAvgProj Cfam (Ω k) (w k) z‖ := by
              rw [hy k, hproj_z]
        _ ≤ ‖u k - z‖ :=
            (hw k).isAdmissibleStringWeights.norm_stringAvgProj_sub_le hC_ne hC_closed hC_conv
              (u k) z
    have htri : ‖u k - z‖ ≤ ‖y k - z‖ + e k := by
      simpa [u, e, add_sub_right_comm] using norm_add_le (y k - z) (β k • v k)
    exact hnonexp.trans htri
  have hy_bdd : Bornology.IsBounded (Set.range y) :=
    isBounded_range_of_norm_sub_le_add hInter he_nn he_sum hfejer
  have hy_dist : ∀ i : ι,
      Tendsto (fun k ↦ Metric.infDist (y k) (Cfam i)) atTop (𝓝 0) := fun i ↦ by
    obtain ⟨z₀, hz₀⟩ := hInter
    set R : ℝ := ‖y 0 - z₀‖ + ∑' j : ℕ, e j
    have hy_le_R : ∀ k, ‖y k - z₀‖ ≤ R := fun k ↦ by
      simpa [R] using norm_sub_le_add_tsum_shift he_nn he_sum hfejer hz₀ (Nat.zero_le k)
    have he_le_R : ∀ k, e k ≤ R := fun k ↦ by
      have hle : e k ≤ ∑' j : ℕ, e j := he_sum.le_tsum k fun j _ ↦ he_nn j
      linarith [norm_nonneg (y 0 - z₀)]
    have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hy_le_R 0)
    have hu_sq_le : ∀ k, ‖u k - z₀‖ ^ 2 ≤ ‖y k - z₀‖ ^ 2 + 3 * R * e k := fun k ↦ by
      have htri : ‖u k - z₀‖ ≤ ‖y k - z₀‖ + e k := by
        simpa [u, e, add_sub_right_comm] using norm_add_le (y k - z₀) (β k • v k)
      have hsq : ‖u k - z₀‖ ^ 2 ≤ (‖y k - z₀‖ + e k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [hy_le_R k, he_le_R k, he_nn k]
    have hstep_diss : ∀ k,
        (Δ / (qBar : ℝ)) * (Metric.infDist (u k) (Cfam i)) ^ 2 ≤
          (‖y k - z₀‖ ^ 2 - ‖y (k + 1) - z₀‖ ^ 2) + 3 * R * e k := fun k ↦ by
      have hdiss :=
        norm_stringAvgProj_sub_sq_le_sub_div_mul_infDist_sq hC_ne hC_closed hC_conv hΔ (hw k)
          hz₀ (u k) i
      rw [← hy k] at hdiss
      linarith [hu_sq_le k]
    have hqBar_pos : (0 : ℝ) < qBar :=
      Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw 0).one_le_qBar)
    have hcoef_pos : 0 < Δ / (qBar : ℝ) := div_pos hΔ hqBar_pos
    have hsum_scaled :
        Summable (fun k ↦ (Δ / (qBar : ℝ)) * (Metric.infDist (u k) (Cfam i)) ^ 2) := by
      refine summable_of_sum_range_le (c := ‖y 0 - z₀‖ ^ 2 + 3 * R * ∑' j : ℕ, e j)
        (fun _ ↦ mul_nonneg hcoef_pos.le (sq_nonneg _)) fun N ↦ ?_
      have htel :
          ∑ k ∈ Finset.range N, (‖y k - z₀‖ ^ 2 - ‖y (k + 1) - z₀‖ ^ 2) =
            ‖y 0 - z₀‖ ^ 2 - ‖y N - z₀‖ ^ 2 := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          ring
      have herr_le : ∑ k ∈ Finset.range N, 3 * R * e k ≤ 3 * R * ∑' j : ℕ, e j := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (he_sum.sum_le_tsum (Finset.range N) fun j _ ↦ he_nn j) (by positivity)
      calc ∑ k ∈ Finset.range N, (Δ / (qBar : ℝ)) * (Metric.infDist (u k) (Cfam i)) ^ 2
          ≤ ∑ k ∈ Finset.range N,
              ((‖y k - z₀‖ ^ 2 - ‖y (k + 1) - z₀‖ ^ 2) + 3 * R * e k) :=
            Finset.sum_le_sum fun k _ ↦ hstep_diss k
        _ = (‖y 0 - z₀‖ ^ 2 - ‖y N - z₀‖ ^ 2) + ∑ k ∈ Finset.range N, 3 * R * e k := by
            rw [Finset.sum_add_distrib, htel]
        _ ≤ ‖y 0 - z₀‖ ^ 2 + 3 * R * ∑' j : ℕ, e j := by
            linarith [sq_nonneg ‖y N - z₀‖]
    have hsum_sq : Summable (fun k ↦ (Metric.infDist (u k) (Cfam i)) ^ 2) := by
      have hmul := hsum_scaled.mul_left (Δ / (qBar : ℝ))⁻¹
      refine hmul.congr fun k ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ hcoef_pos.ne', one_mul]
    have hu_dist : Tendsto (fun k ↦ Metric.infDist (u k) (Cfam i)) atTop (𝓝 0) := by
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum_sq.tendsto_atTop_zero
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr fun k ↦ Real.sqrt_sq Metric.infDist_nonneg
    have hsum_zero : Tendsto (fun k ↦ Metric.infDist (u k) (Cfam i) + e k) atTop (𝓝 0) := by
      simpa using hu_dist.add he_sum.tendsto_atTop_zero
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) hsum_zero
    have hlip := Metric.infDist_le_infDist_add_dist (x := y k) (y := u k) (s := Cfam i)
    have hdist_eq : dist (y k) (u k) = e k := by
      simp [u, e, dist_eq_norm]
    linarith
  have hInter_dist : Tendsto (fun k ↦ Metric.infDist (y k) (⋂ i, Cfam i)) atTop (𝓝 0) :=
    hReg.tendsto_infDist_iInter_zero hy_bdd hy_dist
  exact exists_mem_and_tendsto_of_norm_sub_le_add_of_tendsto_infDist_zero hInter
    (isClosed_iInter hC_closed) he_nn he_sum hfejer hInter_dist

/-- **Strong convergence of additively perturbed DSAP**: under the hypotheses of
`dsap_perturbed_tendsto` (with `[Nonempty ι]` deduced automatically from `hMstar 0`), for any
norm-summable additive error sequence `p : ℕ → X` (`Summable (fun k ↦ ‖p k‖)`), every sequence
satisfying `y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + p k)` converges strongly (in norm)
to a point `yStar ∈ ⋂ i, Cfam i`. -/
theorem dsap_additive_perturbed_tendsto {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {ι : Type*} [Finite ι] {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {p y : ℕ → X} (hp : Summable (fun k ↦ ‖p k‖))
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + p k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) := by
  have : Nonempty ι :=
    (mem_boundedStringPairs_iff.mp (hMstar 0)).isAdmissibleStringWeights.nonempty_index
  obtain ⟨β, v, hPert, _, hβv⟩ := exists_isBoundedPerturbation_of_summable_norm hp
  exact dsap_perturbed_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar hPert
    fun k ↦ by rw [hβv k]; exact hy k

/-- **Strong convergence of unperturbed Dynamic String-Averaging Projections (DSAP)**: under the
hypotheses of `dsap_perturbed_tendsto`, every unperturbed orbit satisfying
`x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)` converges strongly (in norm) to a point
`xStar ∈ ⋂ i, Cfam i`. -/
theorem dsap_tendsto {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {ι : Type*} [Finite ι] [Nonempty ι] {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {x : ℕ → X} (hx : ∀ k, x (k + 1) = stringAvgProj Cfam (Ω k) (w k) (x k)) :
    ∃ xStar ∈ ⋂ i, Cfam i, Filter.Tendsto x Filter.atTop (nhds xStar) :=
  dsap_perturbed_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ hMstar
    (isBoundedPerturbation_zero (X := X)) fun k ↦ by simpa using hx k

/-- Unconditional strong convergence of iterates `(stringAvgProj Cfam Ω w)^[k] x₀` of a stationary
string-averaging operator `(Ω, w) ∈ boundedStringPairs ι Δ qBar` (`0 < Δ`) to a point of
`⋂ i, Cfam i`. -/
theorem tendsto_iterate_stringAvgProj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {ι : Type*} [Finite ι] [Nonempty ι] {Cfam : ι → Set X}
    (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hMstar : (Ω, w) ∈ boundedStringPairs ι Δ qBar)
    (x₀ : X) :
    ∃ xStar ∈ ⋂ i, Cfam i,
      Filter.Tendsto (fun k ↦ (stringAvgProj Cfam Ω w)^[k] x₀) Filter.atTop (nhds xStar) :=
  dsap_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ (fun _ ↦ hMstar)
    fun k ↦ Function.iterate_succ_apply' (stringAvgProj Cfam Ω w) k x₀

/-- **Bounded perturbation resilience of stationary string-averaging operators**: for any
`(Ω, w) ∈ boundedStringPairs ι Δ qBar` (`0 < Δ`) and boundedly regular family `Cfam` of nonempty
closed convex sets with nonempty intersection, `stringAvgProj Cfam Ω w` is bounded perturbation
resilient with respect to `⋂ i, Cfam i`. -/
theorem isBoundedPerturbationResilient_stringAvgProj {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {ι : Type*} [Finite ι] [Nonempty ι]
    {Cfam : ι → Set X} (hC_ne : ∀ i, (Cfam i).Nonempty) (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    (hReg : IsBoundedlyRegularFamily Cfam) {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ)
    {Ω : Finset (List ι)} {w : List ι → ℝ} (hMstar : (Ω, w) ∈ boundedStringPairs ι Δ qBar) :
    IsBoundedPerturbationResilient (⋂ i, Cfam i) (stringAvgProj Cfam Ω w) := by
  rw [isBoundedPerturbationResilient_iff]
  intro _ β v hPert y₀
  exact dsap_perturbed_tendsto hC_ne hC_closed hC_conv hInter hReg hΔ (fun _ ↦ hMstar) hPert
    (perturbedIter_succ (stringAvgProj Cfam Ω w) β v y₀)

end DSAPConvergence

section ProperAndFiniteDimDSAP

/-- **Proper-space perturbed DSAP convergence**: in a proper real inner product space, bounded
regularity holds automatically for any finite nonempty family of closed convex sets with nonempty
intersection, so perturbed DSAP iterates converge in norm to a point of `⋂ i, Cfam i`. -/
theorem dsap_perturbed_tendsto_properSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [ProperSpace X] {ι : Type*} [Finite ι] [Nonempty ι]
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {β : ℕ → ℝ} {v y : ℕ → X} (hPert : IsBoundedPerturbation β v)
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_perturbed_tendsto (fun i ↦ hInter.mono (Set.iInter_subset Cfam i)) hC_closed hC_conv hInter
    (isBoundedlyRegularFamily_of_properSpace hC_closed hInter) hΔ hMstar hPert hy

/-- **Finite-dimensional perturbed DSAP convergence**: in any finite-dimensional real inner product
space, perturbed DSAP iterates across a finite nonempty family of closed convex sets with nonempty
intersection converge in norm to a point of `⋂ i, Cfam i`. -/
theorem dsap_perturbed_tendsto_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*} [Finite ι] [Nonempty ι]
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {β : ℕ → ℝ} {v y : ℕ → X} (hPert : IsBoundedPerturbation β v)
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + β k • v k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_perturbed_tendsto_properSpace hC_closed hC_conv hInter hΔ hMstar hPert hy

/-- In a proper real inner product space, Cimmino's simultaneous averaged projector
`x ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Metric.nearestPointProj (Cfam i) x` is bounded perturbation
resilient with respect to `⋂ i, Cfam i`. -/
theorem isBoundedPerturbationResilient_cimmino_properSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [ProperSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty) :
    IsBoundedPerturbationResilient (⋂ i, Cfam i)
      (fun x : X ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Metric.nearestPointProj (Cfam i) x) := by
  have hfn :
      (fun x : X ↦ (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, Metric.nearestPointProj (Cfam i) x) =
        stringAvgProj Cfam (parallelStringSet ι) (uniformStringWeight (parallelStringSet ι)) := by
    ext x
    exact (stringAvgProj_parallelStringSet Cfam x).symm
  rw [hfn]
  have hpos : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos (α := ι)))
  exact isBoundedPerturbationResilient_stringAvgProj
    (fun i ↦ hInter.mono (Set.iInter_subset Cfam i)) hC_closed hC_conv hInter
    (isBoundedlyRegularFamily_of_properSpace hC_closed hInter) hpos
    (parallelStringSet_mem_boundedStringPairs le_rfl
      (Nat.succ_le_of_lt (Fintype.card_pos (α := ι))))

/-- In a proper real inner product space, the cyclic Kaczmarz sweep
`stringProj Cfam (cyclicString e)` along any enumeration `e : Fin n ≃ ι` is bounded perturbation
resilient with respect to `⋂ i, Cfam i`. -/
theorem isBoundedPerturbationResilient_cyclicString_properSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [ProperSpace X] {ι : Type*} [Nonempty ι] {n : ℕ} (e : Fin n ≃ ι)
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty) :
    IsBoundedPerturbationResilient (⋂ i, Cfam i) (stringProj Cfam (cyclicString e)) := by
  have : Finite ι := Finite.of_equiv (Fin n) e
  have hfn :
      stringProj Cfam (cyclicString e) =
        stringAvgProj Cfam {cyclicString e} (fun _ ↦ (1 : ℝ)) := by
    ext x
    exact (stringAvgProj_cyclicString Cfam e x).symm
  rw [hfn]
  exact isBoundedPerturbationResilient_stringAvgProj
    (fun i ↦ hInter.mono (Set.iInter_subset Cfam i)) hC_closed hC_conv hInter
    (isBoundedlyRegularFamily_of_properSpace hC_closed hInter) zero_lt_one
    (cyclicString_mem_boundedStringPairs e le_rfl le_rfl)

/-- **Proper-space additively perturbed DSAP convergence**: in a proper real inner product space,
bounded regularity holds automatically for any finite family of closed convex sets with nonempty
intersection, so additively perturbed DSAP iterates with `Summable (fun k ↦ ‖p k‖)` converge in
norm to a point of `⋂ i, Cfam i`. -/
theorem dsap_additive_perturbed_tendsto_properSpace {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [ProperSpace X] {ι : Type*} [Finite ι]
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {p y : ℕ → X} (hp : Summable (fun k ↦ ‖p k‖))
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + p k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_additive_perturbed_tendsto (fun i ↦ hInter.mono (Set.iInter_subset Cfam i))
    hC_closed hC_conv hInter (isBoundedlyRegularFamily_of_properSpace hC_closed hInter)
    hΔ hMstar hp hy

/-- **Finite-dimensional additively perturbed DSAP convergence**: in any finite-dimensional real
inner product space, additively perturbed DSAP iterates with `Summable (fun k ↦ ‖p k‖)` across a
finite family of closed convex sets with nonempty intersection converge in norm to a point of
`⋂ i, Cfam i`. -/
theorem dsap_additive_perturbed_tendsto_finiteDimensional {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {ι : Type*} [Finite ι]
    {Cfam : ι → Set X} (hC_closed : ∀ i, IsClosed (Cfam i))
    (hC_conv : ∀ i, Convex ℝ (Cfam i)) (hInter : (⋂ i, Cfam i).Nonempty)
    {Δ : ℝ} {qBar : ℕ} (hΔ : 0 < Δ) {Ω : ℕ → Finset (List ι)} {w : ℕ → List ι → ℝ}
    (hMstar : ∀ k, (Ω k, w k) ∈ boundedStringPairs ι Δ qBar)
    {p y : ℕ → X} (hp : Summable (fun k ↦ ‖p k‖))
    (hy : ∀ k, y (k + 1) = stringAvgProj Cfam (Ω k) (w k) (y k + p k)) :
    ∃ yStar ∈ ⋂ i, Cfam i, Filter.Tendsto y Filter.atTop (nhds yStar) :=
  dsap_additive_perturbed_tendsto_properSpace hC_closed hC_conv hInter hΔ hMstar hp hy

/-- Two orthogonal closed halfspaces in `EuclideanSpace ℝ (Fin 2)`:
`C 0 = {u | 0 ≤ u 0}` (right half-plane) and `C 1 = {u | 0 ≤ u 1}` (upper half-plane),
intersecting in the nonnegative quadrant `{u | 0 ≤ u 0 ∧ 0 ≤ u 1}`. -/
def dsapHalfspaceFamilyFin2 : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {u | 0 ≤ u 0}
  | 1 => {u | 0 ≤ u 1}

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  ring

private lemma dsapHalfspaceFamilyFin2_nonempty (i : Fin 2) :
    (dsapHalfspaceFamilyFin2 i).Nonempty := by
  fin_cases i <;> exact ⟨0, by simp [dsapHalfspaceFamilyFin2]⟩

private lemma dsapHalfspaceFamilyFin2_isClosed (i : Fin 2) :
    IsClosed (dsapHalfspaceFamilyFin2 i) := by
  fin_cases i
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)

private lemma dsapHalfspaceFamilyFin2_convex (i : Fin 2) :
    Convex ℝ (dsapHalfspaceFamilyFin2 i) := by
  fin_cases i <;>
    { intro x hx y hy a b ha hb _
      change 0 ≤ a * x _ + b * y _
      exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy) }

private lemma nearestPointProj_dsapHalfspaceFamilyFin2_zero (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (dsapHalfspaceFamilyFin2 0) u =
      WithLp.toLp 2 ![max (u 0) 0, u 1] := by
  symm
  rw [Metric.eq_nearestPointProj_iff_inner_le_zero (dsapHalfspaceFamilyFin2_nonempty 0)
    (dsapHalfspaceFamilyFin2_isClosed 0) (dsapHalfspaceFamilyFin2_convex 0)]
  refine ⟨le_max_right (u 0) 0, fun y hy ↦ ?_⟩
  rw [inner_fin2_eq]
  change (u 0 - max (u 0) 0) * (y 0 - max (u 0) 0) + (u 1 - u 1) * (y 1 - u 1) ≤ 0
  rcases le_total 0 (u 0) with hu0 | hu0
  · rw [max_eq_left hu0]; ring_nf; exact le_rfl
  · rw [max_eq_right hu0]; have hy0 : 0 ≤ y 0 := hy; nlinarith

private lemma nearestPointProj_dsapHalfspaceFamilyFin2_one (u : EuclideanSpace ℝ (Fin 2)) :
    Metric.nearestPointProj (dsapHalfspaceFamilyFin2 1) u =
      WithLp.toLp 2 ![u 0, max (u 1) 0] := by
  symm
  rw [Metric.eq_nearestPointProj_iff_inner_le_zero (dsapHalfspaceFamilyFin2_nonempty 1)
    (dsapHalfspaceFamilyFin2_isClosed 1) (dsapHalfspaceFamilyFin2_convex 1)]
  refine ⟨le_max_right (u 1) 0, fun y hy ↦ ?_⟩
  rw [inner_fin2_eq]
  change (u 0 - u 0) * (y 0 - u 0) + (u 1 - max (u 1) 0) * (y 1 - max (u 1) 0) ≤ 0
  rcases le_total 0 (u 1) with hu1 | hu1
  · rw [max_eq_left hu1]; ring_nf; exact le_rfl
  · rw [max_eq_right hu1]; have hy1 : 0 ≤ y 1 := hy; nlinarith

/-- Concrete non-degenerate 2D Euclidean DSAP witness: `dsapHalfspaceFamilyFin2` consists of two
distinct orthogonal closed halfspaces in `EuclideanSpace ℝ (Fin 2)` with nonempty intersection, is
boundedly regular, and under cyclic Kaczmarz string averaging (`Ω = {[0, 1]}`, `w ≡ 1`) maps every
`u` to `(max (u 0) 0, max (u 1) 0)` and is bounded perturbation resilient with respect to the
nonnegative quadrant `⋂ i, dsapHalfspaceFamilyFin2 i`. -/
theorem dsap_halfspace_fin2_witness :
    dsapHalfspaceFamilyFin2 0 ≠ dsapHalfspaceFamilyFin2 1 ∧
      (⋂ i, dsapHalfspaceFamilyFin2 i).Nonempty ∧
      IsBoundedlyRegularFamily dsapHalfspaceFamilyFin2 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2),
        stringAvgProj dsapHalfspaceFamilyFin2
          ({List.finRange 2} : Finset (List (Fin 2))) (fun _ ↦ 1) u =
          WithLp.toLp 2 ![max (u 0) 0, max (u 1) 0]) ∧
      IsBoundedPerturbationResilient (⋂ i, dsapHalfspaceFamilyFin2 i)
        (stringAvgProj dsapHalfspaceFamilyFin2
          ({List.finRange 2} : Finset (List (Fin 2))) (fun _ ↦ 1)) := by
  have hinter_ne : (⋂ i, dsapHalfspaceFamilyFin2 i).Nonempty :=
    ⟨0, Set.mem_iInter.mpr fun i ↦ by fin_cases i <;> simp [dsapHalfspaceFamilyFin2]⟩
  have hreg := isBoundedlyRegularFamily_finiteDimensional
    dsapHalfspaceFamilyFin2_isClosed hinter_ne
  have hcyc : cyclicString (Equiv.refl (Fin 2)) = List.finRange 2 := by
    simp [cyclicString_def]
  refine ⟨?_, hinter_ne, hreg, fun u ↦ ?_, ?_⟩
  · intro heq
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
    have hp0 : p ∈ dsapHalfspaceFamilyFin2 0 := by change (0 : ℝ) ≤ 1; norm_num
    have hp1 : p ∉ dsapHalfspaceFamilyFin2 1 := by change ¬ ((0 : ℝ) ≤ -1); norm_num
    exact hp1 (heq ▸ hp0)
  · rw [stringAvgProj_singleton, one_smul, show List.finRange 2 = [0, 1] from rfl,
      stringProj_cons, stringProj_cons, stringProj_nil,
      nearestPointProj_dsapHalfspaceFamilyFin2_zero,
      nearestPointProj_dsapHalfspaceFamilyFin2_one]
    rfl
  · rw [← hcyc]
    exact isBoundedPerturbationResilient_stringAvgProj dsapHalfspaceFamilyFin2_nonempty
      dsapHalfspaceFamilyFin2_isClosed dsapHalfspaceFamilyFin2_convex hinter_ne hreg
      zero_lt_one (cyclicString_mem_boundedStringPairs (Equiv.refl (Fin 2)) le_rfl le_rfl)

end ProperAndFiniteDimDSAP

end Optimization
