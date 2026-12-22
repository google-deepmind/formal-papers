module

public import PaperLib.Probability.StochasticCalculus.HilbertBanachIto

import PaperLib.Probability.StochasticCalculus.MultiMartingaleRepresentationExt

/-!
# Multidimensional Separable Hilbert-Space Brownian Itô Integrals and Martingale Representation

This module extends the single-Brownian separable real Hilbert-space Itô stochastic integral
`ProbabilityTheory.hilbertIto` to finite families of independent pre-Brownian motions
`ProbabilityTheory.IsFilteredIndepPreBrownian.multiHilbertIto`, establishing linearity,
coordinatewise reduction to `ProbabilityTheory.indepMultiIto`, the `[0, T]` multidimensional
separable Hilbert-space `L²`-martingale representation theorem
(`ProbabilityTheory.IsFilteredIndepPreBrownian`
  `.exists_multiHilbertBrownianIntegrable_martingale_ae_eq`),
and uniqueness of the initial vector and predictable integrand
(`ProbabilityTheory.IsFilteredIndepPreBrownian.eq_and_ae_eq_of_const_add_multiHilbertIto_ae_eq`).

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiHilbertIto`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.martingale_multiHilbertIto`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.memLp_multiHilbertIto`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.ae_continuous_multiHilbertIto`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.inner_multiHilbertIto_ae_eq`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiHilbertIto_zero_ae_eq`
* `ProbabilityTheory.IsFilteredIndepPreBrownian.multiHilbertIto_add_indist`
* `ProbabilityTheory.IsFilteredIndepPreBrownian`
  `.exists_multiHilbertBrownianIntegrable_martingale_ae_eq`
* `ProbabilityTheory.IsFilteredIndepPreBrownian`
  `.eq_and_ae_eq_of_const_add_multiHilbertIto_ae_eq`

## References

* Luc Tri Tuyen, Vu Thai Luan, *A representation theorem for set-valued submartingales*,
  arXiv:2312.04006 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TopologicalSpace
open TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

section MultiHilbertIto

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ}

private lemma coordBrownian {ι : Type*} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (i : ι) :
    IsFilteredPreBrownianReal ℱ (B i) P :=
  ⟨hB.2.1 i, hB.2.2.1 i, fun _ _ hst t1 t2 ⟨U, hU, hEq⟩ ht2 ↦ (hB.2.2.2 hst).2 t1 t2
    ⟨(fun f : ι → ℝ ↦ f i) ⁻¹' U, hU.preimage (measurable_pi_apply i), hEq⟩ ht2⟩

private lemma memLp_finset_sum_multi {α E κ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset κ) {f : κ → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun a ↦ ∑ i ∈ s, f i a) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x := by
      ext x; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma martingale_finset_sum_multi {E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset κ)
    {M : κ → ℝ≥0 → Ω → E} (hM : ∀ i ∈ s, Martingale (M i) ℱ P) :
    Martingale (fun t ω ↦ ∑ i ∈ s, M i t ω) ℱ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact martingale_zero E ℱ P
  | insert a s ha ih =>
    have hsum : (fun t ω ↦ ∑ i ∈ insert a s, M i t ω) =
        M a + fun t ω ↦ ∑ i ∈ s, M i t ω := by
      ext t ω; simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hM a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hM i (Finset.mem_insert_of_mem hi))

private lemma countable_hilbertBasis_multi {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∃ (w : Set H) (_ : HilbertBasis w ℝ H), Countable w := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hex (x : w) : ∃ d ∈ D, dist (b x) d < 1 / 2 := by
    have hne : (Metric.ball (b x) (1 / 2) ∩ D).Nonempty :=
      hD_dense.inter_open_nonempty (Metric.ball (b x) (1 / 2)) Metric.isOpen_ball
        (Metric.nonempty_ball.mpr (by norm_num))
    obtain ⟨d, hdB, hdD⟩ := hne
    exact ⟨d, hdD, Metric.mem_ball'.mp hdB⟩
  choose d hdD hd_dist using hex
  have hinj : Function.Injective (fun x : w ↦ (⟨d x, hdD x⟩ : D)) := by
    intro x y hxy
    by_contra hne
    have hxy_eq : d x = d y := Subtype.ext_iff.mp hxy
    have hdist_lt : dist (b x) (b y) < 1 := by
      calc
        dist (b x) (b y) ≤ dist (b x) (d x) + dist (b y) (d y) := by
          rw [hxy_eq]; exact dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (hd_dist x) (hd_dist y)
        _ = 1 := by norm_num
    have hnorm_sq : dist (b x) (b y) ^ 2 = 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.2 hne, b.orthonormal.1 x, b.orthonormal.1 y]
      ring
    nlinarith [dist_nonneg (x := b x) (y := b y)]
  have : Countable D := hD_count.to_subtype
  exact ⟨w, b, hinj.countable⟩

private lemma exists_finset_exhaustion_multi (α : Type*) [Countable α] :
    ∃ S : ℕ → Finset α, Monotone S ∧ ∀ i : α, ∃ n : ℕ, i ∈ S n := by
  classical
  rcases isEmpty_or_nonempty α with hemp | hne
  · exact ⟨fun _ ↦ ∅, fun _ _ _ ↦ Finset.empty_subset _, fun i ↦ IsEmpty.elim hemp i⟩
  · obtain ⟨f, hf⟩ := exists_surjective_nat α
    refine ⟨fun n ↦ (Finset.range (n + 1)).image f, fun m n hmn ↦ ?_, fun i ↦ ?_⟩
    · exact Finset.image_subset_image (Finset.range_mono (Nat.add_le_add_right hmn 1))
    · obtain ⟨k, rfl⟩ := hf i
      exact ⟨k, Finset.mem_image_of_mem f (Finset.mem_range.mpr (Nat.lt_succ_self k))⟩

/-- Multidimensional separable real Hilbert-space Brownian Itô integral
`∑ i : ι, ∫₀ᵗ Zᵢ(s) dBᵢ(s)` with respect to independent pre-Brownian motions `Bᵢ`. -/
noncomputable def IsFilteredIndepPreBrownian.multiHilbertIto {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (Z : ι → ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) : H :=
  ∑ i : ι, hilbertIto (coordBrownian hB i) (hc i) (Z i) t ω

/-- The multidimensional Hilbert-space Brownian Itô integral is an `(ℱ, P)`-martingale. -/
theorem IsFilteredIndepPreBrownian.martingale_multiHilbertIto {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z : ι → ℝ≥0 → Ω → H} (hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) :
    Martingale (hB.multiHilbertIto hc Z) ℱ P :=
  martingale_finset_sum_multi Finset.univ fun i _ ↦
    martingale_hilbertIto (coordBrownian hB i) (hc i) (hZ i)

/-- Square-integrability (`MemLp ... 2 P`) of the multidimensional Hilbert-space Itô integral at
every time `t : ℝ≥0`. -/
theorem IsFilteredIndepPreBrownian.memLp_multiHilbertIto {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z : ι → ℝ≥0 → Ω → H} (hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) (t : ℝ≥0) :
    MemLp (hB.multiHilbertIto hc Z t) 2 P :=
  memLp_finset_sum_multi Finset.univ fun i _ ↦
    memLp_hilbertIto (coordBrownian hB i) (hc i) (hZ i) t

/-- Almost-sure sample-path continuity of the multidimensional Hilbert-space Itô integral. -/
theorem IsFilteredIndepPreBrownian.ae_continuous_multiHilbertIto {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z : ι → ℝ≥0 → Ω → H} (hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ hB.multiHilbertIto hc Z t ω) := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ι, Continuous
      (fun t ↦ hilbertIto (coordBrownian hB i) (hc i) (Z i) t ω) :=
    ae_all_iff.mpr fun i ↦ ae_continuous_hilbertIto (coordBrownian hB i) (hc i) (hZ i)
  filter_upwards [hall] with ω hω
  change Continuous (fun t ↦ ∑ i : ι, hilbertIto (coordBrownian hB i) (hc i) (Z i) t ω)
  fun_prop

/-- Inner products of the multidimensional Hilbert-space Itô integral against `v : H` agree
almost surely with the scalar multidimensional Itô integral `indepMultiIto`. -/
theorem IsFilteredIndepPreBrownian.inner_multiHilbertIto_ae_eq {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z : ι → ℝ≥0 → Ω → H} (hZ : ∀ i, HilbertBrownianIntegrable ℱ P (Z i)) (v : H) (t : ℝ≥0) :
    (fun ω ↦ ⟪hB.multiHilbertIto hc Z t ω, v⟫_ℝ) =ᵐ[P]
      indepMultiIto hB (fun i s ω ↦ ⟪Z i s ω, v⟫_ℝ) t := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ι,
      ⟪hilbertIto (coordBrownian hB i) (hc i) (Z i) t ω, v⟫_ℝ =
        (coordBrownian hB i).itoIntegral (fun s ω' ↦ ⟪Z i s ω', v⟫_ℝ) t ω :=
    ae_all_iff.mpr fun i ↦ inner_hilbertIto_ae_eq (coordBrownian hB i) (hc i) (hZ i) v t
  filter_upwards [hall] with ω hω
  dsimp only [IsFilteredIndepPreBrownian.multiHilbertIto]
  rw [indepMultiIto_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ hω i

/-- The multidimensional Hilbert-space Itô integral of the zero integrand vanishes almost surely. -/
theorem IsFilteredIndepPreBrownian.multiHilbertIto_zero_ae_eq {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (t : ℝ≥0) :
    hB.multiHilbertIto hc (0 : ι → ℝ≥0 → Ω → H) t =ᵐ[P] 0 := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ι,
      hilbertIto (coordBrownian hB i) (hc i) (0 : ℝ≥0 → Ω → H) t ω = 0 :=
    ae_all_iff.mpr fun i ↦ (hilbertIto_zero_indist (coordBrownian hB i) (hc i)).ae_eq_eval t
  filter_upwards [hall] with ω hω
  simp [IsFilteredIndepPreBrownian.multiHilbertIto, hω]

/-- Additivity of the multidimensional Hilbert-space Itô integral up to `P`-indistinguishability. -/
theorem IsFilteredIndepPreBrownian.multiHilbertIto_add_indist {ι : Type*} [Fintype ι]
    {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H]
    [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {Z₁ Z₂ : ι → ℝ≥0 → Ω → H} (hZ₁ : ∀ i, HilbertBrownianIntegrable ℱ P (Z₁ i))
    (hZ₂ : ∀ i, HilbertBrownianIntegrable ℱ P (Z₂ i)) :
    hB.multiHilbertIto hc (Z₁ + Z₂) ≡ᵐ[P] hB.multiHilbertIto hc Z₁ + hB.multiHilbertIto hc Z₂ := by
  have hall : ∀ᵐ ω ∂P, ∀ i : ι, ∀ t,
      hilbertIto (coordBrownian hB i) (hc i) (Z₁ i + Z₂ i) t ω =
        (hilbertIto (coordBrownian hB i) (hc i) (Z₁ i) +
          hilbertIto (coordBrownian hB i) (hc i) (Z₂ i)) t ω :=
    ae_all_iff.mpr fun i ↦
      hilbertIto_add_indist (coordBrownian hB i) (hc i) (hZ₁ i) (hZ₂ i)
  filter_upwards [hall] with ω hω t
  simp [IsFilteredIndepPreBrownian.multiHilbertIto, hω, Finset.sum_add_distrib]

/-- **Multidimensional separable Hilbert-space `L²`-martingale representation on `[0, T]`**:
every `(ℱ, P)`-martingale `M` taking values in a separable real Hilbert space `H` with
`MemLp (M T) 2 P` is represented on `[0, T]` as `(∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t`
for a `HilbertBrownianIntegrable` family `Z` vanishing after `T`. -/
theorem IsFilteredIndepPreBrownian.exists_multiHilbertBrownianIntegrable_martingale_ae_eq
    {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    (hmeas : ∀ t, StronglyMeasurable (fun ω (i : ι) ↦ B i t ω)) {T : ℝ≥0}
    (hnat : ℱ T ≤ (Filtration.natural (fun u ω (i : ι) ↦ B i u ω) hmeas).nullAugment P T)
    {M : ℝ≥0 → Ω → H} (hM : Martingale M ℱ P) (hMT2 : MemLp (M T) 2 P) :
    ∃ Z : ι → ℝ≥0 → Ω → H, (∀ i, HilbertBrownianIntegrable ℱ P (Z i)) ∧
      (∀ i t ω, T < t → Z i t ω = 0) ∧
      ∀ t ≤ T, M t =ᵐ[P] fun ω ↦ (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω := by
  classical
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_multi (H := H)
  have : Countable w := hw_count
  obtain ⟨S, hS_mono, hS_cov⟩ := exists_finset_exhaustion_multi w
  let M_coord (k : w) (t : ℝ≥0) (ω : Ω) : ℝ := ⟪b k, M t ω⟫_ℝ
  have hM_coord_mart (k : w) : Martingale (M_coord k) ℱ P := by
    refine ⟨fun t ↦ ?_, fun {s t} hst ↦ ?_⟩
    · simpa only [M_coord, innerSL_apply_apply] using
        (innerSL ℝ (b k)).continuous.comp_stronglyMeasurable (hM.stronglyAdapted t)
    · have hce_L := (innerSL ℝ (b k)).comp_condExp_comm (hM.integrable t) (m := ℱ s)
      have hce_M := hM.condExp_ae_eq hst
      filter_upwards [hce_L, hce_M] with ω h1 h2
      have h1' : P[fun ω' ↦ ⟪b k, M t ω'⟫_ℝ | ℱ s] ω = ⟪b k, P[M t | ℱ s] ω⟫_ℝ := by
        simpa only [Function.comp_def, innerSL_apply_apply] using h1.symm
      dsimp only [M_coord]
      rw [h1', h2]
  have hM_coord_memLp (k : w) : MemLp (M_coord k T) 2 P :=
    hMT2.continuousLinearMap_comp (innerSL ℝ (b k))
  have hcoord_repr (k : w) :=
    hB.exists_brownianIntegrable_martingale_ae_eq hc hmeas hnat
      (hM_coord_mart k) (hM_coord_memLp k)
  choose g hg_bi hg_zero hg_ae using hcoord_repr
  let μT : Measure (ℝ≥0 × Ω) := (timeMeasure T).prod P
  let ΔM (ω : Ω) : H := M T ω - ∫ ω', M 0 ω' ∂P
  have hΔM_memLp : MemLp ΔM 2 P := hMT2.sub (memLp_const _)
  have hmean_k (k : w) : ∫ ω', M_coord k 0 ω' ∂P = ⟪b k, ∫ ω', M 0 ω' ∂P⟫_ℝ := by
    have hcomm := (innerSL ℝ (b k)).integral_comp_comm (hM.integrable 0)
    simpa only [M_coord, innerSL_apply_apply] using hcomm
  have hE_le_coord (k : w) :
      ∑ i : ι, ∫ p, (g k i p.1 p.2) ^ 2 ∂μT = ∫ ω, ⟪b k, ΔM ω⟫_ℝ ^ 2 ∂P := by
    have hmean_T : ∫ ω', M_coord k T ω' ∂P = ∫ ω', M_coord k 0 ω' ∂P := by
      have hset := (hM_coord_mart k).setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
      simpa only [Measure.restrict_univ] using hset.symm
    have hrepr : M_coord k T =ᵐ[P]
        fun ω ↦ (∫ ω', M_coord k T ω' ∂P) + indepMultiIto hB (g k) T ω := by
      simpa only [hmean_T] using hg_ae k T le_rfl
    rw [← hB.integral_sq_sub_integral_eq_of_repr hc (hg_bi k) hrepr]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [M_coord, ΔM]
    rw [hmean_T, hmean_k k, inner_sub_right]
  have hsum_g_le (i : ι) (s : Finset w) :
      ∑ k ∈ s, ∫ p, (g k i p.1 p.2) ^ 2 ∂μT ≤ ∫ ω, ‖ΔM ω‖ ^ 2 ∂P := by
    have h1 : ∑ k ∈ s, ∫ p, (g k i p.1 p.2) ^ 2 ∂μT ≤
        ∑ k ∈ s, ∑ j : ι, ∫ p, (g k j p.1 p.2) ^ 2 ∂μT := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact Finset.single_le_sum
        (fun j _ ↦ integral_nonneg fun (p : ℝ≥0 × Ω) ↦ sq_nonneg (g k j p.1 p.2))
        (Finset.mem_univ i)
    refine h1.trans ?_
    simp_rw [hE_le_coord]
    have hint_coord (k : w) : Integrable (fun ω ↦ ⟪b k, ΔM ω⟫_ℝ ^ 2) P :=
      (hΔM_memLp.continuousLinearMap_comp (innerSL ℝ (b k))).integrable_sq.congr
        (Eventually.of_forall fun ω ↦ by
          simp only [innerSL_apply_apply])
    have hint_norm : Integrable (fun ω ↦ ‖ΔM ω‖ ^ 2) P := hΔM_memLp.norm.integrable_sq
    have hint_finset : ∀ t : Finset w, Integrable (fun ω ↦ ∑ k ∈ t, ⟪b k, ΔM ω⟫_ℝ ^ 2) P := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t' ha' ih' =>
        have hsum_fn : (fun ω ↦ ∑ k ∈ insert a t', ⟪b k, ΔM ω⟫_ℝ ^ 2) =
            (fun ω ↦ ⟪b a, ΔM ω⟫_ℝ ^ 2) + fun ω ↦ ∑ k ∈ t', ⟪b k, ΔM ω⟫_ℝ ^ 2 := by
          ext ω; exact Finset.sum_insert ha'
        rw [hsum_fn]
        exact (hint_coord a).add ih'
    have hsum_int : ∑ k ∈ s, ∫ ω, ⟪b k, ΔM ω⟫_ℝ ^ 2 ∂P =
        ∫ ω, ∑ k ∈ s, ⟪b k, ΔM ω⟫_ℝ ^ 2 ∂P := by
      clear h1
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s' ha ih =>
        rw [Finset.sum_insert ha, ih, ← integral_add (hint_coord a) (hint_finset s')]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        dsimp only
        rw [Finset.sum_insert ha]
    rw [hsum_int]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
      hint_norm
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hparseval := b.tsum_inner_mul_inner (ΔM ω) (ΔM ω)
    simp only [real_inner_comm (ΔM ω), ← sq, real_inner_self_eq_norm_sq] at hparseval
    rw [← hparseval]
    simp_rw [real_inner_comm (ΔM ω)]
    have hsumm : Summable (fun k : w ↦ ⟪b k, ΔM ω⟫_ℝ ^ 2) := by
      have hm2 := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp
        (b.repr (ΔM ω)).memℓp
      simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs, b.repr_apply_apply] using hm2
    simp_rw [real_inner_comm (ΔM ω)] at hsumm
    exact Summable.sum_le_tsum s (fun k _ ↦ sq_nonneg _) hsumm
  have htsum_enn_lt_top (i : ι) :
      ∫⁻ p, (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) ∂μT < ∞ := by
    have hmeas_k (k : w) :
        Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        (((((hg_bi k i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const 2))
    rw [lintegral_tsum fun k ↦ (hmeas_k k).aemeasurable]
    have h_eq_k (k : w) : ∫⁻ p, ENNReal.ofReal ((g k i p.1 p.2) ^ 2) ∂μT =
        ENNReal.ofReal (∫ p, (g k i p.1 p.2) ^ 2 ∂μT) := by
      have hint_k : Integrable (fun p : ℝ≥0 × Ω ↦ (g k i p.1 p.2) ^ 2) μT := by
        have hm : MemLp (Function.uncurry (g k i)) 2 μT := (hg_bi k i).memLp_timeMeasure T
        simpa [Function.uncurry_def, Real.norm_eq_abs, sq_abs] using hm.integrable_sq
      rw [ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    simp_rw [h_eq_k]
    have h_enn_bound (s : Finset w) :
        ∑ k ∈ s, ENNReal.ofReal (∫ p, (g k i p.1 p.2) ^ 2 ∂μT) ≤
          ENNReal.ofReal (∫ ω, ‖ΔM ω‖ ^ 2 ∂P) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hsum_g_le i s)
    rw [tsum_eq_iSup_sum]
    exact lt_of_le_of_lt (iSup_le h_enn_bound) ENNReal.ofReal_lt_top
  let Good (i : ι) (s : ℝ≥0) (ω : Ω) : Prop :=
    s ≤ T ∧ Summable (fun k : w ↦ (g k i s ω) ^ 2)
  have hGood_meas (i : ι) : MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | Good i p.1 p.2} := by
    have hiff (p : ℝ≥0 × Ω) : Good i p.1 p.2 ↔
        p.1 ≤ T ∧ ∃ M : ℕ, ∀ n : ℕ, ∑ k ∈ S n, (g k i p.1 p.2) ^ 2 ≤ (M : ℝ) := by
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩, fun ⟨h1, M, hM_bnd⟩ ↦ ⟨h1, ?_⟩⟩
      · obtain ⟨M, hM⟩ := exists_nat_ge (∑' k : w, (g k i p.1 p.2) ^ 2)
        refine ⟨M, fun n ↦ (Summable.sum_le_tsum (S n) (fun _ _ ↦ sq_nonneg _) h2).trans hM⟩
      · refine summable_of_sum_le (c := (M : ℝ)) (fun _ ↦ sq_nonneg _) fun s ↦ ?_
        choose idx hidx using hS_cov
        have hs_sub : s ⊆ S (s.sup idx) := fun k hk ↦ hS_mono (Finset.le_sup hk) (hidx k)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ sq_nonneg _).trans
          (hM_bnd (s.sup idx))
    have hset_eq : {p : ℝ≥0 × Ω | Good i p.1 p.2} =
        {p : ℝ≥0 × Ω | p.1 ≤ T} ∩
          ⋃ M : ℕ, ⋂ n : ℕ, {p : ℝ≥0 × Ω | ∑ k ∈ S n, (g k i p.1 p.2) ^ 2 ≤ (M : ℝ)} := by
      ext p; simp [hiff]
    rw [hset_eq]
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine (ℱ.measurable_fst_predictable measurableSet_Iic).inter
      (MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦ ?_)
    have hsum_meas : Measurable (fun p : ℝ≥0 × Ω ↦ ∑ k ∈ S n, (g k i p.1 p.2) ^ 2) :=
      Finset.measurable_sum (S n) fun k _ ↦
        ((hg_bi k i).isStronglyPredictable.measurable).pow_const 2
    exact hsum_meas measurableSet_Iic
  have hGood_ae (i : ι) : ∀ᵐ p ∂μT, Good i p.1 p.2 := by
    have hnull : μT ((Ioc 0 T)ᶜ ×ˢ (Set.univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        compl_inter_self, measure_empty, zero_mul]
    have hle_ae : ∀ᵐ p ∂μT, p.1 ≤ T := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with p hp
      exact (by by_contra hnot; exact hp ⟨hnot, trivial⟩ : p.1 ∈ Ioc 0 T).2
    have hfin_ae : ∀ᵐ p ∂μT, ∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2) < ∞ :=
      ae_lt_top' ((Measurable.tsum fun k ↦
        ENNReal.measurable_ofReal.comp
          (((((hg_bi k i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable).pow_const
            2))).aemeasurable)
        (htsum_enn_lt_top i).ne
    filter_upwards [hle_ae, hfin_ae] with p hp_le hp_fin
    refine ⟨hp_le, summable_of_sum_le
      (c := (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)).toReal)
      (fun _ ↦ sq_nonneg _) fun s ↦ ?_⟩
    have h_enn : ENNReal.ofReal (∑ k ∈ s, (g k i p.1 p.2) ^ 2) ≤
        ∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact sum_le_tsum s
    exact (ENNReal.ofReal_le_iff_le_toReal hp_fin.ne).mp h_enn
  have hp2_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  let Z (i : ι) (s : ℝ≥0) (ω : Ω) : H :=
    if h : Good i s ω then b.repr.symm ⟨fun k ↦ g k i s ω,
      (memℓp_gen_iff hp2_pos).mpr
        (by simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h.2)⟩ else 0
  have hZ_inner (i : ι) (k : w) (s : ℝ≥0) (ω : Ω) :
      ⟪b k, Z i s ω⟫_ℝ = if Good i s ω then g k i s ω else 0 := by
    dsimp only [Z]
    split_ifs with h
    · rw [← b.repr_apply_apply, b.repr.apply_symm_apply, lp.coe_mk]
    · simp
  have hS_tendsto : Tendsto S atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    choose N hN using hS_cov
    refine ⟨s.sup N, fun n hn i hi ↦ hS_mono ((Finset.le_sup hi).trans hn) (hN i)⟩
  have hZ_pred (i : ι) : IsStronglyPredictable ℱ (Z i) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    let Z_approx (n : ℕ) (p : ℝ≥0 × Ω) : H :=
      if Good i p.1 p.2 then ∑ k ∈ S n, (g k i p.1 p.2) • b k else 0
    have hZ_approx_sm (n : ℕ) : StronglyMeasurable (Z_approx n) := by
      refine StronglyMeasurable.ite (hGood_meas i) ?_ stronglyMeasurable_const
      have hsum_fn : (fun p : ℝ≥0 × Ω ↦ ∑ k ∈ S n, (g k i p.1 p.2) • b k) =
          ∑ k ∈ S n, fun p : ℝ≥0 × Ω ↦ (g k i p.1 p.2) • b k := by
        ext p; simp
      rw [hsum_fn]
      exact Finset.stronglyMeasurable_sum (S n) fun k _ ↦
        (hg_bi k i).isStronglyPredictable.smul_const (b k)
    refine stronglyMeasurable_of_tendsto atTop hZ_approx_sm
      (tendsto_pi_nhds.mpr fun p ↦ ?_)
    dsimp only [Function.uncurry_def, Z_approx, Z]
    split_ifs with h
    · have hrepr := b.hasSum_repr (b.repr.symm ⟨fun k ↦ g k i p.1 p.2,
        (memℓp_gen_iff hp2_pos).mpr
          (by simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h.2)⟩)
      simp only [b.repr.apply_symm_apply, lp.coe_mk] at hrepr
      simpa only [Function.comp_def] using hrepr.comp hS_tendsto
    · exact tendsto_const_nhds
  have hZ_norm_sq (i : ι) (s : ℝ≥0) (ω : Ω) :
      ENNReal.ofReal (‖Z i s ω‖ ^ 2) ≤ ∑' k : w, ENNReal.ofReal ((g k i s ω) ^ 2) := by
    dsimp only [Z]
    split_ifs with h
    · rw [b.repr.symm.norm_map]
      have hnorm_lp : ‖(⟨fun k ↦ g k i s ω,
          (memℓp_gen_iff hp2_pos).mpr
            (by simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h.2)⟩ :
          lp (fun _ : w ↦ ℝ) 2)‖ ^ 2 = ∑' k : w, (g k i s ω) ^ 2 := by
        have htr := lp.norm_rpow_eq_tsum hp2_pos
          (⟨fun k ↦ g k i s ω, (memℓp_gen_iff hp2_pos).mpr
            (by simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using h.2)⟩ :
          lp (fun _ : w ↦ ℝ) 2)
        simpa [ENNReal.toReal_ofNat, Real.norm_eq_abs, sq_abs] using htr
      rw [hnorm_lp, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.2]
    · simp
  have hZ_bi (i : ι) : HilbertBrownianIntegrable ℱ P (Z i) := by
    refine ⟨hZ_pred i, fun T' ↦ ?_⟩
    let μT' : Measure (ℝ≥0 × Ω) := (timeMeasure T').prod P
    have haesm : AEStronglyMeasurable (Function.uncurry (Z i)) μT' :=
      ((hZ_pred i).mono ℱ.predictable_le_prod).aestronglyMeasurable
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top haesm]
    simp only [ENNReal.toReal_ofNat]
    have h_le_T' : ∫⁻ p, ‖Function.uncurry (Z i) p‖ₑ ^ (2 : ℝ) ∂μT' ≤
        ∫⁻ p, (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) ∂μT := by
      have h1 : ∫⁻ p, ‖Function.uncurry (Z i) p‖ₑ ^ (2 : ℝ) ∂μT' ≤
          ∫⁻ p, (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) ∂μT' := by
        refine lintegral_mono fun p ↦ ?_
        rw [Function.uncurry_apply_pair, ← ofReal_norm, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _) 2]
        exact hZ_norm_sq i p.1 p.2
      refine h1.trans ?_
      have h_supp : ∫⁻ p, (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) ∂μT' =
          ∫⁻ p in Iic T ×ˢ (Set.univ : Set Ω),
            (∑' k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2)) ∂μT' := by
        symm
        refine setLIntegral_eq_of_support_subset fun p hp ↦ ?_
        rw [Set.mem_prod]
        refine ⟨?_, trivial⟩
        simp only [Function.mem_support, ne_eq] at hp
        by_contra hnot
        apply hp
        have hnot' : T < p.1 := lt_of_not_ge hnot
        have h0 : ∀ k : w, ENNReal.ofReal ((g k i p.1 p.2) ^ 2) = 0 := fun k ↦ by
          rw [hg_zero k i p.1 p.2 hnot']; simp
        simp [h0]
      rw [h_supp]
      refine lintegral_mono' ?_ le_rfl
      rw [← Measure.prod_restrict]
      refine Measure.prod_mono ?_ Measure.restrict_le_self
      rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
      exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 T') (s' := Ioc 0 T)
        (fun _ ht ↦ ⟨ht.2.1, ht.1⟩) le_rfl
    exact lt_of_le_of_lt h_le_T' (htsum_enn_lt_top i)
  refine ⟨Z, hZ_bi, fun i t ω ht ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [Z]
    rw [dite_eq_right]
    intro h
    exact absurd h.1 (not_le_of_gt ht)
  · have hcoord_match (k : w) :
        indepMultiIto hB (fun i s ω ↦ ⟪Z i s ω, b k⟫_ℝ) t =ᵐ[P]
          indepMultiIto hB (g k) t := by
      have hall_i : ∀ i : ι, (fun ω ↦
          (coordBrownian hB i).itoIntegral (fun s ω' ↦ ⟪Z i s ω', b k⟫_ℝ) t ω) =ᵐ[P]
          fun ω ↦ (coordBrownian hB i).itoIntegral (g k i) t ω := by
        intro i
        refine ((coordBrownian hB i).itoIntegral_congr_indist (hc i)
          ((hZ_bi i).coord (b k)) (hg_bi k i).isStronglyPredictable ?_).ae_eq_eval t
        intro T'
        let μT' := (timeMeasure T').prod P
        have h_ae_T' : ∀ᵐ p ∂μT', Good i p.1 p.2 ∨ T < p.1 := by
          have hsub : μT'.restrict (Iic T ×ˢ (Set.univ : Set Ω)) ≤ μT := by
            rw [← Measure.prod_restrict]
            refine Measure.prod_mono ?_ Measure.restrict_le_self
            rw [timeMeasure_def, timeMeasure_def, Measure.restrict_restrict measurableSet_Iic]
            exact Measure.restrict_mono (s := Iic T ∩ Ioc 0 T') (s' := Ioc 0 T)
              (fun _ ht' ↦ ⟨ht'.2.1, ht'.1⟩) le_rfl
          have hgood_res : ∀ᵐ p ∂(μT'.restrict (Iic T ×ˢ (Set.univ : Set Ω))), Good i p.1 p.2 :=
            ae_mono hsub (hGood_ae i)
          rw [ae_restrict_iff' (measurableSet_Iic.prod MeasurableSet.univ)] at hgood_res
          filter_upwards [hgood_res] with p hp
          by_cases hpT : p.1 ≤ T
          · exact Or.inl (hp ⟨hpT, trivial⟩)
          · exact Or.inr (lt_of_not_ge hpT)
        filter_upwards [h_ae_T'] with p hp
        dsimp only [Function.uncurry_def]
        rw [real_inner_comm, hZ_inner i k p.1 p.2]
        rcases hp with hgood | hgt
        · simp [hgood]
        · rw [ite_eq_right, hg_zero k i p.1 p.2 hgt]
          intro h; exact absurd h.1 (not_le_of_gt hgt)
      have hall_ω : ∀ᵐ ω ∂P, ∀ i : ι,
          (coordBrownian hB i).itoIntegral (fun s ω' ↦ ⟪Z i s ω', b k⟫_ℝ) t ω =
            (coordBrownian hB i).itoIntegral (g k i) t ω :=
        ae_all_iff.mpr hall_i
      filter_upwards [hall_ω] with ω hω
      rw [indepMultiIto_apply, indepMultiIto_apply]
      exact Finset.sum_congr rfl fun i _ ↦ hω i
    have hk_ae (k : w) :
        (fun ω ↦ ⟪b k, M t ω⟫_ℝ) =ᵐ[P]
          fun ω ↦ ⟪b k, (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω⟫_ℝ := by
      filter_upwards [hg_ae k t ht, hB.inner_multiHilbertIto_ae_eq hc hZ_bi (b k) t,
        hcoord_match k] with ω h1 h2 h3
      have h1' : ⟪b k, M t ω⟫_ℝ = ⟪b k, ∫ ω', M 0 ω' ∂P⟫_ℝ + indepMultiIto hB (g k) t ω := by
        simpa only [M_coord, hmean_k k] using h1
      rw [inner_add_right, real_inner_comm (hB.multiHilbertIto hc Z t ω) (b k), h2, h3, h1']
    have hall_k : ∀ᵐ ω ∂P, ∀ k : w,
        ⟪b k, M t ω⟫_ℝ = ⟪b k, (∫ ω', M 0 ω' ∂P) + hB.multiHilbertIto hc Z t ω⟫_ℝ :=
      ae_all_iff.mpr hk_ae
    filter_upwards [hall_k] with ω hω
    apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact hω k

/-- Uniqueness of `(c, Z)` in the `[0, T]` multidimensional separable Hilbert-space representation
`c + hB.multiHilbertIto hc Z t`: matching processes at `T` have identical initial vectors and
`((timeMeasure T).prod P)`-a.e. equal predictable integrands. -/
theorem IsFilteredIndepPreBrownian.eq_and_ae_eq_of_const_add_multiHilbertIto_ae_eq
    {ι : Type*} [Fintype ι] {B : ι → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [SeparableSpace H] [IsProbabilityMeasure P]
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {T : ℝ≥0} {c₁ c₂ : H} {Z₁ Z₂ : ι → ℝ≥0 → Ω → H}
    (hZ₁ : ∀ i, HilbertBrownianIntegrable ℱ P (Z₁ i))
    (hZ₂ : ∀ i, HilbertBrownianIntegrable ℱ P (Z₂ i))
    (heq : (fun ω ↦ c₁ + hB.multiHilbertIto hc Z₁ T ω) =ᵐ[P]
      fun ω ↦ c₂ + hB.multiHilbertIto hc Z₂ T ω) :
    c₁ = c₂ ∧ ∀ i, Function.uncurry (Z₁ i) =ᵐ[(timeMeasure T).prod P] Function.uncurry (Z₂ i) := by
  classical
  obtain ⟨w, b, hw_count⟩ := countable_hilbertBasis_multi (H := H)
  have : Countable w := hw_count
  have hcoord (k : w) : ⟪b k, c₁⟫_ℝ = ⟪b k, c₂⟫_ℝ ∧
      ∀ i, Function.uncurry (fun s ω ↦ ⟪Z₁ i s ω, b k⟫_ℝ) =ᵐ[(timeMeasure T).prod P]
        Function.uncurry (fun s ω ↦ ⟪Z₂ i s ω, b k⟫_ℝ) := by
    let Z₁k : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ ⟪Z₁ i s ω, b k⟫_ℝ
    let Z₂k : ι → ℝ≥0 → Ω → ℝ := fun i s ω ↦ ⟪Z₂ i s ω, b k⟫_ℝ
    have hZ₁k : ∀ i, BrownianIntegrable ℱ P (Z₁k i) := fun i ↦ (hZ₁ i).coord (b k)
    have hZ₂k : ∀ i, BrownianIntegrable ℱ P (Z₂k i) := fun i ↦ (hZ₂ i).coord (b k)
    have hEq_k : (fun ω ↦ ⟪b k, c₁⟫_ℝ + indepMultiIto hB Z₁k T ω) =ᵐ[P]
        fun ω ↦ ⟪b k, c₂⟫_ℝ + indepMultiIto hB Z₂k T ω := by
      filter_upwards [heq, hB.inner_multiHilbertIto_ae_eq hc hZ₁ (b k) T,
        hB.inner_multiHilbertIto_ae_eq hc hZ₂ (b k) T] with ω h1 h2 h3
      have h1' := congrArg (fun x ↦ ⟪x, b k⟫_ℝ) h1
      rw [inner_add_left, inner_add_left, real_inner_comm (b k) c₁, real_inner_comm (b k) c₂,
        h2, h3] at h1'
      exact h1'
    have hInt₁ : ∫ ω, (⟪b k, c₁⟫_ℝ + indepMultiIto hB Z₁k T ω) ∂P = ⟪b k, c₁⟫_ℝ := by
      rw [integral_add (integrable_const _)
          ((hB.memLp_indepMultiIto hc hZ₁k T).integrable one_le_two),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        hB.integral_indepMultiIto_eq_zero hc hZ₁k T, add_zero]
    have hInt₂ : ∫ ω, (⟪b k, c₂⟫_ℝ + indepMultiIto hB Z₂k T ω) ∂P = ⟪b k, c₂⟫_ℝ := by
      rw [integral_add (integrable_const _)
          ((hB.memLp_indepMultiIto hc hZ₂k T).integrable one_le_two),
        integral_const, probReal_univ, smul_eq_mul, one_mul,
        hB.integral_indepMultiIto_eq_zero hc hZ₂k T, add_zero]
    have hc_eq : ⟪b k, c₁⟫_ℝ = ⟪b k, c₂⟫_ℝ := by
      rw [← hInt₁, integral_congr_ae hEq_k, hInt₂]
    let ξ (ω : Ω) : ℝ := ⟪b k, c₁⟫_ℝ + indepMultiIto hB Z₁k T ω
    have hrepr₁ : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z₁k T ω :=
      Eventually.of_forall fun ω ↦ by dsimp only [ξ]; rw [hInt₁]
    have hrepr₂ : ξ =ᵐ[P] fun ω ↦ (∫ ω', ξ ω' ∂P) + indepMultiIto hB Z₂k T ω :=
      hEq_k.mono fun ω hω ↦ by rw [hInt₁, hc_eq]; exact hω
    exact ⟨hc_eq, fun i ↦
      (hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc hZ₁k hrepr₁ i).symm.trans
        (hB.multiMartingaleReprIntegrand_ae_eq_of_repr hc hZ₂k hrepr₂ i)⟩
  refine ⟨?_, fun i ↦ ?_⟩
  · apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact (hcoord k).1
  · have hall_k : ∀ᵐ p ∂((timeMeasure T).prod P), ∀ k : w,
        ⟪Z₁ i p.1 p.2, b k⟫_ℝ = ⟪Z₂ i p.1 p.2, b k⟫_ℝ :=
      ae_all_iff.mpr fun k ↦ (hcoord k).2 i
    filter_upwards [hall_k] with p hp
    dsimp only [Function.uncurry_def]
    apply b.repr.injective
    ext k
    rw [b.repr_apply_apply, b.repr_apply_apply,
      real_inner_comm (Z₁ i p.1 p.2) (b k), real_inner_comm (Z₂ i p.1 p.2) (b k)]
    exact hp k

end MultiHilbertIto

end ProbabilityTheory

end

end
