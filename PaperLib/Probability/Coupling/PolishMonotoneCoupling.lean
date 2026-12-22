module

public import PaperLib.Probability.Coupling.PolishStrassen
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Compactness
import TauCeti.Topology.Order.OrderClosed

/-!
# Polish-Space Monotone Couplings, Weak-Limit Closure, and Monotone Markov Kernels

Extensions of Strassen's monotone coupling theory on preordered and partially ordered Polish Borel
spaces `(S, ≤)` with `OrderClosedTopology S`: `[0, 1]`-test measure domination,
Kamae–Krengel–O'Brien weak-limit closure, partial-order antisymmetry, composition-product and
Markov-chain path-law monotonicity, Machida–Shibakov's bivariate Markov coupling kernel, and
non-Dirac witnesses on `ℝ` for `upperSetDiscrepancy`.

## Main declarations

* `ProbabilityTheory.measure_le_of_forall_integral_le_continuous_Icc`,
  `ProbabilityTheory.le_of_tendsto_finiteMeasure_of_le`,
  `ProbabilityTheory.le_of_tendsto_finiteMeasure_of_le_const`.
* `ProbabilityTheory.isStochasticallyDominated_of_tendsto_probabilityMeasure`,
  `ProbabilityTheory.isStochasticallyDominated_of_tendsto_finiteMeasure`,
  `ProbabilityTheory.IsStochasticallyDominated.antisymm_polish`,
  `ProbabilityTheory.eq_of_forall_measure_isClosed_isUpperSet_eq`.
* `ProbabilityTheory.IsStochasticallyMonotoneKernel.compProd_measure`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.markovChainKernel`,
  `ProbabilityTheory.IsStochasticallyMonotoneKernel.markovChainLaw`.
* `ProbabilityTheory.exists_markovKernel_isCoupling_absorbing_orderGraph`,
  `ProbabilityTheory.exists_nonDirac_max_order_coupling_real`,
  `ProbabilityTheory.exists_upperSetDiscrepancy_pos_real`.

## References

* Takashi Kamihigashi, John Stachurski, *A Unified Stability Theory for Classical and Monotone
  Markov Chains*, arXiv:2410.00472 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### Measure Domination via Continuous `[0, 1]` Test Functions -/
section MeasureDomination

private lemma measure_isClosed_le_of_forall_integral_le_continuous_Icc {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν)
    {F : Set S} (hF : IsClosed F) : μ F ≤ ν F := by
  obtain ⟨f, hfIcc, -, hflim⟩ := exists_continuous_Icc_tendsto_indicator_of_isClosed hF
  have hint : ∀ (ρ : Measure S) [IsFiniteMeasure ρ],
      Tendsto (fun n ↦ ∫ x, f n x ∂ρ) atTop (𝓝 (ρ.real F)) := fun ρ _ ↦ by
    simpa only [integral_indicator_one hF.measurableSet] using
      tendsto_integral_of_dominated_convergence (μ := ρ) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (f n).continuous.aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hfIcc n x).1]; exact (hfIcc n x).2)
        (.of_forall hflim)
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ F) (measure_ne_top ν F)).1 <|
    le_of_tendsto_of_tendsto (hint μ) (hint ν)
      (.of_forall fun n ↦ h (f n) (f n).continuous (hfIcc n))

/-- On a Polish Borel space `S`, if two finite measures `μ, ν` satisfy `∫ f dμ ≤ ∫ f dν` for every
continuous `f : S → ℝ` valued in `[0, 1]`, then `μ ≤ ν`. -/
theorem measure_le_of_forall_integral_le_continuous_Icc {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : S → ℝ, Continuous f → (∀ x, f x ∈ Icc (0 : ℝ) 1) → ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) :
    μ ≤ ν := by
  refine Measure.le_iff.2 fun A hA ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKA, -, hKcl, hdiff⟩ :=
    hA.exists_isCompact_isClosed_sdiff_lt (measure_ne_top μ A) (ENNReal.coe_ne_zero.2 hε.ne')
  calc μ A = μ (K ∪ (A \ K)) := by rw [union_sdiff_cancel hKA]
    _ ≤ μ K + μ (A \ K) := measure_union_le _ _
    _ ≤ ν A + ε := add_le_add
        ((measure_isClosed_le_of_forall_integral_le_continuous_Icc h hKcl).trans (measure_mono hKA))
        hdiff.le

/-- Measure domination is closed under weak convergence of `FiniteMeasure S`. -/
theorem le_of_tendsto_finiteMeasure_of_le {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs νs : ι → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs l (𝓝 μ)) (hν : Tendsto νs l (𝓝 ν))
    (hle : ∀ᶠ i in l, (μs i : Measure S) ≤ (νs i : Measure S)) :
    (μ : Measure S) ≤ (ν : Measure S) := by
  refine measure_le_of_forall_integral_le_continuous_Icc fun f hf hfIcc ↦ ?_
  let g : S →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y ↦ by
    rw [Real.dist_eq, abs_sub_le_iff]; change f x - f y ≤ 1 ∧ f y - f x ≤ 1
    exact ⟨by linarith [(hfIcc x).2, (hfIcc y).1], by linarith [(hfIcc y).2, (hfIcc x).1]⟩
  refine le_of_tendsto_of_tendsto (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ g)
    (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hν g) (hle.mono fun i hi ↦ ?_)
  dsimp only; have hnn : ∀ x, 0 ≤ g x := fun x ↦ (hfIcc x).1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) (g.integrable _).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hnn) (g.integrable _).aestronglyMeasurable]
  exact ENNReal.toReal_mono (g.integrable _).lintegral_lt_top.ne (lintegral_mono' hi le_rfl)

/-- Specialization of `le_of_tendsto_finiteMeasure_of_le` with a constant dominating measure. -/
theorem le_of_tendsto_finiteMeasure_of_le_const {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    {ι : Type*} {l : Filter ι} [l.NeBot] {μs : ι → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs l (𝓝 μ)) (hle : ∀ᶠ i in l, (μs i : Measure S) ≤ (ν : Measure S)) :
    (μ : Measure S) ≤ (ν : Measure S) := le_of_tendsto_finiteMeasure_of_le hμ tendsto_const_nhds hle

end MeasureDomination

/-! ### Partial-Order Antisymmetry and Weak-Limit Closure -/

section AntisymmetryAndWeakLimits

section WeakLimits

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

/-- **Kamae–Krengel–O'Brien weak-limit closure (probability measures).** -/
theorem isStochasticallyDominated_of_tendsto_probabilityMeasure
    {μs νs : ℕ → ProbabilityMeasure S} {μ ν : ProbabilityMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hdom : ∀ n, IsStochasticallyDominated (μs n : Measure S) (νs n : Measure S)) :
    IsStochasticallyDominated (μ : Measure S) (ν : Measure S) := by
  have hπ_ex : ∀ n, ∃ π : ProbabilityMeasure (S × S),
      IsMonotoneCoupling (π : Measure (S × S)) (μs n : Measure S) (νs n : Measure S) := fun n ↦
    let ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish.2 (hdom n)
    ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ⟩
  choose πs hπs using hπ_ex
  obtain ⟨_, π, _, _, hπ_tend, hπ_cpl⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet (l := atTop)
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμ⟩
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hν⟩
      hμ hν (.of_forall fun n ↦ (hπs n).isCoupling)
  refine IsMonotoneCoupling.isStochasticallyDominated (isMonotoneCoupling_iff.2 ⟨hπ_cpl, ?_⟩)
  rw [ae_iff]
  have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hπ_tend
    isClosed_le_prod.isOpen_compl
  have hzero : ∀ n, (πs n : Measure (S × S)) {p : S × S | p.1 ≤ p.2}ᶜ = 0 := fun n ↦
    ae_iff.1 (hπs n).ae_le
  simp only [hzero, liminf_const] at hlim
  exact nonpos_iff_eq_zero.1 hlim

/-- **Kamae–Krengel–O'Brien weak-limit closure (finite measures).** -/
theorem isStochasticallyDominated_of_tendsto_finiteMeasure
    {μs νs : ℕ → FiniteMeasure S} {μ ν : FiniteMeasure S}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hν : Tendsto νs atTop (𝓝 ν))
    (hdom : ∀ n, IsStochasticallyDominated (μs n : Measure S) (νs n : Measure S)) :
    IsStochasticallyDominated (μ : Measure S) (ν : Measure S) := by
  have hmass_eq : ∀ n, (μs n).mass = (νs n).mass := fun n ↦ by
    rw [← ENNReal.coe_inj, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    exact (hdom n).measure_univ_eq
  have hmass_lim := tendsto_nhds_unique hμ.mass (by simpa only [hmass_eq] using hν.mass)
  by_cases hμ0 : μ = 0
  · have hν0 : ν = 0 := by
      rw [← FiniteMeasure.mass_zero_iff, ← hmass_lim, hμ0, FiniteMeasure.zero_mass]
    subst hμ0 hν0; exact IsStochasticallyDominated.refl 0
  · have : Nonempty S := by
      by_contra h; have : IsEmpty S := not_nonempty_iff.1 h
      exact hμ0 (Subtype.ext (Measure.ext fun s _ ↦ by simp [Set.eq_empty_of_isEmpty s]))
    have hν0 : ν ≠ 0 := fun h ↦ hμ0 (by
      rw [← FiniteMeasure.mass_zero_iff, hmass_lim, h, FiniteMeasure.zero_mass])
    obtain ⟨N, hN⟩ := eventually_atTop.1 <| (hμ.mass.eventually (Ioi_mem_nhds (pos_iff_ne_zero.2
      ((FiniteMeasure.mass_ne_zero_iff μ).2 hμ0)))).mono fun n hn ↦
        (FiniteMeasure.mass_ne_zero_iff (μs n)).1 (ne_of_gt hn)
    have hdom_norm : ∀ k, IsStochasticallyDominated ((μs (k + N)).normalize : Measure S)
        ((νs (k + N)).normalize : Measure S) := fun k ↦ by
      have hμk := hN (k + N) (Nat.le_add_left N k)
      have hνk : νs (k + N) ≠ 0 := by
        rw [← FiniteMeasure.mass_ne_zero_iff, ← hmass_eq]
        exact (FiniteMeasure.mass_ne_zero_iff _).2 hμk
      rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hμk,
        FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hνk, hmass_eq (k + N)]
      exact (hdom (k + N)).smul _
    have hdom_lim := isStochasticallyDominated_of_tendsto_probabilityMeasure
      ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hμ0).comp (tendsto_add_atTop_nat N))
      ((FiniteMeasure.tendsto_normalize_of_tendsto hν hν0).comp (tendsto_add_atTop_nat N)) hdom_norm
    have hscale : ∀ ρ : FiniteMeasure S,
        (ρ : Measure S) = (ρ.mass : ℝ≥0∞) • (ρ.normalize : Measure S) := fun ρ ↦ by
      ext s _; simpa only [smul_apply, smul_eq_mul, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
        ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_mul] using
        congrArg ENNReal.ofNNReal (ρ.self_eq_mass_mul_normalize s)
    rw [hscale μ, hscale ν, hmass_lim]; exact hdom_lim.smul _

end WeakLimits

section Antisymmetry

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [PartialOrder S] [OrderClosedTopology S]

/-- **Kamae–Krengel (1978) Lemma 1 — Antisymmetry of stochastic dominance on partially ordered
Polish spaces.** -/
theorem IsStochasticallyDominated.antisymm_polish {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h₁ : IsStochasticallyDominated μ ν) (h₂ : IsStochasticallyDominated ν μ) : μ = ν := by
  obtain ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish.2 h₁
  let _ : IsFiniteMeasure π := hπ.isCoupling.isFiniteMeasure
  have hK_ex : ∀ m : ℕ, ∃ K : Set S, IsCompact K ∧ ν Kᶜ < ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun m ↦ by
    obtain ⟨K, -, hK_comp, -, hdiff⟩ := MeasurableSet.univ.exists_isCompact_isClosed_sdiff_lt
      (measure_ne_top ν univ) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (m + 1)))
    exact ⟨K, hK_comp, by simpa only [compl_eq_univ_sdiff] using hdiff⟩
  choose K hK_comp hK_tail using hK_ex
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis S
  have hC_ae : ∀ (m : ℕ) (U : Set S), U ∈ B →
      ∀ᵐ p ∂π, p.2 ∈ (upperClosure (K m ∩ closure U) : Set S) →
        p.1 ∈ (upperClosure (K m ∩ closure U) : Set S) := fun m U _ ↦ by
    let C : Set S := upperClosure (K m ∩ closure U)
    have hC_meas : MeasurableSet C :=
      ((hK_comp m).inter_right isClosed_closure).isClosed_upperClosure.measurableSet
    have h_eq : μ C = ν C := le_antisymm (h₁.measure_upperSet_le hC_meas (UpperSet.upper _))
      (h₂.measure_upperSet_le hC_meas (UpperSet.upper _))
    have h_inter : π ((C ×ˢ univ) ∩ (univ ×ˢ C)) = π (C ×ˢ univ) :=
      le_antisymm (measure_mono inter_subset_left) <| measure_mono_ae <|
        hπ.ae_le.mono fun p hp h1 ↦ ⟨h1, mem_univ p.1, UpperSet.upper _ hp h1.1⟩
    have h_sdiff_zero : π ((univ ×ˢ C) \ (C ×ˢ univ)) = 0 := by
      have h_eq_cyl : π (univ ×ˢ C) = π (C ×ˢ univ) := by
        rw [hπ.isCoupling.measure_univ_prod hC_meas, hπ.isCoupling.measure_prod_univ hC_meas, h_eq]
      have h_union : π (univ ×ˢ C) =
          π ((univ ×ˢ C) ∩ (C ×ˢ univ)) + π ((univ ×ˢ C) \ (C ×ˢ univ)) := by
        rw [← measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right)
          ((MeasurableSet.univ.prod hC_meas).diff (hC_meas.prod .univ)), inter_union_sdiff]
      rw [inter_comm, h_inter, ← h_eq_cyl] at h_union
      exact (ENNReal.add_right_inj (measure_ne_top π _)).1
        (by simpa only [add_zero] using h_union.symm)
    rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) h_sdiff_zero
    simp only [mem_ofPred_eq, not_imp] at hp; exact ⟨⟨mem_univ p.1, hp.1⟩, fun h1 ↦ hp.2 h1.1⟩
  have hK_union_ae : ∀ᵐ p ∂π, p.2 ∈ ⋃ m : ℕ, K m := by
    have hν_null : ν (⋃ m : ℕ, K m)ᶜ = 0 := nonpos_iff_eq_zero.1 <|
      ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ by
        rw [zero_add]; obtain ⟨m, hm⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hε.ne')
        have hm' : ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (m : ℝ≥0∞)⁻¹ := by
          rcases eq_or_ne m 0 with rfl | _; · simp
          exact ENNReal.inv_le_inv.2 (Nat.cast_le.2 (Nat.le_succ m))
        exact (measure_mono (compl_subset_compl.2 (subset_iUnion K m))).trans
          ((hK_tail m).le.trans (hm'.trans hm.le))
    have hπ_null : π (univ ×ˢ (⋃ m : ℕ, K m)ᶜ) = 0 := by
      rw [hπ.isCoupling.measure_univ_prod
        (MeasurableSet.iUnion fun m ↦ (hK_comp m).isClosed.measurableSet).compl, hν_null]
    rw [ae_iff]; refine measure_mono_null (fun p hp ↦ ?_) hπ_null; exact ⟨mem_univ p.1, hp⟩
  have hall_ae := hπ.ae_le.and
    (hK_union_ae.and (ae_all_iff.2 fun m ↦ (ae_ball_iff hB_count).2 (hC_ae m)))
  have hdiag_ae : ∀ᵐ p ∂π, p.1 = p.2 := by
    filter_upwards [hall_ae] with p ⟨hle, hpK, hC⟩; by_contra hne
    obtain ⟨V, W, hV_op, _, hp2V, hp1W, hVW⟩ := isOpen_prod_iff.1
      isClosed_le_prod.isOpen_compl p.2 p.1 (fun hge ↦ hne (le_antisymm hle hge))
    obtain ⟨U₀, ⟨hU₀_nhds, hU₀_cl⟩, hU₀V⟩ := (closed_nhds_basis p.2).mem_iff.1 (hV_op.mem_nhds hp2V)
    obtain ⟨U, hUB, hp2U, hUU₀⟩ := hB_basis.mem_nhds_iff.1 hU₀_nhds
    obtain ⟨m, hp2Km⟩ := mem_iUnion.1 hpK
    obtain ⟨z, ⟨-, hzclU⟩, hzp1⟩ := mem_upperClosure.1
      (hC m U hUB (subset_upperClosure ⟨hp2Km, subset_closure hp2U⟩))
    exact hVW (mk_mem_prod (((hU₀_cl.closure_subset_iff.2 hUU₀).trans hU₀V) hzclU) hp1W) hzp1
  rw [← hπ.isCoupling.fst_eq, ← hπ.isCoupling.snd_eq, Measure.fst, Measure.snd]
  exact Measure.map_congr hdiag_ae

/-- Equal-mass finite Borel measures on a partially ordered Polish space with an order-closed
topology that agree on all closed upper sets are equal. -/
theorem eq_of_forall_measure_isClosed_isUpperSet_eq {μ ν : Measure S}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hmass : μ Set.univ = ν Set.univ)
    (h : ∀ C : Set S, IsClosed C → IsUpperSet C → μ C = ν C) : μ = ν :=
  (isStochasticallyDominated_iff_forall_isClosed_isUpperSet.2
    ⟨hmass, fun C hC hUp ↦ (h C hC hUp).le⟩).antisymm_polish
    (isStochasticallyDominated_iff_forall_isClosed_isUpperSet.2
      ⟨hmass.symm, fun C hC hUp ↦ (h C hC hUp).ge⟩)

end Antisymmetry
end AntisymmetryAndWeakLimits

/-! ### Monotone Kernel Composition-Products and Path-Space Markov Laws -/

section MonotoneCompProdAndPathSpace
section CompProd

variable {E F : Type*} [MeasurableSpace E] [Preorder E] [MeasurableSpace F] [Preorder F]

/-- **Kamae–Krengel–O'Brien Proposition 1 (composition-product monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.compProd_measure {κ : Kernel E F} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {μ ν : Measure E} [SFinite μ] [SFinite ν]
    (hμν : IsStochasticallyDominated μ ν) : IsStochasticallyDominated (μ ⊗ₘ κ) (ν ⊗ₘ κ) := by
  rw [isStochasticallyDominated_iff]
  refine ⟨by rw [Measure.compProd_apply_univ, Measure.compProd_apply_univ, hμν.measure_univ_eq],
    fun U hU_meas hU_upper ↦ ?_⟩
  rw [Measure.compProd_apply hU_meas, Measure.compProd_apply hU_meas]
  refine hμν.lintegral_le_of_monotone (fun x y hxy ↦ ?_)
    (Kernel.measurable_kernel_prodMk_left hU_meas)
  exact ((hκ.isStochasticallyDominated hxy).measure_upperSet_le
    (hU_meas.preimage measurable_prodMk_left)
    fun _ _ hb hmem ↦ hU_upper (Prod.mk_le_mk.2 ⟨le_rfl, hb⟩) hmem).trans
    (measure_mono fun _ hmem ↦ hU_upper (Prod.mk_le_mk.2 ⟨hxy, le_rfl⟩) hmem)

end CompProd

section PathSpace

private lemma isStochasticallyDominated_markovChainLaw_prefix {E : Type*} [MeasurableSpace E]
    [Preorder E] {κ : Kernel E E} [IsMarkovKernel κ] (hκ : IsStochasticallyMonotoneKernel κ)
    {μ ν : Measure E} [SFinite μ] [SFinite ν] (hμν : IsStochasticallyDominated μ ν) (n : ℕ) :
    IsStochasticallyDominated
      ((TauCeti.Probability.markovChainLaw μ κ).map fun x (i : Fin (n + 1)) ↦ x i.val)
      ((TauCeti.Probability.markovChainLaw ν κ).map fun x (i : Fin (n + 1)) ↦ x i.val) := by
  induction n with
  | zero =>
    have hc : (fun (x : ℕ → E) (i : Fin 1) ↦ x i.val) =
        (fun (a : E) (_ : Fin 1) ↦ a) ∘ (fun x : ℕ → E ↦ x 0) :=
      funext fun _ ↦ funext fun i ↦ by simp [Fin.fin_one_eq_zero i]
    have hm : Measurable (fun (a : E) (_ : Fin 1) ↦ a) := measurable_pi_iff.2 fun _ ↦ measurable_id
    rw [hc, ← Measure.map_map hm (measurable_pi_apply 0),
      ← Measure.map_map hm (measurable_pi_apply 0),
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
    exact hμν.map (fun _ _ hab _ ↦ hab) hm
  | succ n ih =>
    have hstep : IsStochasticallyMonotoneKernel
        (κ.comap (fun w : Fin (n + 1) → E ↦ w (Fin.last n)) (measurable_pi_apply (Fin.last n))) :=
      isStochasticallyMonotoneKernel_iff.2 fun _ _ hw ↦ by
        rw [Kernel.comap_apply, Kernel.comap_apply]
        exact hκ.isStochasticallyDominated (hw (Fin.last n))
    have hprod : Measurable (fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) := by
      fun_prop
    have hsnoc :
        Measurable (fun p : (Fin (n + 1) → E) × E ↦ (Fin.snoc p.1 p.2 : Fin (n + 2) → E)) :=
      measurable_pi_iff.2 fun i ↦ Fin.lastCases (by simp only [Fin.snoc_last]; fun_prop)
        (fun _ ↦ by simp only [Fin.snoc_castSucc]; fun_prop) i
    have hc : (fun (x : ℕ → E) (i : Fin (n + 2)) ↦ x i.val) =
        (fun p : (Fin (n + 1) → E) × E ↦ Fin.snoc p.1 p.2) ∘
          (fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) :=
      funext fun _ ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
    rw [hc, ← Measure.map_map hsnoc hprod, ← Measure.map_map hsnoc hprod,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd,
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd]
    exact (hstep.compProd_measure ih).map (fun _ _ hpq i ↦
      Fin.lastCases (by simpa only [Fin.snoc_last] using hpq.2)
        (fun j ↦ by simpa only [Fin.snoc_castSucc] using hpq.1 j) i) hsnoc

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

private lemma isStochasticallyDominated_markovChainLaw_of_isFiniteMeasure {κ : Kernel S S}
    [IsMarkovKernel κ] (hκ : IsStochasticallyMonotoneKernel κ)
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : IsStochasticallyDominated μ ν) :
    IsStochasticallyDominated (TauCeti.Probability.markovChainLaw μ κ)
      (TauCeti.Probability.markovChainLaw ν κ) := by
  let P := TauCeti.Probability.markovChainLaw μ κ; let Q := TauCeti.Probability.markovChainLaw ν κ
  have hmass : P univ = Q univ := by
    rw [← preimage_univ (f := fun x : ℕ → S ↦ x 0),
      ← Measure.map_apply (measurable_pi_apply 0) .univ,
      ← Measure.map_apply (measurable_pi_apply 0) .univ,
      TauCeti.Probability.markovChainLaw_map_eval_zero,
      TauCeti.Probability.markovChainLaw_map_eval_zero, hμν.measure_univ_eq]
  rw [isStochasticallyDominated_iff_forall_isClosed_isUpperSet]
  refine ⟨hmass, fun C hC_cl hC_up ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_⟩
  obtain ⟨K, hKC, hK_comp, -, hdiff⟩ := hC_cl.measurableSet.exists_isCompact_isClosed_sdiff_lt
    (measure_ne_top P C) (ENNReal.coe_ne_zero.2 hε.ne')
  have hPC : P C ≤ P K + ε := calc P C = P (K ∪ (C \ K)) := by rw [union_sdiff_cancel hKC]
    _ ≤ P K + P (C \ K) := measure_union_le _ _
    _ ≤ P K + ε := add_le_add_right hdiff.le _
  refine hPC.trans (add_le_add_left ?_ _)
  let pref : ∀ n : ℕ, (ℕ → S) → (Fin (n + 1) → S) := fun n x i ↦ x i.val
  have hpref_cont : ∀ n, Continuous (pref n) :=
    fun _ ↦ continuous_pi fun i ↦ continuous_apply i.val
  let U_fin : ∀ n : ℕ, Set (Fin (n + 1) → S) := fun n ↦ upperClosure (pref n '' K)
  have hU_cl : ∀ n, IsClosed (U_fin n) := fun n ↦
    (hK_comp.image (hpref_cont n)).isClosed_upperClosure
  let A : ℕ → Set (ℕ → S) := fun n ↦ pref n ⁻¹' U_fin n
  have hA_anti : Antitone A := fun m n hmn x hx ↦ by
    obtain ⟨_, ⟨y, hyK, rfl⟩, hwx⟩ := mem_upperClosure.1 hx
    exact mem_upperClosure.2 ⟨pref m y, ⟨y, hyK, rfl⟩, fun i ↦
      hwx ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.add_le_add_right hmn 1)⟩⟩
  have hInter_sub : (⋂ n : ℕ, A n) ⊆ C := fun x hx ↦ by
    let F : ℕ → Set (ℕ → S) := fun n ↦ K ∩ {y : ℕ → S | ∀ i : Fin (n + 1), y i.val ≤ x i.val}
    have hF_cl : ∀ n, IsClosed (F n) := fun n ↦ hK_comp.isClosed.inter (by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (continuous_apply i.val) continuous_const)
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      F (fun _ _ ⟨hyK, hyle⟩ ↦ ⟨hyK, fun i ↦ hyle i.castSucc⟩)
      (fun n ↦ let ⟨_, ⟨y, hyK, rfl⟩, hwx⟩ := mem_upperClosure.1 (mem_iInter.1 hx n); ⟨y, hyK, hwx⟩)
      (hK_comp.of_isClosed_subset (hF_cl 0) inter_subset_left) hF_cl
    exact hC_up (fun k ↦ (mem_iInter.1 hy k).2 (Fin.last k)) (hKC (mem_iInter.1 hy 0).1)
  have hPQ_A : ∀ n, P K ≤ Q (A n) := fun n ↦ by
    have hm := (hpref_cont n).measurable
    calc P K ≤ P (A n) := measure_mono fun _ hxK ↦ subset_upperClosure ⟨_, hxK, rfl⟩
      _ = (P.map (pref n)) (U_fin n) := (Measure.map_apply hm (hU_cl n).measurableSet).symm
      _ ≤ (Q.map (pref n)) (U_fin n) :=
          (isStochasticallyDominated_markovChainLaw_prefix hκ hμν n).measure_upperSet_le
            (hU_cl n).measurableSet (UpperSet.upper _)
      _ = Q (A n) := Measure.map_apply hm (hU_cl n).measurableSet
  have htend := tendsto_measure_iInter_atTop
    (fun n ↦ ((hU_cl n).measurableSet.preimage (hpref_cont n).measurable).nullMeasurableSet)
    hA_anti ⟨0, measure_ne_top Q (A 0)⟩
  exact (ge_of_tendsto htend (.of_forall hPQ_A)).trans (measure_mono hInter_sub)

/-- **Kamae–Krengel–O'Brien Proposition 2 (path-space kernel monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.markovChainKernel {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) :
    IsStochasticallyMonotoneKernel κ.markovChainKernel :=
  isStochasticallyMonotoneKernel_iff.2 fun _ _ hxy ↦ by
    rw [Kernel.markovChainKernel_apply, Kernel.markovChainKernel_apply]
    exact isStochasticallyDominated_markovChainLaw_of_isFiniteMeasure hκ
      (isStochasticallyDominated_dirac_of_le hxy)

/-- **Kamae–Krengel–O'Brien Proposition 2 (path-space law monotonicity).** -/
theorem IsStochasticallyMonotoneKernel.markovChainLaw {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) {μ ν : Measure S}
    (hμν : IsStochasticallyDominated μ ν) :
    IsStochasticallyDominated (TauCeti.Probability.markovChainLaw μ κ)
      (TauCeti.Probability.markovChainLaw ν κ) := by
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
  exact hκ.markovChainKernel.comp_measure hμν

end PathSpace
end MonotoneCompProdAndPathSpace

/-! ### Machida–Shibakov Bivariate Markov Coupling Kernel with Absorbing Order Graph -/

section MachidaShibakov
variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
  [Preorder S] [OrderClosedTopology S]

private lemma isClosed_orderGraph_eq_one :
    IsClosed {π : ProbabilityMeasure (S × S) | (π : Measure (S × S)) (orderGraph S) = 1} := by
  let _ : PseudoMetricSpace (S × S) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (S × S)
  have heq : {π : ProbabilityMeasure (S × S) | (π : Measure (S × S)) (orderGraph S) = 1} =
      {π : ProbabilityMeasure (S × S) |
        ∫⁻ z, orderOffGraphCost S z ∂(π : Measure (S × S)) ≤ 0} := by
    ext π
    simp only [mem_ofPred_eq, orderGraph_def,
      lintegral_orderOffGraphCost _ isClosed_le_prod.measurableSet, nonpos_iff_eq_zero]
    have hsum :=
      measure_add_measure_compl (μ := (π : Measure (S × S))) isClosed_le_prod.measurableSet
    rw [measure_univ] at hsum
    exact ⟨fun h1 ↦ (ENNReal.add_right_inj ENNReal.one_ne_top).1
        (by simpa only [h1, add_zero] using hsum), fun h0 ↦ by simpa only [h0, add_zero] using hsum⟩
  rw [heq]
  exact isClosed_setOfPred_lintegral_le_probabilityMeasure
    (lowerSemicontinuous_orderOffGraphCost S) 0

private lemma isClosed_exists_monotoneCoupling_mem_closed
    {F : Set (ProbabilityMeasure (S × S))} (hF : IsClosed F) :
    IsClosed {q : ProbabilityMeasure S × ProbabilityMeasure S |
      ∃ π ∈ F, IsCoupling (π : Measure (S × S)) (q.1 : Measure S) (q.2 : Measure S) ∧
        (π : Measure (S × S)) (orderGraph S) = 1} := by
  rw [← isSeqClosed_iff_isClosed]; intro qs q hqs hq_lim
  choose πs hπs_F hπs_cpl hπs_G using hqs
  have hμ_lim : Tendsto (fun n ↦ (qs n).1) atTop (𝓝 q.1) := (continuous_fst.tendsto q).comp hq_lim
  have hν_lim : Tendsto (fun n ↦ (qs n).2) atTop (𝓝 q.2) := (continuous_snd.tendsto q).comp hq_lim
  obtain ⟨_, π, _, _, hπ_tend, hπ_cpl⟩ :=
    exists_isCoupling_tendsto_of_isTightMeasureSet (l := atTop)
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hμ_lim⟩
      ⟨univ, univ_mem, by simpa only [image_univ] using isTightMeasureSet_range_of_tendsto hν_lim⟩
      hμ_lim hν_lim (.of_forall hπs_cpl)
  exact ⟨π, hF.mem_of_tendsto hπ_tend (.of_forall hπs_F), hπ_cpl,
    isClosed_orderGraph_eq_one.mem_of_tendsto hπ_tend (.of_forall hπs_G)⟩

/-- **Machida–Shibakov (2010) Theorem 2.3 — Bivariate Markov coupling kernel with absorbing
order graph.** -/
theorem exists_markovKernel_isCoupling_absorbing_orderGraph (κ : Kernel S S) [IsMarkovKernel κ]
    (hκ : IsStochasticallyMonotoneKernel κ) :
    ∃ M : Kernel (S × S) (S × S), IsMarkovKernel M ∧
      (∀ p : S × S, IsCoupling (M p) (κ p.1) (κ p.2)) ∧
      (∀ p : S × S, p.1 ≤ p.2 → M p (orderGraph S) = 1) := by
  classical
  let μp : S × S → ProbabilityMeasure S := fun p ↦ ⟨κ p.1, IsMarkovKernel.isProbabilityMeasure p.1⟩
  let νp : S × S → ProbabilityMeasure S := fun p ↦ ⟨κ p.2, IsMarkovKernel.isProbabilityMeasure p.2⟩
  have hpair_meas : Measurable (fun p : S × S ↦ (μp p, νp p)) :=
    (κ.measurable.comp measurable_fst).subtype_mk.prodMk
      (κ.measurable.comp measurable_snd).subtype_mk
  let Γ : S × S → Set (ProbabilityMeasure (S × S)) := fun p ↦
    if p.1 ≤ p.2 then {π : ProbabilityMeasure (S × S) |
      IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧ (π : Measure (S × S)) (orderGraph S) = 1}
    else {(μp p).prod (νp p)}
  have hΓ_closed : ∀ p : S × S, IsClosed (Γ p) := fun p ↦ by
    dsimp only [Γ]; split_ifs
    exacts [(isClosed_setOfPred_isCoupling (μp p) (νp p)).inter isClosed_orderGraph_eq_one,
      isClosed_singleton]
  have hΓ_ne : ∀ p : S × S, (Γ p).Nonempty := fun p ↦ by
    dsimp only [Γ]; split_ifs with hle
    · obtain ⟨π, hπ⟩ := exists_isMonotoneCoupling_iff_isStochasticallyDominated_polish.2
        (hκ.isStochasticallyDominated hle)
      refine ⟨⟨π, hπ.isCoupling.isProbabilityMeasure⟩, hπ.isCoupling, ?_⟩
      have hsum := measure_add_measure_compl (μ := π) measurableSet_orderGraph
      have : IsProbabilityMeasure π := hπ.isCoupling.isProbabilityMeasure
      rwa [measure_univ, show π (orderGraph S)ᶜ = 0 from orderGraph_def S ▸ ae_iff.1 hπ.ae_le,
        add_zero] at hsum
    · exact ⟨(μp p).prod (νp p), mem_singleton _⟩
  have hΓ_meas : ∀ U : Set (ProbabilityMeasure (S × S)), IsOpen U →
      MeasurableSet {p : S × S | (Γ p ∩ U).Nonempty} := fun U hU ↦ by
    have hsplit : {p : S × S | (Γ p ∩ U).Nonempty} =
        ({p : S × S | p.1 ≤ p.2 ∧ ∃ π ∈ U, IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧
          (π : Measure (S × S)) (orderGraph S) = 1} ∪
        {p : S × S | ¬ p.1 ≤ p.2 ∧ (μp p).prod (νp p) ∈ U}) := by
      ext p; simp only [mem_ofPred_eq, mem_union, Γ]; split_ifs with hle
      · refine ⟨fun ⟨π, ⟨h1, h2⟩, hU⟩ ↦ .inl ⟨hle, π, hU, h1, h2⟩, ?_⟩
        rintro (⟨-, π, hU, h1, h2⟩ | ⟨hn, -⟩); exacts [⟨π, ⟨h1, h2⟩, hU⟩, (hn hle).elim]
      · refine ⟨fun ⟨π, hEq, hU⟩ ↦ .inr ⟨hle, mem_singleton_iff.1 hEq ▸ hU⟩, ?_⟩
        rintro (⟨h', -⟩ | ⟨-, hm⟩); exacts [(hle h').elim, ⟨_, mem_singleton _, hm⟩]
    rw [hsplit]; refine MeasurableSet.union ?_ ?_
    · let _ : PseudoMetricSpace (ProbabilityMeasure (S × S)) :=
        TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (S × S))
      obtain ⟨F, hF_cl, -, hFU, -⟩ := hU.exists_iUnion_isClosed
      have heq1 : {p : S × S | p.1 ≤ p.2 ∧ ∃ π ∈ U,
          IsCoupling (π : Measure (S × S)) (κ p.1) (κ p.2) ∧
            (π : Measure (S × S)) (orderGraph S) = 1} =
          orderGraph S ∩ ⋃ k : ℕ, (fun p : S × S ↦ (μp p, νp p)) ⁻¹'
            {q : ProbabilityMeasure S × ProbabilityMeasure S |
              ∃ π ∈ F k, IsCoupling (π : Measure (S × S)) (q.1 : Measure S) (q.2 : Measure S) ∧
                (π : Measure (S × S)) (orderGraph S) = 1} := by
        ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_orderGraph_iff, mem_iUnion,
          mem_preimage, ← hFU, μp, νp]
        exact ⟨fun ⟨hle, π, ⟨k, hk⟩, h1, h2⟩ ↦ ⟨hle, k, π, hk, h1, h2⟩,
          fun ⟨hle, k, π, hk, h1, h2⟩ ↦ ⟨hle, π, ⟨k, hk⟩, h1, h2⟩⟩
      rw [heq1]; exact measurableSet_orderGraph.inter (MeasurableSet.iUnion fun k ↦
        hpair_meas (isClosed_exists_monotoneCoupling_mem_closed (hF_cl k)).measurableSet)
    · have hprod_meas : Measurable (fun p : S × S ↦ (μp p).prod (νp p)) := by
        have h : (fun p : S × S ↦ (μp p).prod (νp p)) =
            (fun q : ProbabilityMeasure S × ProbabilityMeasure S ↦
              (⟨(q.1 : Measure S).prod (q.2 : Measure S), inferInstance⟩ :
                ProbabilityMeasure (S × S))) ∘ (fun p ↦ (μp p, νp p)) :=
          funext fun _ ↦
            ProbabilityMeasure.toMeasure_injective (ProbabilityMeasure.toMeasure_prod _ _)
        rw [h]; exact ProbabilityMeasure.measurable_fun_prod.subtype_mk.comp hpair_meas
      have heq2 : {p : S × S | ¬ p.1 ≤ p.2 ∧ (μp p).prod (νp p) ∈ U} =
          (orderGraph S)ᶜ ∩ (fun p : S × S ↦ (μp p).prod (νp p)) ⁻¹' U := by ext p; simp
      rw [heq2]; exact measurableSet_orderGraph.compl.inter (hprod_meas hU.measurableSet)
  obtain ⟨f, hf_meas, hf_mem⟩ := exists_measurable_forall_mem (M := Γ) hΓ_closed hΓ_ne hΓ_meas
  refine ⟨⟨fun p ↦ (f p : Measure (S × S)), hf_meas.subtypeVal⟩, ⟨fun p ↦ (f p).property⟩,
    fun p ↦ ?_, fun p hle ↦ ?_⟩
  · have hm := hf_mem p; dsimp only [Γ] at hm; split_ifs at hm; · exact hm.1
    change IsCoupling ((f p : ProbabilityMeasure (S × S)) : Measure (S × S)) (κ p.1) (κ p.2)
    rw [mem_singleton_iff.1 hm, ProbabilityMeasure.toMeasure_prod]; exact isCoupling_prod _ _
  · have hm := hf_mem p; simp only [Γ, hle, ↓reduceIte, mem_ofPred_eq] at hm; exact hm.2

end MachidaShibakov

/-! ### Concrete Non-Dirac Witnesses on `ℝ` -/

section ConcreteWitnesses

private lemma half_dirac_add_ne_dirac {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) ≠ Measure.dirac x := by
  intro hx
  have ha := congrArg (fun m : Measure ℝ ↦ m {a}) hx
  have hb := congrArg (fun m : Measure ℝ ↦ m {b}) hx
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
    indicator_singleton, Pi.one_apply] at ha hb
  by_cases hxa : x = a
  · subst hxa; rw [Pi.single_eq_same, Pi.single_eq_of_ne hab, mul_zero, zero_add, mul_one] at hb
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) hb
  · rw [Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hxa, mul_one, mul_zero,
      add_zero] at ha
    exact (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top) ha

/-- Positive witness on `ℝ`: distinct non-Dirac probability measures attaining maximal order
coupling with `upperSetDiscrepancy μ ν = 0` and strict stochastic dominance. -/
theorem exists_nonDirac_max_order_coupling_real :
    ∃ (μ ν : Measure ℝ) (π : Measure (ℝ × ℝ)), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∀ x : ℝ, μ ≠ Measure.dirac x) ∧ (∀ y : ℝ, ν ≠ Measure.dirac y) ∧
      IsStochasticallyDominated μ ν ∧ ¬ IsStochasticallyDominated ν μ ∧
      upperSetDiscrepancy μ ν = 0 ∧ IsCoupling π μ ν ∧ π.real (orderGraph ℝ) = 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hdom : IsStochasticallyDominated μ ν :=
    ((isStochasticallyDominated_dirac_of_le (by norm_num : (0 : ℝ) ≤ 1)).smul 2⁻¹).add
      ((isStochasticallyDominated_dirac_of_le (by norm_num : (1 : ℝ) ≤ 2)).smul 2⁻¹)
  have hndom : ¬ IsStochasticallyDominated ν μ := fun hrev ↦ by
    have hle := hrev.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at hle
    norm_num at hle
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  obtain ⟨π, hπ_cpl, hπ_eq, -⟩ := exists_max_order_coupling_polish μ ν
  have hdisc := upperSetDiscrepancy_eq_zero_of_isStochasticallyDominated hdom
  rw [hdisc, sub_zero] at hπ_eq
  exact ⟨μ, ν, π, hμ, hν, half_dirac_add_ne_dirac zero_ne_one,
    half_dirac_add_ne_dirac (by norm_num), hdom, hndom, hdisc, hπ_cpl, hπ_eq⟩

/-- Negative witness on `ℝ`: non-dominated probability measures with `0 < upperSetDiscrepancy μ ν`
and `σ.real (orderGraph ℝ) < 1` for every coupling `σ`. -/
theorem exists_upperSetDiscrepancy_pos_real :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      ¬ IsStochasticallyDominated μ ν ∧ 0 < upperSetDiscrepancy μ ν ∧
      ∀ σ : Measure (ℝ × ℝ), IsCoupling σ μ ν → σ.real (orderGraph ℝ) < 1 := by
  let μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  let ν : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1
  have hμ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have hν : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  have hndom : ¬ IsStochasticallyDominated μ ν := fun hdom ↦ by
    have hle := hdom.measure_upperSet_le measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at hle
    norm_num at hle
  have hpos : 0 < upperSetDiscrepancy μ ν := by
    have h := measureReal_sub_le_upperSetDiscrepancy (μ := μ) (ν := ν)
      measurableSet_Ici (IsUpperSet.Ici (2 : ℝ))
    simp only [μ, ν, measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici, indicator, mem_Ici, Pi.one_apply] at h
    norm_num at h; linarith
  exact ⟨μ, ν, hμ, hν, hndom, hpos, fun σ hσ ↦ by
    linarith [measureReal_orderGraph_le_one_sub_upperSetDiscrepancy hσ measurableSet_orderGraph]⟩

end ConcreteWitnesses
end ProbabilityTheory
