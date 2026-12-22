module

public import PaperLib.Probability.Ergodic.StationaryProcess
public import PaperLib.Probability.Queueing.LindleyRecursion
public import PaperLib.Probability.Renewal.LadderDuality
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Stationary Lindley Processes and Loynes's Theorem

This module develops the Markov-kernel and stationary-law foundations of the single-server
Lindley recursion $X_{j+1} = (X_j + Z_j)^+$ driven by negative-mean i.i.d. increments
$Z_j \sim \mu_Z$:

1. **Lindley Markov kernel and path-law bridge**: one-step update `lindleyStep`, Markov kernel
   `lindleyKernel`, and equality in distribution with the Markov chain law of `lindleyWait`.
2. **Loynes's theorem**: the all-time random-walk supremum `lindleyAllTimeSup`, a.s. finiteness
   under negative drift $\int z\,\mu_Z(dz) < 0$, existence and uniqueness of the stationary
   probability measure `lindleyStationaryMeasure`, strict positivity of its atom at zero, and a
   concrete deterministic witness for `δ_{-1}`.

## Main declarations

* `ProbabilityTheory.lindleyStep`, `ProbabilityTheory.lindleyKernel`,
  `ProbabilityTheory.hasLaw_lindleyWait_markovChainLaw`,
  `ProbabilityTheory.hasLaw_lindleyWait_zero_markovChainLaw`.
* `ProbabilityTheory.lindleyAllTimeSup`, `ProbabilityTheory.ae_tendsto_walkPartialSum_atBot`,
  `ProbabilityTheory.lindleyStationaryMeasure`,
  `ProbabilityTheory.invariant_lindleyStationaryMeasure`,
  `ProbabilityTheory.eq_lindleyStationaryMeasure_of_invariant`.
* `ProbabilityTheory.lindleyStationaryMeasure_singleton_zero_pos`,
  `ProbabilityTheory.lindleyStationaryMeasure_real_singleton_zero_pos`.
* `ProbabilityTheory.lindleyStationaryMeasure_dirac_neg_one`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Lindley Markov Kernel, All-Time Supremum, and Loynes's Theorem -/

section LindleyKernelAndLoynes

/-- One-step Lindley reflection update $(x, z) \mapsto \max(0, x + z)$. -/
def lindleyStep (x z : ℝ) : ℝ := max 0 (x + z)

/-- Pointwise evaluation of `ProbabilityTheory.lindleyStep`. -/
@[simp, grind =]
lemma lindleyStep_apply (x z : ℝ) : lindleyStep x z = max 0 (x + z) := by rfl

/-- Unconditional nonnegativity of `ProbabilityTheory.lindleyStep`. -/
lemma lindleyStep_nonneg (x z : ℝ) : 0 ≤ lindleyStep x z := le_max_left 0 _

/-- Joint measurability of `ProbabilityTheory.lindleyStep`. -/
@[fun_prop]
lemma measurable_lindleyStep : Measurable (Function.uncurry lindleyStep) :=
  measurable_const.max (measurable_fst.add measurable_snd)

/-- Measurability of `lindleyStep x` for fixed `x : ℝ`. -/
@[fun_prop]
lemma measurable_lindleyStep_left (x : ℝ) : Measurable (lindleyStep x) :=
  measurable_lindleyStep.comp (measurable_const.prodMk measurable_id)

/-- Bridge from `lindleyWait w₀ Z (fun _ ↦ 0)` to the one-step Lindley reflection map. -/
theorem lindleyWait_zero_interarrival_succ (w₀ : ℝ) (Z : ℕ → ℝ) (n : ℕ) :
    lindleyWait w₀ Z (fun _ ↦ 0) (n + 1) =
      lindleyStep (lindleyWait w₀ Z (fun _ ↦ 0) n) (Z n) := by
  simp [lindleyWait_succ, lindleyStep_apply]

/-- Reich's partial-sum formula specialized to zero inter-arrivals. -/
theorem lindleyWait_zero_interarrival_eq_sup'_walkPartialSum (Z : ℕ → ℝ) (n : ℕ) :
    lindleyWait 0 Z (fun _ ↦ 0) n =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum n Z - walkPartialSum k Z) := by
  rw [lindleyWait_zero_eq_sup'_partialSum]
  refine Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk ↦ ?_
  have hsplit := Finset.sum_Ico_consecutive Z (Nat.zero_le k)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [Nat.Ico_zero_eq_range, Nat.Ico_zero_eq_range] at hsplit
  simp only [lindleyPartialSum_def, walkPartialSum_def, sub_zero]; linarith

/-- Reversing the first `n` increments turns `lindleyWait 0 · 0 n` into `max_{0 ≤ m ≤ n} S_m`. -/
theorem lindleyWait_zero_walkPrefixRev (ω : WalkStepSpace) (n : ℕ) :
    lindleyWait 0 (walkPrefixRev n ω) (fun _ ↦ 0) n =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun m ↦ walkPartialSum m ω) := by
  rw [lindleyWait_zero_interarrival_eq_sup'_walkPartialSum]
  refine le_antisymm (Finset.sup'_le _ _ fun k hk ↦ ?_) (Finset.sup'_le _ _ fun m hm ↦ ?_)
  · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [walkPartialSum_self_walkPrefixRev, walkPartialSum_walkPrefixRev hkn, sub_sub_cancel]
    exact Finset.le_sup' (fun m ↦ walkPartialSum m ω) (Finset.mem_range.mpr (by omega))
  · have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hle := Finset.le_sup'
      (fun k ↦ walkPartialSum n (walkPrefixRev n ω) - walkPartialSum k (walkPrefixRev n ω))
      (Finset.mem_range.mpr (show n - m < n + 1 by omega))
    have hval : walkPartialSum n (walkPrefixRev n ω) -
        walkPartialSum (n - m) (walkPrefixRev n ω) = walkPartialSum m ω := by
      rw [walkPartialSum_self_walkPrefixRev, walkPartialSum_walkPrefixRev (Nat.sub_le n m),
        Nat.sub_sub_self hmn, sub_sub_cancel]
    exact hval ▸ hle

/-- The Lindley Markov transition kernel
$K_{\mu_Z}(x, A) = \mu_Z(\{z \mid \max(0, x + z) \in A\})$. -/
def lindleyKernel (μZ : Measure ℝ) : Kernel ℝ ℝ :=
  (Kernel.deterministic (Function.uncurry lindleyStep) measurable_lindleyStep) ∘ₖ
    (Kernel.id ×ₖ Kernel.const ℝ μZ)

/-- Pointwise evaluation of `ProbabilityTheory.lindleyKernel`. -/
@[simp, grind =]
theorem lindleyKernel_apply (μZ : Measure ℝ) [SFinite μZ] (x : ℝ) :
    lindleyKernel μZ x = μZ.map (lindleyStep x) := by
  rw [lindleyKernel, Kernel.comp_apply, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hs) measurable_prodMk_left,
    Measure.map_apply (measurable_lindleyStep_left x) hs]
  simp_rw [Kernel.deterministic_apply' _ _ hs]
  change ∫⁻ a, (lindleyStep x ⁻¹' s).indicator (fun _ ↦ 1) a ∂μZ = μZ (lindleyStep x ⁻¹' s)
  rw [lintegral_indicator (hs.preimage (measurable_lindleyStep_left x)),
    lintegral_const, Measure.restrict_apply_univ, one_mul]

/-- For any probability measure `μZ` on `ℝ`, `lindleyKernel μZ` is a Markov kernel. -/
instance instIsMarkovKernelLindleyKernel (μZ : Measure ℝ) [IsProbabilityMeasure μZ] :
    IsMarkovKernel (lindleyKernel μZ) := by
  rw [lindleyKernel]; infer_instance

/-- Every transition `lindleyKernel μZ x` assigns zero mass to `(-∞, 0)`. -/
theorem lindleyKernel_Iio_zero (μZ : Measure ℝ) [SFinite μZ] (x : ℝ) :
    lindleyKernel μZ x (Set.Iio 0) = 0 := by
  rw [lindleyKernel_apply, Measure.map_apply (measurable_lindleyStep_left x) measurableSet_Iio,
    show lindleyStep x ⁻¹' Set.Iio 0 = ∅ by ext z; simp [lindleyStep_apply], measure_empty]

/-- Any measure invariant under `lindleyKernel μZ` assigns zero mass to `(-∞, 0)`. -/
theorem measure_Iio_zero_of_invariant_lindleyKernel {μZ π : Measure ℝ} [SFinite μZ]
    (hπ : (lindleyKernel μZ).Invariant π) : π (Set.Iio 0) = 0 := by
  rw [← hπ.def, Measure.bind_apply measurableSet_Iio (Kernel.aemeasurable _)]
  exact (lintegral_eq_zero_iff (Kernel.measurable_coe _ measurableSet_Iio)).mpr
    (ae_of_all _ (lindleyKernel_Iio_zero μZ))

/-- **Lindley recursion as a homogeneous Markov chain**: if `X₀ ~ ν` is independent of i.i.d.
`Z_n ~ μZ`, then `X_n = lindleyWait X₀ Z 0 n` has path law `markovChainLaw ν (lindleyKernel μZ)`. -/
theorem hasLaw_lindleyWait_markovChainLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μZ ν : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure ν] {X₀ : Ω → ℝ} {Z : ℕ → Ω → ℝ}
    (hX₀_meas : Measurable X₀) (hX₀_law : HasLaw X₀ ν P)
    (hZ_meas : ∀ n, Measurable (Z n)) (hZ_indep : iIndepFun Z P)
    (hZ_law : ∀ n, HasLaw (Z n) μZ P) (hX₀Z : IndepFun X₀ (fun ω n ↦ Z n ω) P) :
    HasLaw (fun ω n ↦ lindleyWait (X₀ ω) (fun j ↦ Z j ω) (fun _ ↦ 0) n)
      (markovChainLaw ν (lindleyKernel μZ)) P := by
  let X (ω : Ω) (n : ℕ) : ℝ := lindleyWait (X₀ ω) (fun j ↦ Z j ω) (fun _ ↦ 0) n
  have hX_meas : Measurable X := measurable_pi_iff.mpr fun n ↦
    measurable_lindleyWait hX₀_meas (fun k _ ↦ hZ_meas k) (fun _ _ ↦ measurable_const)
  refine ⟨hX_meas.aemeasurable, Measure.eq_markovChainLaw ν (lindleyKernel μZ) ?_ fun n ↦ ?_⟩
  · rw [Measure.map_map (measurable_pi_apply 0) hX_meas]
    simpa only [Function.comp_def, X, lindleyWait_zero] using hX₀_law.map_eq
  · let W (ω : Ω) (i : Fin (n + 1)) : ℝ := X ω i
    have hW_meas : Measurable W :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp hX_meas
    let η : Kernel (Fin (n + 1) → ℝ) ℝ :=
      (lindleyKernel μZ).comap (fun w : Fin (n + 1) → ℝ ↦ w (Fin.last n))
        (measurable_pi_apply (Fin.last n))
    let F (w : Fin (n + 1) → ℝ) (z : ℝ) : ℝ := lindleyStep (w (Fin.last n)) z
    have hF_meas : Measurable (Function.uncurry F) := by
      change Measurable (Function.uncurry lindleyStep ∘
        fun p : (Fin (n + 1) → ℝ) × ℝ ↦ (p.1 (Fin.last n), p.2))
      exact measurable_lindleyStep.comp
        (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)
    have hWZ : IndepFun W (Z n) P := by
      have hpair : IndepFun (fun ω ↦ (X₀ ω, fun i : Fin n ↦ Z i ω)) (Z n) P := by
        refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (hZ_meas n).aemeasurable).mpr ?_
        have h1 : P.map (fun ω ↦ (X₀ ω, (fun i : Fin n ↦ Z i ω, Z n ω))) =
            (P.map X₀).prod (P.map (fun ω ↦ (fun i : Fin n ↦ Z i ω, Z n ω))) :=
          (indepFun_iff_map_prod_eq_prod_map_map hX₀_meas.aemeasurable (by fun_prop)).mp
            (hX₀Z.comp measurable_id (show Measurable (fun u : ℕ → ℝ ↦ (fun i : Fin n ↦ u i, u n))
              by fun_prop))
        have h2 := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop)
          (hZ_meas n).aemeasurable).mp (hZ_indep.indepFun_prefix hZ_meas n)
        have h3 : P.map (fun ω ↦ (X₀ ω, fun i : Fin n ↦ Z i ω)) =
            (P.map X₀).prod (P.map (fun ω (i : Fin n) ↦ Z i ω)) :=
          (indepFun_iff_map_prod_eq_prod_map_map hX₀_meas.aemeasurable (by fun_prop)).mp
            (hX₀Z.comp measurable_id (show Measurable (fun u : ℕ → ℝ ↦ fun i : Fin n ↦ u i)
              by fun_prop))
        change P.map ((MeasurableEquiv.prodAssoc).symm ∘
          fun ω ↦ (X₀ ω, (fun i : Fin n ↦ Z i ω, Z n ω))) = _
        rw [← Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop), h1, h2, h3]
        exact (Measure.prod_eq fun s t hs ht ↦ by
          rw [Measure.map_apply (MeasurableEquiv.measurable _) (hs.prod ht),
            Measure.prod_apply ((MeasurableEquiv.measurable _) (hs.prod ht)), Measure.prod_apply hs]
          have hslice (x : ℝ) : (P.map (fun ω (i : Fin n) ↦ Z i ω)).prod (P.map (Z n))
              (Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t))) =
              (P.map (fun ω (i : Fin n) ↦ Z i ω)) (Prod.mk x ⁻¹' s) * (P.map (Z n)) t := by
            rw [show Prod.mk x ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ t)) =
              (Prod.mk x ⁻¹' s) ×ˢ t from rfl, Measure.prod_prod]
          simp_rw [hslice]
          exact lintegral_mul_const _ (measurable_measure_prodMk_left hs)).symm
      let Φ : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ := fun p i ↦
        lindleyWait p.1 (fun j ↦ if h : j < n then p.2 ⟨j, h⟩ else 0) (fun _ ↦ 0) i.val
      have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
        measurable_lindleyWait measurable_fst
          (fun k _ ↦ by
            by_cases hk : k < n
            · simp only [hk, ↓reduceDIte]
              exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).comp measurable_snd
            · simp [hk])
          (fun _ _ ↦ measurable_const)
      have hW_eq : W = Φ ∘ (fun ω ↦ (X₀ ω, fun i : Fin n ↦ Z i ω)) := by
        ext ω i; exact lindleyWait_congr_of_lt (fun j hj ↦ by
          have : j < n := Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ i.isLt); simp [this])
          (fun _ _ ↦ rfl)
      rw [hW_eq]; exact hpair.comp hΦ_meas measurable_id
    calc (P.map X).map (fun x : ℕ → ℝ ↦ (fun i : Fin (n + 1) ↦ x i, x (n + 1)))
        = P.map (fun ω ↦ (W ω, F (W ω) (Z n ω))) := by
          rw [Measure.map_map (by fun_prop) hX_meas]; congr 1; ext ω <;> simp [W, X, F]
      _ = (P.map W) ⊗ₘ η := by
          have hpair := (indepFun_iff_map_prod_eq_prod_map_map hW_meas.aemeasurable
            (hZ_meas n).aemeasurable).mp hWZ
          rw [(hZ_law n).map_eq] at hpair
          have hφ : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ (p.1, F p.1 p.2)) :=
            measurable_fst.prodMk hF_meas
          change P.map ((fun p : (Fin (n + 1) → ℝ) × ℝ ↦ (p.1, F p.1 p.2)) ∘
            fun ω ↦ (W ω, Z n ω)) = _
          rw [← Measure.map_map hφ (hW_meas.prodMk (hZ_meas n)), hpair]
          ext s hs
          rw [Measure.map_apply hφ hs, Measure.prod_apply (hφ hs), Measure.compProd_apply hs]
          refine lintegral_congr fun w ↦ ?_
          rw [Kernel.comap_apply, lindleyKernel_apply,
            Measure.map_apply (measurable_lindleyStep_left (w (Fin.last n)))
              (hs.preimage measurable_prodMk_left)]; rfl
      _ = ((P.map X).map (fun x (i : Fin (n + 1)) ↦ x i)) ⊗ₘ η := by
          rw [Measure.map_map (by fun_prop) hX_meas]; rfl

/-- Zero-started Lindley recursion under `walkStepLaw μZ` has path law
`markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)`. -/
theorem hasLaw_lindleyWait_zero_markovChainLaw (μZ : Measure ℝ) [IsProbabilityMeasure μZ] :
    HasLaw (fun (ω : WalkStepSpace) n ↦ lindleyWait 0 ω (fun _ ↦ 0) n)
      (markovChainLaw (Measure.dirac 0) (lindleyKernel μZ)) (walkStepLaw μZ) :=
  hasLaw_lindleyWait_markovChainLaw (X₀ := fun _ : WalkStepSpace ↦ (0 : ℝ))
    (Z := fun n (ω : WalkStepSpace) ↦ ω n) measurable_const ⟨aemeasurable_const, by simp⟩
    measurable_pi_apply (by rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id)
    (hasLaw_eval_walkStepLaw μZ) (indepFun_const_left 0 _)

/-- The all-time random-walk supremum $M_\infty(\omega) = \sup_{n \ge 0} S_n(\omega)$. -/
def lindleyAllTimeSup (ω : WalkStepSpace) : ℝ := ⨆ n : ℕ, walkPartialSum n ω

/-- Definitional unfolding of `ProbabilityTheory.lindleyAllTimeSup`. -/
lemma lindleyAllTimeSup_def (ω : WalkStepSpace) :
    lindleyAllTimeSup ω = ⨆ n : ℕ, walkPartialSum n ω := by rfl

/-- Unconditional nonnegativity of `ProbabilityTheory.lindleyAllTimeSup`. -/
theorem lindleyAllTimeSup_nonneg (ω : WalkStepSpace) : 0 ≤ lindleyAllTimeSup ω := by
  by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω)
  · exact (walkPartialSum_zero ω).symm.trans_le (le_ciSup hbdd 0)
  · rw [lindleyAllTimeSup_def, Real.iSup_of_not_bddAbove hbdd]

/-- Measurability of `ProbabilityTheory.lindleyAllTimeSup` on `WalkStepSpace`. -/
@[fun_prop]
theorem measurable_lindleyAllTimeSup : Measurable lindleyAllTimeSup := by
  have hmeas_bdd : MeasurableSet {ω : WalkStepSpace |
      BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω)} := by
    rw [show {ω : WalkStepSpace | BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω)} =
        ⋃ M : ℕ, ⋂ n : ℕ, {ω : WalkStepSpace | walkPartialSum n ω ≤ (M : ℝ)} by
      ext ω; simp only [Set.mem_ofPred_eq, BddAbove, upperBounds, Set.mem_range,
        forall_exists_index, forall_apply_eq_imp_iff, Set.mem_iUnion, Set.mem_iInter]
      exact ⟨fun ⟨B, hB⟩ ↦ let ⟨M, hM⟩ := exists_nat_ge B; ⟨M, fun n ↦ (hB n).trans hM⟩,
        fun ⟨M, hM⟩ ↦ ⟨M, hM⟩⟩]
    exact MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun n ↦
      measurableSet_le (measurable_walkPartialSum n) measurable_const
  have henn : Measurable (fun ω : WalkStepSpace ↦
      (⨆ n : ℕ, ENNReal.ofReal (walkPartialSum n ω)).toReal) :=
    (Measurable.iSup fun n ↦
      ENNReal.measurable_ofReal.comp (measurable_walkPartialSum n)).ennreal_toReal
  have heq : lindleyAllTimeSup = {ω | BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω)}.indicator
      (fun ω ↦ (⨆ n : ℕ, ENNReal.ofReal (walkPartialSum n ω)).toReal) := by
    ext ω
    by_cases hbdd : BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω)
    · rw [Set.indicator_of_mem hbdd]
      obtain ⟨B, hB⟩ := hbdd
      have hne : (⨆ k : ℕ, ENNReal.ofReal (walkPartialSum k ω)) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (hB ⟨k, rfl⟩))
      have hsup : (⨆ n : ℕ, ENNReal.ofReal (walkPartialSum n ω)) =
          ENNReal.ofReal (lindleyAllTimeSup ω) :=
        le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (le_ciSup ⟨B, hB⟩ n))
          ((ENNReal.ofReal_le_iff_le_toReal hne).mpr (ciSup_le fun n ↦
            (ENNReal.ofReal_le_iff_le_toReal hne).mp
              (le_iSup (fun k ↦ ENNReal.ofReal (walkPartialSum k ω)) n)))
      rw [hsup, ENNReal.toReal_ofReal (lindleyAllTimeSup_nonneg ω)]
    · rw [Set.indicator_of_notMem hbdd, lindleyAllTimeSup_def, Real.iSup_of_not_bddAbove hbdd]
  rw [heq]; exact henn.indicator hmeas_bdd

/-- Under negative drift $\int z\,\mu_Z(dz) < 0$, `walkPartialSum n ω → -∞` a.s. -/
theorem ae_tendsto_walkPartialSum_atBot {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂walkStepLaw μZ, Tendsto (fun n : ℕ ↦ walkPartialSum n ω) atTop atBot := by
  have hlaw0 := hasLaw_eval_walkStepLaw μZ 0
  have hint0 : Integrable (fun ω : WalkStepSpace ↦ ω 0) (walkStepLaw μZ) :=
    (integrable_map_measure aestronglyMeasurable_id hlaw0.aemeasurable).mp (by rwa [hlaw0.map_eq])
  have hindep : iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hslln := strong_law_ae_real (fun n (ω : WalkStepSpace) ↦ ω n) hint0
    (fun _ _ hne ↦ hindep.indepFun hne) (fun n ↦ (hasLaw_eval_walkStepLaw μZ n).identDistrib hlaw0)
  have hmean : ∫ ω, ω 0 ∂walkStepLaw μZ = ∫ z, z ∂μZ := by
    conv_rhs => rw [← hlaw0.map_eq]
    exact (integral_map hlaw0.aemeasurable aestronglyMeasurable_id).symm
  rw [hmean] at hslln
  filter_upwards [hslln] with ω hω
  have hhalf : ∀ᶠ n : ℕ in atTop, walkPartialSum n ω ≤ ((∫ z, z ∂μZ) / 2) * (n : ℝ) := by
    filter_upwards [hω.eventually (eventually_lt_nhds
      (show ∫ z, z ∂μZ < (∫ z, z ∂μZ) / 2 by linarith)), eventually_ge_atTop (1 : ℕ)] with n hlt hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    exact le_of_lt ((div_lt_iff₀ hn_pos).mp (by simpa [walkPartialSum_def] using hlt))
  exact tendsto_atBot_mono' atTop hhalf
    (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)

/-- Under negative drift, the range of `walkPartialSum · ω` is bounded above almost surely. -/
theorem ae_bddAbove_range_walkPartialSum {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂walkStepLaw μZ, BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω) := by
  filter_upwards [ae_tendsto_walkPartialSum_atBot hint hneg] with ω hω
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω.eventually (eventually_le_atBot (0 : ℝ)))
  refine ⟨(Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k ↦ walkPartialSum k ω),
    ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · exact Finset.le_sup' (fun k ↦ walkPartialSum k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact (hN n (Nat.le_of_not_ge hn)).trans ((walkPartialSum_zero ω).symm.trans_le
      (Finset.le_sup' (fun k ↦ walkPartialSum k ω) (Finset.mem_range.mpr (Nat.succ_pos N))))

/-- Under negative drift, `lindleyAllTimeSup ω` is attained at some finite index almost surely. -/
theorem ae_exists_eq_lindleyAllTimeSup {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    ∀ᵐ ω ∂walkStepLaw μZ, ∃ n : ℕ, walkPartialSum n ω = lindleyAllTimeSup ω := by
  filter_upwards [ae_tendsto_walkPartialSum_atBot hint hneg,
    ae_bddAbove_range_walkPartialSum hint hneg] with ω hbot hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_le_atBot (0 : ℝ)))
  obtain ⟨k, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
    (fun j ↦ walkPartialSum j ω)
  refine ⟨k, le_antisymm (le_ciSup hbdd k) (ciSup_le fun n ↦ ?_)⟩
  by_cases hn : n ≤ N
  · exact hmax ▸ Finset.le_sup' (fun j ↦ walkPartialSum j ω)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  · exact (hN n (Nat.le_of_not_ge hn)).trans ((walkPartialSum_zero ω).symm.trans_le
      (hmax ▸ Finset.le_sup' (fun j ↦ walkPartialSum j ω) (Finset.mem_range.mpr (Nat.succ_pos N))))

/-- Shift identity for random-walk partial sums. -/
lemma walkPartialSum_succ_eq_add_shift (ω : WalkStepSpace) (n : ℕ) :
    walkPartialSum (n + 1) ω = ω 0 + walkPartialSum n (shift ℝ ω) := by
  simp only [walkPartialSum_def, Finset.sum_range_succ', shift_apply]; ring

/-- Pathwise fixed-point identity `M_∞(ω) = max(0, ω 0 + M_∞(shift ω))`. -/
theorem lindleyAllTimeSup_eq_lindleyStep_shift {ω : WalkStepSpace}
    (hbdd : BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n (shift ℝ ω))) :
    lindleyAllTimeSup ω = lindleyStep (lindleyAllTimeSup (shift ℝ ω)) (ω 0) := by
  have hbdd_ω : BddAbove (Set.range fun n : ℕ ↦ walkPartialSum n ω) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨max 0 (ω 0 + B), ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n =>
      exact (walkPartialSum_succ_eq_add_shift ω n ▸
        add_le_add_right (hB ⟨n, rfl⟩) (ω 0)).trans (le_max_right _ _)
  rw [lindleyStep_apply, add_comm]
  refine le_antisymm (ciSup_le fun n ↦ ?_) (max_le (lindleyAllTimeSup_nonneg ω) ?_)
  · cases n with
    | zero => simp
    | succ n =>
      exact (walkPartialSum_succ_eq_add_shift ω n ▸
        add_le_add_right (le_ciSup hbdd n) (ω 0)).trans (le_max_right _ _)
  · rw [lindleyAllTimeSup_def, ← le_sub_iff_add_le']
    exact ciSup_le fun n ↦ le_sub_iff_add_le'.mpr
      (walkPartialSum_succ_eq_add_shift ω n ▸ le_ciSup hbdd_ω (n + 1))

/-- The canonical stationary probability measure $\pi_L = \mathrm{law}(M_\infty)$ of the Lindley
process with increment distribution `μZ`. -/
def lindleyStationaryMeasure (μZ : Measure ℝ) : Measure ℝ :=
  (walkStepLaw μZ).map lindleyAllTimeSup

/-- Definitional unfolding of `ProbabilityTheory.lindleyStationaryMeasure`. -/
lemma lindleyStationaryMeasure_def (μZ : Measure ℝ) :
    lindleyStationaryMeasure μZ = (walkStepLaw μZ).map lindleyAllTimeSup := by rfl

/-- For any probability measure `μZ` on `ℝ`, `lindleyStationaryMeasure μZ` is a probability
measure. -/
instance instIsProbabilityMeasureLindleyStationaryMeasure (μZ : Measure ℝ)
    [IsProbabilityMeasure μZ] : IsProbabilityMeasure (lindleyStationaryMeasure μZ) :=
  ⟨by rw [lindleyStationaryMeasure_def, Measure.map_apply measurable_lindleyAllTimeSup .univ]; simp⟩

/-- `lindleyStationaryMeasure μZ` is supported on `[0, ∞)`. -/
theorem lindleyStationaryMeasure_Iio_zero (μZ : Measure ℝ) :
    lindleyStationaryMeasure μZ (Set.Iio 0) = 0 := by
  rw [lindleyStationaryMeasure_def,
    Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Iio,
    show lindleyAllTimeSup ⁻¹' Set.Iio 0 = ∅ by
      ext ω; simp [not_lt.mpr (lindleyAllTimeSup_nonneg ω)],
    measure_empty]

/-- **Loynes's Theorem (existence)**: under negative drift $\int z\,\mu_Z(dz) < 0$,
`lindleyStationaryMeasure μZ` is an invariant probability measure of `lindleyKernel μZ`. -/
theorem invariant_lindleyStationaryMeasure {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    (lindleyKernel μZ).Invariant (lindleyStationaryMeasure μZ) := by
  have hshift_mp : MeasurePreserving (shift ℝ) (walkStepLaw μZ) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact (Measure.ergodic_shift_infinitePi_const μZ).toMeasurePreserving
  have hbdd_shift :=
    hshift_mp.quasiMeasurePreserving.ae (ae_bddAbove_range_walkPartialSum hint hneg)
  have hindep_coord : iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep_pair : IndepFun (fun ω : WalkStepSpace ↦ lindleyAllTimeSup (shift ℝ ω))
      (fun ω : WalkStepSpace ↦ ω 0) (walkStepLaw μZ) :=
    (hindep_coord.indepFun_set (Set.Ici 1) {0}
      (Set.disjoint_singleton_right.2 (by simp)) measurable_pi_apply).comp
      (show Measurable (fun z : ∀ _ : Set.Ici (1 : ℕ), ℝ ↦
        lindleyAllTimeSup (fun n ↦ z ⟨n + 1, by simp⟩)) from
        measurable_lindleyAllTimeSup.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
      (show Measurable (fun z : ∀ _ : ({0} : Set ℕ), ℝ ↦ z ⟨0, rfl⟩) from measurable_pi_apply _)
  have hcomp_eq : lindleyKernel μZ ∘ₘ lindleyStationaryMeasure μZ =
      ((lindleyStationaryMeasure μZ).prod μZ).map (Function.uncurry lindleyStep) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply measurable_lindleyStep hs, Measure.prod_apply (measurable_lindleyStep hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [lindleyKernel_apply, Measure.map_apply (measurable_lindleyStep_left x) hs]; rfl
  have hprod_eq : (lindleyStationaryMeasure μZ).prod μZ =
      (walkStepLaw μZ).map (fun ω ↦ ((lindleyAllTimeSup ∘ shift ℝ) ω, ω 0)) := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_lindleyAllTimeSup.comp measurable_shift).aemeasurable
      (measurable_pi_apply 0).aemeasurable).mp hindep_pair
    rw [← Measure.map_map measurable_lindleyAllTimeSup measurable_shift, hshift_mp.map_eq,
      (hasLaw_eval_walkStepLaw μZ 0).map_eq] at h
    exact h.symm
  rw [Kernel.Invariant, hcomp_eq, hprod_eq, Measure.map_map measurable_lindleyStep
    ((measurable_lindleyAllTimeSup.comp measurable_shift).prodMk (measurable_pi_apply 0)),
    lindleyStationaryMeasure_def]
  exact Measure.map_congr
    (hbdd_shift.mono fun ω hω ↦ (lindleyAllTimeSup_eq_lindleyStep_shift hω).symm)

/-- **Loynes's Theorem (uniqueness)**: under negative drift $\int z\,\mu_Z(dz) < 0$, any invariant
probability measure of `lindleyKernel μZ` equals `lindleyStationaryMeasure μZ`. -/
theorem eq_lindleyStationaryMeasure_of_invariant {μZ π : Measure ℝ} [IsProbabilityMeasure μZ]
    [IsProbabilityMeasure π] (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0)
    (hπ : (lindleyKernel μZ).Invariant π) :
    π = lindleyStationaryMeasure μZ := by
  let P : Measure (ℝ × WalkStepSpace) := π.prod (walkStepLaw μZ)
  let X (n : ℕ) (p : ℝ × WalkStepSpace) : ℝ := lindleyWait p.1 p.2 (fun _ ↦ 0) n
  have hX_meas (n : ℕ) : Measurable (X n) :=
    measurable_lindleyWait measurable_fst (fun k _ ↦ (measurable_pi_apply k).comp measurable_snd)
      (fun _ _ ↦ measurable_const)
  have hmp_fst : MeasurePreserving Prod.fst P π := ⟨measurable_fst, by simp [P]⟩
  have hmp_snd : MeasurePreserving Prod.snd P (walkStepLaw μZ) := ⟨measurable_snd, by simp [P]⟩
  have hX_law (n : ℕ) : P.map (X n) = π := by
    have hindep_snd : iIndepFun (fun k (p : ℝ × WalkStepSpace) ↦ p.2 k) P := by
      have hc : iIndepFun (fun k (ω : WalkStepSpace) ↦ ω k) (walkStepLaw μZ) := by
        rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hc ⊢
      intro S sets hsets
      have hpre (k : ℕ) : (fun p : ℝ × WalkStepSpace ↦ p.2 k) ⁻¹' sets k =
          Prod.snd ⁻¹' ((fun ω : WalkStepSpace ↦ ω k) ⁻¹' sets k) := rfl
      simp_rw [hpre, ← Set.preimage_iInter₂]
      have hm (k : ℕ) (hk : k ∈ S) : MeasurableSet ((fun ω : WalkStepSpace ↦ ω k) ⁻¹' sets k) :=
        (measurable_pi_apply k) (hsets k hk)
      rw [hmp_snd.measure_preimage (Finset.measurableSet_biInter S hm).nullMeasurableSet,
        hc S hsets]
      exact Finset.prod_congr rfl fun k hk ↦
        (hmp_snd.measure_preimage (hm k hk).nullMeasurableSet).symm
    have hmc : HasLaw (fun p m ↦ X m p) (markovChainLaw π (lindleyKernel μZ)) P :=
      hasLaw_lindleyWait_markovChainLaw measurable_fst hmp_fst.hasLaw
        (fun k ↦ (measurable_pi_apply k).comp measurable_snd) hindep_snd
        (fun k ↦ (hasLaw_eval_walkStepLaw μZ k).comp hmp_snd.hasLaw)
        ((indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
          measurable_snd.aemeasurable).mpr (by simp [P]))
    have h1 := congrArg (fun ρ ↦ ρ.map (fun x : ℕ → ℝ ↦ x n)) hmc.map_eq
    rw [Measure.map_map (measurable_pi_apply n) (measurable_pi_iff.mpr hX_meas)] at h1
    have hstat := (hπ.measurePreserving_shift_markovChainLaw).iterate n
    have hcomp : (fun x : ℕ → ℝ ↦ x n) = (fun x : ℕ → ℝ ↦ x 0) ∘ (shift ℝ)^[n] := by
      ext x; simp [shift_iterate_apply]
    exact h1.trans (by rw [hcomp, ← Measure.map_map (measurable_pi_apply 0)
      (measurable_shift_iterate n), hstat.map_eq, markovChainLaw_map_eval_zero])
  refine Measure.ext_of_Iic π (lindleyStationaryMeasure μZ) fun x ↦ ?_
  have hX₀_nonneg : ∀ᵐ p ∂P, 0 ≤ p.1 := hmp_fst.quasiMeasurePreserving.ae (by
    rw [ae_iff, show {y : ℝ | ¬ 0 ≤ y} = Set.Iio 0 by ext y; simp]
    exact measure_Iio_zero_of_invariant_lindleyKernel hπ)
  have hbot : ∀ᵐ p ∂P, Tendsto (fun n ↦ p.1 + walkPartialSum n p.2) atTop atBot :=
    (hmp_snd.quasiMeasurePreserving.ae (ae_tendsto_walkPartialSum_atBot hint hneg)).mono
      fun p hp ↦ tendsto_atBot_add_const_left atTop p.1 hp
  have hlim_zero : Tendsto (fun n ↦ P {p | x < p.1 + walkPartialSum n p.2}) atTop (𝓝 0) := by
    have hinter : P (⋂ n : ℕ, {p : ℝ × WalkStepSpace |
        ∃ k ≥ n, x < p.1 + walkPartialSum k p.2}) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hbot] with p hp
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt]
      exact eventually_atTop.mp (hp.eventually (eventually_le_atBot x))
    have htend : Tendsto (fun n ↦ P {p | ∃ k ≥ n, x < p.1 + walkPartialSum k p.2}) atTop (𝓝 0) := by
      rw [← hinter]
      refine tendsto_measure_iInter_atTop (fun n ↦ ?_)
        (fun _ _ hmn _ ⟨k, hk, h⟩ ↦ ⟨k, hmn.trans hk, h⟩) ⟨0, measure_ne_top P _⟩
      rw [show {p : ℝ × WalkStepSpace | ∃ k ≥ n, x < p.1 + walkPartialSum k p.2} =
        ⋃ k ≥ n, {p | x < p.1 + walkPartialSum k p.2} by ext p; simp]
      exact (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_lt
        measurable_const (measurable_fst.add ((measurable_walkPartialSum k).comp measurable_snd)))
        |>.nullMeasurableSet
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
      (fun _ ↦ zero_le) (fun n ↦ measure_mono fun p hp ↦ ⟨n, le_rfl, hp⟩)
  have hfin_sup_law (n : ℕ) : P {p | lindleyWait 0 p.2 (fun _ ↦ 0) n ≤ x} =
      walkStepLaw μZ {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k ω) ≤ x} := by
    have hm : MeasurableSet {ω : WalkStepSpace | lindleyWait 0 ω (fun _ ↦ 0) n ≤ x} :=
      measurableSet_le (measurable_lindleyWait measurable_const
        (fun k _ ↦ measurable_pi_apply k) (fun _ _ ↦ measurable_const)) measurable_const
    change P (Prod.snd ⁻¹' {ω : WalkStepSpace | lindleyWait 0 ω (fun _ ↦ 0) n ≤ x}) = _
    rw [hmp_snd.measure_preimage hm.nullMeasurableSet,
      ← (measurePreserving_walkPrefixRev μZ n).measure_preimage hm.nullMeasurableSet]
    congr 1; ext ω; exact iff_of_eq (congrArg (· ≤ x) (lindleyWait_zero_walkPrefixRev ω n))
  have hlim_sup : Tendsto (fun n ↦ P {p | lindleyWait 0 p.2 (fun _ ↦ 0) n ≤ x}) atTop
      (𝓝 (lindleyStationaryMeasure μZ (Set.Iic x))) := by
    simp_rw [hfin_sup_law]
    have hmeas_set (n : ℕ) : MeasurableSet {ω : WalkStepSpace |
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ walkPartialSum k ω) ≤ x} := by
      rw [show {ω : WalkStepSpace | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ walkPartialSum k ω) ≤ x} =
          ⋂ k ∈ Finset.range (n + 1), {ω | walkPartialSum k ω ≤ x} by
        ext ω; simp [Finset.sup'_le_iff]]
      exact Finset.measurableSet_biInter _ fun k _ ↦
        measurableSet_le (measurable_walkPartialSum k) measurable_const
    have hinter_eq : walkStepLaw μZ (⋂ n : ℕ, {ω : WalkStepSpace |
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ walkPartialSum k ω) ≤ x}) = lindleyStationaryMeasure μZ (Set.Iic x) := by
      rw [lindleyStationaryMeasure_def,
        Measure.map_apply measurable_lindleyAllTimeSup measurableSet_Iic]
      refine measure_congr ?_
      filter_upwards [ae_bddAbove_range_walkPartialSum hint hneg] with ω hbdd
      change (ω ∈ ⋂ n : ℕ, {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ walkPartialSum k ω) ≤ x}) ↔ lindleyAllTimeSup ω ≤ x
      rw [Set.mem_iInter]
      simp only [Set.mem_ofPred_eq, Finset.sup'_le_iff, Finset.mem_range, lindleyAllTimeSup_def,
        ciSup_le_iff hbdd]
      exact ⟨fun h n ↦ h n n (Nat.lt_succ_self n), fun h _ k _ ↦ h k⟩
    rw [← hinter_eq]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hmeas_set n).nullMeasurableSet)
      (fun _ _ hmn ω hω ↦ Finset.sup'_le _ _ fun k hk ↦
        (Finset.le_sup' (fun j ↦ walkPartialSum j ω)
          (Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.succ_le_succ hmn)))).trans hω)
      ⟨0, measure_ne_top _ _⟩
  have hpi_eq (n : ℕ) : π (Set.Iic x) = P {p | X n p ≤ x} := by
    rw [← hX_law n, Measure.map_apply (hX_meas n) measurableSet_Iic]; rfl
  refine le_antisymm (ge_of_tendsto hlim_sup (Eventually.of_forall fun n ↦ ?_)) ?_
  · rw [hpi_eq n]
    refine measure_mono_ae (hX₀_nonneg.mono fun p hp hle ↦ ?_)
    have hle' : lindleyWait p.1 p.2 (fun _ ↦ 0) n ≤ x := hle
    exact (le_max_right _ _).trans
      ((lindleyWait_eq_max_sup'_partialSum hp p.2 (fun _ ↦ 0) n) ▸ hle')
  · have hsum : Tendsto (fun n ↦ π (Set.Iic x) + P {p | x < p.1 + walkPartialSum n p.2})
        atTop (𝓝 (π (Set.Iic x))) := by simpa using tendsto_const_nhds.add hlim_zero
    refine le_of_tendsto_of_tendsto hlim_sup hsum (Eventually.of_forall fun n ↦ ?_)
    rw [hpi_eq n]
    refine (measure_mono_ae (hX₀_nonneg.mono fun p hp hle ↦ ?_)).trans (measure_union_le _ _)
    by_cases hgt : x < p.1 + walkPartialSum n p.2
    · exact Or.inr hgt
    · left; change lindleyWait p.1 p.2 (fun _ ↦ 0) n ≤ x
      rw [lindleyWait_eq_max_sup'_partialSum hp p.2 (fun _ ↦ 0) n,
        show lindleyPartialSum p.2 (fun _ ↦ 0) 0 n = walkPartialSum n p.2 by
          simp [lindleyPartialSum_def, walkPartialSum_def]]
      exact max_le (not_lt.mp hgt) hle

/-- Under negative drift $\int z\,\mu_Z(dz) < 0$, `lindleyStationaryMeasure μZ {0} > 0`. -/
theorem lindleyStationaryMeasure_singleton_zero_pos {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    0 < lindleyStationaryMeasure μZ {0} := by
  have hneg_mass : 0 < μZ (Set.Iio 0) := by
    by_contra h0
    have hnn : 0 ≤ ∫ z, z ∂μZ := integral_nonneg_of_ae (show ∀ᵐ z ∂μZ, (0 : ℝ) ≤ z by
      rw [ae_iff, show {z : ℝ | ¬ (0 : ℝ) ≤ z} = Set.Iio 0 by ext z; simp]
      exact le_antisymm (not_lt.mp h0) zero_le)
    linarith
  obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, 0 < μZ (Set.Iic (-(((k + 1 : ℕ) : ℝ)⁻¹))) := by
    by_contra! hall
    refine hneg_mass.ne' (by rw [show Set.Iio (0 : ℝ) = ⋃ k : ℕ, Set.Iic (-(((k + 1 : ℕ) : ℝ)⁻¹)) by
      ext z; simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      refine ⟨fun hz ↦ ?_, fun ⟨k, hk⟩ ↦ lt_of_le_of_lt hk (neg_lt_zero.mpr (by positivity))⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (neg_pos.mpr hz)
      rw [one_div] at hk; exact ⟨k, by push_cast at hk ⊢; linarith⟩,
      measure_iUnion_null_iff]; exact fun k ↦ le_antisymm (hall k) zero_le)
  set δ : ℝ := (((k + 1 : ℕ) : ℝ)⁻¹)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K, hK_pos⟩ : ∃ K : ℕ, 0 < walkStepLaw μZ {ω | lindleyAllTimeSup ω ≤ (K : ℝ)} := by
    by_contra! hall
    have h0 : walkStepLaw μZ Set.univ = 0 := by
      rw [show (Set.univ : Set WalkStepSpace) = ⋃ K : ℕ, {ω | lindleyAllTimeSup ω ≤ (K : ℝ)} by
        ext ω; simp [exists_nat_ge], measure_iUnion_null_iff]
      exact fun K ↦ le_antisymm (hall K) zero_le
    simp at h0
  obtain ⟨m, hm⟩ := exists_nat_gt ((K : ℝ) / δ)
  have hm_ge : (K : ℝ) ≤ (m : ℝ) * δ := le_of_lt ((div_lt_iff₀ hδ_pos).mp hm)
  let A : Set WalkStepSpace := {ω | ∀ j < m, ω j ≤ -δ}
  let B : Set WalkStepSpace := {ω | lindleyAllTimeSup ((shift ℝ)^[m] ω) ≤ (K : ℝ)}
  have hAB_sub : A ∩ B ∩ {ω | BddAbove (Set.range fun n ↦ walkPartialSum n ((shift ℝ)^[m] ω))} ⊆
      lindleyAllTimeSup ⁻¹' {0} := by
    rintro ω ⟨⟨hA, hB⟩, hbdd_sh⟩
    refine le_antisymm (ciSup_le fun n ↦ ?_) (lindleyAllTimeSup_nonneg ω)
    by_cases hnm : n ≤ m
    · rw [walkPartialSum_def]
      calc ∑ j ∈ Finset.range n, ω j
          ≤ ∑ _j ∈ Finset.range n, (-δ) :=
            Finset.sum_le_sum fun j hj ↦ hA j (lt_of_lt_of_le (Finset.mem_range.mp hj) hnm)
        _ = -((n : ℝ) * δ) := by simp
        _ ≤ 0 := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) hδ_pos.le)
    · have hmn : m ≤ n := Nat.le_of_not_ge hnm
      have hdecomp : walkPartialSum n ω =
          walkPartialSum m ω + walkPartialSum (n - m) ((shift ℝ)^[m] ω) := by
        conv_lhs => rw [(Nat.add_sub_cancel' hmn).symm]
        simp only [walkPartialSum_def, Finset.sum_range_add]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [shift_iterate_apply, Nat.add_comm]
      have h1 : walkPartialSum m ω ≤ -((m : ℝ) * δ) := by
        rw [walkPartialSum_def]
        exact (Finset.sum_le_sum fun j hj ↦ hA j (Finset.mem_range.mp hj)).trans (by simp)
      linarith [(le_ciSup hbdd_sh (n - m)).trans hB]
  have hshiftm_mp : MeasurePreserving ((shift ℝ)^[m]) (walkStepLaw μZ) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]
    exact (Measure.ergodic_shift_infinitePi_const μZ).toMeasurePreserving.iterate m
  have hindep_coord : iIndepFun (fun n (ω : WalkStepSpace) ↦ ω n) (walkStepLaw μZ) := by
    rw [walkStepLaw_def]; exact iIndepFun_infinitePi fun _ ↦ measurable_id
  have hindep_AB : walkStepLaw μZ (A ∩ B) = walkStepLaw μZ A * walkStepLaw μZ B := by
    have h := hindep_coord.indepFun_set (Set.Iio m) (Set.Ici m)
      (Set.disjoint_left.mpr fun j hj1 hj2 ↦ not_lt_of_ge (Set.mem_Ici.mp hj2) (Set.mem_Iio.mp hj1))
      measurable_pi_apply
    have hSA : MeasurableSet {z : ∀ _ : Set.Iio m, ℝ | ∀ j, z j ≤ -δ} := by
      rw [show {z : ∀ _ : Set.Iio m, ℝ | ∀ j, z j ≤ -δ} = ⋂ j, {z | z j ≤ -δ} by ext z; simp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const
    have hSB : MeasurableSet {z : ∀ _ : Set.Ici m, ℝ |
        lindleyAllTimeSup (fun n ↦ z ⟨m + n, Nat.le_add_right m n⟩) ≤ (K : ℝ)} :=
      measurableSet_le (measurable_lindleyAllTimeSup.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)) measurable_const
    have hB_eq : B = (fun ω (j : Set.Ici m) ↦ ω j) ⁻¹' {z |
        lindleyAllTimeSup (fun n ↦ z ⟨m + n, Nat.le_add_right m n⟩) ≤ (K : ℝ)} := by
      ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [show (shift ℝ)^[m] ω = fun n ↦ ω (m + n) by ext n; rw [shift_iterate_apply, Nat.add_comm]]
    rw [show A = (fun ω (j : Set.Iio m) ↦ ω j) ⁻¹' {z | ∀ j, z j ≤ -δ} by ext ω; simp [A], hB_eq]
    exact h.measure_inter_preimage_eq_mul _ _ hSA hSB
  have hA_val : walkStepLaw μZ A = μZ (Set.Iic (-δ)) ^ m := by
    rw [show A = ⋂ j ∈ Finset.range m, (fun ω : WalkStepSpace ↦ ω j) ⁻¹' Set.Iic (-δ) by
      ext ω; simp [A],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep_coord (Finset.range m)
        (fun _ _ ↦ measurableSet_Iic)]
    simp [← Measure.map_apply (measurable_pi_apply _) measurableSet_Iic,
      (hasLaw_eval_walkStepLaw μZ _).map_eq]
  have hB_val : walkStepLaw μZ B = walkStepLaw μZ {ω | lindleyAllTimeSup ω ≤ (K : ℝ)} :=
    hshiftm_mp.measure_preimage
      (measurableSet_le measurable_lindleyAllTimeSup measurable_const).nullMeasurableSet
  have hpos_AB : 0 < walkStepLaw μZ (A ∩ B) := by
    rw [hindep_AB, hA_val, hB_val]
    exact ENNReal.mul_pos (ENNReal.pow_pos hk_pos m).ne' hK_pos.ne'
  rw [lindleyStationaryMeasure_def, Measure.map_apply measurable_lindleyAllTimeSup (.singleton 0)]
  exact hpos_AB.trans_le ((measure_congr (inter_ae_eq_left_of_ae_eq_univ (ae_eq_univ.mpr
    (hshiftm_mp.quasiMeasurePreserving.ae
      (ae_bddAbove_range_walkPartialSum hint hneg))))).symm.le.trans (measure_mono hAB_sub))

/-- Real-valued strict positivity `0 < (lindleyStationaryMeasure μZ).real {0}`. -/
theorem lindleyStationaryMeasure_real_singleton_zero_pos {μZ : Measure ℝ} [IsProbabilityMeasure μZ]
    (hint : Integrable id μZ) (hneg : ∫ z, z ∂μZ < 0) :
    0 < (lindleyStationaryMeasure μZ).real {0} :=
  ENNReal.toReal_pos (lindleyStationaryMeasure_singleton_zero_pos hint hneg).ne'
    (measure_ne_top _ _)

end LindleyKernelAndLoynes

/-! ### 3. Concrete Witness -/

section Witness

/-- Concrete non-vacuity witness: for deterministic unit negative increments
`μZ = Measure.dirac (-1)`, the unique stationary Lindley distribution is `Measure.dirac 0`. -/
theorem lindleyStationaryMeasure_dirac_neg_one :
    lindleyStationaryMeasure (Measure.dirac (-1 : ℝ)) = Measure.dirac 0 := by
  have hint : Integrable id (Measure.dirac (-1 : ℝ)) := integrable_dirac (by simp)
  have hneg : ∫ z, z ∂Measure.dirac (-1 : ℝ) < 0 := by simp
  have hinv : (lindleyKernel (Measure.dirac (-1 : ℝ))).Invariant (Measure.dirac 0) := by
    rw [Kernel.Invariant]
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_dirac,
      lindleyKernel_apply, Measure.map_dirac' (measurable_lindleyStep_left 0)]
    simp [lindleyStep_apply]
  exact (eq_lindleyStationaryMeasure_of_invariant hint hneg hinv).symm


end Witness

end ProbabilityTheory

end
