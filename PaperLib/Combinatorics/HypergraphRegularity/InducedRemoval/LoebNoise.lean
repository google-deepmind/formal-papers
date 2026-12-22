module

public import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.LoebCounting
import PaperLib.Combinatorics.HypergraphRegularity.InducedRemoval.FiniteQuasirandom
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Symmetric Independent Uniform Noise on Loeb Spaces

This module constructs symmetric `[0, 1]`-valued Loeb-measurable uniform random variables on
`UltraTuple N U j` (`j ≥ 1`) that are independent of both the lower-arity `σ`-algebra
`lowerSigma hN U j` and any countable family of Loeb-measurable events (in particular, any
Loeb-measurable real-valued function).

## Main Results

* `exists_indep_uniform_sets`: given `1 ≤ j`, fast growth `∀ n, 8 ^ n ≤ N n`, and any
  countable family `S : ℕ → Set (UltraTuple N U j)` of Loeb-measurable sets, there exists an
  everywhere permutation-invariant Loeb-measurable `U_rv : UltraTuple N U j → ℝ` valued in
  `[0, 1]` that is uniform and independent of
  `lowerSigma hN U j ⊔ MeasurableSpace.generateFrom (Set.range S)`.
* `exists_indep_uniform_of_fun`: specialization to
  `lowerSigma hN U j ⊔ MeasurableSpace.comap Y _`.
* `measure_inter_lt_of_indep_uniform`: integration formula
  `(μ (E ∩ {x | U_rv x < W x})).toReal = ∫ x in E, W x ∂μ` for `[0, 1]`-valued `W` and `E`
  measurable in the independent `σ`-algebra.
-/

open Filter MeasureTheory Topology Finset

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

public section LoebNoise

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

private lemma lowerSigma_le_iSup_succAbove (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (j' : ℕ) :
    lowerSigma hN U (j' + 1) ≤
      ⨆ i : Fin (j' + 1),
        MeasurableSpace.comap (UltraTuple.reindex i.succAbove) (loebMeasurableSpace hN U j') := by
  refine iSup₂_le fun S hS ↦ ?_
  have hne : S ≠ Finset.univ := fun h ↦ by simp [h] at hS
  obtain ⟨i, hi⟩ : ∃ i : Fin (j' + 1), i ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  have hex : ∀ a : Fin #S, ∃ b : Fin j', i.succAbove b = S.orderEmbOfFin rfl a := fun a ↦ by
    have hmem : S.orderEmbOfFin rfl a ∈ S := Finset.orderEmbOfFin_mem S rfl a
    have hne_i : S.orderEmbOfFin rfl a ≠ i := fun h ↦ hi (h ▸ hmem)
    exact Fin.exists_succAbove_eq hne_i
  choose ψ hψ using hex
  have hψ_inj : Function.Injective ψ := fun a₁ a₂ h ↦
    (S.orderEmbOfFin rfl).injective (by rw [← hψ a₁, ← hψ a₂, h])
  have hcomp : UltraTuple.reindex (N := N) (U := U) (S.orderEmbOfFin rfl) =
      UltraTuple.reindex ψ ∘ UltraTuple.reindex i.succAbove := by
    funext x
    ext a
    simp [UltraTuple.reindex_coords, hψ a]
  refine le_trans ?_ (le_iSup (fun i : Fin (j' + 1) ↦
    MeasurableSpace.comap (UltraTuple.reindex i.succAbove) (loebMeasurableSpace hN U j')) i)
  change MeasurableSpace.comap (UltraTuple.reindex (S.orderEmbOfFin rfl))
    (loebMeasurableSpace hN U #S) ≤ _
  rw [hcomp, ← MeasurableSpace.comap_comp]
  let _ : MeasurableSpace (UltraTuple N U j') := loebMeasurableSpace hN U j'
  let _ : MeasurableSpace (UltraTuple N U #S) := loebMeasurableSpace hN U #S
  exact MeasurableSpace.comap_mono (measurePreserving_reindex hN hU hψ_inj).measurable.comap_le

private lemma reindex_succAbove_measurable_and_null (hN : ∀ n, 0 < N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j' : ℕ} (i : Fin (j' + 1))
    {C A₀ : Set (UltraTuple N U j')}
    (hCm : MeasurableSet[loebMeasurableSpace hN U j'] C)
    (hA₀m : MeasurableSet[loebMeasurableSpace hN U j'] A₀)
    (h0 : loebMeasure hN hU j' (symmDiff C A₀) = 0) :
    MeasurableSet[loebMeasurableSpace hN U (j' + 1)] (UltraTuple.reindex i.succAbove ⁻¹' C) ∧
    loebMeasure hN hU (j' + 1)
      (symmDiff (UltraTuple.reindex i.succAbove ⁻¹' C)
        (UltraTuple.reindex i.succAbove ⁻¹' A₀)) = 0 := by
  let _ : MeasurableSpace (UltraTuple N U (j' + 1)) := loebMeasurableSpace hN U (j' + 1)
  let _ : MeasurableSpace (UltraTuple N U j') := loebMeasurableSpace hN U j'
  have hmp := measurePreserving_reindex (N := N) (U := U) hN hU
    (Fin.succAbove_right_injective (p := i))
  refine ⟨hmp.measurable hCm, ?_⟩
  have hsd : MeasurableSet[loebMeasurableSpace hN U j'] (symmDiff C A₀) :=
    MeasurableSet.symmDiff hCm hA₀m
  have hpre : symmDiff (UltraTuple.reindex i.succAbove ⁻¹' C)
      (UltraTuple.reindex i.succAbove ⁻¹' A₀) =
      UltraTuple.reindex i.succAbove ⁻¹' symmDiff C A₀ := rfl
  rw [hpre, hmp.measure_preimage hsd.nullMeasurableSet, h0]

private lemma exists_indep_uniform_sets_succ (hN : ∀ n, 0 < N n)
    (hN_fast : ∀ n, 8 ^ n ≤ N n) (hU : (U : Filter ℕ) ≤ atTop) (j' : ℕ)
    (S : ℕ → Set (UltraTuple N U (j' + 1)))
    (hS : ∀ m, MeasurableSet[loebMeasurableSpace hN U (j' + 1)] (S m)) :
    ∃ U_rv : UltraTuple N U (j' + 1) → ℝ,
      Measurable[loebMeasurableSpace hN U (j' + 1)] U_rv ∧
      (∀ x, 0 ≤ U_rv x ∧ U_rv x ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin (j' + 1))) (x : UltraTuple N U (j' + 1)),
        U_rv (x.reindex π) = U_rv x) ∧
      ∀ B, MeasurableSet[lowerSigma hN U (j' + 1) ⊔
          MeasurableSpace.generateFrom (Set.range S)] B →
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          loebMeasure hN hU (j' + 1) (B ∩ {x | U_rv x ≤ u}) =
            ENNReal.ofReal u * loebMeasure hN hU (j' + 1) B ∧
          loebMeasure hN hU (j' + 1) (B ∩ {x | U_rv x < u}) =
            ENNReal.ofReal u * loebMeasure hN hU (j' + 1) B := by
  classical
  let _ : MeasurableSpace (UltraTuple N U (j' + 1)) := loebMeasurableSpace hN U (j' + 1)
  let μ := loebMeasure hN hU (j' + 1)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_loebMeasure hN hU
  have happrox : ∀ m : ℕ, ∃ E : ∀ n : ℕ, Finset (Fin (j' + 1) → Fin (N n)),
      μ (symmDiff (S m) (internalSet U E)) = 0 := fun m ↦ exists_internal_ae_eq hN hU (hS m)
  choose E hE_ae using happrox
  obtain ⟨c, hc_sym, hc_disc⟩ := eventually_stage_quasirandom hN_fast E
  let U_rv : UltraTuple N U (j' + 1) → ℝ := fun x ↦
    ultraLim U (fun n ↦ ((c n (repTuple x n) : ℕ) : ℝ) / ((2 : ℝ) ^ n))
  have hU_bounds : ∀ x, 0 ≤ U_rv x ∧ U_rv x ≤ 1 := by
    intro x
    have h0 : ∀ n, (0 : ℝ) ≤ ((c n (repTuple x n) : ℕ) : ℝ) / ((2 : ℝ) ^ n) := fun n ↦
      by positivity
    have h1 : ∀ n, ((c n (repTuple x n) : ℕ) : ℝ) / ((2 : ℝ) ^ n) ≤ 1 := fun n ↦ by
      rw [div_le_one (by positivity)]
      exact_mod_cast (c n (repTuple x n)).isLt.le
    exact ⟨ultraLim_nonneg (M := 1) (Eventually.of_forall h0) (Eventually.of_forall h1),
      ultraLim_le (M := 1) (Eventually.of_forall h0) (Eventually.of_forall h1)⟩
  have hU_sym : ∀ (π : Equiv.Perm (Fin (j' + 1))) (x : UltraTuple N U (j' + 1)),
      U_rv (x.reindex π) = U_rv x := by
    intro π x
    dsimp only [U_rv]
    congr 1
    funext n
    have hrep : repTuple (x.reindex π) n = (repTuple x n) ∘ π := by
      funext i
      rw [repTuple_apply, UltraTuple.reindex_coords, Function.comp_apply, repTuple_apply]
    rw [hrep, hc_sym n π (repTuple x n)]
  let bStage : ℝ → ℕ → ℕ := fun u n ↦ Nat.floor (u * (2 : ℝ) ^ n)
  let D : ℝ → ∀ n : ℕ, Finset (Fin (j' + 1) → Fin (N n)) := fun u n ↦
    Finset.univ.filter fun t ↦ (c n t : ℕ) < bStage u n
  have hb_le : ∀ {u : ℝ}, u ≤ 1 → ∀ n, bStage u n ≤ 2 ^ n := by
    intro u hu n
    refine Nat.floor_le_of_le ?_
    have : u * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    simpa using this
  have hb_tendsto : ∀ {u : ℝ}, 0 ≤ u →
      Tendsto (fun n ↦ (bStage u n : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 u) := by
    intro u hu0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n ↦ u - 1 / (2 : ℝ) ^ n) (h := fun _ ↦ u) ?_ tendsto_const_nhds ?_ ?_
    · have h0 : Tendsto (fun n : ℕ ↦ 1 / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using tendsto_const_nhds.sub h0
    · refine Eventually.of_forall fun n ↦ ?_
      have hfl := Nat.sub_one_lt_floor (u * (2 : ℝ) ^ n)
      have hdiv := div_le_div_of_nonneg_right hfl.le
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)
      rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)] at hdiv
      exact hdiv
    · refine Eventually.of_forall fun n ↦ ?_
      rw [div_le_iff₀ (by positivity)]
      exact Nat.floor_le (mul_nonneg hu0 (by positivity))
  have hD_sub_le : ∀ {u : ℝ}, 0 ≤ u → internalSet U (D u) ⊆ {x | U_rv x ≤ u} := by
    intro u hu0 x hx
    rw [mem_internalSet_iff] at hx
    have hle : ∀ᶠ n in (U : Filter ℕ),
        ((c n (repTuple x n) : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ u := by
      refine hx.mono fun n hn ↦ ?_
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hn
      have h1 : ((c n (repTuple x n) : ℕ) : ℝ) ≤ (bStage u n : ℝ) := by exact_mod_cast hn.le
      have h2 : (bStage u n : ℝ) ≤ u * (2 : ℝ) ^ n :=
        Nat.floor_le (mul_nonneg hu0 (by positivity))
      exact (div_le_iff₀ (by positivity)).mpr (h1.trans h2)
    have htend := tendsto_ultraLim (U := U)
      (a := fun n ↦ ((c n (repTuple x n) : ℕ) : ℝ) / (2 : ℝ) ^ n) (M := 1)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun n ↦ (div_le_one (by positivity)).mpr
        (by exact_mod_cast (c n (repTuple x n)).isLt.le))
    exact le_of_tendsto htend hle
  have hlt_sub_D : ∀ {u : ℝ}, 0 ≤ u → {x | U_rv x < u} ⊆ internalSet U (D u) := by
    intro u hu0 x hx
    change U_rv x < u at hx
    rw [mem_internalSet_iff]
    have htend : Tendsto (fun n ↦ ((c n (repTuple x n) : ℕ) : ℝ) / (2 : ℝ) ^ n)
        (U : Filter ℕ) (𝓝 (U_rv x)) :=
      tendsto_ultraLim (U := U)
        (a := fun n ↦ ((c n (repTuple x n) : ℕ) : ℝ) / (2 : ℝ) ^ n) (M := 1)
        (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun n ↦ (div_le_one (by positivity)).mpr
          (by exact_mod_cast (c n (repTuple x n)).isLt.le))
    have h1 : ∀ᶠ n in (U : Filter ℕ),
        ((c n (repTuple x n) : ℕ) : ℝ) / (2 : ℝ) ^ n < u - (u - U_rv x) / 2 :=
      htend.eventually (eventually_lt_nhds (by linarith))
    have h2 : ∀ᶠ n in (U : Filter ℕ),
        u - (u - U_rv x) / 2 < (bStage u n : ℝ) / (2 : ℝ) ^ n :=
      ((hb_tendsto hu0).mono_left hU).eventually (eventually_gt_nhds (by linarith))
    refine (h1.and h2).mono fun n ⟨hn1, hn2⟩ ↦ ?_
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    have hltR : ((c n (repTuple x n) : ℕ) : ℝ) < (bStage u n : ℝ) :=
      (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp (hn1.trans hn2)
    exact_mod_cast hltR
  -- Generating π-system of internal face intersections with finite sign constraints.
  let stageGen : (Fin (j' + 1) → ∀ n, Finset (Fin j' → Fin (N n))) →
      Finset ℕ → (ℕ → Bool) → ∀ n, Finset (Fin (j' + 1) → Fin (N n)) :=
    fun A F sg n ↦
      (faceInterFinset (fun i ↦ A i n)).filter fun t ↦ ∀ m ∈ F, decide (t ∈ E m n) = sg m
  let P_sys : Set (Set (UltraTuple N U (j' + 1))) :=
    {B | ∃ (A : Fin (j' + 1) → ∀ n, Finset (Fin j' → Fin (N n)))
        (F : Finset ℕ) (sg : ℕ → Bool),
      B = internalSet U (stageGen A F sg)}
  have hP_empty : (∅ : Set (UltraTuple N U (j' + 1))) ∈ P_sys := by
    refine ⟨fun _ _ ↦ ∅, ∅, fun _ ↦ true, ?_⟩
    ext x
    simp only [Set.mem_empty_iff_false, mem_internalSet_iff, stageGen, Finset.mem_filter,
      mem_faceInterFinset, Finset.notMem_empty, IsEmpty.forall_iff, false_iff]
    intro h
    obtain ⟨n, hn⟩ := h.exists
    exact hn.1 0
  have hP_univ : (Set.univ : Set (UltraTuple N U (j' + 1))) ∈ P_sys := by
    refine ⟨fun _ _ ↦ Finset.univ, ∅, fun _ ↦ true, ?_⟩
    ext x
    simp [mem_internalSet_iff, stageGen]
  have hP_inter : IsPiSystem P_sys := by
    rintro B₁ ⟨A₁, F₁, sg₁, rfl⟩ B₂ ⟨A₂, F₂, sg₂, rfl⟩ _
    by_cases hcompat : ∀ m ∈ F₁ ∩ F₂, sg₁ m = sg₂ m
    · refine ⟨fun i n ↦ A₁ i n ∩ A₂ i n, F₁ ∪ F₂,
        fun m ↦ if m ∈ F₁ then sg₁ m else sg₂ m, ?_⟩
      rw [internalSet_inter]
      congr 1
      funext n
      ext t
      simp only [Finset.mem_inter, stageGen, Finset.mem_filter, mem_faceInterFinset,
        Finset.mem_union]
      constructor
      · rintro ⟨⟨hA₁, hF₁⟩, ⟨hA₂, hF₂⟩⟩
        refine ⟨fun i ↦ ⟨hA₁ i, hA₂ i⟩, fun m hm ↦ ?_⟩
        by_cases hm₁ : m ∈ F₁
        · simp only [hm₁, ↓reduceIte]; exact hF₁ m hm₁
        · simp only [hm₁, ↓reduceIte]
          exact hF₂ m (hm.resolve_left hm₁)
      · rintro ⟨hA, hF⟩
        refine ⟨⟨fun i ↦ (hA i).1, fun m hm₁ ↦ ?_⟩,
          ⟨fun i ↦ (hA i).2, fun m hm₂ ↦ ?_⟩⟩
        · simpa [hm₁] using hF m (Or.inl hm₁)
        · by_cases hm₁ : m ∈ F₁
          · rw [← hcompat m (Finset.mem_inter.mpr ⟨hm₁, hm₂⟩)]
            simpa [hm₁] using hF m (Or.inl hm₁)
          · simpa [hm₁] using hF m (Or.inr hm₂)
    · push Not at hcompat
      obtain ⟨m, hm, hne⟩ := hcompat
      rw [Finset.mem_inter] at hm
      have hempty : internalSet U (stageGen A₁ F₁ sg₁) ∩
          internalSet U (stageGen A₂ F₂ sg₂) = ∅ := by
        rw [internalSet_inter]
        ext x
        simp only [mem_internalSet_iff, Finset.mem_inter, stageGen, Finset.mem_filter,
          Set.mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨n, ⟨⟨_, h1⟩, ⟨_, h2⟩⟩⟩ := h.exists
        exact hne ((h1 m hm.1).symm.trans (h2 m hm.2))
      rw [hempty]
      exact hP_empty
  have hP_indep_D : ∀ B ∈ P_sys, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ internalSet U (D u)) = ENNReal.ofReal u * μ B := by
    rintro B ⟨A, F, sg, rfl⟩ u hu0 hu1
    rw [internalSet_inter, loebMeasure_internalSet hN hU, loebMeasure_internalSet hN hU,
      ← ENNReal.ofReal_mul hu0]
    congr 1
    let g := stageGen A F sg
    have hlog_ev : ∀ᶠ n : ℕ in atTop, ∀ m ∈ F, m < Nat.log 2 (n + 1) := by
      let M₀ := F.sup id + 1
      refine Filter.eventually_atTop.mpr ⟨2 ^ M₀, fun n hn m hm ↦ ?_⟩
      have hm_lt : m < M₀ := Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)
      have hM₀_le : M₀ ≤ Nat.log 2 (n + 1) :=
        Nat.le_log_of_pow_le (by norm_num) (le_trans hn (Nat.le_succ n))
      exact lt_of_lt_of_le hm_lt hM₀_le
    have hstage_err : ∀ᶠ n : ℕ in atTop,
        |(#(g n ∩ D u n) : ℝ) / (N n : ℝ) ^ (j' + 1) -
          ((bStage u n : ℝ) / (2 : ℝ) ^ n) * ((#(g n) : ℝ) / (N n : ℝ) ^ (j' + 1))| ≤
          ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) := by
      refine (hc_disc.and hlog_ev).mono fun n ⟨hdisc, hFlt⟩ ↦ ?_
      let k := Nat.log 2 (n + 1)
      let atomF : (Fin k → Bool) → Finset (Fin (j' + 1) → Fin (N n)) := fun τ ↦
        atomFinset (fun m : Fin k ↦ E m.val n) τ ∩ faceInterFinset (fun i ↦ A i n)
      let good : Finset (Fin k → Bool) :=
        Finset.univ.filter fun τ ↦ ∀ m (hm : m ∈ F), τ ⟨m, hFlt m hm⟩ = sg m
      have hpart : g n = good.biUnion atomF := by
        ext t
        simp only [g, stageGen, Finset.mem_filter, Finset.mem_biUnion, good, atomF,
          Finset.mem_inter, mem_atomFinset, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hA, hF⟩
          refine ⟨fun m ↦ decide (t ∈ E m.val n), fun m hm ↦ hF m hm, fun _ ↦ rfl, hA⟩
        · rintro ⟨τ, hτ, htτ, hA⟩
          exact ⟨hA, fun m hm ↦ (htτ ⟨m, hFlt m hm⟩).trans (hτ m hm)⟩
      have hdisj : Set.PairwiseDisjoint (good : Set (Fin k → Bool)) atomF := by
        intro τ₁ _ τ₂ _ hne
        refine Finset.disjoint_left.mpr fun t h1 h2 ↦ hne (funext fun m ↦ ?_)
        have ht1 := mem_atomFinset.mp (Finset.mem_inter.mp h1).1 m
        have ht2 := mem_atomFinset.mp (Finset.mem_inter.mp h2).1 m
        exact ht1.symm.trans ht2
      have hcard_g : (#(g n) : ℝ) = ∑ τ ∈ good, (#(atomF τ) : ℝ) := by
        conv_lhs => rw [hpart]
        exact_mod_cast Finset.card_biUnion hdisj
      have hpartD : g n ∩ D u n = good.biUnion
          (fun τ ↦ (atomF τ).filter fun t ↦ (c n t : ℕ) < bStage u n) := by
        ext t
        rw [Finset.mem_inter, hpart, Finset.mem_biUnion, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨τ, hτ, ht⟩, hD⟩
          exact ⟨τ, hτ, Finset.mem_filter.mpr ⟨ht, (Finset.mem_filter.mp hD).2⟩⟩
        · rintro ⟨τ, hτ, ht⟩
          rw [Finset.mem_filter] at ht
          exact ⟨⟨τ, hτ, ht.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.2⟩⟩
      have hdisjD : Set.PairwiseDisjoint (good : Set (Fin k → Bool))
          (fun τ ↦ (atomF τ).filter fun t ↦ (c n t : ℕ) < bStage u n) :=
        fun τ₁ h₁ τ₂ h₂ hne ↦
          (hdisj h₁ h₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcard_gD : (#(g n ∩ D u n) : ℝ) = ∑ τ ∈ good,
          (#((atomF τ).filter fun t ↦ (c n t : ℕ) < bStage u n) : ℝ) := by
        conv_lhs => rw [hpartD]
        exact_mod_cast Finset.card_biUnion hdisjD
      have hgood_le : (#good : ℝ) ≤ (n : ℝ) + 1 := by
        have h1 : #good ≤ Fintype.card (Fin k → Bool) := Finset.card_le_univ good
        have h2 : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
        have h3 : 2 ^ k ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
        exact_mod_cast (h1.trans_eq h2).trans h3
      let term : (Fin k → Bool) → ℝ := fun τ ↦
        (#((atomF τ).filter fun t ↦ (c n t : ℕ) < bStage u n) : ℝ) / (N n : ℝ) ^ (j' + 1) -
          ((bStage u n : ℝ) / (2 : ℝ) ^ n) * (#(atomF τ) : ℝ) / (N n : ℝ) ^ (j' + 1)
      have hdiff_sum : (#(g n ∩ D u n) : ℝ) / (N n : ℝ) ^ (j' + 1) -
          ((bStage u n : ℝ) / (2 : ℝ) ^ n) * ((#(g n) : ℝ) / (N n : ℝ) ^ (j' + 1)) =
          ∑ τ ∈ good, term τ := by
        rw [hcard_gD, hcard_g, Finset.sum_div, Finset.sum_div, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun τ _ ↦ by dsimp only [term]; ring
      rw [hdiff_sum]
      calc |∑ τ ∈ good, term τ|
          ≤ ∑ τ ∈ good, |term τ| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _τ ∈ good, (1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) :=
            Finset.sum_le_sum fun τ _ ↦
              hdisc (bStage u n) (hb_le hu1 n) τ (fun i ↦ A i n)
        _ = (#good : ℝ) * (1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) :=
            mul_le_mul_of_nonneg_right hgood_le (by positivity)
    have herr_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) *
        (1 / ((n : ℝ) + 1) ^ 2 + ((j' + 1 : ℝ) ^ 2) / (N n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun n : ℕ ↦ ((j' + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
        have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [one_div, div_eq_mul_inv] using hhalf.const_mul ((j' + 1 : ℝ) ^ 2)
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) (by simpa using h1.add h2)
      have hpow4 : (n + 1 : ℝ) ≤ (4 : ℝ) ^ n := by
        have hnat : n + 1 ≤ 4 ^ n := by
          induction n with
          | zero => norm_num
          | succ k ih =>
            have : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
            rw [pow_succ]; omega
        exact_mod_cast hnat
      have hN8 : (8 : ℝ) ^ n ≤ (N n : ℝ) := by exact_mod_cast hN_fast n
      have hNpos : (0 : ℝ) < (N n : ℝ) := by exact_mod_cast hN n
      have hterm1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) = ((n : ℝ) + 1)⁻¹ := by
        field_simp
      have hterm2 : ((n : ℝ) + 1) * (((j' + 1 : ℝ) ^ 2) / (N n : ℝ)) ≤
          ((j' + 1 : ℝ) ^ 2) / (2 : ℝ) ^ n := by
        rw [mul_div_assoc', div_le_div_iff₀ hNpos (by positivity)]
        calc ((n : ℝ) + 1) * (j' + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n
            = (j' + 1 : ℝ) ^ 2 * (((n : ℝ) + 1) * (2 : ℝ) ^ n) := by ring
          _ ≤ (j' + 1 : ℝ) ^ 2 * ((4 : ℝ) ^ n * (2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow4 (by positivity))
                (sq_nonneg _)
          _ = (j' + 1 : ℝ) ^ 2 * (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
          _ ≤ (j' + 1 : ℝ) ^ 2 * (N n : ℝ) := mul_le_mul_of_nonneg_left hN8 (sq_nonneg _)
      rw [mul_add, hterm1]
      linarith
    have htL := tendsto_ultraLim (U := U)
      (a := fun n ↦ (#(g n ∩ D u n) : ℝ) / (N n : ℝ) ^ (j' + 1)) (M := 1)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall (internalDensity_stage_le_one hN (fun n ↦ g n ∩ D u n)))
    have htG := tendsto_ultraLim (U := U)
      (a := fun n ↦ (#(g n) : ℝ) / (N n : ℝ) ^ (j' + 1)) (M := 1)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall (internalDensity_stage_le_one hN g))
    have htR : Tendsto (fun n ↦
        ((bStage u n : ℝ) / (2 : ℝ) ^ n) * ((#(g n) : ℝ) / (N n : ℝ) ^ (j' + 1)))
        (U : Filter ℕ) (𝓝 (u * internalDensity N U g)) := by
      rw [internalDensity_def]
      exact ((hb_tendsto hu0).mono_left hU).mul htG
    have hdiff_zero : Tendsto (fun n ↦
        (#(g n ∩ D u n) : ℝ) / (N n : ℝ) ^ (j' + 1) -
          ((bStage u n : ℝ) / (2 : ℝ) ^ n) * ((#(g n) : ℝ) / (N n : ℝ) ^ (j' + 1)))
        (U : Filter ℕ) (𝓝 0) :=
      squeeze_zero_norm' (hU hstage_err) (herr_zero.mono_left hU)
    have hlim_eq := tendsto_nhds_unique (htL.sub htR) hdiff_zero
    rw [internalDensity_def]
    linarith
  have hD_meas_eq : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (internalSet U (D u)) = ENNReal.ofReal u := by
    intro u hu0 hu1
    have h := hP_indep_D Set.univ hP_univ u hu0 hu1
    simpa [loebMeasure_univ hN hU] using h
  -- Show {U_rv < u} ⊆ internalSet U (D u) ⊆ {U_rv ≤ u} all agree μ-a.e.
  have hD_ae_le : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ ({x | U_rv x ≤ u} \ internalSet U (D u)) = 0 := by
    intro u hu0 hu1
    by_cases hu_eq1 : u = 1
    · subst hu_eq1
      have hD1 : internalSet U (D 1) = Set.univ := by
        ext x
        simp only [mem_internalSet_iff, D, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_univ, iff_true]
        refine Eventually.of_forall fun n ↦ ?_
        have hfl : bStage 1 n = 2 ^ n := by
          dsimp only [bStage]
          have h2 : (1 : ℝ) * (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by norm_cast; rw [one_mul]
          rw [h2, Nat.floor_natCast]
        rw [hfl]
        exact (c n (repTuple x n)).isLt
      rw [hD1, Set.sdiff_univ, measure_empty]
    · have hu_lt1 : u < 1 := lt_of_le_of_ne hu1 hu_eq1
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      let δ : ℝ := min (1 - u) (ε : ℝ) / 2
      have hδ0 : 0 < δ := by
        have := lt_min (sub_pos.mpr hu_lt1) hε_pos
        dsimp only [δ]; linarith
      have hδ_lt : δ < 1 - u := by
        have := min_le_left (1 - u) (ε : ℝ)
        dsimp only [δ]; linarith
      have hδ_le_ε : ENNReal.ofReal δ ≤ (ε : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have := min_le_right (1 - u) (ε : ℝ)
        dsimp only [δ]; linarith
      have hsub : {x | U_rv x ≤ u} \ internalSet U (D u) ⊆
          internalSet U (D (u + δ)) \ internalSet U (D u) := by
        intro x ⟨hxle, hxnot⟩
        change U_rv x ≤ u at hxle
        exact ⟨hlt_sub_D (by linarith) (by change U_rv x < u + δ; linarith), hxnot⟩
      have hmono : internalSet U (D u) ⊆ internalSet U (D (u + δ)) := by
        intro x hx
        rw [mem_internalSet_iff] at hx ⊢
        refine hx.mono fun n hn ↦ ?_
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
        have hfl : bStage u n ≤ bStage (u + δ) n :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        exact lt_of_lt_of_le hn hfl
      calc μ ({x | U_rv x ≤ u} \ internalSet U (D u))
          ≤ μ (internalSet U (D (u + δ)) \ internalSet U (D u)) := measure_mono hsub
        _ = μ (internalSet U (D (u + δ))) - μ (internalSet U (D u)) :=
            measure_sdiff hmono (measurableSet_internalSet hN _).nullMeasurableSet
              (loebMeasure_ne_top hN hU _)
        _ = ENNReal.ofReal (u + δ) - ENNReal.ofReal u := by
            rw [hD_meas_eq (u + δ) (by linarith) (by linarith), hD_meas_eq u hu0 hu1]
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_sub _ hu0]; ring_nf
        _ ≤ (ε : ENNReal) := hδ_le_ε
  have hD_ae_lt : ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (internalSet U (D u) \ {x | U_rv x < u}) = 0 := by
    intro u hu0 hu1
    by_cases hu_eq0 : u = 0
    · subst hu_eq0
      have hD0 : internalSet U (D 0) = ∅ := by
        ext x
        simp only [mem_internalSet_iff, D, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨n, hn⟩ := h.exists
        have hfl : bStage 0 n = 0 := by simp [bStage]
        omega
      rw [hD0, Set.empty_sdiff, measure_empty]
    · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq0)
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hε_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      let δ : ℝ := min u (ε : ℝ) / 2
      have hδ0 : 0 < δ := by
        have := lt_min hu_pos hε_pos
        dsimp only [δ]; linarith
      have hδ_lt : δ < u := by
        have := min_le_left u (ε : ℝ)
        dsimp only [δ]; linarith
      have hδ_le_ε : ENNReal.ofReal δ ≤ (ε : ENNReal) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have := min_le_right u (ε : ℝ)
        dsimp only [δ]; linarith
      have hsub : internalSet U (D u) \ {x | U_rv x < u} ⊆
          internalSet U (D u) \ internalSet U (D (u - δ)) := by
        intro x ⟨hxD, hxnot⟩
        refine ⟨hxD, fun hxsub ↦ hxnot ?_⟩
        have hxle := hD_sub_le (by linarith) hxsub
        change U_rv x < u
        change U_rv x ≤ u - δ at hxle
        linarith
      have hmono : internalSet U (D (u - δ)) ⊆ internalSet U (D u) := by
        intro x hx
        rw [mem_internalSet_iff] at hx ⊢
        refine hx.mono fun n hn ↦ ?_
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
        have hfl : bStage (u - δ) n ≤ bStage u n :=
          Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        exact lt_of_lt_of_le hn hfl
      calc μ (internalSet U (D u) \ {x | U_rv x < u})
          ≤ μ (internalSet U (D u) \ internalSet U (D (u - δ))) := measure_mono hsub
        _ = μ (internalSet U (D u)) - μ (internalSet U (D (u - δ))) :=
            measure_sdiff hmono (measurableSet_internalSet hN _).nullMeasurableSet
              (loebMeasure_ne_top hN hU _)
        _ = ENNReal.ofReal u - ENNReal.ofReal (u - δ) := by
            rw [hD_meas_eq u hu0 hu1, hD_meas_eq (u - δ) (by linarith) (by linarith)]
        _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_sub _ (by linarith)]; ring_nf
        _ ≤ (ε : ENNReal) := hδ_le_ε
  have hU_meas : Measurable[loebMeasurableSpace hN U (j' + 1)] U_rv := by
    refine measurable_of_Iic fun u ↦ ?_
    change MeasurableSet[loebMeasurableSpace hN U (j' + 1)] {x | U_rv x ≤ u}
    by_cases hu0 : u < 0
    · have hempty : {x | U_rv x ≤ u} = ∅ := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hu0 (hU_bounds x).1
      rw [hempty]; exact MeasurableSet.empty
    · push Not at hu0
      by_cases hu1 : 1 ≤ u
      · have huniv : {x | U_rv x ≤ u} = Set.univ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact (hU_bounds x).2.trans hu1
        rw [huniv]; exact MeasurableSet.univ
      · push Not at hu1
        refine measurableSet_of_ae_eq_loeb hN hU (measurableSet_internalSet hN (D u)) ?_
        have hsd : symmDiff {x | U_rv x ≤ u} (internalSet U (D u)) =
            {x | U_rv x ≤ u} \ internalSet U (D u) := by
          rw [symmDiff_def, Set.sdiff_eq_empty.mpr (hD_sub_le hu0), Set.union_empty]
        rw [hsd]
        exact hD_ae_le u hu0 hu1.le
  -- Upgrade independence from P_sys to m₀ = generateFrom P_sys via π-λ, then to G.
  let m₀ : MeasurableSpace (UltraTuple N U (j' + 1)) := MeasurableSpace.generateFrom P_sys
  have hm₀_le : m₀ ≤ loebMeasurableSpace hN U (j' + 1) := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro B ⟨A, F, sg, rfl⟩
    exact measurableSet_internalSet hN _
  have h_ae_inter_eq : ∀ (B X Y : Set (UltraTuple N U (j' + 1))),
      μ (symmDiff X Y) = 0 → μ (B ∩ X) = μ (B ∩ Y) := by
    intro B X Y hXY
    have hsub1 : B ∩ X ⊆ (B ∩ Y) ∪ symmDiff X Y := by
      intro x ⟨hxB, hxX⟩
      by_cases hxY : x ∈ Y
      · exact Or.inl ⟨hxB, hxY⟩
      · exact Or.inr (Or.inl ⟨hxX, hxY⟩)
    have hsub2 : B ∩ Y ⊆ (B ∩ X) ∪ symmDiff X Y := by
      intro x ⟨hxB, hxY⟩
      by_cases hxX : x ∈ X
      · exact Or.inl ⟨hxB, hxX⟩
      · exact Or.inr (Or.inr ⟨hxY, hxX⟩)
    refine le_antisymm ?_ ?_
    · calc μ (B ∩ X) ≤ μ ((B ∩ Y) ∪ symmDiff X Y) := measure_mono hsub1
        _ ≤ μ (B ∩ Y) + μ (symmDiff X Y) := measure_union_le _ _
        _ = μ (B ∩ Y) := by rw [hXY, add_zero]
    · calc μ (B ∩ Y) ≤ μ ((B ∩ X) ∪ symmDiff X Y) := measure_mono hsub2
        _ ≤ μ (B ∩ X) + μ (symmDiff X Y) := measure_union_le _ _
        _ = μ (B ∩ X) := by rw [hXY, add_zero]
  have hm₀_indep : ∀ B, MeasurableSet[m₀] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | U_rv x ≤ u}) = ENNReal.ofReal u * μ B ∧
      μ (B ∩ {x | U_rv x < u}) = ENNReal.ofReal u * μ B := by
    intro B hB u hu0 hu1
    have hsym_le : μ (symmDiff {x | U_rv x ≤ u} (internalSet U (D u))) = 0 := by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr (hD_sub_le hu0), Set.union_empty]
      exact hD_ae_le u hu0 hu1
    have hsym_lt : μ (symmDiff {x | U_rv x < u} (internalSet U (D u))) = 0 := by
      rw [symmDiff_def, Set.sdiff_eq_empty.mpr (hlt_sub_D hu0), Set.empty_union]
      exact hD_ae_lt u hu0 hu1
    suffices hD_eq : μ (B ∩ internalSet U (D u)) = ENNReal.ofReal u * μ B by
      exact ⟨(h_ae_inter_eq B _ _ hsym_le).trans hD_eq,
        (h_ae_inter_eq B _ _ hsym_lt).trans hD_eq⟩
    refine MeasurableSpace.induction_on_inter (m := m₀) (s := P_sys) rfl hP_inter ?_ ?_ ?_ ?_ B hB
    · simp
    · intro t ht; exact hP_indep_D t ht u hu0 hu1
    · intro t htm ih
      have htm_loeb : MeasurableSet[loebMeasurableSpace hN U (j' + 1)] t := hm₀_le t htm
      have hD_meas : MeasurableSet[loebMeasurableSpace hN U (j' + 1)] (internalSet U (D u)) :=
        measurableSet_internalSet hN (D u)
      have hsplit : μ (t ∩ internalSet U (D u)) + μ (tᶜ ∩ internalSet U (D u)) =
          μ (internalSet U (D u)) := by
        rw [← measure_union (Disjoint.mono Set.inter_subset_left Set.inter_subset_left
            disjoint_compl_right) (htm_loeb.compl.inter hD_meas)]
        congr 1; ext x; by_cases hx : x ∈ t <;> simp [hx]
      have hsplit_t : μ t + μ tᶜ = 1 := by
        rw [← measure_union disjoint_compl_right htm_loeb.compl, Set.union_compl_self,
          loebMeasure_univ hN hU]
      have h1 : μ (tᶜ ∩ internalSet U (D u)) = ENNReal.ofReal u - ENNReal.ofReal u * μ t := by
        have hsub := ENNReal.eq_sub_of_add_eq' ENNReal.ofReal_ne_top
          (add_comm (μ (t ∩ internalSet U (D u))) (μ (tᶜ ∩ internalSet U (D u))) ▸
            hsplit.trans (hD_meas_eq u hu0 hu1))
        rw [hsub, ih]
      have h2 : μ tᶜ = 1 - μ t :=
        ENNReal.eq_sub_of_add_eq' ENNReal.one_ne_top (add_comm (μ t) (μ tᶜ) ▸ hsplit_t)
      rw [h1, h2, ENNReal.mul_sub (fun _ _ ↦ ENNReal.ofReal_ne_top), mul_one]
    · intro f hdisj hfm ih
      have hfm_loeb : ∀ i, MeasurableSet[loebMeasurableSpace hN U (j' + 1)] (f i) :=
        fun i ↦ hm₀_le (f i) (hfm i)
      have hD_meas : MeasurableSet[loebMeasurableSpace hN U (j' + 1)] (internalSet U (D u)) :=
        measurableSet_internalSet hN (D u)
      rw [Set.iUnion_inter, measure_iUnion (fun i k hik ↦ (hdisj hik).mono Set.inter_subset_left
          Set.inter_subset_left) (fun i ↦ (hfm_loeb i).inter hD_meas),
        measure_iUnion hdisj hfm_loeb, ← ENNReal.tsum_mul_left]
      exact tsum_congr ih
  let G : MeasurableSpace (UltraTuple N U (j' + 1)) :=
    { MeasurableSet' := fun B ↦ MeasurableSet[loebMeasurableSpace hN U (j' + 1)] B ∧
        ∃ B', MeasurableSet[m₀] B' ∧ μ (symmDiff B B') = 0
      measurableSet_empty :=
        ⟨@MeasurableSet.empty _ (loebMeasurableSpace hN U (j' + 1)), ∅,
          @MeasurableSet.empty _ m₀, by simp⟩
      measurableSet_compl := fun B ⟨hBm, B', hB'm, hB'0⟩ ↦ by
        have hsc : symmDiff Bᶜ B'ᶜ = symmDiff B B' := by
          ext x; simp only [Set.mem_symmDiff, Set.mem_compl_iff]; tauto
        exact ⟨hBm.compl, B'ᶜ, hB'm.compl, by rwa [hsc]⟩
      measurableSet_iUnion := fun f hf ↦ by
        choose g hg_m hg_0 using fun i ↦ (hf i).2
        refine ⟨MeasurableSet.iUnion (fun i ↦ (hf i).1), ⋃ i, g i,
          MeasurableSet.iUnion hg_m, ?_⟩
        have hsub : symmDiff (⋃ i, f i) (⋃ i, g i) ⊆ ⋃ i, symmDiff (f i) (g i) := by
          intro x hx
          simp only [Set.mem_symmDiff, Set.mem_iUnion, not_exists] at hx ⊢
          rcases hx with ⟨⟨i, hfi⟩, hnotg⟩ | ⟨⟨i, hgi⟩, hnotf⟩
          · exact ⟨i, Or.inl ⟨hfi, hnotg i⟩⟩
          · exact ⟨i, Or.inr ⟨hgi, hnotf i⟩⟩
        exact measure_mono_null hsub (measure_iUnion_null hg_0) }
  have hlower_le_G : lowerSigma hN U (j' + 1) ≤ G := by
    refine le_trans (lowerSigma_le_iSup_succAbove hN hU j') (iSup_le fun i B hB ↦ ?_)
    obtain ⟨C, hCm, rfl⟩ := hB
    obtain ⟨A₀, hA₀⟩ := exists_internal_ae_eq hN hU hCm
    let A : Fin (j' + 1) → ∀ n, Finset (Fin j' → Fin (N n)) :=
      fun l n ↦ if l = i then A₀ n else Finset.univ
    have hpre_eq : UltraTuple.reindex i.succAbove ⁻¹' internalSet U A₀ =
        internalSet U (stageGen A ∅ (fun _ ↦ true)) := by
      ext x
      simp only [Set.mem_preimage, mem_internalSet_iff, stageGen, Finset.mem_filter,
        mem_faceInterFinset, Finset.notMem_empty, IsEmpty.forall_iff]
      refine Filter.eventually_congr (Eventually.of_forall fun n ↦ ?_)
      constructor
      · intro h
        refine ⟨fun l ↦ ?_, fun _ ↦ trivial⟩
        by_cases hli : l = i
        · rw [hli]
          simp only [A, ↓reduceIte]
          convert h using 1
          funext a
          rw [repTuple_apply, repTuple_apply, UltraTuple.reindex_coords]
        · simp [A, hli]
      · intro h
        have hi := h.1 i
        simp only [A, ↓reduceIte] at hi
        convert hi using 1
        funext a
        rw [repTuple_apply, repTuple_apply, UltraTuple.reindex_coords]
    obtain ⟨hpre_m, hpre_null⟩ := reindex_succAbove_measurable_and_null hN hU i hCm
      (measurableSet_internalSet hN A₀) hA₀
    exact ⟨hpre_m, UltraTuple.reindex i.succAbove ⁻¹' internalSet U A₀,
      MeasurableSpace.measurableSet_generateFrom ⟨A, ∅, fun _ ↦ true, hpre_eq⟩, hpre_null⟩
  have hS_le_G : MeasurableSpace.generateFrom (Set.range S) ≤ G := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨m, rfl⟩
    have hEm_eq : internalSet U (E m) =
        internalSet U (stageGen (fun _ _ ↦ Finset.univ) {m} (fun _ ↦ true)) := by
      congr 1; funext n; ext t
      simp [stageGen]
    refine ⟨hS m, internalSet U (E m),
      MeasurableSpace.measurableSet_generateFrom
        ⟨fun _ _ ↦ Finset.univ, {m}, fun _ ↦ true, hEm_eq⟩,
      hE_ae m⟩
  refine ⟨U_rv, hU_meas, hU_bounds, hU_sym, fun B hB u hu0 hu1 ↦ ?_⟩
  have hBG : MeasurableSet[G] B := sup_le hlower_le_G hS_le_G B hB
  obtain ⟨_, B', hB'm, hB'0⟩ := hBG
  obtain ⟨hle, hlt⟩ := hm₀_indep B' hB'm u hu0 hu1
  have hμB : μ B = μ B' := by
    simpa only [Set.univ_inter] using h_ae_inter_eq Set.univ B B' hB'0
  have hμBle : μ (B ∩ {x | U_rv x ≤ u}) = μ (B' ∩ {x | U_rv x ≤ u}) := by
    rw [Set.inter_comm B, Set.inter_comm B']
    exact h_ae_inter_eq _ B B' hB'0
  have hμBlt : μ (B ∩ {x | U_rv x < u}) = μ (B' ∩ {x | U_rv x < u}) := by
    rw [Set.inter_comm B, Set.inter_comm B']
    exact h_ae_inter_eq _ B B' hB'0
  rw [hμBle, hμBlt, hμB]
  exact ⟨hle, hlt⟩

/-- For any `j ≥ 1`, fast-growing `N` (`∀ n, 8 ^ n ≤ N n`), and any countable sequence `S` of
Loeb-measurable sets on `UltraTuple N U j`, there exists an everywhere symmetric `[0, 1]`-valued
Loeb-measurable random variable `U_rv` that is uniform and independent of
`lowerSigma hN U j ⊔ MeasurableSpace.generateFrom (Set.range S)`. -/
theorem exists_indep_uniform_sets (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} (hj : 1 ≤ j)
    (S : ℕ → Set (UltraTuple N U j))
    (hS : ∀ m, MeasurableSet[loebMeasurableSpace hN U j] (S m)) :
    ∃ U_rv : UltraTuple N U j → ℝ,
      Measurable[loebMeasurableSpace hN U j] U_rv ∧
      (∀ x, 0 ≤ U_rv x ∧ U_rv x ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin j)) (x : UltraTuple N U j), U_rv (x.reindex π) = U_rv x) ∧
      ∀ B, MeasurableSet[lowerSigma hN U j ⊔ MeasurableSpace.generateFrom (Set.range S)] B →
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          loebMeasure hN hU j (B ∩ {x | U_rv x ≤ u}) =
            ENNReal.ofReal u * loebMeasure hN hU j B ∧
          loebMeasure hN hU j (B ∩ {x | U_rv x < u}) =
            ENNReal.ofReal u * loebMeasure hN hU j B := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact exists_indep_uniform_sets_succ hN hN_fast hU j' S hS

/-- Specialization of `exists_indep_uniform_sets` to a single Loeb-measurable real-valued function
`Y : UltraTuple N U j → ℝ`, producing symmetric uniform noise independent of
`lowerSigma hN U j ⊔ MeasurableSpace.comap Y inferInstance`. -/
theorem exists_indep_uniform_of_fun (hN : ∀ n, 0 < N n) (hN_fast : ∀ n, 8 ^ n ≤ N n)
    (hU : (U : Filter ℕ) ≤ atTop) {j : ℕ} (hj : 1 ≤ j)
    {Y : UltraTuple N U j → ℝ} (hY : Measurable[loebMeasurableSpace hN U j] Y) :
    ∃ U_rv : UltraTuple N U j → ℝ,
      Measurable[loebMeasurableSpace hN U j] U_rv ∧
      (∀ x, 0 ≤ U_rv x ∧ U_rv x ≤ 1) ∧
      (∀ (π : Equiv.Perm (Fin j)) (x : UltraTuple N U j), U_rv (x.reindex π) = U_rv x) ∧
      ∀ B, MeasurableSet[lowerSigma hN U j ⊔ MeasurableSpace.comap Y inferInstance] B →
        ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
          loebMeasure hN hU j (B ∩ {x | U_rv x ≤ u}) =
            ENNReal.ofReal u * loebMeasure hN hU j B ∧
          loebMeasure hN hU j (B ∩ {x | U_rv x < u}) =
            ENNReal.ofReal u * loebMeasure hN hU j B := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let S : ℕ → Set (UltraTuple N U j) := fun m ↦ Y ⁻¹' Set.Iic ((e m : ℚ) : ℝ)
  have hS : ∀ m, MeasurableSet[loebMeasurableSpace hN U j] (S m) := fun m ↦
    hY measurableSet_Iic
  have hcomap_eq : MeasurableSpace.comap Y inferInstance =
      MeasurableSpace.generateFrom (Set.range S) := by
    have hborel : (inferInstance : MeasurableSpace ℝ) =
        MeasurableSpace.generateFrom (⋃ q : ℚ, {Set.Iic (q : ℝ)}) := by
      rw [← Real.borel_eq_generateFrom_Iic_rat]; rfl
    rw [hborel, MeasurableSpace.comap_generateFrom]
    congr 1
    ext A
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_range, S]
    constructor
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨e.symm q, by simp⟩
    · rintro ⟨m, rfl⟩
      exact ⟨Set.Iic ((e m : ℚ) : ℝ), ⟨e m, rfl⟩, rfl⟩
  rw [hcomap_eq]
  exact exists_indep_uniform_sets hN hN_fast hU hj S hS

/-! ### Integration against an independent uniform variable -/

private lemma measure_inter_rel_of_indep_uniform {α : Type*} {m : MeasurableSpace α}
    [m₀ : MeasurableSpace α] (hm : m ≤ m₀) {μ : Measure α} [IsProbabilityMeasure μ]
    {rel : ℝ → ℝ → Prop} (hrel_mono : ∀ {a b c : ℝ}, b ≤ c → rel a b → rel a c)
    {U_rv W : α → ℝ} (hrel_meas : MeasurableSet[m₀] {x | rel (U_rv x) (W x)})
    (hU_indep : ∀ B, MeasurableSet[m] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | rel (U_rv x) u}) = ENNReal.ofReal u * μ B)
    (hW_meas : Measurable[m] W) (hW_bounds : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    {E : Set α} (hE : MeasurableSet[m] E) :
    (μ (E ∩ {x | rel (U_rv x) (W x)})).toReal = ∫ x in E, W x ∂μ := by
  have hbound : ∀ M : ℕ, 0 < M →
      |(μ (E ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in E, W x ∂μ| ≤ 1 / (M : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    let slab : Fin (M + 1) → Set α := fun i ↦
      if i.val < M then
        E ∩ {x | (i.val : ℝ) / (M : ℝ) ≤ W x ∧ W x < ((i.val : ℝ) + 1) / (M : ℝ)}
      else
        E ∩ {x | W x = 1}
    have hslab_m : ∀ i : Fin (M + 1), MeasurableSet[m] (slab i) := by
      intro i
      dsimp only [slab]
      split_ifs
      · exact hE.inter ((measurableSet_le measurable_const hW_meas).inter
          (measurableSet_lt hW_meas measurable_const))
      · exact hE.inter (measurableSet_eq_fun hW_meas measurable_const)
    have hslab_disj : Pairwise (Function.onFun Disjoint slab) := by
      intro i l hil
      refine Set.disjoint_left.mpr fun x hi hl ↦ ?_
      dsimp only [slab] at hi hl
      by_cases hiM : i.val < M <;> by_cases hlM : l.val < M <;>
        simp only [hiM, hlM, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hi hl
      · have hlt : i.val < l.val ∨ l.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hil)
        rcases hlt with h | h
        · have hle : ((i.val : ℝ) + 1) / (M : ℝ) ≤ (l.val : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h) hMpos.le
          linarith [hi.2.2, hl.2.1]
        · have hle : ((l.val : ℝ) + 1) / (M : ℝ) ≤ (i.val : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast h) hMpos.le
          linarith [hl.2.2, hi.2.1]
      · have hle : ((i.val : ℝ) + 1) / (M : ℝ) ≤ 1 :=
          (div_le_one hMpos).mpr (by exact_mod_cast hiM)
        linarith [hi.2.2, hl.2]
      · have hle : ((l.val : ℝ) + 1) / (M : ℝ) ≤ 1 :=
          (div_le_one hMpos).mpr (by exact_mod_cast hlM)
        linarith [hi.2, hl.2.2]
      · exact hil (Fin.ext (by omega))
    have hslab_union : ⋃ i : Fin (M + 1), slab i = E := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        dsimp only [slab] at hi
        split_ifs at hi <;> exact hi.1
      · intro hxE
        by_cases hW1 : W x = 1
        · refine ⟨⟨M, Nat.lt_succ_self M⟩, ?_⟩
          simp [slab, hxE, hW1]
        · have hWlt : W x < 1 := lt_of_le_of_ne (hW_bounds x).2 hW1
          let k := Nat.floor (W x * (M : ℝ))
          have hklt : k < M := by
            have h1 : (k : ℝ) ≤ W x * (M : ℝ) :=
              Nat.floor_le (mul_nonneg (hW_bounds x).1 hMpos.le)
            have h2 : W x * (M : ℝ) < (M : ℝ) := by nlinarith
            exact_mod_cast h1.trans_lt h2
          refine ⟨⟨k, Nat.lt_succ_of_lt hklt⟩, ?_⟩
          simp only [slab, hklt, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine ⟨hxE, ?_, ?_⟩
          · exact (div_le_iff₀ hMpos).mpr (Nat.floor_le (mul_nonneg (hW_bounds x).1 hMpos.le))
          · exact (lt_div_iff₀ hMpos).mpr (Nat.lt_floor_add_one _)
    have hmeas_sum : (μ (E ∩ {x | rel (U_rv x) (W x)})).toReal =
        ∑ i : Fin (M + 1), (μ (slab i ∩ {x | rel (U_rv x) (W x)})).toReal := by
      rw [← hslab_union, Set.iUnion_inter,
        measure_iUnion (fun i l hil ↦ (hslab_disj hil).mono Set.inter_subset_left
          Set.inter_subset_left) (fun i ↦ (hm _ (hslab_m i)).inter hrel_meas),
        tsum_fintype, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
    have hW_int : Integrable W μ :=
      Integrable.of_bound (hW_meas.mono hm le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (hW_bounds x).1]; exact (hW_bounds x).2)
    have hint_sum : ∫ x in E, W x ∂μ = ∑ i : Fin (M + 1), ∫ x in slab i, W x ∂μ := by
      rw [← hslab_union, integral_iUnion_fintype (fun i ↦ hm _ (hslab_m i)) hslab_disj
        (fun _ ↦ hW_int.integrableOn)]
    have hterm : ∀ i : Fin (M + 1),
        |(μ (slab i ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in slab i, W x ∂μ| ≤
          (1 / (M : ℝ)) * (μ (slab i)).toReal := by
      intro i
      let lo : ℝ := (i.val : ℝ) / (M : ℝ)
      let hi : ℝ := min 1 (((i.val : ℝ) + 1) / (M : ℝ))
      have hlo0 : 0 ≤ lo := by positivity
      have hlo1 : lo ≤ 1 := by
        dsimp only [lo]; rw [div_le_one hMpos]; exact_mod_cast Nat.lt_succ_iff.mp i.isLt
      have hhi0 : 0 ≤ hi := le_min zero_le_one (by positivity)
      have hhi1 : hi ≤ 1 := min_le_left _ _
      have hW_in : ∀ x ∈ slab i, lo ≤ W x ∧ W x ≤ hi := by
        intro x hx
        dsimp only [slab] at hx
        split_ifs at hx with hiM
        · exact ⟨hx.2.1, le_min (hW_bounds x).2 hx.2.2.le⟩
        · have hi_eq : i.val = M := by omega
          have hlo_eq : lo = 1 := by dsimp only [lo]; rw [hi_eq, div_self hMpos.ne']
          have hhi_eq : hi = 1 := min_eq_left (by
            rw [hi_eq, le_div_iff₀ hMpos]; linarith)
          rw [hlo_eq, hhi_eq, hx.2]; exact ⟨le_rfl, le_rfl⟩
      have hgap : hi - lo ≤ 1 / (M : ℝ) := by
        have : hi ≤ ((i.val : ℝ) + 1) / (M : ℝ) := min_le_right _ _
        dsimp only [lo]
        linarith [add_div (i.val : ℝ) 1 (M : ℝ)]
      have hμ_lo : lo * (μ (slab i)).toReal ≤
          (μ (slab i ∩ {x | rel (U_rv x) (W x)})).toReal := by
        have hsub : slab i ∩ {x | rel (U_rv x) lo} ⊆ slab i ∩ {x | rel (U_rv x) (W x)} :=
          fun x ⟨hxs, hrel⟩ ↦ ⟨hxs, hrel_mono (hW_in x hxs).1 hrel⟩
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        rw [hU_indep (slab i) (hslab_m i) lo hlo0 hlo1, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hlo0] at h1
        exact h1
      have hμ_hi : (μ (slab i ∩ {x | rel (U_rv x) (W x)})).toReal ≤
          hi * (μ (slab i)).toReal := by
        have hsub : slab i ∩ {x | rel (U_rv x) (W x)} ⊆ slab i ∩ {x | rel (U_rv x) hi} :=
          fun x ⟨hxs, hrel⟩ ↦ ⟨hxs, hrel_mono (hW_in x hxs).2 hrel⟩
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        rw [hU_indep (slab i) (hslab_m i) hi hhi0 hhi1, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hhi0] at h1
        exact h1
      have hint_lo : lo * (μ (slab i)).toReal ≤ ∫ x in slab i, W x ∂μ := by
        have hconst : ∫ _x in slab i, lo ∂μ = lo * (μ (slab i)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_const (measure_ne_top μ _)) hW_int.integrableOn
          (hm _ (hslab_m i)) fun x hx ↦ (hW_in x hx).1
      have hint_hi : ∫ x in slab i, W x ∂μ ≤ hi * (μ (slab i)).toReal := by
        have hconst : ∫ _x in slab i, hi ∂μ = hi * (μ (slab i)).toReal := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
        rw [← hconst]
        refine setIntegral_mono_on hW_int.integrableOn (integrableOn_const (measure_ne_top μ _))
          (hm _ (hslab_m i)) fun x hx ↦ (hW_in x hx).2
      rw [abs_le]
      constructor <;> nlinarith [ENNReal.toReal_nonneg (a := μ (slab i))]
    have hsum_slabs : ∑ i : Fin (M + 1), (μ (slab i)).toReal = (μ E).toReal := by
      rw [← hslab_union, measure_iUnion hslab_disj (fun i ↦ hm _ (hslab_m i)), tsum_fintype,
        ENNReal.toReal_sum (fun i _ ↦ measure_ne_top μ _)]
    have hμE_le1 : (μ E).toReal ≤ 1 := by
      have h1 : μ E ≤ 1 := by
        simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ E)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (h1.trans_eq ENNReal.ofReal_one.symm)
    let diff : Fin (M + 1) → ℝ := fun i ↦
      (μ (slab i ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in slab i, W x ∂μ
    have hdiff_eq : (μ (E ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in E, W x ∂μ =
        ∑ i : Fin (M + 1), diff i := by
      rw [hmeas_sum, hint_sum, ← Finset.sum_sub_distrib]
    rw [hdiff_eq]
    calc |∑ i : Fin (M + 1), diff i|
        ≤ ∑ i : Fin (M + 1), |diff i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (M + 1), (1 / (M : ℝ)) * (μ (slab i)).toReal :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 / (M : ℝ)) * (μ E).toReal := by rw [← Finset.mul_sum, hsum_slabs]
      _ ≤ (1 / (M : ℝ)) * 1 := mul_le_mul_of_nonneg_left hμE_le1 (by positivity)
      _ = 1 / (M : ℝ) := mul_one _
  by_contra hne
  have hpos : 0 < |(μ (E ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in E, W x ∂μ| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (1 / |(μ (E ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in E, W x ∂μ|)
  have hMpos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
    exact_mod_cast this
  have hb := hbound M hMpos
  have hlt : 1 / (M : ℝ) <
      |(μ (E ∩ {x | rel (U_rv x) (W x)})).toReal - ∫ x in E, W x ∂μ| := by
    rw [div_lt_iff₀ (by exact_mod_cast hMpos)]
    have := (div_lt_iff₀ hpos).mp hM
    linarith
  linarith

/-- If `U_rv` is uniform on `[0, 1]` and independent of a sub-`σ`-algebra `m`, then for any
`m`-measurable set `E` and `[0, 1]`-valued `m`-measurable function `W`, the probability of
`E ∩ {x | U_rv x < W x}` equals the integral of `W` over `E`. -/
theorem measure_inter_lt_of_indep_uniform {α : Type*} {m : MeasurableSpace α}
    [m₀ : MeasurableSpace α] (hm : m ≤ m₀) {μ : Measure α} [IsProbabilityMeasure μ]
    {U_rv W : α → ℝ} (hU_meas : Measurable[m₀] U_rv)
    (hU_indep : ∀ B, MeasurableSet[m] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | U_rv x < u}) = ENNReal.ofReal u * μ B)
    (hW_meas : Measurable[m] W) (hW_bounds : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    {E : Set α} (hE : MeasurableSet[m] E) :
    (μ (E ∩ {x | U_rv x < W x})).toReal = ∫ x in E, W x ∂μ :=
  measure_inter_rel_of_indep_uniform (μ := μ) (rel := (· < ·)) hm
    (fun hbc hab ↦ lt_of_lt_of_le hab hbc)
    (measurableSet_lt hU_meas (hW_meas.mono hm le_rfl)) hU_indep hW_meas hW_bounds hE

/-- Non-strict variant of `measure_inter_lt_of_indep_uniform`: the probability of
`E ∩ {x | U_rv x ≤ W x}` equals the integral of `W` over `E`. -/
theorem measure_inter_le_of_indep_uniform {α : Type*} {m : MeasurableSpace α}
    [m₀ : MeasurableSpace α] (hm : m ≤ m₀) {μ : Measure α} [IsProbabilityMeasure μ]
    {U_rv W : α → ℝ} (hU_meas : Measurable[m₀] U_rv)
    (hU_indep : ∀ B, MeasurableSet[m] B → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      μ (B ∩ {x | U_rv x ≤ u}) = ENNReal.ofReal u * μ B)
    (hW_meas : Measurable[m] W) (hW_bounds : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    {E : Set α} (hE : MeasurableSet[m] E) :
    (μ (E ∩ {x | U_rv x ≤ W x})).toReal = ∫ x in E, W x ∂μ :=
  measure_inter_rel_of_indep_uniform (μ := μ) (rel := (· ≤ ·)) hm
    (fun hbc hab ↦ le_trans hab hbc)
    (measurableSet_le hU_meas (hW_meas.mono hm le_rfl)) hU_indep hW_meas hW_bounds hE

end LoebNoise

end TauCeti.UniformHypergraph.InducedRemoval
