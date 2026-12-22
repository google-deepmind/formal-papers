module

public import PaperLib.Probability.MarkovProcess.InhomogeneousJumpChain

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Probability.Independence.InfinitePi

/-!
# Forward Kolmogorov Marginal Law Identification for Inhomogeneous Jump Chains

Identifies the time-`t` (`t ≥ 0`) marginal law of the canonical Poisson-uniformized inhomogeneous
jump chain `ProbabilityTheory.inhomogeneousJumpChain` with row `i₀` of `Matrix.markovEvolution`
and the controlled probability flow `Matrix.markovFlow`.

## Main declarations

* `ProbabilityTheory.inhomogeneousJumpChain_prob_eq_markovEvolution`
* `ProbabilityTheory.inhomogeneousJumpChain_prob_eq_markovFlow`

## References

* Bernd Heidergott, Frank den Hollander, Ines Lindner, Azadeh Parvaneh, *Optimal Structure of
  Signal Networks for Efficient Information Aggregation*, arXiv:2505.21350 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology unitInterval

namespace ProbabilityTheory

section ForwardKolmogorov
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma arrival_jumpGap_eq_clock (m : ℕ) (ω : JumpChainSample) :
    TauCeti.Probability.arrival jumpGap m ω = TauCeti.Probability.arrival clockGap m ω.1 := by
  simp only [TauCeti.Probability.arrival_def]; rfl

private lemma renewalCountNat_jumpGap_eq_clock (t : ℝ≥0) (ω : JumpChainSample) :
    TauCeti.Probability.renewalCountNat jumpGap t ω =
      TauCeti.Probability.renewalCountNat clockGap t ω.1 :=
  TauCeti.Probability.renewalCountNat_comp clockGap Prod.fst t ω

private noncomputable def clockArrivalReal (m : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  (TauCeti.Probability.arrival clockGap m ξ : ℝ)

private lemma clockArrivalReal_succ (m : ℕ) (ξ : ℕ → ℝ) :
    clockArrivalReal (m + 1) ξ = clockArrivalReal m ξ + (clockGap m ξ : ℝ) := by
  simp [clockArrivalReal, TauCeti.Probability.arrival_succ]

private lemma clockArrivalReal_nonneg (m : ℕ) (ξ : ℕ → ℝ) : 0 ≤ clockArrivalReal m ξ :=
  (TauCeti.Probability.arrival clockGap m ξ).coe_nonneg

private noncomputable def chainMatrixProd (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) :
    ℕ → (ℕ → ℝ) → Matrix S S ℝ
  | 0, _ => 1
  | m + 1, ξ =>
    chainMatrixProd Q Λ m ξ * Matrix.uniformizedChain (Q (clockArrivalReal (m + 1) ξ)) Λ

private lemma isStochasticMatrix_chainMatrixProd {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) :
    ∀ (m : ℕ) (ξ : ℕ → ℝ), ProbabilityTheory.IsStochasticMatrix (chainMatrixProd Q Λ m ξ)
  | 0, _ => ProbabilityTheory.isStochasticMatrix_one
  | m + 1, ξ =>
    have htm := clockArrivalReal_nonneg (m + 1) ξ
    (isStochasticMatrix_chainMatrixProd ha hΛ hbdd m ξ).mul
      (Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator htm) hΛ (hbdd _ htm))

private lemma chainMatrixProd_apply_mem_Icc {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) (m : ℕ) (ξ : ℕ → ℝ) (i j : S) :
    0 ≤ chainMatrixProd Q Λ m ξ i j ∧ chainMatrixProd Q Λ m ξ i j ≤ 1 := by
  have hst := isStochasticMatrix_chainMatrixProd ha hΛ hbdd m ξ
  exact ⟨hst.nonneg i j,
    (Finset.single_le_sum (fun k _ ↦ hst.nonneg i k) (Finset.mem_univ j)).trans_eq (hst.row_sum i)⟩

private lemma indepFun_prefix_coord_infinitePi {β α : Type*} [MeasurableSpace β]
    [MeasurableSpace α] (μ : Measure β) [IsProbabilityMeasure μ] (m : ℕ)
    {Z : (ℕ → β) → α} {Z₀ : (↥({k : ℕ | k < m}) → β) → α} (hZ₀ : Measurable Z₀)
    (hZ : ∀ x, Z x = Z₀ (Set.domRestrict {k : ℕ | k < m} x)) :
    IndepFun Z (fun x : ℕ → β ↦ x m) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hdisj : Disjoint {k : ℕ | k < m} ({m} : Set ℕ) := by rw [Set.disjoint_singleton_right]; simp
  have hcomp := (TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ) hdisj).comp
    hZ₀ (measurable_pi_apply (⟨m, rfl⟩ : ↥({m} : Set ℕ)))
  have hfun1 : Z₀ ∘ Set.domRestrict {k : ℕ | k < m} = Z := by ext x; exact (hZ x).symm
  have hfun2 : (fun y : ↥({m} : Set ℕ) → β ↦ y ⟨m, rfl⟩) ∘ Set.domRestrict {m} =
      fun x : ℕ → β ↦ x m := rfl
  rwa [hfun1, hfun2] at hcomp

private lemma jumpChainStep_factors_unif (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (i₀ : S) (ξ : ℕ → ℝ) :
    ∀ m : ℕ, ∃ (G : (↥({k : ℕ | k < m}) → unitInterval) → S),
      (∀ k, MeasurableSet {w | G w = k}) ∧
      ∀ u : ℕ → unitInterval, jumpChainStep Q Λ i₀ m (ξ, u) = G (Set.domRestrict {k | k < m} u)
  | 0 => ⟨fun _ ↦ i₀, fun k ↦ by by_cases h : i₀ = k <;> simp [h], fun _ ↦ rfl⟩
  | m + 1 => by
    let _ : Nonempty S := ⟨i₀⟩
    obtain ⟨G, hG_meas, hG_eq⟩ := jumpChainStep_factors_unif Q Λ i₀ ξ m
    let proj : (↥({k : ℕ | k < m + 1}) → unitInterval) → (↥({k : ℕ | k < m}) → unitInterval) :=
      fun w r ↦ w ⟨r.val, Nat.lt_succ_of_lt r.property⟩
    have hproj : Measurable proj := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    let G' : (↥({k : ℕ | k < m + 1}) → unitInterval) → S := fun w ↦
      selectFromRow (Matrix.uniformizedChain (Q (clockArrivalReal (m + 1) ξ)) Λ (G (proj w)))
        (w ⟨m, Nat.lt_succ_self m⟩)
    refine ⟨G', fun j ↦ ?_, fun u ↦ ?_⟩
    · rw [show {w | G' w = j} = ⋃ k : S, ({w | G (proj w) = k} ∩
          {w | selectFromRow (Matrix.uniformizedChain (Q (clockArrivalReal (m + 1) ξ)) Λ k)
            (w ⟨m, Nat.lt_succ_self m⟩) = j}) by ext w; simp [G']]
      exact MeasurableSet.iUnion fun k ↦ ((hG_meas k).preimage hproj).inter
        ((measurableSet_selectFromRow_eq j).preimage (measurable_const.prodMk
          (measurable_pi_apply (⟨m, Nat.lt_succ_self m⟩ : ↥({k : ℕ | k < m + 1})))))
    · simp only [jumpChainStep_succ, arrival_jumpGap_eq_clock, hG_eq]; rfl

private lemma unifSeqMeasure_real_jumpChainStep_eq {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (i₀ : S) (ξ : ℕ → ℝ) :
    ∀ (m : ℕ) (j : S),
      jumpUnifSeqMeasure.real {u | jumpChainStep Q Λ i₀ m (ξ, u) = j} =
        chainMatrixProd Q Λ m ξ i₀ j
  | 0, j => by
    by_cases hij : i₀ = j
    · subst hij; simp [chainMatrixProd]
    · simp [chainMatrixProd, hij, Matrix.one_apply_ne hij]
  | m + 1, j => by
    let _ : Nonempty S := ⟨i₀⟩
    obtain ⟨G, hG_meas, hG_eq⟩ := jumpChainStep_factors_unif Q Λ i₀ ξ m
    let eS := Fintype.equivFin S
    have hG_fin : Measurable (fun w ↦ eS (G w)) := fun E _ ↦ by
      classical
      rw [show (fun w ↦ eS (G w)) ⁻¹' E =
          ⋃ k ∈ Finset.univ.filter (fun k ↦ eS k ∈ E), {w | G w = k} by ext w; simp]
      exact MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ ↦ hG_meas k
    have hind := indepFun_prefix_coord_infinitePi (volume : Measure unitInterval) m hG_fin
      (fun u ↦ congrArg eS (hG_eq u))
    let t1 := clockArrivalReal (m + 1) ξ
    have ht1 : 0 ≤ t1 := clockArrivalReal_nonneg (m + 1) ξ
    have hB_stoc := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator ht1) hΛ
      (hbdd t1 ht1)
    let E_step (k : S) : Set (ℕ → unitInterval) :=
      {u | jumpChainStep Q Λ i₀ m (ξ, u) = k} ∩
        {u | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) (u m) = j}
    have hE_meas (k : S) : MeasurableSet (E_step k) := by
      rw [show E_step k = ((Set.domRestrict {r | r < m}) ⁻¹' {w | G w = k}) ∩
          {u | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) (u m) = j} by
        ext u; simp [E_step, hG_eq]]
      exact ((hG_meas k).preimage (Set.measurable_restrict _)).inter
        ((measurableSet_selectFromRow_eq j).preimage
          (measurable_const.prodMk (measurable_pi_apply m)))
    have hunion : {u : ℕ → unitInterval | jumpChainStep Q Λ i₀ (m + 1) (ξ, u) = j} =
        ⋃ k ∈ Finset.univ, E_step k := by
      ext u; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_univ, exists_true_left, E_step,
        mem_inter_iff, jumpChainStep_succ, arrival_jumpGap_eq_clock]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk.symm ▸ h⟩
    have hdisj : PairwiseDisjoint ((Finset.univ : Finset S) : Set S) E_step :=
      fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun u h1 h2 ↦
        hne ((mem_ofPred_eq.mp h1.1).symm.trans (mem_ofPred_eq.mp h2.1))
    rw [hunion, measureReal_biUnion_finset hdisj fun k _ ↦ hE_meas k]
    have hterm (k : S) : jumpUnifSeqMeasure.real (E_step k) =
        chainMatrixProd Q Λ m ξ i₀ k * Matrix.uniformizedChain (Q t1) Λ k j := by
      have hinter := hind.measure_inter_preimage_eq_mul (s := {eS k})
        (t := {v | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j})
        (MeasurableSet.singleton (eS k))
        ((measurableSet_selectFromRow_eq j).preimage (measurable_const.prodMk measurable_id))
      have hpre_eq : (fun u ↦ eS (jumpChainStep Q Λ i₀ m (ξ, u))) ⁻¹' {eS k} =
          {u | jumpChainStep Q Λ i₀ m (ξ, u) = k} := by ext u; simp [eS.injective.eq_iff]
      rw [hpre_eq] at hinter
      have hum_map : jumpUnifSeqMeasure ((fun u : ℕ → unitInterval ↦ u m) ⁻¹'
          {v | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j}) =
          (volume : Measure unitInterval)
            {v | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j} := by
        have hm_sel : MeasurableSet
            {v : unitInterval | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j} :=
          (measurableSet_selectFromRow_eq j).preimage (measurable_const.prodMk measurable_id)
        have hpi := Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure unitInterval)) m
        have happ := Measure.map_apply (measurable_pi_apply m) hm_sel
          (μ := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
        rw [hpi] at happ; exact happ.symm
      have heq_set : E_step k = {u | jumpChainStep Q Λ i₀ m (ξ, u) = k} ∩
          (fun u : ℕ → unitInterval ↦ u m) ⁻¹'
            {v | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j} := rfl
      have h_inter_real : jumpUnifSeqMeasure.real (E_step k) =
          jumpUnifSeqMeasure.real {u | jumpChainStep Q Λ i₀ m (ξ, u) = k} *
            (volume : Measure unitInterval).real
              {v | selectFromRow (Matrix.uniformizedChain (Q t1) Λ k) v = j} := by
        rw [measureReal_def, heq_set]
        change (Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) _).toReal = _
        rw [hinter, ENNReal.toReal_mul]; congr 1
        change (jumpUnifSeqMeasure ((fun u : ℕ → unitInterval ↦ u m) ⁻¹' _)).toReal = _
        rw [hum_map, measureReal_def]
      rw [h_inter_real, unifSeqMeasure_real_jumpChainStep_eq ha hΛ hbdd i₀ ξ m k,
        volume_real_selectFromRow_eq (hB_stoc.nonneg k) (hB_stoc.row_sum k) j]
    simp_rw [hterm]; simp [chainMatrixProd, Matrix.mul_apply, t1]

private def clockCountEvent (m : ℕ) (t : ℝ) : Set (ℕ → ℝ) :=
  {ξ | clockArrivalReal m ξ ≤ t ∧ t < clockArrivalReal (m + 1) ξ}

private lemma measurableSet_clockCountEvent (m : ℕ) (t : ℝ) :
    MeasurableSet (clockCountEvent m t) :=
  (measurableSet_le (TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real
    measurable_const).inter (measurableSet_lt measurable_const
      (TauCeti.Probability.measurable_arrival measurable_clockGap (m + 1)).coe_nnreal_real)

private lemma measurable_chainMatrixProd {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) :
    ∀ m : ℕ, Measurable (chainMatrixProd Q Λ m)
  | 0 => measurable_const
  | m + 1 => by
    have hm_arr :=
      (TauCeti.Probability.measurable_arrival measurable_clockGap (m + 1)).coe_nnreal_real
    have hm_B : Measurable fun ξ : ℕ → ℝ ↦
        Matrix.uniformizedChain (Q (clockArrivalReal (m + 1) ξ)) Λ :=
      Measurable.of_eval_matrix _ fun _ _ ↦
        measurable_const.add (measurable_const.mul ((hQ.comp hm_arr).eval_matrix))
    refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
    simp only [chainMatrixProd, Matrix.mul_apply]
    exact Finset.measurable_sum _ fun _ _ ↦
      ((measurable_chainMatrixProd hQ Λ m).eval_matrix).mul hm_B.eval_matrix

private noncomputable def clockStageMatrix (Q : ℝ → Matrix S S ℝ) (Λ : ℝ) (m : ℕ) (t : ℝ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦ ∫ ξ in clockCountEvent m t, chainMatrixProd Q Λ m ξ i j ∂jumpClockMeasure Λ

private lemma prefix_factors_clock {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q) (Λ : ℝ) :
    ∀ m : ℕ, ∃ (F : (↥({k : ℕ | k < m}) → ℝ) → Matrix S S ℝ × ℝ),
      Measurable F ∧
      ∀ ξ : ℕ → ℝ, (chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ) =
        F (Set.domRestrict {k | k < m} ξ)
  | 0 => ⟨fun _ ↦ (1, 0), measurable_const,
      fun ξ ↦ by simp [chainMatrixProd, clockArrivalReal]⟩
  | m + 1 => by
    obtain ⟨F, hF_m, hF_eq⟩ := prefix_factors_clock hQ Λ m
    let proj : (↥({k : ℕ | k < m + 1}) → ℝ) → (↥({k : ℕ | k < m}) → ℝ) :=
      fun w r ↦ w ⟨r.val, Nat.lt_succ_of_lt r.property⟩
    let gapAt : (↥({k : ℕ | k < m + 1}) → ℝ) → ℝ := fun w ↦
      let x := w ⟨m, Nat.lt_succ_self m⟩
      ((if 0 < x then Real.toNNReal x else 1 : ℝ≥0) : ℝ)
    have hgapAt : Measurable gapAt :=
      (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
        (measurable_pi_apply _).real_toNNReal measurable_const).coe_nnreal_real
    let Fp := fun w ↦ F (proj w)
    have hFp : Measurable Fp := hF_m.comp (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    let t1_fn := fun w ↦ (Fp w).2 + gapAt w
    have ht1 : Measurable t1_fn := (measurable_snd.comp hFp).add hgapAt
    have hB : Measurable fun w ↦ Matrix.uniformizedChain (Q (t1_fn w)) Λ :=
      Measurable.of_eval_matrix _ fun _ _ ↦
        measurable_const.add (measurable_const.mul ((hQ.comp ht1).eval_matrix))
    have hprodM : Measurable fun w ↦ (Fp w).1 * Matrix.uniformizedChain (Q (t1_fn w)) Λ := by
      refine Measurable.of_eval_matrix _ fun _ _ ↦ ?_
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun _ _ ↦
        ((measurable_fst.comp hFp).eval_matrix).mul hB.eval_matrix
    refine ⟨fun w ↦ ((Fp w).1 * Matrix.uniformizedChain (Q (t1_fn w)) Λ, t1_fn w),
      hprodM.prodMk ht1, fun ξ ↦ ?_⟩
    have hprev := hF_eq ξ
    have hdom : proj (Set.domRestrict {k | k < m + 1} ξ) = Set.domRestrict {k | k < m} ξ := rfl
    have hfst : (Fp (Set.domRestrict {k | k < m + 1} ξ)).1 = chainMatrixProd Q Λ m ξ := by
      change (F (proj (Set.domRestrict {k | k < m + 1} ξ))).1 = _; rw [hdom, ← hprev]
    have hsnd : t1_fn (Set.domRestrict {k | k < m + 1} ξ) = clockArrivalReal (m + 1) ξ := by
      have h2 : (Fp (Set.domRestrict {k | k < m + 1} ξ)).2 = clockArrivalReal m ξ := by
        change (F (proj (Set.domRestrict {k | k < m + 1} ξ))).2 = _; rw [hdom, ← hprev]
      dsimp [t1_fn, gapAt]; rw [h2, clockArrivalReal_succ]; rfl
    refine Prod.ext ?_ hsnd.symm
    change chainMatrixProd Q Λ m ξ * Matrix.uniformizedChain (Q (clockArrivalReal (m + 1) ξ)) Λ =
      (Fp (Set.domRestrict {k | k < m + 1} ξ)).1 *
        Matrix.uniformizedChain (Q (t1_fn (Set.domRestrict {k | k < m + 1} ξ))) Λ
    rw [hfst, hsnd]

private lemma indepFun_chainMatrixProd_clockGap {Q : ℝ → Matrix S S ℝ} (hQ : Measurable Q)
    (Λ : ℝ) (m : ℕ) :
    IndepFun (fun ξ ↦ (chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ))
      (fun ξ ↦ (clockGap m ξ : ℝ)) (jumpClockMeasure Λ) := by
  obtain ⟨F, hF_m, hF_eq⟩ := prefix_factors_clock hQ Λ m
  have hExpProb : IsProbabilityMeasure (expMeasure (if 0 < Λ then Λ else 1)) :=
    isProbabilityMeasure_expMeasure (by split_ifs with h <;> [exact h; exact zero_lt_one])
  exact (indepFun_prefix_coord_infinitePi (expMeasure (if 0 < Λ then Λ else 1)) m hF_m hF_eq).comp
    measurable_id ((Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_real_toNNReal measurable_const).coe_nnreal_real)

private lemma integral_indep_expMeasure {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → α} {G : Ω → ℝ} {Λ : ℝ} (hΛ : 0 < Λ)
    (hmZ : Measurable Z) (hmG : Measurable G) (hind : IndepFun Z G μ)
    (hG : HasLaw G (expMeasure (Real.toNNReal Λ)) μ)
    {φ : α × ℝ → ℝ} (hmφ : Measurable φ) {C : ℝ} (hbdd : ∀ p, ‖φ p‖ ≤ C) :
    ∫ ω, φ (Z ω, G ω) ∂μ = ∫ ω, (∫ y, φ (Z ω, y) ∂expMeasure Λ) ∂μ := by
  have hG' : HasLaw G (expMeasure Λ) μ := by simpa [Real.coe_toNNReal Λ hΛ.le] using hG
  have _ : IsProbabilityMeasure (expMeasure Λ) := isProbabilityMeasure_expMeasure hΛ
  have _ : IsProbabilityMeasure (μ.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).mpr inferInstance
  have hmap : μ.map (fun ω ↦ (Z ω, G ω)) = (μ.map Z).prod (expMeasure Λ) := by
    rw [hind.map_prod_eq_prod_map_map hmZ.aemeasurable hmG.aemeasurable, hG'.map_eq]
  have hint_prod : Integrable φ ((μ.map Z).prod (expMeasure Λ)) :=
    (integrable_const C).mono' hmφ.aestronglyMeasurable (Eventually.of_forall hbdd)
  have h1 : ∫ ω, φ (Z ω, G ω) ∂μ = ∫ p, φ p ∂((μ.map Z).prod (expMeasure Λ)) := by
    rw [← hmap, integral_map (hmZ.prodMk hmG).aemeasurable hmφ.aestronglyMeasurable]
  rw [h1, integral_prod φ hint_prod,
    integral_map hmZ.aemeasurable hmφ.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]

private lemma clockStageMatrix_eq_reduced {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) (m : ℕ) (t : ℝ) (i j : S) :
    clockStageMatrix Q Λ m t i j =
      ∫ ξ, (if clockArrivalReal m ξ ≤ t then
        Real.exp (-(Λ * (t - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i j else 0)
        ∂jumpClockMeasure Λ := by
  let clamp01 : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  let φ : (Matrix S S ℝ × ℝ) × ℝ → ℝ := fun p ↦
    if p.1.2 ≤ t ∧ t < p.1.2 + p.2 then clamp01 (p.1.1 i j) else 0
  have hmφ : Measurable φ :=
    Measurable.ite ((measurableSet_le (measurable_snd.comp measurable_fst) measurable_const).inter
      (measurableSet_lt measurable_const ((measurable_snd.comp measurable_fst).add measurable_snd)))
      ((measurable_const.max (measurable_const.min measurable_id)).comp
        ((measurable_fst.comp measurable_fst).eval_matrix)) measurable_const
  have hφ_bdd (p : (Matrix S S ℝ × ℝ) × ℝ) : ‖φ p‖ ≤ 1 := by
    change |φ p| ≤ 1; dsimp [φ]; split_ifs
    · dsimp [clamp01]; rw [abs_of_nonneg (le_max_left 0 _)]
      exact max_le zero_le_one (min_le_left 1 _)
    · simp
  have hmZ : Measurable fun ξ : ℕ → ℝ ↦ (chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ) :=
    (measurable_chainMatrixProd ha.measurable Λ m).prodMk
      (TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real
  have hlhs : clockStageMatrix Q Λ m t i j =
      ∫ ξ, φ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), (clockGap m ξ : ℝ))
        ∂jumpClockMeasure Λ := by
    dsimp [clockStageMatrix]; rw [← integral_indicator (measurableSet_clockCountEvent m t)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hmem := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i j
    have hc : clamp01 (chainMatrixProd Q Λ m ξ i j) = chainMatrixProd Q Λ m ξ i j := by
      dsimp [clamp01]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
    by_cases hE : ξ ∈ clockCountEvent m t
    · have hE' : clockArrivalReal m ξ ≤ t ∧ t < clockArrivalReal m ξ + (clockGap m ξ : ℝ) := by
        simpa [clockCountEvent, clockArrivalReal_succ] using hE
      simp [Set.indicator_of_mem hE, φ, hE', hc]
    · have hE' : ¬ (clockArrivalReal m ξ ≤ t ∧
          t < clockArrivalReal m ξ + (clockGap m ξ : ℝ)) := by
        simpa [clockCountEvent, clockArrivalReal_succ] using hE
      simp [Set.indicator_of_notMem hE, φ, hE']
  rw [hlhs, integral_indep_expMeasure hΛ hmZ (measurable_clockGap m).coe_nnreal_real
    (indepFun_chainMatrixProd_clockGap ha.measurable Λ m) (hasLaw_clockGap hΛ m) hmφ hφ_bdd]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hmem := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i j
  have hc : clamp01 (chainMatrixProd Q Λ m ξ i j) = chainMatrixProd Q Λ m ξ i j := by
    dsimp [clamp01]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
  by_cases hle : clockArrivalReal m ξ ≤ t
  · have hfn : (fun y : ℝ ↦ φ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y)) =
        (Ioi (t - clockArrivalReal m ξ)).indicator (fun _ ↦ chainMatrixProd Q Λ m ξ i j) := by
      ext y; dsimp [φ]
      by_cases hy : t - clockArrivalReal m ξ < y
      · rw [ite_eq_left ⟨hle, by linarith⟩, Set.indicator_of_mem hy, hc]
      · rw [ite_eq_right (fun h ↦ hy (by linarith [h.2])), Set.indicator_of_notMem hy]
    have _ : IsProbabilityMeasure (expMeasure Λ) := isProbabilityMeasure_expMeasure hΛ
    have hint_lhs : (∫ y, φ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y) ∂expMeasure Λ) =
        Real.exp (-(Λ * (t - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i j := by
      rw [hfn, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
        TauCeti.Probability.measureReal_Ioi_expMeasure hΛ, ite_eq_left (sub_nonneg.mpr hle)]
    exact hint_lhs.trans (ite_eq_left hle).symm
  · have hzero : ∀ y : ℝ, φ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y) = 0 :=
      fun y ↦ by dsimp [φ]; exact ite_eq_right fun h ↦ hle h.1
    have hint_lhs : (∫ y, φ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y) ∂expMeasure Λ) =
        0 := by simp [hzero]
    exact hint_lhs.trans (ite_eq_right hle).symm

private lemma clockStageMatrix_zero {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) {t : ℝ} (ht : 0 ≤ t) :
    clockStageMatrix Q Λ 0 t = Real.exp (-(Λ * t)) • (1 : Matrix S S ℝ) := by
  ext i j; rw [clockStageMatrix_eq_reduced ha hΛ hbdd 0 t i j]
  simp [clockArrivalReal, ht, chainMatrixProd, Matrix.smul_apply, smul_eq_mul]

private lemma clockStageMatrix_succ {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    clockStageMatrix Q Λ (m + 1) t =
      Matrix.matrixIntervalIntegral
        (fun u ↦ (Λ * Real.exp (-(Λ * (t - u)))) •
          (clockStageMatrix Q Λ m u * Matrix.uniformizedChain (Q u) Λ)) 0 t := by
  ext i j
  rw [Matrix.matrixIntervalIntegral_apply, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, clockStageMatrix_eq_reduced ha hΛ hbdd (m + 1) t i j]
  let clamp01 : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_abs (x : ℝ) : |clamp01 x| ≤ 1 := by
    dsimp [clamp01]; rw [abs_of_nonneg (le_max_left 0 _)]
    exact max_le zero_le_one (min_le_left 1 x)
  let B_clamped (u : ℝ) (k l : S) : ℝ :=
    if 0 ≤ u then Matrix.uniformizedChain (Q u) Λ k l else 0
  have hB_meas (k l : S) : Measurable (fun u ↦ B_clamped u k l) :=
    Measurable.ite measurableSet_Ici
      (measurable_const.add (measurable_const.mul ha.measurable.eval_matrix)) measurable_const
  have hB_bdd (u : ℝ) (k l : S) : |B_clamped u k l| ≤ 1 := by
    dsimp [B_clamped]; split_ifs with hu
    · have hst := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator hu) hΛ
        (hbdd u hu)
      rw [abs_of_nonneg (hst.nonneg k l)]
      exact (Finset.single_le_sum (fun r _ ↦ hst.nonneg k r) (Finset.mem_univ l)).trans_eq
        (hst.row_sum k)
    · simp
  let ψ : (Matrix S S ℝ × ℝ) × ℝ → ℝ := fun p ↦
    if 0 < p.2 ∧ max 0 p.1.2 + p.2 ≤ t then
      Real.exp (-(Λ * (t - (max 0 p.1.2 + p.2)))) *
        ∑ k : S, clamp01 (p.1.1 i k) * B_clamped (max 0 p.1.2 + p.2) k j
    else 0
  have hmψ : Measurable ψ := by
    have hu : Measurable fun p : (Matrix S S ℝ × ℝ) × ℝ ↦ max 0 p.1.2 + p.2 :=
      (measurable_const.max (measurable_snd.comp measurable_fst)).add measurable_snd
    exact Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le hu measurable_const))
      ((Real.continuous_exp.measurable.comp ((measurable_const.mul
        (measurable_const.sub hu)).neg)).mul (Finset.measurable_sum _ fun k _ ↦
        ((measurable_const.max (measurable_const.min measurable_id)).comp
          ((measurable_fst.comp measurable_fst).eval_matrix)).mul ((hB_meas k j).comp hu)))
      measurable_const
  have hψ_bdd (p : (Matrix S S ℝ × ℝ) × ℝ) : ‖ψ p‖ ≤ (Fintype.card S : ℝ) := by
    change |ψ p| ≤ (Fintype.card S : ℝ); dsimp [ψ]; split_ifs with hp
    · have hexp_le : Real.exp (-(Λ * (t - (max 0 p.1.2 + p.2)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hp.2])
      have hsum_le : |∑ k : S, clamp01 (p.1.1 i k) * B_clamped (max 0 p.1.2 + p.2) k j| ≤
          (Fintype.card S : ℝ) := by
        calc |∑ k : S, clamp01 (p.1.1 i k) * B_clamped (max 0 p.1.2 + p.2) k j|
          _ ≤ ∑ k : S, |clamp01 (p.1.1 i k)| * |B_clamped (max 0 p.1.2 + p.2) k j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
          _ ≤ ∑ _k : S, (1 : ℝ) * 1 := Finset.sum_le_sum fun k _ ↦
              mul_le_mul (hclamp_abs _) (hB_bdd _ k j) (abs_nonneg _) zero_le_one
          _ = (Fintype.card S : ℝ) := by simp
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul hexp_le hsum_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · simp
  have hmZ : Measurable fun ξ : ℕ → ℝ ↦ (chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ) :=
    (measurable_chainMatrixProd ha.measurable Λ m).prodMk
      (TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real
  have hlhs_eq : (∫ ξ, (if clockArrivalReal (m + 1) ξ ≤ t then
      Real.exp (-(Λ * (t - clockArrivalReal (m + 1) ξ))) *
        chainMatrixProd Q Λ (m + 1) ξ i j else 0) ∂jumpClockMeasure Λ) =
      ∫ ξ, ψ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), (clockGap m ξ : ℝ))
        ∂jumpClockMeasure Λ := by
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    have hs0 : max 0 (clockArrivalReal m ξ) = clockArrivalReal m ξ :=
      max_eq_right (clockArrivalReal_nonneg m ξ)
    have hg_pos : 0 < (clockGap m ξ : ℝ) := by exact_mod_cast jumpGap_pos m (ξ, fun _ ↦ 0)
    have hu_eq : max 0 (clockArrivalReal m ξ) + (clockGap m ξ : ℝ) =
        clockArrivalReal (m + 1) ξ := by rw [hs0, ← clockArrivalReal_succ]
    dsimp [ψ]; rw [hu_eq]
    by_cases hle : clockArrivalReal (m + 1) ξ ≤ t
    · rw [ite_eq_left hle, ite_eq_left ⟨hg_pos, hle⟩]
      congr 1; simp only [chainMatrixProd, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmem := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i k
      have hc : clamp01 (chainMatrixProd Q Λ m ξ i k) = chainMatrixProd Q Λ m ξ i k := by
        dsimp [clamp01]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
      rw [hc]; dsimp [B_clamped]; rw [ite_eq_left (clockArrivalReal_nonneg (m + 1) ξ)]
    · rw [ite_eq_right hle, ite_eq_right fun h ↦ hle h.2]
  rw [hlhs_eq, integral_indep_expMeasure hΛ hmZ (measurable_clockGap m).coe_nnreal_real
    (indepFun_chainMatrixProd_clockGap ha.measurable Λ m) (hasLaw_clockGap hΛ m) hmψ hψ_bdd]
  let F_kern : (ℕ → ℝ) × ℝ → ℝ := fun q ↦
    if clockArrivalReal m q.1 ≤ q.2 ∧ q.2 ≤ t then
      (Λ * Real.exp (-(Λ * (t - q.2)))) *
        (Real.exp (-(Λ * (q.2 - clockArrivalReal m q.1))) *
          ∑ k : S, chainMatrixProd Q Λ m q.1 i k * Matrix.uniformizedChain (Q q.2) Λ k j)
    else 0
  have hshift (ξ : ℕ → ℝ) :
      (∫ y, ψ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y) ∂expMeasure Λ) =
        ∫ u in Icc 0 t, F_kern (ξ, u) := by
    rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hΛ]
    set s := clockArrivalReal m ξ
    have hs0 : 0 ≤ s := clockArrivalReal_nonneg m ξ
    have hs_max : max 0 s = s := max_eq_right hs0
    have hclamp_row (k : S) :
        clamp01 (chainMatrixProd Q Λ m ξ i k) = chainMatrixProd Q Λ m ξ i k := by
      have hmem := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i k
      dsimp [clamp01]; rw [min_eq_right hmem.2, max_eq_right hmem.1]
    rcases le_or_gt t s with hts | hst
    · have hl0 : (∫ x in Ioi (0 : ℝ), (Λ * Real.exp (-(Λ * x))) •
          ψ ((chainMatrixProd Q Λ m ξ, s), x)) = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        have hψ0 : ψ ((chainMatrixProd Q Λ m ξ, s), x) = 0 := by
          dsimp [ψ]; exact ite_eq_right fun h ↦ by linarith [mem_Ioi.mp hx, hs_max, h.2]
        rw [hψ0, smul_zero]
      have hr0 : (∫ u in Icc 0 t, F_kern (ξ, u)) = 0 := by
        have hae_ne : ∀ᵐ u ∂volume.restrict (Icc 0 t), u ≠ s := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [show ∀ᵐ u : ℝ, u ≠ s by simp [ae_iff, measure_singleton]] with u hu _
          exact hu
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae_ne, ae_restrict_mem measurableSet_Icc] with u hus hu
        dsimp [F_kern]; change (if s ≤ u ∧ u ≤ t then _ else 0) = 0
        exact ite_eq_right fun h ↦ not_le.mpr (lt_of_le_of_ne (hu.2.trans hts) hus) h.1
      rw [hl0, hr0]
    · have hl_ioc : (∫ x in Ioi (0 : ℝ), (Λ * Real.exp (-(Λ * x))) •
          ψ ((chainMatrixProd Q Λ m ξ, s), x)) =
          ∫ x in (0 : ℝ)..(t - s), (Λ * Real.exp (-(Λ * x))) *
            (Real.exp (-(Λ * (t - (s + x)))) *
              ∑ k : S, chainMatrixProd Q Λ m ξ i k *
                Matrix.uniformizedChain (Q (s + x)) Λ k j) := by
        rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le),
          ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ Ioc (0 : ℝ) (t - s)
        · rw [Set.indicator_of_mem hx.1, Set.indicator_of_mem hx]
          dsimp [ψ, smul_eq_mul]
          rw [hs_max, ite_eq_left ⟨hx.1, by linarith [hx.2]⟩]
          simp only [hclamp_row, B_clamped, ite_eq_left (by linarith [hx.1] : 0 ≤ s + x)]
        · rw [Set.indicator_of_notMem hx]
          by_cases hx_pos : 0 < x
          · rw [Set.indicator_of_mem hx_pos]
            have hψ0 : ψ ((chainMatrixProd Q Λ m ξ, s), x) = 0 := by
              dsimp [ψ]; rw [hs_max]
              exact ite_eq_right fun h ↦ hx ⟨hx_pos, by linarith [h.2]⟩
            rw [hψ0, smul_zero]
          · rw [Set.indicator_of_notMem hx_pos]
      have hcomp_sub := intervalIntegral.integral_comp_sub_right
        (fun x : ℝ ↦ (Λ * Real.exp (-(Λ * x))) *
          (Real.exp (-(Λ * (t - (s + x)))) *
            ∑ k : S, chainMatrixProd Q Λ m ξ i k *
              Matrix.uniformizedChain (Q (s + x)) Λ k j)) s (a := s) (b := t)
      rw [sub_self] at hcomp_sub
      rw [hl_ioc, ← hcomp_sub, intervalIntegral.integral_of_le hst.le,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u : ℝ, u ≠ s by simp [ae_iff, measure_singleton]] with u hus
      by_cases hu_mem : u ∈ Ioc s t
      · rw [Set.indicator_of_mem hu_mem, Set.indicator_of_mem (show u ∈ Icc 0 t from
          ⟨hs0.trans hu_mem.1.le, hu_mem.2⟩)]
        dsimp [F_kern]; change _ = if s ≤ u ∧ u ≤ t then _ else 0
        rw [ite_eq_left ⟨hu_mem.1.le, hu_mem.2⟩, show s + (u - s) = u by ring]; ring
      · rw [Set.indicator_of_notMem hu_mem]
        by_cases hu_icc : u ∈ Icc 0 t
        · rw [Set.indicator_of_mem hu_icc]
          dsimp [F_kern]; change 0 = if s ≤ u ∧ u ≤ t then _ else 0
          rw [ite_eq_right fun hsu ↦ hu_mem ⟨lt_of_le_of_ne hsu.1 hus.symm, hsu.2⟩]
        · rw [Set.indicator_of_notMem hu_icc]
  let ν_t : Measure ℝ := volume.restrict (Icc 0 t)
  have _ : IsFiniteMeasure ν_t := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hmF : Measurable F_kern := by
    have hm_arr : Measurable fun q : (ℕ → ℝ) × ℝ ↦ clockArrivalReal m q.1 :=
      ((TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real).comp
        measurable_fst
    exact Measurable.ite ((measurableSet_le hm_arr measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const))
      ((measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (measurable_const.sub measurable_snd)).neg))).mul
        ((Real.continuous_exp.measurable.comp
          ((measurable_const.mul (measurable_snd.sub hm_arr)).neg)).mul
          (Finset.measurable_sum _ fun k _ ↦
            (((measurable_chainMatrixProd ha.measurable Λ m).eval_matrix).comp measurable_fst).mul
            (measurable_const.add (measurable_const.mul
              ((ha.measurable.comp measurable_snd).eval_matrix))))))
      measurable_const
  have hF_bdd (q : (ℕ → ℝ) × ℝ) : ‖F_kern q‖ ≤ Λ * (Fintype.card S : ℝ) := by
    change |F_kern q| ≤ Λ * (Fintype.card S : ℝ); dsimp [F_kern]; split_ifs with hq
    · have hq0 : 0 ≤ q.2 := (clockArrivalReal_nonneg m q.1).trans hq.1
      have hstB := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator hq0) hΛ
        (hbdd q.2 hq0)
      have he1 : Real.exp (-(Λ * (t - q.2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hq.2])
      have he2 : Real.exp (-(Λ * (q.2 - clockArrivalReal m q.1))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hq.1])
      have hsum_nn : 0 ≤ ∑ k : S, chainMatrixProd Q Λ m q.1 i k *
          Matrix.uniformizedChain (Q q.2) Λ k j :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (chainMatrixProd_apply_mem_Icc ha hΛ hbdd m q.1 i k).1 (hstB.nonneg k j)
      have hsum_le : (∑ k : S, chainMatrixProd Q Λ m q.1 i k *
          Matrix.uniformizedChain (Q q.2) Λ k j) ≤ (Fintype.card S : ℝ) := by
        calc ∑ k : S, chainMatrixProd Q Λ m q.1 i k * Matrix.uniformizedChain (Q q.2) Λ k j
          _ ≤ ∑ _k : S, (1 : ℝ) * 1 := Finset.sum_le_sum fun k _ ↦ mul_le_mul
              (chainMatrixProd_apply_mem_Icc ha hΛ hbdd m q.1 i k).2
              ((Finset.single_le_sum (fun r _ ↦ hstB.nonneg k r) (Finset.mem_univ j)).trans_eq
                (hstB.row_sum k)) (hstB.nonneg k j) zero_le_one
          _ = (Fintype.card S : ℝ) := by simp
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hΛ.le (Real.exp_pos _).le)
        (mul_nonneg (Real.exp_pos _).le hsum_nn))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left he1 hΛ.le)
        (mul_le_mul he2 hsum_le hsum_nn zero_le_one)
        (mul_nonneg (Real.exp_pos _).le hsum_nn) (mul_nonneg hΛ.le zero_le_one)).trans_eq (by ring)
    · rw [abs_zero]; positivity
  have hint_F : Integrable F_kern ((jumpClockMeasure Λ).prod ν_t) :=
    (integrable_const (Λ * (Fintype.card S : ℝ))).mono' hmF.aestronglyMeasurable
      (Eventually.of_forall hF_bdd)
  have hswap_rev :
      (∫ ξ : ℕ → ℝ, (∫ u : ℝ in Icc (0 : ℝ) t, F_kern (ξ, u)) ∂jumpClockMeasure Λ) =
      ∫ u : ℝ in Icc (0 : ℝ) t, (∫ ξ : ℕ → ℝ, F_kern (ξ, u) ∂jumpClockMeasure Λ) := by
    change (∫ ξ : ℕ → ℝ, (∫ u : ℝ, F_kern (ξ, u) ∂ν_t) ∂jumpClockMeasure Λ) =
      ∫ u : ℝ, (∫ ξ : ℕ → ℝ, F_kern (ξ, u) ∂jumpClockMeasure Λ) ∂ν_t
    exact (integral_prod F_kern hint_F).symm.trans (integral_prod_symm F_kern hint_F)
  have hleft : (∫ ξ, ∫ y, ψ ((chainMatrixProd Q Λ m ξ, clockArrivalReal m ξ), y) ∂expMeasure Λ
        ∂jumpClockMeasure Λ) =
      ∫ u : ℝ in Icc (0 : ℝ) t, (∫ ξ : ℕ → ℝ, F_kern (ξ, u) ∂jumpClockMeasure Λ) := by
    rw [integral_congr_ae (Eventually.of_forall hshift), hswap_rev]
  refine hleft.trans (setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_)
  have hinner_eq (ξ : ℕ → ℝ) : F_kern (ξ, u) =
      (Λ * Real.exp (-(Λ * (t - u)))) * ∑ k : S,
        (if clockArrivalReal m ξ ≤ u then
          Real.exp (-(Λ * (u - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i k else 0) *
          Matrix.uniformizedChain (Q u) Λ k j := by
    dsimp [F_kern]
    by_cases hle : clockArrivalReal m ξ ≤ u
    · rw [ite_eq_left ⟨hle, hu.2⟩]; simp only [ite_eq_left hle, Finset.mul_sum, mul_assoc]
    · rw [ite_eq_right fun h ↦ hle h.1]; simp [ite_eq_right hle]
  simp_rw [hinner_eq]; rw [integral_const_mul]
  have hint_term (k : S) : Integrable (fun ξ : ℕ → ℝ ↦
      (if clockArrivalReal m ξ ≤ u then
        Real.exp (-(Λ * (u - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i k else 0) *
        Matrix.uniformizedChain (Q u) Λ k j) (jumpClockMeasure Λ) := by
    have hm_t : Measurable fun ξ : ℕ → ℝ ↦
        (if clockArrivalReal m ξ ≤ u then
          Real.exp (-(Λ * (u - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i k else 0) *
          Matrix.uniformizedChain (Q u) Λ k j :=
      (Measurable.ite (measurableSet_le
          (TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real
          measurable_const)
        ((Real.continuous_exp.measurable.comp ((measurable_const.mul (measurable_const.sub
          (TauCeti.Probability.measurable_arrival measurable_clockGap m).coe_nnreal_real)).neg)).mul
          (measurable_chainMatrixProd ha.measurable Λ m).eval_matrix)
        measurable_const).mul measurable_const
    refine (integrable_const |Matrix.uniformizedChain (Q u) Λ k j|).mono' hm_t.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    change |_ * Matrix.uniformizedChain (Q u) Λ k j| ≤ _; rw [abs_mul]
    split_ifs with hle
    · have he : Real.exp (-(Λ * (u - clockArrivalReal m ξ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hle])
      have hp := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i k
      rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hp.1)]
      have h1 : Real.exp (-(Λ * (u - clockArrivalReal m ξ))) * chainMatrixProd Q Λ m ξ i k ≤ 1 :=
        (mul_le_mul he hp.2 hp.1 zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
    · simp
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint_term k]
  change (Λ * Real.exp (-(Λ * (t - u)))) * _ =
    (Λ * Real.exp (-(Λ * (t - u)))) * ∑ k : S, clockStageMatrix Q Λ m u i k *
      Matrix.uniformizedChain (Q u) Λ k j
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_mul_const, ← clockStageMatrix_eq_reduced ha hΛ hbdd m u i k]

private lemma clockStageMatrix_apply_mem_Icc {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (m : ℕ) {t : ℝ} (ht : 0 ≤ t) (i j : S) :
    0 ≤ clockStageMatrix Q Λ m t i j ∧
      clockStageMatrix Q Λ m t i j ≤ Real.exp (-(Λ * t)) * (Λ * t) ^ m / m.factorial := by
  dsimp [clockStageMatrix]
  have hnn : 0 ≤ ∫ ξ in clockCountEvent m t, chainMatrixProd Q Λ m ξ i j ∂jumpClockMeasure Λ :=
    setIntegral_nonneg (measurableSet_clockCountEvent m t) fun ξ _ ↦
      (chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i j).1
  have hint_prod : IntegrableOn (fun ξ ↦ chainMatrixProd Q Λ m ξ i j)
      (clockCountEvent m t) (jumpClockMeasure Λ) :=
    (integrable_const (1 : ℝ)).mono'
      (measurable_chainMatrixProd ha.measurable Λ m).eval_matrix.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ by
        have hp := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i j
        rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2)
  have hle_meas :
      (∫ ξ in clockCountEvent m t, chainMatrixProd Q Λ m ξ i j ∂jumpClockMeasure Λ) ≤
      (jumpClockMeasure Λ).real (clockCountEvent m t) :=
    (setIntegral_mono hint_prod integrableOn_const fun ξ ↦
      (chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i j).2).trans_eq (by simp)
  have hae_ev : clockCountEvent m t =ᵐ[jumpClockMeasure Λ]
      {ξ | TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ = m} := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (iIndepFun_clockGap Λ) (hasLaw_clockGap hΛ)] with ξ hξ
    change clockArrivalReal m ξ ≤ t ∧ t < clockArrivalReal (m + 1) ξ ↔
      TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ = m
    rw [TauCeti.Probability.renewalCountNat_eq_iff hξ]; dsimp [clockArrivalReal]
    rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht]
  have hpois := TauCeti.Probability.measureReal_renewalCountNat_eq_of_expMeasure
    (iIndepFun_clockGap Λ) (hasLaw_clockGap hΛ) (Real.toNNReal t) m
  rw [Real.coe_toNNReal Λ hΛ.le, Real.coe_toNNReal t ht] at hpois
  exact ⟨hnn, hle_meas.trans_eq ((measureReal_congr hae_ev).trans hpois)⟩

private lemma jumpChainMeasure_real_eq_tsum_clockStageMatrix {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (i₀ j : S) {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      ∑' m : ℕ, clockStageMatrix Q Λ m t i₀ j := by
  have hm_ev := measurableSet_inhomogeneousJumpChain_eq ha.measurable Λ i₀ t j
  have hprod : jumpChainMeasure Λ {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      ∫⁻ ξ, jumpUnifSeqMeasure {u | inhomogeneousJumpChain Q Λ i₀ t (ξ, u) = j}
        ∂jumpClockMeasure Λ := by
    rw [jumpChainMeasure_eq_prod]; exact Measure.prod_apply hm_ev
  have hslice (ξ : ℕ → ℝ) :
      jumpUnifSeqMeasure {u | inhomogeneousJumpChain Q Λ i₀ t (ξ, u) = j} =
        ENNReal.ofReal
          (chainMatrixProd Q Λ (TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ)
            ξ i₀ j) := by
    set m := TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ
    rw [show {u : ℕ → unitInterval | inhomogeneousJumpChain Q Λ i₀ t (ξ, u) = j} =
        {u | jumpChainStep Q Λ i₀ m (ξ, u) = j} by
      ext u; simp [inhomogeneousJumpChain_def, renewalCountNat_jumpGap_eq_clock, m],
      ← ofReal_measureReal, unifSeqMeasure_real_jumpChainStep_eq ha hΛ hbdd i₀ ξ m j]
  let indStage : ℕ → (ℕ → ℝ) → ℝ≥0∞ := fun m ↦
    (clockCountEvent m t).indicator fun ξ ↦ ENNReal.ofReal (chainMatrixProd Q Λ m ξ i₀ j)
  have hindStage_m (m : ℕ) : Measurable (indStage m) :=
    ((ENNReal.measurable_ofReal.comp
      (measurable_chainMatrixProd ha.measurable Λ m).eval_matrix).indicator
      (measurableSet_clockCountEvent m t))
  have hae_sum : ∀ᵐ ξ ∂jumpClockMeasure Λ,
      ENNReal.ofReal
        (chainMatrixProd Q Λ (TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ)
          ξ i₀ j) = ∑' m : ℕ, indStage m ξ := by
    filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop_of_expMeasure
      (iIndepFun_clockGap Λ) (hasLaw_clockGap hΛ)] with ξ hξ
    set m₀ := TauCeti.Probability.renewalCountNat clockGap (Real.toNNReal t) ξ
    have hm₀_mem : ξ ∈ clockCountEvent m₀ t := by
      have h := (TauCeti.Probability.renewalCountNat_eq_iff hξ).mp (rfl : m₀ = m₀)
      rw [clockCountEvent, mem_ofPred_eq, clockArrivalReal, clockArrivalReal,
        ← Real.coe_toNNReal t ht]
      exact ⟨NNReal.coe_le_coe.mpr h.1, NNReal.coe_lt_coe.mpr h.2⟩
    rw [tsum_eq_single m₀]
    · dsimp [indStage]; rw [Set.indicator_of_mem hm₀_mem]
    · intro m hne
      have hnot : ξ ∉ clockCountEvent m t := fun hm ↦ hne <| by
        have h' : TauCeti.Probability.arrival clockGap m ξ ≤ Real.toNNReal t ∧
            Real.toNNReal t < TauCeti.Probability.arrival clockGap (m + 1) ξ := by
          rw [← NNReal.coe_le_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht]; exact hm
        exact ((TauCeti.Probability.renewalCountNat_eq_iff hξ).mpr h').symm
      dsimp [indStage]; rw [Set.indicator_of_notMem hnot]
  have hterm_eq (m : ℕ) :
      ∫⁻ ξ, indStage m ξ ∂jumpClockMeasure Λ =
        ENNReal.ofReal (clockStageMatrix Q Λ m t i₀ j) := by
    dsimp [indStage]; rw [lintegral_indicator (measurableSet_clockCountEvent m t)]
    have hint : IntegrableOn (fun ξ ↦ chainMatrixProd Q Λ m ξ i₀ j)
        (clockCountEvent m t) (jumpClockMeasure Λ) :=
      (integrable_const (1 : ℝ)).mono'
        (measurable_chainMatrixProd ha.measurable Λ m).eval_matrix.aestronglyMeasurable
        (Eventually.of_forall fun ξ ↦ by
          have hp := chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i₀ j
          rw [Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2)
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun ξ ↦ (chainMatrixProd_apply_mem_Icc ha hΛ hbdd m ξ i₀ j).1)).symm
  have hlin : jumpChainMeasure Λ {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      ∑' m : ℕ, ENNReal.ofReal (clockStageMatrix Q Λ m t i₀ j) := by
    rw [hprod]; simp_rw [hslice]
    rw [lintegral_congr_ae hae_sum, lintegral_tsum fun m ↦ (hindStage_m m).aemeasurable]
    simp_rw [hterm_eq]
  rw [measureReal_def, hlin, ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.ofReal_ne_top]
  exact tsum_congr fun m ↦ ENNReal.toReal_ofReal
    (clockStageMatrix_apply_mem_Icc ha hΛ hbdd m ht i₀ j).1

private lemma clockStageMatrix_scaled_bounds {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (i k : S) :
    0 ≤ Real.exp (Λ * s) * clockStageMatrix Q Λ m s i k ∧
      Real.exp (Λ * s) * clockStageMatrix Q Λ m s i k ≤ (Λ * s) ^ m / m.factorial := by
  have hq := clockStageMatrix_apply_mem_Icc ha hΛ hbdd m hs i k
  refine ⟨mul_nonneg (Real.exp_pos _).le hq.1, ?_⟩
  calc Real.exp (Λ * s) * clockStageMatrix Q Λ m s i k
    _ ≤ Real.exp (Λ * s) * (Real.exp (-(Λ * s)) * (Λ * s) ^ m / m.factorial) :=
        mul_le_mul_of_nonneg_left hq.2 (Real.exp_pos _).le
    _ = (Real.exp (Λ * s) * Real.exp (-(Λ * s))) * ((Λ * s) ^ m / m.factorial) := by ring
    _ = (Λ * s) ^ m / m.factorial := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

private lemma clockStageMatrix_scaled_succ {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (m : ℕ) {s : ℝ} (hs : 0 ≤ s) (i k : S) :
    Real.exp (Λ * s) * clockStageMatrix Q Λ (m + 1) s i k =
      ∫ u in (0 : ℝ)..s,
        Λ * ∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
          Matrix.uniformizedChain (Q u) Λ l k := by
  rw [clockStageMatrix_succ ha hΛ hbdd m hs, Matrix.matrixIntervalIntegral_apply,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hexp : Real.exp (Λ * s) * (Λ * Real.exp (-(Λ * (s - u)))) = Λ * Real.exp (Λ * u) := by
    have h1 : Real.exp (Λ * s) * Real.exp (-(Λ * (s - u))) = Real.exp (Λ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination Λ * h1
  change Real.exp (Λ * s) * ((Λ * Real.exp (-(Λ * (s - u)))) *
      ∑ l : S, clockStageMatrix Q Λ m u i l * Matrix.uniformizedChain (Q u) Λ l k) = _
  rw [← mul_assoc, hexp, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma continuousOn_clockStageMatrix_scaled {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ) (t : ℝ) (ht : 0 ≤ t) :
    ∀ (m : ℕ) (i k : S),
      ContinuousOn (fun s ↦ Real.exp (Λ * s) * clockStageMatrix Q Λ m s i k) (Icc 0 t)
  | 0, i, k => (continuousOn_const (c := (1 : Matrix S S ℝ) i k)).congr fun s hs ↦ by
      rw [clockStageMatrix_zero ha hΛ hbdd hs.1, Matrix.smul_apply, smul_eq_mul,
        ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  | m + 1, i, k => by
    have hm_int : IntegrableOn (fun u ↦
        Λ * ∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
          Matrix.uniformizedChain (Q u) Λ l k) (Icc 0 t) := by
      have hmeas_u : AEStronglyMeasurable (fun u ↦
          Λ * ∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
            Matrix.uniformizedChain (Q u) Λ l k) (volume.restrict (Icc 0 t)) := by
        refine AEStronglyMeasurable.const_mul ?_ Λ
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
          ((continuousOn_clockStageMatrix_scaled ha hΛ hbdd t ht m i l).aestronglyMeasurable
            measurableSet_Icc).mul (measurable_const.add
              (measurable_const.mul ha.measurable.eval_matrix)).aestronglyMeasurable
      refine (integrableOn_const (C := Λ * (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial))
        (hs := measure_Icc_lt_top.ne)).mono' hmeas_u ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      have hstB := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator hu.1) hΛ
        (hbdd u hu.1)
      have hsum_nn : 0 ≤ ∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
          Matrix.uniformizedChain (Q u) Λ l k :=
        Finset.sum_nonneg fun l _ ↦
          mul_nonneg (clockStageMatrix_scaled_bounds ha hΛ hbdd m hu.1 i l).1 (hstB.nonneg l k)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ.le hsum_nn)]
      have hle_sum : (∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
          Matrix.uniformizedChain (Q u) Λ l k) ≤
          (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial) := by
        calc ∑ l : S, (Real.exp (Λ * u) * clockStageMatrix Q Λ m u i l) *
              Matrix.uniformizedChain (Q u) Λ l k
          _ ≤ ∑ _l : S, ((Λ * t) ^ m / m.factorial) * 1 := Finset.sum_le_sum fun l _ ↦
              mul_le_mul ((clockStageMatrix_scaled_bounds ha hΛ hbdd m hu.1 i l).2.trans <|
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hΛ.le hu.1)
                  (mul_le_mul_of_nonneg_left hu.2 hΛ.le) m) (Nat.cast_nonneg _))
                ((Finset.single_le_sum (fun z _ ↦ hstB.nonneg l z) (Finset.mem_univ k)).trans_eq
                  (hstB.row_sum l)) (hstB.nonneg l k) (by positivity)
          _ = (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial) := by simp
      exact (mul_le_mul_of_nonneg_left hle_sum hΛ.le).trans_eq (by ring)
    have hac := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      hm_int).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
    exact (hac.continuousOn.mono (by rw [uIcc_of_le ht])).congr fun s hs ↦
      clockStageMatrix_scaled_succ ha hΛ hbdd m hs.1 i k

/-- **Forward Kolmogorov marginal law identification**: for any locally integrable Markov generator
`Q` whose departure rates on `[0, ∞)` are bounded above by `Λ > 0`, the time-`t` (`t ≥ 0`) marginal
distribution of `inhomogeneousJumpChain Q Λ i₀` under `jumpChainMeasure Λ` equals row `i₀` of
`Matrix.markovEvolution Q 0 t`. -/
theorem inhomogeneousJumpChain_prob_eq_markovEvolution {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (i₀ j : S) {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      Matrix.markovEvolution Q 0 t i₀ j := by
  let r : ℕ → ℝ → S → S → ℝ := fun m s i k ↦ Real.exp (Λ * s) * clockStageMatrix Q Λ m s i k
  let R : ℝ → S → S → ℝ := fun s i k ↦ ∑' m : ℕ, r m s i k
  have hr_cont := continuousOn_clockStageMatrix_scaled ha hΛ hbdd t ht
  have hr_zero {s : ℝ} (hs : 0 ≤ s) (i k : S) : r 0 s i k = (1 : Matrix S S ℝ) i k := by
    dsimp [r]; rw [clockStageMatrix_zero ha hΛ hbdd hs, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hR_cont (i k : S) : ContinuousOn (fun s ↦ R s i k) (Icc 0 t) :=
    continuousOn_tsum (fun m ↦ hr_cont m i k) (Real.summable_pow_div_factorial (Λ * t))
      fun m s hs ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (clockStageMatrix_scaled_bounds ha hΛ hbdd m hs.1 i k).1]
        exact (clockStageMatrix_scaled_bounds ha hΛ hbdd m hs.1 i k).2.trans <|
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hΛ.le hs.1)
            (mul_le_mul_of_nonneg_left hs.2 hΛ.le) m) (Nat.cast_nonneg _)
  have hR_sol (s : ℝ) (hs : s ∈ Icc 0 t) (i k : S) :
      R s i k = (1 : Matrix S S ℝ) i k +
        ∫ u in (0 : ℝ)..s, Λ * ∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k := by
    have hsum_r : Summable fun m : ℕ ↦ r m s i k :=
      Summable.of_nonneg_of_le (fun m ↦ (clockStageMatrix_scaled_bounds ha hΛ hbdd m hs.1 i k).1)
        (fun m ↦ (clockStageMatrix_scaled_bounds ha hΛ hbdd m hs.1 i k).2)
        (Real.summable_pow_div_factorial (Λ * s))
    have hshift_sum : R s i k = (1 : Matrix S S ℝ) i k + ∑' m : ℕ, r (m + 1) s i k := by
      dsimp [R]; rw [← hsum_r.sum_add_tsum_nat_add 1, Finset.sum_range_one, hr_zero hs.1 i k]
    rw [hshift_sum]; congr 1
    have hsucc : (fun m : ℕ ↦ r (m + 1) s i k) = fun m : ℕ ↦
        ∫ u in (0 : ℝ)..s,
          Λ * ∑ l : S, r m u i l * Matrix.uniformizedChain (Q u) Λ l k :=
      funext fun m ↦ clockStageMatrix_scaled_succ ha hΛ hbdd m hs.1 i k
    rw [hsucc]
    refine (intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0)
      (b := s)
      (F := fun m u ↦ Λ * ∑ l : S, r m u i l * Matrix.uniformizedChain (Q u) Λ l k)
      (f := fun u ↦ Λ * ∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k)
      (bound := fun m _ ↦ Λ * (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial))
      (fun m ↦ by
        rw [uIoc_of_le hs.1]; refine AEStronglyMeasurable.const_mul ?_ Λ
        exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
          ((((hr_cont m i l).mono (Icc_subset_Icc_right hs.2)).aestronglyMeasurable
            measurableSet_Icc).mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).mul
            (measurable_const.add
              (measurable_const.mul ha.measurable.eval_matrix)).aestronglyMeasurable)
      (fun m ↦ Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hs.1] at hu
        have hu_icc : u ∈ Icc 0 t := ⟨hu.1.le, hu.2.trans hs.2⟩
        have hstB := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator hu_icc.1) hΛ
          (hbdd u hu_icc.1)
        have hsum_nn : 0 ≤ ∑ l : S, r m u i l * Matrix.uniformizedChain (Q u) Λ l k :=
          Finset.sum_nonneg fun l _ ↦ mul_nonneg
            (clockStageMatrix_scaled_bounds ha hΛ hbdd m hu_icc.1 i l).1 (hstB.nonneg l k)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ.le hsum_nn)]
        have hle_sum : (∑ l : S, r m u i l * Matrix.uniformizedChain (Q u) Λ l k) ≤
            (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial) := by
          calc ∑ l : S, r m u i l * Matrix.uniformizedChain (Q u) Λ l k
            _ ≤ ∑ _l : S, ((Λ * t) ^ m / m.factorial) * 1 := Finset.sum_le_sum fun l _ ↦
                mul_le_mul ((clockStageMatrix_scaled_bounds ha hΛ hbdd m hu_icc.1 i l).2.trans <|
                  div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hΛ.le hu_icc.1)
                    (mul_le_mul_of_nonneg_left hu_icc.2 hΛ.le) m) (Nat.cast_nonneg _))
                  ((Finset.single_le_sum (fun z _ ↦ hstB.nonneg l z)
                    (Finset.mem_univ k)).trans_eq (hstB.row_sum l))
                  (hstB.nonneg l k) (by positivity)
            _ = (Fintype.card S : ℝ) * ((Λ * t) ^ m / m.factorial) := by simp
        exact (mul_le_mul_of_nonneg_left hle_sum hΛ.le).trans_eq (by ring))
      (Eventually.of_forall fun _ _ ↦
        (Real.summable_pow_div_factorial (Λ * t)).mul_left (Λ * (Fintype.card S : ℝ)))
      intervalIntegrable_const
      (Eventually.of_forall fun u hu ↦ by
        rw [uIoc_of_le hs.1] at hu; rw [Finset.mul_sum]
        have hsum_term (l : S) :
            HasSum (fun m : ℕ ↦ Λ * (r m u i l * Matrix.uniformizedChain (Q u) Λ l k))
              (Λ * (R u i l * Matrix.uniformizedChain (Q u) Λ l k)) :=
          (((Summable.of_nonneg_of_le
            (fun m ↦ (clockStageMatrix_scaled_bounds ha hΛ hbdd m hu.1.le i l).1)
            (fun m ↦ (clockStageMatrix_scaled_bounds ha hΛ hbdd m hu.1.le i l).2)
            (Real.summable_pow_div_factorial (Λ * u))).hasSum.mul_right
            (Matrix.uniformizedChain (Q u) Λ l k)).mul_left Λ)
        simpa [Finset.mul_sum] using hasSum_sum (s := (Finset.univ : Finset S)) fun l _ ↦
          hsum_term l)).tsum_eq
  let P_prob : ℝ → Matrix S S ℝ := fun s ↦ Matrix.of fun i k ↦ Real.exp (-(Λ * s)) * R s i k
  have hP_eq_prob (s : ℝ) (hs : 0 ≤ s) (i k : S) :
      P_prob s i k = (jumpChainMeasure Λ).real {ω | inhomogeneousJumpChain Q Λ i s ω = k} := by
    rw [jumpChainMeasure_real_eq_tsum_clockStageMatrix ha hΛ hbdd i k hs]
    dsimp [P_prob, R, r]; rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hRB_int (i k : S) :
      IntervalIntegrable (fun u ↦ Λ * ∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k)
        volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    have hsum_cont : ContinuousOn (fun u ↦ ∑ l : S, |R u i l|) (Icc 0 t) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_finsetSum Finset.univ fun l _ ↦
        continuousOn_iff_continuous_domRestrict.mp (hR_cont i l).abs
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hsum_cont
    have hmeas : AEStronglyMeasurable
        (fun u ↦ Λ * ∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k)
        (volume.restrict (Icc 0 t)) :=
      (Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
        ((hR_cont i l).aestronglyMeasurable measurableSet_Icc).mul
          (measurable_const.add
            (measurable_const.mul ha.measurable.eval_matrix)).aestronglyMeasurable).const_mul Λ
    refine (integrableOn_const (C := Λ * max M₀ 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hstB := Matrix.isStochasticMatrix_uniformizedChain (ha.isMarkovGenerator hu.1) hΛ
      (hbdd u hu.1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hΛ]
    refine mul_le_mul_of_nonneg_left ?_ hΛ.le
    calc |∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k|
      _ ≤ ∑ l : S, |R u i l| * Matrix.uniformizedChain (Q u) Λ l k :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ ↦ by
            rw [abs_mul, abs_of_nonneg (hstB.nonneg l k)])
      _ ≤ ∑ l : S, |R u i l| * 1 := Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
          ((Finset.single_le_sum (fun z _ ↦ hstB.nonneg l z) (Finset.mem_univ k)).trans_eq
            (hstB.row_sum l)) (abs_nonneg _)
      _ ≤ max M₀ 0 := by
          have h := hM₀ u hu
          have hnn_sum : 0 ≤ ∑ l : S, |R u i l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          rw [Real.norm_eq_abs, abs_of_nonneg hnn_sum] at h
          simpa using h.trans (le_max_left M₀ 0)
  have hexp_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ Real.exp (-(Λ * s))) 0 t := by
    have hlin_int : IntervalIntegrable (fun _ : ℝ ↦ -Λ) volume 0 t := intervalIntegrable_const
    have hlin_ac : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ -(Λ * s)) 0 t :=
      (hlin_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr fun s _ ↦ by
        change ∫ _v in (0 : ℝ)..s, -Λ = -(Λ * s)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    exact hlin_ac.comp_of_contDiffAt fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hP_ac (i k : S) : AbsolutelyContinuousOnInterval (fun s ↦ P_prob s i k) 0 t := by
    have hc_ac : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ (1 : Matrix S S ℝ) i k) 0 t :=
      (LipschitzWith.const ((1 : Matrix S S ℝ) i k)).lipschitzOnWith.absolutelyContinuousOnInterval
    exact hexp_ac.mul ((hc_ac.add
      ((hRB_int i k).absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr
      fun s hs ↦ (hR_sol s (uIcc_of_le ht ▸ hs) i k).symm)
  have hP_deriv (i k : S) : ∀ᵐ u ∂volume.restrict (Icc 0 t),
      HasDerivAt (fun s ↦ P_prob s i k) ((P_prob u * Q u) i k) u := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(hRB_int i k).ae_hasDerivAt_integral,
      show ∀ᵐ u : ℝ, u ≠ 0 by simp [ae_iff, measure_singleton],
      show ∀ᵐ u : ℝ, u ≠ t by simp [ae_iff, measure_singleton]] with u hdu u0 ut hu
    have hd_int : HasDerivAt (fun s ↦ R s i k)
        (Λ * ∑ l : S, R u i l * Matrix.uniformizedChain (Q u) Λ l k) u := by
      have hd0 := (hasDerivAt_const u ((1 : Matrix S S ℝ) i k)).add
        (hdu (uIcc_of_le ht ▸ hu) 0 left_mem_uIcc)
      rw [zero_add] at hd0
      refine hd0.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (hu.1.lt_of_ne' u0) (hu.2.lt_of_ne ut)] with s hs
      exact hR_sol s (Ioo_subset_Icc_self hs) i k
    have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(Λ * s)))
        ((-Λ) * Real.exp (-(Λ * u))) u := by
      simpa [mul_comm] using (((hasDerivAt_id u).const_mul Λ).neg.exp)
    refine (hd_exp.mul hd_int).congr_deriv ?_
    dsimp [P_prob]; simp only [Matrix.of_apply, Matrix.mul_apply,
      Matrix.uniformizedChain_apply, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ l : S, R u i l * (1 : Matrix S S ℝ) l k = R u i k := by
      rw [Finset.sum_eq_single k (fun l _ hlk ↦ by simp [Matrix.one_apply_ne hlk]) (by simp)]; simp
    rw [h1]
    have hsum_pull : ∑ x : S, R u i x * (Λ⁻¹ * Q u x k) =
        Λ⁻¹ * ∑ x : S, R u i x * Q u x k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum_exp : Real.exp (-(Λ * u)) * ∑ x : S, R u i x * Q u x k =
        ∑ x : S, (Real.exp (-(Λ * u)) * R u i x) * Q u x k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_pull, ← hsum_exp]
    linear_combination (Real.exp (-(Λ * u)) * ∑ x : S, R u i x * Q u x k) * mul_inv_cancel₀ hΛ.ne'
  have hP0 : P_prob 0 = 1 := by
    ext i k; dsimp [P_prob]
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul, hR_sol 0 ⟨le_rfl, ht⟩ i k,
      intervalIntegral.integral_same, add_zero]
  have hPQ_int (i k : S) : IntegrableOn (fun u ↦ (P_prob u * Q u) i k) (Icc 0 t) := by
    have hmPQ : AEStronglyMeasurable (fun u ↦ (P_prob u * Q u) i k)
        (volume.restrict (Icc 0 t)) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦
        (((hP_ac i l).continuousOn.mono (by rw [uIcc_of_le ht])).aestronglyMeasurable
          measurableSet_Icc).mul ha.measurable.eval_matrix.aestronglyMeasurable
    refine ((ha.integrableOn_totalOffDiagRate ht).const_mul (Fintype.card S : ℝ)).mono' hmPQ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hQu := ha.isMarkovGenerator hu.1; rw [Real.norm_eq_abs]
    calc |(P_prob u * Q u) i k|
      _ ≤ ∑ l : S, |P_prob u i l| * |Q u l k| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
      _ ≤ ∑ _l : S, 1 * Matrix.totalOffDiagRate (Q u) := Finset.sum_le_sum fun l _ ↦ by
          refine mul_le_mul ?_ (Matrix.abs_apply_le_totalOffDiagRate hQu l k) (abs_nonneg _)
            zero_le_one
          rw [hP_eq_prob u hu.1 i l, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
      _ = (Fintype.card S : ℝ) * Matrix.totalOffDiagRate (Q u) := by simp
  have hP_eq_evol : P_prob t = Matrix.markovEvolution Q 0 t := by
    open scoped Matrix.Norms.Operator in
    let _ := Matrix.linftyOpTopologicalSpace S S ℝ
    have hP_cont : ContinuousOn P_prob (Icc 0 t) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_matrix fun i k ↦ continuousOn_iff_continuous_domRestrict.mp
        ((hP_ac i k).continuousOn.mono (by rw [uIcc_of_le ht]))
    have hP_sol : ∀ s ∈ Icc 0 t, P_prob s = 1 + ∫ u in (0 : ℝ)..s, P_prob u * Q u := by
      intro s hs
      have hint_mat : IntervalIntegrable (fun u ↦ P_prob u * Q u) volume 0 s := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1]
        have hmeas_mat : AEStronglyMeasurable (fun u ↦ P_prob u * Q u)
            (volume.restrict (Icc 0 s)) := by
          have : SecondCountableTopology (Matrix S S ℝ) :=
            inferInstanceAs (SecondCountableTopology (S → S → ℝ))
          have : OpensMeasurableSpace (Matrix S S ℝ) :=
            inferInstanceAs (OpensMeasurableSpace (S → S → ℝ))
          exact (continuous_fst.matrix_mul continuous_snd).comp_aestronglyMeasurable
            (((hP_cont.mono (Icc_subset_Icc_right hs.2)).aestronglyMeasurable
              measurableSet_Icc).prodMk ha.measurable.aestronglyMeasurable)
        refine ((ha.integrableOn_totalOffDiagRate hs.1).const_mul (2 : ℝ)).mono' hmeas_mat ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
        have hQu := ha.isMarkovGenerator hu.1
        have hP_op : ‖P_prob u‖ ≤ 1 := by
          rw [Matrix.linfty_opNorm_def]
          have hrow_sum (i : S) : ∑ k : S, ‖P_prob u i k‖₊ ≤ (1 : NNReal) := by
            rw [← NNReal.coe_le_coe]; push_cast; simp only [Real.norm_eq_abs, hP_eq_prob u hu.1]
            simp_rw [abs_of_nonneg measureReal_nonneg]
            have hdisj : PairwiseDisjoint ((Finset.univ : Finset S) : Set S)
                (fun k ↦ {ω : JumpChainSample | inhomogeneousJumpChain Q Λ i u ω = k}) :=
              fun k₁ _ k₂ _ hne ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦
                hne ((mem_ofPred_eq.mp h1).symm.trans (mem_ofPred_eq.mp h2))
            rw [← measureReal_biUnion_finset hdisj fun k _ ↦
              measurableSet_inhomogeneousJumpChain_eq ha.measurable Λ i u k]
            exact measureReal_le_one
          exact_mod_cast Finset.sup_le fun i _ ↦ hrow_sum i
        have hQ_op : ‖Q u‖ ≤ 2 * Matrix.totalOffDiagRate (Q u) := by
          rw [Matrix.linfty_opNorm_def]
          have hnn : 0 ≤ 2 * Matrix.totalOffDiagRate (Q u) :=
            mul_nonneg zero_le_two (Matrix.totalOffDiagRate_nonneg hQu.isMetzler)
          have hle : (Finset.univ.sup fun i : S ↦ ∑ k : S, ‖Q u i k‖₊) ≤
              Real.toNNReal (2 * Matrix.totalOffDiagRate (Q u)) := Finset.sup_le fun i _ ↦ by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hnn]; push_cast; simp_rw [Real.norm_eq_abs]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hQu.diag_eq_neg_departureRate i,
              abs_neg, abs_of_nonneg (Matrix.departureRate_nonneg hQu.isMetzler i),
              Finset.sum_congr rfl fun k hk ↦
                abs_of_nonneg (hQu.offDiag (Finset.ne_of_mem_erase hk).symm),
              ← Matrix.departureRate_def]
            linarith [Matrix.departureRate_le_totalOffDiagRate hQu.isMetzler i]
          exact (show ((Finset.univ.sup fun i : S ↦ ∑ k : S, ‖Q u i k‖₊ : NNReal) : ℝ) ≤
            (Real.toNNReal (2 * Matrix.totalOffDiagRate (Q u)) : ℝ) by
            exact_mod_cast hle).trans (Real.coe_toNNReal _ hnn).le
        exact (Matrix.linfty_opNorm_mul (P_prob u) (Q u)).trans <|
          (mul_le_mul hP_op hQ_op (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      let entryCLM (i k : S) : Matrix S S ℝ →L[ℝ] ℝ :=
        { toFun := fun M ↦ M i k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
          cont := continuous_apply_apply i k }
      ext i k; rw [← hP0]
      have hcomm := (entryCLM i k).intervalIntegral_comp_comm hint_mat
      change P_prob s i k = P_prob 0 i k + (entryCLM i k) (∫ u in (0 : ℝ)..s, P_prob u * Q u)
      rw [← hcomm]
      exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hs.1 ((hPQ_int i k).mono_set (Icc_subset_Icc_right hs.2))).mp
        ⟨(hP_ac i k).mono (by rw [uIcc_of_le hs.1, uIcc_of_le ht]; exact Icc_subset_Icc_right hs.2),
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) (hP_deriv i k)⟩)
        s ⟨hs.1, le_rfl⟩
    exact Matrix.eqOn_markovEvolution_of_eq_integral ha le_rfl ht hP_cont hP_sol ⟨ht, le_rfl⟩
  rw [← hP_eq_prob t ht i₀ j, hP_eq_evol]

/-- **Controlled probability flow identification**: the time-`t` (`t ≥ 0`) marginal probability of
state `j` for `inhomogeneousJumpChain Q Λ i₀` equals coordinate `j` of `Matrix.markovFlow` started
at the unit basis vector `EuclideanSpace.single i₀ 1`. -/
theorem inhomogeneousJumpChain_prob_eq_markovFlow {Q : ℝ → Matrix S S ℝ}
    (ha : Matrix.IsLocallyIntegrableGenerator Q) {Λ : ℝ} (hΛ : 0 < Λ)
    (hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (Q t) i ≤ Λ)
    (i₀ j : S) {t : ℝ} (ht : 0 ≤ t) :
    (jumpChainMeasure Λ).real {ω | inhomogeneousJumpChain Q Λ i₀ t ω = j} =
      Matrix.markovFlow Q (EuclideanSpace.single i₀ (1 : ℝ)) t j := by
  rw [inhomogeneousJumpChain_prob_eq_markovEvolution ha hΛ hbdd i₀ j ht,
    Matrix.markovFlow_apply, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [hi]
  · simp

end ForwardKolmogorov
end ProbabilityTheory

