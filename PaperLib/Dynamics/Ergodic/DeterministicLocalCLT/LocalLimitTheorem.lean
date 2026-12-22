module

public import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.AlpernCopying
public import PaperLib.Dynamics.Ergodic.DeterministicLocalCLT.CharFunTightness
public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Basic

/-!
# The Deterministic Lattice Local Central Limit Theorem for Aperiodic Systems

This module combines three-stage Alpern multitower block copying, Kosloff–Volný coboundary series
moment and characteristic-function tightness estimates, and compact lattice Fourier inversion to
establish the Kosloff–Volný deterministic lattice local central limit theorem:

1. **Block-sequence realization (`exists_isKVBlockSeq`)**: applying `exists_indep_kvBlockSeq_pmf`
   on `Fin 3` with weights `(α_k ^ 2 / 2, 1 - α_k ^ 2, α_k ^ 2 / 2)` mapped to `{-1, 0, 1}`
   constructs a Kosloff–Volný block sequence `IsKVBlockSeq μ T fBar` for every aperiodic invertible
   probability-preserving transformation `T : X ≃ᵐ X` on `[MeasurableSpace.CountablySeparated X]`.
2. **Lattice local CLT for `kvObservable`**: combining `tendsto_charFun_birkhoffSum_kvObservable`
   and `exists_highFreq_charFun_integral_le_kvObservable` with
   `satisfiesLatticeLocalCLTWith_of_charFun_and_tail` proves
   `satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable` with explicit variance
   `σ ^ 2 = (Real.log 2) ^ 2 / 2`.
3. **Full deterministic lattice local CLT with asymptotic `L²` variance**: every aperiodic
   invertible probability-preserving transformation on a countably separated (or standard Borel)
   probability space—and in particular every ergodic invertible probability-preserving
   transformation on a countably separated atomless probability space—admits a measurable
   square-integrable zero-mean observable `f : X → ℤ` satisfying both
   `lim_{n → ∞} ‖S_n(f)‖_2 ^ 2 / n = σ ^ 2 > 0` and the uniform lattice local central limit
   theorem.
4. **Sharpness of `[MeasurableSpace.CountablySeparated X]`**: on Dieudonné's cocountable
   probability space `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` under `x ↦ x + 1`, no
   measurable `f : ℝ → ℤ` satisfies the lattice local central limit theorem
   (`not_exists_detLocalCLT_cocountable`).

## Main results

* `PaperLib.Dynamics.exists_isKVBlockSeq`: existence of a `{-1, 0, 1}`-valued Kosloff–Volný
  block sequence on any countably separated aperiodic invertible probability-preserving system.
* `PaperLib.Dynamics.satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable`,
  `PaperLib.Dynamics.satisfiesLatticeLocalCLT_birkhoffSum_kvObservable`: lattice local central
  limit theorem with variance `(Real.log 2) ^ 2 / 2` for `kvObservable T fBar`.
* `PaperLib.Dynamics.exists_int_observable_variance_and_localCLTWith`,
  `PaperLib.Dynamics.exists_int_observable_tendsto_variance_and_iSup_localCLT`: deterministic
  lattice local central limit theorem with simultaneous asymptotic `L²` variance convergence for
  aperiodic invertible probability-preserving transformations without ergodicity.
* `PaperLib.Dynamics.isAperiodic_of_ergodic_of_isAtomless`,
  `PaperLib.Dynamics.exists_int_observable_localCLT_of_ergodic`,
  `PaperLib.Dynamics.exists_int_observable_localCLT_of_ergodic_isAtomless`,
  `PaperLib.Dynamics.exists_int_observable_localCLT_of_standardBorel`: ergodic, atomless-ergodic,
  and standard Borel specializations.
* `PaperLib.Dynamics.not_exists_detLocalCLT_cocountable`: cocountable sharpness counterexample
  refuting the deterministic lattice local CLT without `[MeasurableSpace.CountablySeparated X]`.

## References

* Z. Kosloff and D. Volný, *Local limit theorem in deterministic systems*, Ann. Inst. H. Poincaré
  Probab. Statist. **58** (2022), 548–566, doi:10.1214/21-AIHP1169.
* R. Burton and M. Denker, *On the Central Limit Theorem for Dynamical Systems*, Trans. Amer.
  Math. Soc. **302** (1987), 715–726, doi:10.1090/S0002-9947-1987-0891642-6.
* K. Petersen, *Ergodic Theory*, CUP, 1983, doi:10.1017/CBO9780511608728.
* Wen Huang, Song Shao, Xiangdong Ye, *A counterexample on polynomial multiple convergence
  without commutativity*, arXiv:2301.12409 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

/-! ### 1. Existence of Kosloff–Volný Block Sequences on Aperiodic Systems -/

section BlockSeqConstruction

private def kvThreePointToInt : Fin 3 → ℤ
  | 0 => -1
  | 1 => 0
  | 2 => 1

private noncomputable def kvThreePointWeights (k : ℕ) : Fin 3 → ℝ≥0∞
  | 0 => ENNReal.ofReal (kvScaleAlphaSq k / 2)
  | 1 => ENNReal.ofReal (1 - kvScaleAlphaSq k)
  | 2 => ENNReal.ofReal (kvScaleAlphaSq k / 2)

private lemma sum_kvThreePointWeights (k : ℕ) : ∑ a : Fin 3, kvThreePointWeights k a = 1 := by
  have hnn : 0 ≤ kvScaleAlphaSq k := kvScaleAlphaSq_nonneg k
  have hle : kvScaleAlphaSq k ≤ 1 / 4 := kvScaleAlphaSq_le_quarter k
  rw [Fin.sum_univ_three]
  dsimp only [kvThreePointWeights]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith),
    show kvScaleAlphaSq k / 2 + (1 - kvScaleAlphaSq k) + kvScaleAlphaSq k / 2 = 1 by ring,
    ENNReal.ofReal_one]

private lemma kvThreePointToInt_mem (a : Fin 3) :
    kvThreePointToInt a ∈ ({-1, 0, 1} : Set ℤ) := by
  fin_cases a <;> simp [kvThreePointToInt]

private lemma kvThreePointToInt_eq_one_iff (a : Fin 3) :
    kvThreePointToInt a = 1 ↔ a = 2 := by
  fin_cases a <;> decide

private lemma kvThreePointToInt_eq_neg_one_iff (a : Fin 3) :
    kvThreePointToInt a = -1 ↔ a = 0 := by
  fin_cases a <;> decide

private lemma kvThreePointToInt_eq_zero_iff (a : Fin 3) :
    kvThreePointToInt a = 0 ↔ a = 1 := by
  fin_cases a <;> decide

/-- Every aperiodic invertible probability-preserving transformation `T : X ≃ᵐ X` on a countably
separated probability space `(X, μ)` admits a `{-1, 0, 1}`-valued Kosloff–Volný block sequence
`fBar : ℕ → X → ℤ`. -/
theorem exists_isKVBlockSeq {X : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablySeparated X] {T : X ≃ᵐ X} {μ : Measure X}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] :
    ∃ fBar : ℕ → X → ℤ, IsKVBlockSeq μ T fBar := by
  let L : ℕ → ℕ := fun k ↦ 2 * kvScaleDelay k + kvScaleStep k + 1
  obtain ⟨g, hg_meas, hg_iindep, hg_marg, hg_indep⟩ :=
    exists_indep_kvBlockSeq_pmf hT L kvThreePointWeights sum_kvThreePointWeights
  let fBar : ℕ → X → ℤ := fun k x ↦ kvThreePointToInt (g k x)
  have hfBar_meas : ∀ k : ℕ, Measurable (fBar k) := fun k ↦
    (Measurable.of_discrete (f := kvThreePointToInt)).comp (hg_meas k)
  refine ⟨fBar, isKVBlockSeq_of_measurePreserving hT (fun k _ ↦ hfBar_meas k)
    (fun k _ x ↦ kvThreePointToInt_mem (g k x)) (fun k _ ↦ ?_) (fun k _ ↦ ?_) (fun k _ ↦ ?_)⟩
  · simpa only [Function.comp_def, fBar] using
      (hg_iindep k).comp (fun _ ↦ kvThreePointToInt)
        (fun _ ↦ Measurable.of_discrete (f := kvThreePointToInt))
  · let j0 : Fin (L k) := ⟨0, Nat.succ_pos _⟩
    have hnn : 0 ≤ kvScaleAlphaSq k := kvScaleAlphaSq_nonneg k
    have hle : kvScaleAlphaSq k ≤ 1 / 4 := kvScaleAlphaSq_le_quarter k
    have hpre1 : {x : X | fBar k x = 1} = {x : X | g k ((T : X → X)^[j0.val] x) = 2} := by
      ext x; simpa [fBar, j0] using kvThreePointToInt_eq_one_iff (g k x)
    have hpre_neg1 : {x : X | fBar k x = -1} = {x : X | g k ((T : X → X)^[j0.val] x) = 0} := by
      ext x; simpa [fBar, j0] using kvThreePointToInt_eq_neg_one_iff (g k x)
    have hpre0 : {x : X | fBar k x = 0} = {x : X | g k ((T : X → X)^[j0.val] x) = 1} := by
      ext x; simpa [fBar, j0] using kvThreePointToInt_eq_zero_iff (g k x)
    refine ⟨?_, ?_, ?_⟩
    · rw [Measure.real_def, hpre1, hg_marg k j0 2, kvThreePointWeights,
        ENNReal.toReal_ofReal (by positivity)]
    · rw [Measure.real_def, hpre_neg1, hg_marg k j0 0, kvThreePointWeights,
        ENNReal.toReal_ofReal (by positivity)]
    · rw [Measure.real_def, hpre0, hg_marg k j0 1, kvThreePointWeights,
        ENNReal.toReal_ofReal (by linarith)]
  · let φ₁ : (Fin (L k) → Fin 3) → (Fin (L k) → ℤ) := fun u j ↦ kvThreePointToInt (u j)
    let φ₂ : (Fin k × Fin (L k) → Fin 3) →
        ({l : ℕ // 1 ≤ l ∧ l < k} × Fin (L k) → ℤ) :=
      fun v p ↦ kvThreePointToInt (v (⟨p.1.val, p.1.property.2⟩, p.2))
    have hφ₁ : Measurable φ₁ := Measurable.of_eval fun j ↦
      (Measurable.of_discrete (f := kvThreePointToInt)).comp (measurable_pi_apply j)
    have hφ₂ : Measurable φ₂ := Measurable.of_eval fun p ↦
      (Measurable.of_discrete (f := kvThreePointToInt)).comp
        (measurable_pi_apply ((⟨p.1.val, p.1.property.2⟩ : Fin k), p.2))
    simpa only [Function.comp_def, fBar, φ₁, φ₂] using (hg_indep k).comp hφ₁ hφ₂

end BlockSeqConstruction

/-! ### 2. Lattice Local Central Limit Theorem for `kvObservable` -/

section ObservableLocalCLT

private lemma measurable_birkhoffSum_kvObservable {X : Type*} [MeasurableSpace X]
    {T : X → X} {fBar : ℕ → X → ℤ} (hTm : Measurable T)
    (hfBar : ∀ k, 1 ≤ k → Measurable (fBar k)) (n : ℕ) :
    Measurable (fun x ↦ birkhoffSum T (kvObservable T fBar) n x) := by
  have hf : Measurable (kvObservable T fBar) := measurable_kvObservable hTm hfBar
  simpa only [birkhoffSum, Function.comp_def] using
    Finset.measurable_sum (Finset.range n) fun j _ ↦ hf.comp (hTm.iterate j)

/-- For any Kosloff–Volný block sequence `fBar` under a probability-preserving map `T`, the
Birkhoff sums of `kvObservable T fBar` satisfy `SatisfiesLatticeLocalCLTWith` with explicit
variance `(Real.log 2) ^ 2 / 2`. -/
theorem satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {fBar : ℕ → X → ℤ} (hT : MeasurePreserving T μ μ)
    (hfBar : IsKVBlockSeq μ T fBar) :
    SatisfiesLatticeLocalCLTWith μ
      (fun n x ↦ birkhoffSum T (kvObservable T fBar) n x)
      ((Real.log 2) ^ 2 / 2) := by
  have hv : 0 < (Real.log 2) ^ 2 / 2 :=
    div_pos (sq_pos_of_pos (Real.log_pos (by norm_num))) two_pos
  exact satisfiesLatticeLocalCLTWith_of_charFun_and_tail
    (measurable_birkhoffSum_kvObservable hT.measurable hfBar.measurable_fBar) hv
    (tendsto_charFun_birkhoffSum_kvObservable hT hfBar)
    (fun _ hε ↦ exists_highFreq_charFun_integral_le_kvObservable hT hfBar hε)

/-- Existential-variance corollary of `satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable`. -/
theorem satisfiesLatticeLocalCLT_birkhoffSum_kvObservable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {fBar : ℕ → X → ℤ} (hT : MeasurePreserving T μ μ)
    (hfBar : IsKVBlockSeq μ T fBar) :
    SatisfiesLatticeLocalCLT μ
      (fun n x ↦ birkhoffSum T (kvObservable T fBar) n x) := by
  rw [satisfiesLatticeLocalCLT_iff]
  exact ⟨(Real.log 2) ^ 2 / 2, satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable hT hfBar⟩

end ObservableLocalCLT

/-! ### 3. Main Deterministic Lattice Local CLT and Ergodic / Standard Borel Specializations -/

section MainTheorem

/-- **Kosloff–Volný Deterministic Lattice Local Central Limit Theorem with Explicit Variance**:
every aperiodic invertible probability-preserving transformation `T : X ≃ᵐ X` on a countably
separated probability space `(X, μ)` admits a measurable square-integrable zero-mean observable
`f : X → ℤ` whose Birkhoff sums satisfy both
`lim_{n → ∞} (∫ x, (S_n(f) x) ^ 2 ∂μ) / n = (Real.log 2) ^ 2 / 2` and
`SatisfiesLatticeLocalCLTWith μ (fun n x ↦ birkhoffSum T f n x) ((Real.log 2) ^ 2 / 2)`. -/
theorem exists_int_observable_variance_and_localCLTWith
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] :
    ∃ f : X → ℤ, Measurable f ∧ MemLp (fun x ↦ (f x : ℝ)) 2 μ ∧
      ∫ x, (f x : ℝ) ∂μ = 0 ∧
      Tendsto (fun n : ℕ ↦
        (∫ x, ((birkhoffSum T f n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
        atTop (𝓝 ((Real.log 2) ^ 2 / 2)) ∧
      SatisfiesLatticeLocalCLTWith μ (fun n x ↦ birkhoffSum T f n x)
        ((Real.log 2) ^ 2 / 2) := by
  obtain ⟨fBar, hfBar⟩ := exists_isKVBlockSeq hT
  exact ⟨kvObservable T fBar,
    measurable_kvObservable hT.measurable hfBar.measurable_fBar,
    memLp_kvObservable hT hfBar,
    integral_kvObservable_eq_zero hT hfBar,
    tendsto_integral_sq_birkhoffSum_kvObservable_div hT hfBar,
    satisfiesLatticeLocalCLTWith_birkhoffSum_kvObservable hT hfBar⟩

/-- Existential-variance uniform-supremum formulation of the deterministic lattice local central
limit theorem: every aperiodic invertible probability-preserving transformation `T : X ≃ᵐ X` on a
countably separated probability space `(X, μ)` admits a measurable `f : X → ℤ` in `L²(μ)` with
`∫ x, (f x : ℝ) ∂μ = 0` and `σSq > 0` such that `(∫ x, (S_n(f) x) ^ 2 ∂μ) / n → σSq` and
`⨆ z : ℤ, |√n * μ.real {x | S_n(f) x = z} - (2 π σSq)^(-1/2) exp(-z^2 / (2 n σSq))| → 0`. -/
theorem exists_int_observable_tendsto_variance_and_iSup_localCLT
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] :
    ∃ f : X → ℤ, Measurable f ∧ MemLp (fun x ↦ (f x : ℝ)) 2 μ ∧
      ∫ x, (f x : ℝ) ∂μ = 0 ∧
      ∃ σSq > 0,
        Tendsto (fun n : ℕ ↦
          (∫ x, ((birkhoffSum T f n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
          atTop (𝓝 σSq) ∧
        Tendsto (fun n : ℕ ↦ ⨆ z : ℤ,
          |Real.sqrt (n : ℝ) * μ.real {x | birkhoffSum T f n x = z} -
            (1 / Real.sqrt (2 * Real.pi * σSq)) *
              Real.exp (-((z : ℝ) ^ 2) / (2 * (n : ℝ) * σSq))|)
          atTop (𝓝 0) := by
  obtain ⟨f, hf_meas, hf_lp, hf_int, hvar, hclt⟩ :=
    exists_int_observable_variance_and_localCLTWith hT
  obtain ⟨hv, hlim⟩ := (satisfiesLatticeLocalCLTWith_iff _ _ _).mp hclt
  exact ⟨f, hf_meas, hf_lp, hf_int, (Real.log 2) ^ 2 / 2, hv, hvar, hlim⟩

/-- Every ergodic invertible probability-preserving transformation `T : X ≃ᵐ X` on a countably
separated atomless probability space `(X, μ)` is automatically aperiodic. -/
theorem isAperiodic_of_ergodic_of_isAtomless
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    (hErg : Ergodic T μ) :
    IsAperiodic T μ := by
  rw [isAperiodic_iff]
  obtain ⟨ψ, hψ_meas, hψ_inj⟩ :=
    MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated X
  let E : ℕ → Set X := fun p ↦ {x : X | (T : X → X)^[p] x = x}
  have hE_meas : ∀ p : ℕ, MeasurableSet (E p) := fun p ↦ by
    have hEq : E p = ⋂ m : ℕ, {x : X | ψ ((T : X → X)^[p] x) m = ψ x m} := by
      ext x
      simp only [E, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h m ↦ by rw [h], fun h ↦ hψ_inj (funext h)⟩
    rw [hEq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_eq_fun ((measurable_pi_apply m).comp (hψ_meas.comp (T.measurable.iterate p)))
        ((measurable_pi_apply m).comp hψ_meas)
  have hE_null : ∀ p : ℕ, 1 ≤ p → μ (E p) = 0 := fun p hp ↦ by
    by_contra hp_pos
    have hE_inv : T ⁻¹' E p = E p := by
      ext x
      simp only [E, mem_preimage, mem_ofPred_eq, ← iterate_succ_apply, iterate_succ_apply']
      exact T.injective.eq_iff
    have hE_one : μ (E p) = 1 := by
      rcases hErg.ae_empty_or_univ (hE_meas p).nullMeasurableSet (by rw [hE_inv]) with h0 | h1
      · exact False.elim (hp_pos ((measure_congr h0).trans measure_empty))
      · exact (measure_congr h1).trans measure_univ
    let w : Fin 2 → ℝ≥0∞ := fun i ↦
      if i = 0 then (2 * (p : ℝ≥0∞))⁻¹ else 1 - (2 * (p : ℝ≥0∞))⁻¹
    have h2p_top : (2 * (p : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top p)
    have hinv_le1 : (2 * (p : ℝ≥0∞))⁻¹ ≤ 1 := by
      rw [← inv_one]
      exact ENNReal.inv_le_inv.mpr (by
        have hp1 : (1 : ℝ≥0∞) ≤ p := Nat.one_le_cast.mpr hp
        calc (1 : ℝ≥0∞) ≤ 1 * 1 := by norm_num
          _ ≤ 2 * (p : ℝ≥0∞) := mul_le_mul' (by norm_num) hp1)
    have hw_sum : ∑ i ∈ (Finset.univ : Finset (Fin 2)), w i * μ (E p) = μ (E p) := by
      rw [Fin.sum_univ_two, hE_one]
      simp only [w, ↓reduceIte, Fin.one_eq_zero_iff, mul_one]
      exact add_tsub_cancel_of_le hinv_le1
    obtain ⟨C, hCm, _, hCun, hCmeas⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq (hE_meas p) (measure_lt_top μ _)
        Finset.univ_nonempty hw_sum
    let A : Set X := C 0
    have hA_meas : MeasurableSet A := hCm 0 (Finset.mem_univ 0)
    have hA_sub : A ⊆ E p := by
      intro x hx
      rw [← hCun]
      exact mem_biUnion (Finset.mem_univ 0) hx
    have hA_mu : μ A = (2 * (p : ℝ≥0∞))⁻¹ := by
      have hm0 := hCmeas 0 (Finset.mem_univ 0)
      simpa [A, w, hE_one] using hm0
    let U : Set X := E p ∩ ⋃ j ∈ Finset.range p, (T : X → X)^[j] ⁻¹' A
    have hU_meas : MeasurableSet U := (hE_meas p).inter
      (Finset.measurableSet_biUnion _ fun j _ ↦ (T.measurable.iterate j) hA_meas)
    have hU_inv : T ⁻¹' U = U := by
      ext x
      simp only [U, mem_preimage, mem_inter_iff, mem_iUnion, Finset.mem_range]
      have hxE_iff : T x ∈ E p ↔ x ∈ E p := by
        simpa only [mem_preimage] using Set.ext_iff.mp hE_inv x
      refine ⟨fun ⟨hTxE, j, hj, hTxA⟩ ↦ ?_, fun ⟨hxE, j, hj, hxA⟩ ↦ ?_⟩
      · have hxE : x ∈ E p := hxE_iff.mp hTxE
        by_cases hj1 : j + 1 < p
        · exact ⟨hxE, j + 1, hj1, by simpa only [iterate_succ_apply] using hTxA⟩
        · have hjp : j + 1 = p := by omega
          have hiter : (T : X → X)^[j] (T x) = x := by
            have : (T : X → X)^[j + 1] x = x := hjp ▸ hxE
            rwa [iterate_succ_apply] at this
          exact ⟨hxE, 0, hp, by simpa [hiter] using hTxA⟩
      · refine ⟨hxE_iff.mpr hxE, ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · refine ⟨p - 1, by omega, ?_⟩
          have hiter : (T : X → X)^[p - 1] (T x) = x := by
            have : (T : X → X)^[p - 1 + 1] x = x := by
              rwa [Nat.sub_add_cancel hp]
            rwa [iterate_succ_apply] at this
          simpa [hiter] using hxA
        · exact ⟨j - 1, by omega, by
            have : (T : X → X)^[j - 1] (T x) = (T : X → X)^[j] x := by
              rw [← iterate_succ_apply, show (j - 1).succ = j by omega]
            simpa [this] using hxA⟩
    have hU_pos : μ U ≠ 0 := by
      have hAU : A ⊆ U := fun x hx ↦
        ⟨hA_sub hx, mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hp, by simpa using hx⟩⟩
      intro hU0
      have hA0 : μ A = 0 := le_antisymm ((measure_mono hAU).trans_eq hU0) bot_le
      rw [hA_mu] at hA0
      exact (ENNReal.inv_ne_zero.mpr h2p_top) hA0
    have hU_lt1 : μ U ≤ (2 : ℝ≥0∞)⁻¹ := by
      have hsub_U : U ⊆ ⋃ j ∈ Finset.range p, (T : X → X)^[j] ⁻¹' A := inter_subset_right
      calc μ U ≤ μ (⋃ j ∈ Finset.range p, (T : X → X)^[j] ⁻¹' A) := measure_mono hsub_U
        _ ≤ ∑ j ∈ Finset.range p, μ ((T : X → X)^[j] ⁻¹' A) := measure_biUnion_finset_le _ _
        _ = ∑ _j ∈ Finset.range p, μ A := Finset.sum_congr rfl fun j _ ↦
              (hErg.toMeasurePreserving.iterate j).measure_preimage hA_meas.nullMeasurableSet
        _ = (p : ℝ≥0∞) * (2 * (p : ℝ≥0∞))⁻¹ := by simp [hA_mu]
        _ = (2 : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top),
                mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc,
                ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
                  (ENNReal.natCast_ne_top p),
                one_mul]
    rcases hErg.ae_empty_or_univ hU_meas.nullMeasurableSet (by rw [hU_inv]) with h0 | h1
    · exact hU_pos ((measure_congr h0).trans measure_empty)
    · have hU1 : μ U = 1 := (measure_congr h1).trans measure_univ
      rw [hU1] at hU_lt1
      have hmul := mul_le_mul_of_nonneg_left hU_lt1 (zero_le (a := (2 : ℝ≥0∞)))
      rw [mul_one, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at hmul
      exact absurd hmul (by norm_num)
  have hper_eq : {x : X | ∃ n : ℕ, 1 ≤ n ∧ (T : X → X)^[n] x = x} =
      ⋃ p : ℕ, ⋃ (_ : 1 ≤ p), E p := by
    ext x; simp [E]
  rw [hper_eq]
  exact measure_iUnion_null fun p ↦ measure_iUnion_null fun hp ↦ hE_null p hp

/-- Ergodic aperiodic specialization of the Kosloff–Volný deterministic lattice local central
limit theorem. -/
theorem exists_int_observable_localCLT_of_ergodic
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) [IsAperiodic T μ] :
    ∃ f : X → ℤ, Measurable f ∧ MemLp (fun x ↦ (f x : ℝ)) 2 μ ∧
      ∫ x, (f x : ℝ) ∂μ = 0 ∧
      ∃ σSq > 0,
        Tendsto (fun n : ℕ ↦
          (∫ x, ((birkhoffSum T f n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
          atTop (𝓝 σSq) ∧
        SatisfiesLatticeLocalCLTWith μ (fun n x ↦ birkhoffSum T f n x) σSq := by
  obtain ⟨f, hf_meas, hf_lp, hf_int, hvar, hclt⟩ :=
    exists_int_observable_variance_and_localCLTWith hErg.toMeasurePreserving
  exact ⟨f, hf_meas, hf_lp, hf_int, (Real.log 2) ^ 2 / 2,
    ((satisfiesLatticeLocalCLTWith_iff _ _ _).mp hclt).1, hvar, hclt⟩

/-- Ergodic atomless specialization of the Kosloff–Volný deterministic lattice local central limit
theorem (deriving `[IsAperiodic T μ]` automatically via `isAperiodic_of_ergodic_of_isAtomless`). -/
theorem exists_int_observable_localCLT_of_ergodic_isAtomless
    {X : Type*} [MeasurableSpace X] [MeasurableSpace.CountablySeparated X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]
    (hErg : Ergodic T μ) :
    ∃ f : X → ℤ, Measurable f ∧ MemLp (fun x ↦ (f x : ℝ)) 2 μ ∧
      ∫ x, (f x : ℝ) ∂μ = 0 ∧
      ∃ σSq > 0,
        Tendsto (fun n : ℕ ↦
          (∫ x, ((birkhoffSum T f n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
          atTop (𝓝 σSq) ∧
        SatisfiesLatticeLocalCLTWith μ (fun n x ↦ birkhoffSum T f n x) σSq := by
  have : IsAperiodic T μ := isAperiodic_of_ergodic_of_isAtomless hErg
  exact exists_int_observable_localCLT_of_ergodic hErg

/-- Standard Borel space specialization of the Kosloff–Volný deterministic lattice local central
limit theorem (`[StandardBorelSpace X]` automatically implies
`[MeasurableSpace.CountablySeparated X]`). -/
theorem exists_int_observable_localCLT_of_standardBorel
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {T : X ≃ᵐ X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) [IsAperiodic T μ] :
    ∃ f : X → ℤ, Measurable f ∧ MemLp (fun x ↦ (f x : ℝ)) 2 μ ∧
      ∫ x, (f x : ℝ) ∂μ = 0 ∧
      ∃ σSq > 0,
        Tendsto (fun n : ℕ ↦
          (∫ x, ((birkhoffSum T f n x : ℤ) : ℝ) ^ 2 ∂μ) / (n : ℝ))
          atTop (𝓝 σSq) ∧
        SatisfiesLatticeLocalCLTWith μ (fun n x ↦ birkhoffSum T f n x) σSq := by
  obtain ⟨f, hf_meas, hf_lp, hf_int, hvar, hclt⟩ :=
    exists_int_observable_variance_and_localCLTWith hT
  exact ⟨f, hf_meas, hf_lp, hf_int, (Real.log 2) ^ 2 / 2,
    ((satisfiesLatticeLocalCLTWith_iff _ _ _).mp hclt).1, hvar, hclt⟩

end MainTheorem

/-! ### 4. Cocountable Sharpness of `[MeasurableSpace.CountablySeparated X]` -/

section SharpnessCounterexample

private lemma exists_ae_eq_const_cocountable_int
    {f : ℝ → ℤ} (hf : @Measurable ℝ ℤ (MeasurableSpace.countableCocountable ℝ) inferInstance f) :
    ∃ c : ℤ, cocountableMeasure ℝ {x : ℝ | f x = c} = 1 := by
  let _ : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  by_contra! hnone
  have hzero : ∀ c : ℤ, cocountableMeasure ℝ {x : ℝ | f x = c} = 0 := fun c ↦ by
    have hmeas : MeasurableSet {x : ℝ | f x = c} := hf (measurableSet_singleton c)
    rcases MeasurableSpace.measurableSet_countableCocountable_iff.mp hmeas with hcnt | hcc
    · exact cocountableMeasure_apply_of_countable hcnt
    · exact False.elim (hnone c (cocountableMeasure_apply_of_compl_countable hcc))
  have huniv : (Set.univ : Set ℝ) = ⋃ c : ℤ, {x : ℝ | f x = c} := by ext x; simp
  have h1 : cocountableMeasure ℝ Set.univ = 0 := by
    rw [huniv]
    exact measure_iUnion_null hzero
  simp at h1

/-- **Sharpness of `[MeasurableSpace.CountablySeparated X]`**: on Dieudonné's cocountable
probability space `(ℝ, countableCocountable ℝ, cocountableMeasure ℝ)` with the aperiodic
invertible probability-preserving translation `cocountableAddOneEquiv` (`x ↦ x + 1`), *no*
measurable observable `f : ℝ → ℤ` satisfies `SatisfiesLatticeLocalCLT`. -/
theorem not_exists_detLocalCLT_cocountable :
    @IsAperiodic ℝ (MeasurableSpace.countableCocountable ℝ) cocountableAddOneEquiv
      (cocountableMeasure ℝ) ∧
    @MeasurePreserving ℝ ℝ (MeasurableSpace.countableCocountable ℝ)
      (MeasurableSpace.countableCocountable ℝ) cocountableAddOneEquiv
      (cocountableMeasure ℝ) (cocountableMeasure ℝ) ∧
    ¬ ∃ f : ℝ → ℤ,
      @Measurable ℝ ℤ (MeasurableSpace.countableCocountable ℝ) inferInstance f ∧
      @SatisfiesLatticeLocalCLT ℝ (MeasurableSpace.countableCocountable ℝ)
        (cocountableMeasure ℝ) (fun n x ↦ birkhoffSum cocountableAddOneEquiv f n x) := by
  let _ : MeasurableSpace ℝ := MeasurableSpace.countableCocountable ℝ
  have hmp : MeasurePreserving cocountableAddOneEquiv
      (cocountableMeasure ℝ) (cocountableMeasure ℝ) := measurePreserving_cocountable_add_one
  refine ⟨isAperiodic_cocountable_add_one, hmp, ?_⟩
  rintro ⟨f, hf_meas, hclt⟩
  obtain ⟨c, hc⟩ := exists_ae_eq_const_cocountable_int hf_meas
  have hc_meas : MeasurableSet {x : ℝ | f x = c} := hf_meas (measurableSet_singleton c)
  have hne_meas : MeasurableSet {x : ℝ | f x ≠ c} := hf_meas (measurableSet_singleton c).compl
  have hc_compl : cocountableMeasure ℝ {x : ℝ | f x ≠ c} = 0 := by
    have hcompl_eq : {x : ℝ | f x ≠ c} = ({x : ℝ | f x = c})ᶜ := by ext x; simp
    rw [hcompl_eq, measure_compl hc_meas (measure_ne_top _ _), measure_univ, hc, tsub_self]
  have hshift_null : ∀ j : ℕ,
      cocountableMeasure ℝ {x : ℝ | f ((cocountableAddOneEquiv : ℝ → ℝ)^[j] x) ≠ c} = 0 :=
    fun j ↦ by
      have hpre : {x : ℝ | f ((cocountableAddOneEquiv : ℝ → ℝ)^[j] x) ≠ c} =
          (cocountableAddOneEquiv : ℝ → ℝ)^[j] ⁻¹' {x : ℝ | f x ≠ c} := rfl
      rw [hpre, (hmp.iterate j).measure_preimage hne_meas.nullMeasurableSet, hc_compl]
  have hsum_full : ∀ n : ℕ,
      (cocountableMeasure ℝ).real
        {x : ℝ | birkhoffSum cocountableAddOneEquiv f n x = (n : ℤ) * c} = 1 := fun n ↦ by
    let badSet : Set ℝ :=
      ⋃ j ∈ Finset.range n, {x : ℝ | f ((cocountableAddOneEquiv : ℝ → ℝ)^[j] x) ≠ c}
    have hbad : cocountableMeasure ℝ badSet = 0 :=
      le_antisymm ((measure_biUnion_finset_le (Finset.range n) _).trans_eq
        (Finset.sum_eq_zero fun j _ ↦ hshift_null j)) bot_le
    have hsub : badSetᶜ ⊆ {x : ℝ | birkhoffSum cocountableAddOneEquiv f n x = (n : ℤ) * c} :=
      fun x hx ↦ by
        simp only [badSet, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
          not_not] at hx
        simp only [Set.mem_ofPred_eq, birkhoffSum]
        calc ∑ j ∈ Finset.range n, f ((cocountableAddOneEquiv : ℝ → ℝ)^[j] x)
            = ∑ _j ∈ Finset.range n, c := Finset.sum_congr rfl fun j hj ↦ hx j hj
          _ = (n : ℤ) * c := by simp
    have hgood_meas : MeasurableSet badSet :=
      Finset.measurableSet_biUnion _ fun j _ ↦
        (hf_meas.comp (cocountableAddOneEquiv.measurable.iterate j))
          (measurableSet_singleton c).compl
    have h1 : 1 ≤ cocountableMeasure ℝ
        {x : ℝ | birkhoffSum cocountableAddOneEquiv f n x = (n : ℤ) * c} := by
      have hcompl1 : cocountableMeasure ℝ badSetᶜ = 1 := by
        rw [measure_compl hgood_meas (measure_ne_top _ _), measure_univ, hbad, tsub_zero]
      exact hcompl1 ▸ measure_mono hsub
    have hle1 : cocountableMeasure ℝ
        {x : ℝ | birkhoffSum cocountableAddOneEquiv f n x = (n : ℤ) * c} ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    rw [Measure.real_def, le_antisymm hle1 h1, ENNReal.toReal_one]
  obtain ⟨v, hv⟩ := (satisfiesLatticeLocalCLT_iff _ _).mp hclt
  obtain ⟨hv_pos, hε⟩ := satisfiesLatticeLocalCLTWith_iff_forall_eventually.mp hv
  have h1 : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) < 1 / Real.sqrt (2 * Real.pi * v) + 1 := by
    filter_upwards [hε 1 zero_lt_one] with n hn
    have hpt := hn ((n : ℤ) * c)
    rw [hsum_full n, mul_one] at hpt
    have hexp_le : (1 / Real.sqrt (2 * Real.pi * v)) *
        Real.exp (-((((n : ℤ) * c : ℤ) : ℝ) ^ 2) / (2 * (n : ℝ) * v)) ≤
        1 / Real.sqrt (2 * Real.pi * v) := by
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hv_pos.le)
    linarith [(abs_lt.mp hpt).2, hexp_le]
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / Real.sqrt (2 * Real.pi * v) + 1 ≤ Real.sqrt (n : ℝ) :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n, hlt, hge⟩ := (h1.and hlarge).exists
  exact not_lt.mpr hge hlt

end SharpnessCounterexample

end PaperLib.Dynamics
