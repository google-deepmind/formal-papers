module

public import PaperLib.Statistics.TimeSeries.FunctionalDependence
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Discrete-Time $m$-Dependent Processes and Two-Sided Strict Stationarity

This module develops the foundational theory of discrete-time $m$-dependent stochastic processes
$X : \mathbb{Z} \to \Omega \to E$, exact partial-sum variance identities and uniform upper bounds
for weakly stationary $m$-dependent sequences, and two-sided strict stationarity:

1. **$m$-dependence for $\mathbb{Z}$-indexed processes (`ProbabilityTheory.IsMDependentProcess`)**:
   - Block-$\sigma$-algebra independence across time gaps strictly exceeding $m$, monotonicity in
     $m$, `0`-dependence from mutual independence (`iIndepFun`), lag covariance vanishing for
     $|t - s| > m$, and mutual independence of separated block functionals.
2. **Partial-sum variance identities and bounds**:
   - Exact finite-sample variance identity
     $\mathrm{Var}_\mu(\sum_{t=s}^{s+N-1} X_t) = \sum_{h=-m}^m (N - |h|)_+ \gamma_X(h)$ (and its
     $m < N$ form), the universal uniform bound
     $\mathrm{Var}_\mu(\sum_{t=s}^{s+N-1} X_t) \le (2m + 1) N \gamma_X(0)$, Cesàro convergence
     $N^{-1} \mathrm{Var}_\mu(\sum_{t=1}^N X_t) \to \sum_{h=-m}^m \gamma_X(h)$, and
     nonnegativity of the truncated long-run variance.
3. **Two-sided strict stationarity (`ProbabilityTheory.IsIntStationaryProcess`)**:
   - Shift invariance under `intShift`, distributional invariance of arbitrary shifts, coordinates,
     and contiguous block sums, and weak stationarity (`IsWeaklyStationary`) in $L^2(\mu)$.
4. **Base-case and sharpness witnesses**:
   - The first-order moving-average Rademacher process `maOneCoordProcess` on `ℤ → Bool` is
     strictly stationary and $1$-dependent, while failing $0$-dependence.

## Main declarations

* `ProbabilityTheory.IsMDependentProcess`, `ProbabilityTheory.isMDependentProcess_def`,
  `ProbabilityTheory.isMDependentProcess_iff`,
  `ProbabilityTheory.IsMDependentProcess.indep_blockSigma`,
  `ProbabilityTheory.IsMDependentProcess.mono`,
  `ProbabilityTheory.IsMDependentProcess.of_iIndepFun`,
  `ProbabilityTheory.IsMDependentProcess.indepFun_of_lt`,
  `ProbabilityTheory.IsMDependentProcess.cov_eq_zero_of_lt`,
  `ProbabilityTheory.IsMDependentProcess.indepFun_block_of_gap`.
* `ProbabilityTheory.IsWeaklyStationary.variance_sum_Icc_eq_of_isMDependentProcess`,
  `ProbabilityTheory.IsWeaklyStationary.variance_sum_Icc_eq_of_isMDependentProcess_of_lt`,
  `ProbabilityTheory.IsWeaklyStationary.variance_sum_Icc_le_of_isMDependentProcess`,
  `ProbabilityTheory.IsWeaklyStationary.tendsto_variance_sum_Icc_div_of_isMDependentProcess`,
  `ProbabilityTheory.IsWeaklyStationary.sum_Icc_autocovariance_nonneg_of_isMDependentProcess`.
* `ProbabilityTheory.IsIntStationaryProcess`, `ProbabilityTheory.isIntStationaryProcess_def`,
  `ProbabilityTheory.isIntStationaryProcess_iff`,
  `ProbabilityTheory.IsIntStationaryProcess.aemeasurable`,
  `ProbabilityTheory.IsIntStationaryProcess.measurePreserving_intShift`,
  `ProbabilityTheory.IsIntStationaryProcess.identDistrib_shift`,
  `ProbabilityTheory.IsIntStationaryProcess.identDistrib_coord`,
  `ProbabilityTheory.IsIntStationaryProcess.identDistrib_sum_Icc`,
  `ProbabilityTheory.IsIntStationaryProcess.isWeaklyStationary`.
* `ProbabilityTheory.isIntStationaryProcess_maOneCoordProcess`,
  `ProbabilityTheory.isMDependentProcess_maOneCoordProcess`,
  `ProbabilityTheory.not_isMDependentProcess_zero_maOneCoordProcess`.

## References

* Colin Gallagher, Rebecca Killick, Robert Lund, Xueheng Shi, *Autocovariance Estimation in the
  Presence of Changepoints*, arXiv:2102.10669 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. $m$-Dependent Stochastic Processes on $\mathbb{Z}$ -/

section MDependentDef

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- A discrete-time stochastic process $X : \mathbb{Z} \to \Omega \to E$ is **$m$-dependent**
with respect to a measure $\mu$ if any two interval blocks $[a, b]$ and $[c, d]$ separated by
$b + m < c$ generate independent $\sigma$-algebras under $\mu$. -/
def IsMDependentProcess (X : ℤ → Ω → E) (μ : Measure Ω) (m : ℕ) : Prop :=
  ∀ a b c d : ℤ, a ≤ b → c ≤ d → b + (m : ℤ) < c →
    Indep (TauCeti.Probability.blockSigma X (Set.Icc a b))
      (TauCeti.Probability.blockSigma X (Set.Icc c d)) μ

/-- Definitional unfolding of `ProbabilityTheory.IsMDependentProcess`. -/
lemma isMDependentProcess_def (X : ℤ → Ω → E) (μ : Measure Ω) (m : ℕ) :
    IsMDependentProcess X μ m =
      (∀ a b c d : ℤ, a ≤ b → c ≤ d → b + (m : ℤ) < c →
        Indep (TauCeti.Probability.blockSigma X (Set.Icc a b))
          (TauCeti.Probability.blockSigma X (Set.Icc c d)) μ) := by
  unfold IsMDependentProcess; rfl

/-- Equivalence characterization of `ProbabilityTheory.IsMDependentProcess`. -/
@[simp, grind =]
lemma isMDependentProcess_iff {X : ℤ → Ω → E} {μ : Measure Ω} {m : ℕ} :
    IsMDependentProcess X μ m ↔
      ∀ a b c d : ℤ, a ≤ b → c ≤ d → b + (m : ℤ) < c →
        Indep (TauCeti.Probability.blockSigma X (Set.Icc a b))
          (TauCeti.Probability.blockSigma X (Set.Icc c d)) μ := by
  unfold IsMDependentProcess; exact Iff.rfl

/-- Separated interval blocks of an $m$-dependent process generate independent $\sigma$-algebras. -/
theorem IsMDependentProcess.indep_blockSigma {X : ℤ → Ω → E} {μ : Measure Ω} {m : ℕ}
    (h : IsMDependentProcess X μ m) {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d)
    (hsep : b + (m : ℤ) < c) :
    Indep (TauCeti.Probability.blockSigma X (Set.Icc a b))
      (TauCeti.Probability.blockSigma X (Set.Icc c d)) μ :=
  (isMDependentProcess_iff.mp h) a b c d hab hcd hsep

/-- Monotonicity of `ProbabilityTheory.IsMDependentProcess` in the dependence lag `m`. -/
theorem IsMDependentProcess.mono {X : ℤ → Ω → E} {μ : Measure Ω} {m m' : ℕ}
    (h : IsMDependentProcess X μ m) (hmm' : m ≤ m') : IsMDependentProcess X μ m' :=
  isMDependentProcess_iff.mpr fun a b c d hab hcd hsep ↦
    h.indep_blockSigma hab hcd (lt_of_le_of_lt (by omega) hsep)

/-- Any mutually independent family `X : ℤ → Ω → E` of measurable random variables is
`0`-dependent. -/
theorem IsMDependentProcess.of_iIndepFun {X : ℤ → Ω → E} {μ : Measure Ω}
    (hind : iIndepFun X μ) (hX : ∀ t : ℤ, Measurable (X t)) :
    IsMDependentProcess X μ 0 := by
  rw [isMDependentProcess_iff]
  intro a b c d _ _ hsep
  refine TauCeti.Probability.indep_blockSigma_of_disjoint hind hX ?_
  rw [Set.disjoint_left]
  intro t ht1 ht2
  simp only [Set.mem_Icc] at ht1 ht2
  omega

/-- Coordinates of an $m$-dependent process at indices separated by $|t - s| > m$ are
independent. -/
theorem IsMDependentProcess.indepFun_of_lt {X : ℤ → Ω → E} {μ : Measure Ω} {m : ℕ}
    (h : IsMDependentProcess X μ m) {t s : ℤ} (hts : (m : ℤ) < |t - s|) :
    IndepFun (X t) (X s) μ := by
  rcases lt_or_ge (t - s) 0 with hneg | hpos
  · have hsep : t + (m : ℤ) < s := by
      rw [abs_of_neg hneg] at hts
      omega
    exact indep_of_indep_of_le (h.indep_blockSigma le_rfl le_rfl hsep)
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.left_mem_Icc.mpr le_rfl)).comap_le
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.left_mem_Icc.mpr le_rfl)).comap_le
  · have hsep : s + (m : ℤ) < t := by
      rw [abs_of_nonneg hpos] at hts
      omega
    exact (indep_of_indep_of_le (h.indep_blockSigma le_rfl le_rfl hsep)
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.left_mem_Icc.mpr le_rfl)).comap_le
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (Set.left_mem_Icc.mpr le_rfl)).comap_le).symm

/-- For an $m$-dependent real-valued process, coordinates separated by $|t - s| > m$ have zero
covariance. -/
theorem IsMDependentProcess.cov_eq_zero_of_lt {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    {m : ℕ} (h : IsMDependentProcess X μ m) {t s : ℤ}
    (hXt : MemLp (X t) 2 μ) (hXs : MemLp (X s) 2 μ) (hts : (m : ℤ) < |t - s|) :
    cov[X t, X s; μ] = 0 :=
  (h.indepFun_of_lt hts).covariance_eq_zero hXt hXs

private lemma iIndepFun_fin_succ_of_prefix {Ω' β : Type*} [MeasurableSpace Ω'] [MeasurableSpace β]
    {μ : Measure Ω'} {k : ℕ} {Y : ℕ → Ω' → β}
    (hpref : iIndepFun (fun j : Fin k ↦ Y j.val) μ)
    (hlast : IndepFun (fun ω (j : Fin k) ↦ Y j.val ω) (Y k) μ) :
    iIndepFun (fun j : Fin (k + 1) ↦ Y j.val) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S' : Finset (Fin k) := S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn
  have hS'_mem : ∀ j ∈ S', MeasurableSet (sets j.castSucc) := fun j hj ↦
    hsets j.castSucc (Finset.mem_preimage.mp hj)
  by_cases hlast_mem : Fin.last k ∈ S
  · have hSunion : S = insert (Fin.last k) (S'.image Fin.castSucc) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hlast_mem]
      · simp [S']
    have hnotmem : Fin.last k ∉ S'.image Fin.castSucc := by simp
    let U : Set (Fin k → β) := {y : Fin k → β | ∀ j ∈ S', y j ∈ sets j.castSucc}
    have hinter : (⋂ i ∈ S, Y i.val ⁻¹' sets i) =
        ((fun ω (j : Fin k) ↦ Y j.val ω) ⁻¹' U) ∩ (Y k ⁻¹' sets (Fin.last k)) := by
      ext ω
      rw [hSunion]
      simp only [U, Finset.mem_insert, iInter_iInter_eq_or_left, Finset.mem_image,
        iInter_exists, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq,
        Fin.val_last, and_comm]
      refine and_congr_right fun _ ↦ ⟨fun h j hj ↦ h j.castSucc j ⟨rfl, hj⟩, ?_⟩
      rintro h _ j ⟨rfl, hj⟩
      exact h j hj
    have hmeas_pref : MeasurableSet U := by
      have hU : U = ⋂ j ∈ S', (fun y : Fin k → β ↦ y j) ⁻¹' sets j.castSucc := by
        ext y; simp [U]
      rw [hU]
      exact Finset.measurableSet_biInter S' fun j hj ↦
        (measurable_pi_apply j) (hS'_mem j hj)
    have hmeas_last : MeasurableSet (sets (Fin.last k)) := hsets (Fin.last k) hlast_mem
    have hind_pair := hlast.measure_inter_preimage_eq_mul U (sets (Fin.last k))
      hmeas_pref hmeas_last
    have hpref_eq := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpref) S' hS'_mem
    have hpre_eq :
        ((fun ω (j : Fin k) ↦ Y j.val ω) ⁻¹' U) = ⋂ j ∈ S', Y j.val ⁻¹' sets j.castSucc := by
      ext ω; simp [U]
    rw [hinter, hind_pair, hpre_eq, hpref_eq, hSunion, Finset.prod_insert hnotmem,
      Finset.prod_image (Fin.castSucc_injective k).injOn, mul_comm]
    rfl
  · have hSunion : S = S'.image Fin.castSucc := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hlast_mem]
      · simp [S']
    have hinter : (⋂ i ∈ S, Y i.val ⁻¹' sets i) = ⋂ j ∈ S', Y j.val ⁻¹' sets j.castSucc := by
      ext ω
      rw [hSunion]
      simp only [Finset.mem_image, iInter_exists, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h j hj ↦ h j.castSucc j ⟨hj, rfl⟩, ?_⟩
      rintro h _ j ⟨hj, rfl⟩
      exact h j hj
    rw [hinter, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hpref) S' hS'_mem, hSunion,
      Finset.prod_image (Fin.castSucc_injective k).injOn]
    rfl

/-- Any finite sequence of block-measurable functionals on intervals $[a_j, b_j]$ separated by
$b_j + m < a_{j+1}$ under an $m$-dependent process is mutually independent (`iIndepFun`). -/
theorem IsMDependentProcess.indepFun_block_of_gap {X : ℤ → Ω → E} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m k : ℕ} (h : IsMDependentProcess X μ m)
    {a b : ℕ → ℤ} (hab : ∀ j < k, a j ≤ b j)
    (hgap : ∀ j, j + 1 < k → b j + (m : ℤ) < a (j + 1))
    {β : Type*} [MeasurableSpace β] {Y : ℕ → Ω → β}
    (hY_block : ∀ j < k, Measurable[TauCeti.Probability.blockSigma X (Set.Icc (a j) (b j))] (Y j)) :
    iIndepFun (fun j : Fin k ↦ Y j.val) μ := by
  induction k with
  | zero =>
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S _ _
    rw [Finset.eq_empty_of_isEmpty S]
    simp
  | succ k ih =>
    have hpref : iIndepFun (fun j : Fin k ↦ Y j.val) μ :=
      ih (fun j hj ↦ hab j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hgap j (Nat.lt_succ_of_lt hj))
        (fun j hj ↦ hY_block j (Nat.lt_succ_of_lt hj))
    refine iIndepFun_fin_succ_of_prefix hpref ?_
    cases k with
    | zero =>
      rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s t _ _
      let f0 : Ω → (Fin 0 → β) := fun ω j ↦ Y j.val ω
      change μ (f0 ⁻¹' s ∩ Y 0 ⁻¹' t) = μ (f0 ⁻¹' s) * μ (Y 0 ⁻¹' t)
      by_cases hex : ∃ ω : Ω, f0 ω ∈ s
      · obtain ⟨ω₀, hω₀⟩ := hex
        have hs : f0 ⁻¹' s = Set.univ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_univ, iff_true]
          convert hω₀
        rw [hs, Set.univ_inter, measure_univ, one_mul]
      · have hs : f0 ⁻¹' s = ∅ := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          exact fun hω ↦ hex ⟨ω, hω⟩
        rw [hs, Set.empty_inter, measure_empty, zero_mul]
    | succ k' =>
      have ha_mono : ∀ i j, i ≤ j → j < k' + 2 → a i ≤ a j := by
        intro i j hij hj
        induction hij with
        | refl => exact le_rfl
        | @step d hid ihd =>
          have h1 := hab d (Nat.lt_of_succ_lt hj)
          have h2 := hgap d hj
          have h3 := ihd (Nat.lt_of_succ_lt hj)
          have h4 : a (d + 1) = a d.succ := rfl
          omega
      have hb_mono : ∀ i j, i ≤ j → j < k' + 2 → b i ≤ b j := by
        intro i j hij hj
        induction hij with
        | refl => exact le_rfl
        | @step d hid ihd =>
          have h1 := hab (d + 1) hj
          have h2 := hgap d hj
          have h3 := ihd (Nat.lt_of_succ_lt hj)
          have h4 : b (d + 1) = b d.succ := rfl
          omega
      have hsub : ∀ j : Fin (k' + 1),
          Set.Icc (a j.val) (b j.val) ⊆ Set.Icc (a 0) (b k') := fun j ↦
        Set.Icc_subset_Icc (ha_mono 0 j.val (Nat.zero_le _) (Nat.lt_succ_of_lt j.isLt))
          (hb_mono j.val k' (Nat.lt_succ_iff.mp j.isLt) (by omega))
      have hmeas_vec :
          Measurable[TauCeti.Probability.blockSigma X (Set.Icc (a 0) (b k'))]
            (fun ω (j : Fin (k' + 1)) ↦ Y j.val ω) :=
        (@measurable_pi_iff _ _ _
            (TauCeti.Probability.blockSigma X (Set.Icc (a 0) (b k'))) _ _).mpr
          fun j ↦ (hY_block j.val (Nat.lt_succ_of_lt j.isLt)).mono
            (TauCeti.Probability.blockSigma_mono (hsub j)) le_rfl
      have hab0k : a 0 ≤ b k' :=
        (hab 0 (by omega)).trans (hb_mono 0 k' (Nat.zero_le _) (by omega))
      exact indep_of_indep_of_le
        (h.indep_blockSigma hab0k (hab (k' + 1) (by omega)) (hgap k' (by omega)))
        hmeas_vec.comap_le (hY_block (k' + 1) (by omega)).comap_le

end MDependentDef

/-! ### 2. Stationary $m$-Dependent Partial-Sum Variance Identities and Bounds -/

section StationaryVariance

private lemma sum_Icc_eq_sum_range_shift {Ω : Type*} (X : ℤ → Ω → ℝ) (s : ℤ) (N : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc s (s + (N : ℤ) - 1), X t ω =
      ∑ j ∈ Finset.range N, X (s + (j : ℤ)) ω := by
  symm
  refine Finset.sum_bij (fun j _ ↦ s + (j : ℤ)) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ by omega) (fun t ht ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_range] at hj
    simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_Icc] at ht
    exact ⟨(t - s).toNat, Finset.mem_range.mpr (by omega), by omega⟩

private lemma autocovariance_shift {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℤ → Ω → ℝ} (hX : IsWeaklyStationary X μ) (s h : ℤ) :
    autocovariance (fun t ↦ X (t + s)) μ h = autocovariance X μ h := by
  rw [autocovariance_apply, autocovariance_apply, hX.cov_eq_autocovariance (h + s) (0 + s)]
  congr 1; omega

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x t hx ih =>
    have heq : (fun n ↦ ∑ i ∈ insert x t, f i n) = fun n ↦ f x n + ∑ i ∈ t, f i n := by
      ext n; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Exact partial-sum variance identity for weakly stationary $m$-dependent processes**:
for every $N \in \mathbb{N}$ and $s \in \mathbb{Z}$,
$\mathrm{Var}_\mu(\sum_{t = s}^{s + N - 1} X_t) = \sum_{h = -m}^{m} (N - |h|)_+ \gamma_X(h)$. -/
theorem IsWeaklyStationary.variance_sum_Icc_eq_of_isMDependentProcess {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {m : ℕ} (hm : IsMDependentProcess X μ m) (s : ℤ) (N : ℕ) :
    Var[∑ t ∈ Finset.Icc s (s + (N : ℤ) - 1), X t; μ] =
      ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((N - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
  have hfun : (∑ t ∈ Finset.Icc s (s + (N : ℤ) - 1), X t) =
      ∑ j ∈ Finset.range N, (fun t ↦ X (t + s)) (j : ℤ) := by
    ext ω
    simp only [Finset.sum_apply, add_comm _ s]
    exact sum_Icc_eq_sum_range_shift X s N ω
  rw [hfun]
  cases N with
  | zero => simp
  | succ n =>
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hshift : IsWeaklyStationary (fun t ↦ X (t + s)) μ := hX.shift s
    have hfejer := hshift.variance_sum_range_div_eq_sum_Icc hn
    have hn0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hvar : Var[∑ j ∈ Finset.range (n + 1), (fun t ↦ X (t + s)) (j : ℤ); μ] =
        ∑ h ∈ Finset.Icc (-((n + 1 : ℕ) - 1 : ℤ)) (((n + 1 : ℕ) - 1 : ℤ)),
          (((n + 1) - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
      have hmul := congrArg (· * ((n + 1 : ℕ) : ℝ)) hfejer
      rw [div_mul_cancel₀ _ hn0, Finset.sum_mul] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hle : h.natAbs ≤ n + 1 := by simp only [Finset.mem_Icc] at hh; omega
      rw [autocovariance_shift hX s h, sub_mul, one_mul, sub_mul,
        mul_assoc ((h.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)),
        mul_comm (autocovariance X μ h) ((n + 1 : ℕ) : ℝ),
        ← mul_assoc ((h.natAbs : ℝ) / ((n + 1 : ℕ) : ℝ)),
        div_mul_cancel₀ _ hn0, Nat.cast_sub hle, sub_mul]
    rw [hvar]
    let M : ℕ := max m (n + 1)
    let bigSet : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hsub1 :
        Finset.Icc (-((n + 1 : ℕ) - 1 : ℤ)) (((n + 1 : ℕ) - 1 : ℤ)) ⊆ bigSet := fun h hh ↦ by
      simp only [Finset.mem_Icc, bigSet, M] at hh ⊢; omega
    have hsub2 : Finset.Icc (-(m : ℤ)) (m : ℤ) ⊆ bigSet := fun h hh ↦ by
      simp only [Finset.mem_Icc, bigSet, M] at hh ⊢; omega
    have heq1 :
        (∑ h ∈ Finset.Icc (-((n + 1 : ℕ) - 1 : ℤ)) (((n + 1 : ℕ) - 1 : ℤ)),
          (((n + 1) - h.natAbs : ℕ) : ℝ) * autocovariance X μ h) =
        ∑ h ∈ bigSet, (((n + 1) - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
      refine Finset.sum_subset hsub1 fun h _ hnot ↦ ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hsub0 : n + 1 - h.natAbs = 0 := by omega
      rw [hsub0, Nat.cast_zero, zero_mul]
    have heq2 :
        (∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
          (((n + 1) - h.natAbs : ℕ) : ℝ) * autocovariance X μ h) =
        ∑ h ∈ bigSet, (((n + 1) - h.natAbs : ℕ) : ℝ) * autocovariance X μ h := by
      refine Finset.sum_subset hsub2 fun h _ hnot ↦ ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hnot
      have hgt : (m : ℤ) < |h - 0| := by
        rw [sub_zero]
        rcases hnot with hlt | hgt <;>
          [rw [abs_of_neg (by omega)]; rw [abs_of_nonneg (by omega)]] <;> omega
      rw [autocovariance_apply, hm.cov_eq_zero_of_lt (hX.memLp h) (hX.memLp 0) hgt, mul_zero]
    rw [heq1, heq2]

/-- When $m < N$, $\mathrm{Var}_\mu(\sum_{t = 1}^N X_t) = \sum_{h = -m}^m (N - |h|) \gamma_X(h)$. -/
theorem IsWeaklyStationary.variance_sum_Icc_eq_of_isMDependentProcess_of_lt {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {m N : ℕ} (hm : IsMDependentProcess X μ m) (hmN : m < N) :
    Var[∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t; μ] =
      ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((N : ℝ) - (h.natAbs : ℝ)) * autocovariance X μ h := by
  have h1 : (1 : ℤ) + (N : ℤ) - 1 = (N : ℤ) := by omega
  rw [← h1, hX.variance_sum_Icc_eq_of_isMDependentProcess hm 1 N]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  simp only [Finset.mem_Icc] at hh
  have hle : h.natAbs ≤ N := by omega
  rw [Nat.cast_sub hle]

/-- **Uniform variance upper bound** for weakly stationary $m$-dependent partial sums:
$\mathrm{Var}_\mu(\sum_{t = s}^{s + N - 1} X_t) \le (2m + 1) N \gamma_X(0)$ for all
$N \in \mathbb{N}$. -/
theorem IsWeaklyStationary.variance_sum_Icc_le_of_isMDependentProcess {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {m : ℕ} (hm : IsMDependentProcess X μ m) (s : ℤ) (N : ℕ) :
    Var[∑ t ∈ Finset.Icc s (s + (N : ℤ) - 1), X t; μ] ≤
      ((2 * m + 1 : ℕ) : ℝ) * (N : ℝ) * autocovariance X μ 0 := by
  rw [hX.variance_sum_Icc_eq_of_isMDependentProcess hm s N]
  have hcard : (Finset.Icc (-(m : ℤ)) (m : ℤ)).card = 2 * m + 1 := by
    rw [Int.card_Icc]; omega
  calc ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
        ((N - h.natAbs : ℕ) : ℝ) * autocovariance X μ h
      ≤ ∑ _h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (N : ℝ) * autocovariance X μ 0 := by
        refine Finset.sum_le_sum fun h _ ↦ ?_
        have h1 : ((N - h.natAbs : ℕ) : ℝ) ≤ (N : ℝ) :=
          Nat.cast_le.mpr (Nat.sub_le N h.natAbs)
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul h1 (hX.abs_autocovariance_le h) (abs_nonneg _) (Nat.cast_nonneg _)
    _ = ((2 * m + 1 : ℕ) : ℝ) * (N : ℝ) * autocovariance X μ 0 := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

/-- **Asymptotic variance rate** for weakly stationary $m$-dependent processes:
$N^{-1} \mathrm{Var}_\mu(\sum_{t=1}^N X_t) \to \sum_{h = -m}^m \gamma_X(h)$ as $N \to \infty$. -/
theorem IsWeaklyStationary.tendsto_variance_sum_Icc_div_of_isMDependentProcess {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {m : ℕ} (hm : IsMDependentProcess X μ m) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Var[∑ t ∈ Finset.Icc (1 : ℤ) (N : ℤ), X t; μ])
      atTop (𝓝 (∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h)) := by
  have hlim : Tendsto (fun N : ℕ ↦ ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      (1 - (h.natAbs : ℝ) / (N : ℝ)) * autocovariance X μ h)
      atTop (𝓝 (∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h)) := by
    refine tendsto_finset_sum_real _ _ _ fun h _ ↦ ?_
    have hdiv : Tendsto (fun N : ℕ ↦ (h.natAbs : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (h.natAbs : ℝ)
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul_const (autocovariance X μ h)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop m] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hX.variance_sum_Icc_eq_of_isMDependentProcess_of_lt hm hN, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  field_simp [hN0]

/-- Nonnegativity of the truncated long-run variance $\sum_{h=-m}^m \gamma_X(h) \ge 0$ for any
weakly stationary $m$-dependent process on a probability space. -/
theorem IsWeaklyStationary.sum_Icc_autocovariance_nonneg_of_isMDependentProcess {X : ℤ → Ω → ℝ}
    (hX : IsWeaklyStationary X μ) {m : ℕ} (hm : IsMDependentProcess X μ m) :
    0 ≤ ∑ h ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), autocovariance X μ h :=
  ge_of_tendsto' (hX.tendsto_variance_sum_Icc_div_of_isMDependentProcess hm) fun N ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (variance_nonneg _ _)

end StationaryVariance

/-! ### 3. Two-Sided Strict Stationarity -/

section StrictStationarity

variable {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- A discrete-time stochastic process $X : \mathbb{Z} \to \Omega \to \alpha$ is **strictly
stationary** with respect to $\mu$ if every coordinate $X_t$ is $\mu$-almost everywhere measurable
and the two-sided left shift `intShift α` preserves the trajectory law
$\mu.\mathrm{map}(\omega \mapsto (t \mapsto X_t(\omega)))$. -/
def IsIntStationaryProcess (X : ℤ → Ω → α) (μ : Measure Ω) : Prop :=
  (∀ t : ℤ, AEMeasurable (X t) μ) ∧
    MeasurePreserving (intShift α)
      (μ.map (fun ω t ↦ X t ω)) (μ.map (fun ω t ↦ X t ω))

/-- Definitional unfolding of `ProbabilityTheory.IsIntStationaryProcess`. -/
lemma isIntStationaryProcess_def (X : ℤ → Ω → α) (μ : Measure Ω) :
    IsIntStationaryProcess X μ =
      ((∀ t : ℤ, AEMeasurable (X t) μ) ∧
        MeasurePreserving (intShift α)
          (μ.map (fun ω t ↦ X t ω)) (μ.map (fun ω t ↦ X t ω))) := by
  unfold IsIntStationaryProcess; rfl

/-- Equivalence characterization of `ProbabilityTheory.IsIntStationaryProcess`. -/
@[simp, grind =]
lemma isIntStationaryProcess_iff {X : ℤ → Ω → α} {μ : Measure Ω} :
    IsIntStationaryProcess X μ ↔
      (∀ t : ℤ, AEMeasurable (X t) μ) ∧
        MeasurePreserving (intShift α)
          (μ.map (fun ω t ↦ X t ω)) (μ.map (fun ω t ↦ X t ω)) := by
  unfold IsIntStationaryProcess; exact Iff.rfl

/-- Every coordinate of a strictly stationary process is $\mu$-almost everywhere measurable. -/
lemma IsIntStationaryProcess.aemeasurable {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) (t : ℤ) : AEMeasurable (X t) μ := hX.1 t

/-- The two-sided left shift preserves the trajectory law of a strictly stationary process. -/
lemma IsIntStationaryProcess.measurePreserving_intShift {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) :
    MeasurePreserving (intShift α)
      (μ.map (fun ω t ↦ X t ω)) (μ.map (fun ω t ↦ X t ω)) := hX.2

private def intRightShift (β : Type*) (x : ℤ → β) (t : ℤ) : β := x (t - 1)

private lemma measurable_intRightShift (β : Type*) [MeasurableSpace β] :
    Measurable (intRightShift β) :=
  Measurable.of_eval fun t ↦ measurable_pi_apply (t - 1)

private lemma intRightShift_iterate_apply (β : Type*) (n : ℕ) (x : ℤ → β) (t : ℤ) :
    (intRightShift β)^[n] x t = x (t - (n : ℤ)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, intRightShift]
    push_cast
    ring_nf

private lemma intRightShift_comp_intShift (β : Type*) :
    intRightShift β ∘ intShift β = id := by
  ext x t
  simp [intRightShift, intShift_apply]

/-- For every integer shift $k \in \mathbb{Z}$, the shifted trajectory process
$\omega \mapsto (t \mapsto X_{t + k}(\omega))$ has the same distribution as
$\omega \mapsto (t \mapsto X_t(\omega))$. -/
theorem IsIntStationaryProcess.identDistrib_shift {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) (k : ℤ) :
    IdentDistrib (fun ω t ↦ X (t + k) ω) (fun ω t ↦ X t ω) μ μ := by
  have hpath : AEMeasurable (fun ω t ↦ X t ω) μ := AEMeasurable.of_eval hX.aemeasurable
  have hpath_k : AEMeasurable (fun ω t ↦ X (t + k) ω) μ :=
    AEMeasurable.of_eval fun t ↦ hX.aemeasurable (t + k)
  refine ⟨hpath_k, hpath, ?_⟩
  set P : Measure (ℤ → α) := μ.map (fun ω t ↦ X t ω)
  have hmp_left : MeasurePreserving (intShift α) P P := hX.measurePreserving_intShift
  have hmp_right : MeasurePreserving (intRightShift α) P P := by
    refine ⟨measurable_intRightShift α, ?_⟩
    calc P.map (intRightShift α)
        = (P.map (intShift α)).map (intRightShift α) := by rw [hmp_left.map_eq]
      _ = P.map (intRightShift α ∘ intShift α) :=
          Measure.map_map (measurable_intRightShift α) measurable_intShift
      _ = P := by rw [intRightShift_comp_intShift, Measure.map_id]
  cases k with
  | ofNat n =>
    have hcomp : (fun ω t ↦ X (t + Int.ofNat n) ω) = (intShift α)^[n] ∘ (fun ω t ↦ X t ω) := by
      ext ω t; exact (intShift_iterate_apply α n (fun s ↦ X s ω) t).symm
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((measurable_intShift (E := α)).iterate n).aemeasurable hpath,
      (hmp_left.iterate n).map_eq]
  | negSucc n =>
    have hcomp : (fun ω t ↦ X (t + Int.negSucc n) ω) =
        (intRightShift α)^[n + 1] ∘ (fun ω t ↦ X t ω) := by
      ext ω t
      rw [Function.comp_apply, intRightShift_iterate_apply]
      congr 1
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      ((measurable_intRightShift α).iterate (n + 1)).aemeasurable hpath,
      (hmp_right.iterate (n + 1)).map_eq]

/-- Any two coordinates $X_t$ and $X_s$ of a strictly stationary process are identically
distributed. -/
theorem IsIntStationaryProcess.identDistrib_coord {X : ℤ → Ω → α} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) (t s : ℤ) :
    IdentDistrib (X t) (X s) μ μ := by
  have hid := (hX.identDistrib_shift (t - s)).comp (measurable_pi_apply s)
  have heq : ((fun f : ℤ → α ↦ f s) ∘ fun ω t_1 ↦ X (t_1 + (t - s)) ω) = X t := by
    ext ω; simp
  rwa [heq] at hid

/-- Any two contiguous block sums of the same length $n \in \mathbb{N}$ of a strictly stationary
real-valued process are identically distributed. -/
theorem IsIntStationaryProcess.identDistrib_sum_Icc {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) (s₁ s₂ : ℤ) (n : ℕ) :
    IdentDistrib (fun ω ↦ ∑ t ∈ Finset.Icc s₁ (s₁ + (n : ℤ) - 1), X t ω)
      (fun ω ↦ ∑ t ∈ Finset.Icc s₂ (s₂ + (n : ℤ) - 1), X t ω) μ μ := by
  let φ : (ℤ → ℝ) → ℝ := fun y ↦ ∑ j ∈ Finset.range n, y (s₂ + (j : ℤ))
  have hφ : Measurable φ :=
    Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply (s₂ + (j : ℤ))
  have hid := (hX.identDistrib_shift (s₁ - s₂)).comp hφ
  have hL : (φ ∘ fun ω t ↦ X (t + (s₁ - s₂)) ω) =
      fun ω ↦ ∑ t ∈ Finset.Icc s₁ (s₁ + (n : ℤ) - 1), X t ω := by
    ext ω
    simp only [Function.comp_apply, φ]
    rw [sum_Icc_eq_sum_range_shift]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1; omega
  have hR : (φ ∘ fun ω t ↦ X t ω) =
      fun ω ↦ ∑ t ∈ Finset.Icc s₂ (s₂ + (n : ℤ) - 1), X t ω := by
    ext ω
    simp only [Function.comp_apply, φ]
    rw [sum_Icc_eq_sum_range_shift]
  rwa [hL, hR] at hid

/-- Every strictly stationary real-valued process with $X_0 \in L^2(\mu)$ is weakly stationary
(`IsWeaklyStationary`). -/
theorem IsIntStationaryProcess.isWeaklyStationary {X : ℤ → Ω → ℝ} {μ : Measure Ω}
    (hX : IsIntStationaryProcess X μ) (h0 : MemLp (X 0) 2 μ) :
    IsWeaklyStationary X μ := by
  have hmem : ∀ t : ℤ, MemLp (X t) 2 μ := fun t ↦ (hX.identDistrib_coord 0 t).memLp_snd h0
  have hint : ∀ t : ℤ, ∫ ω, X t ω ∂μ = ∫ ω, X 0 ω ∂μ := fun t ↦
    (hX.identDistrib_coord t 0).integral_eq
  refine ⟨hmem, hint, fun t s ↦ ?_⟩
  let ψ : (ℤ → ℝ) → ℝ × ℝ := fun y ↦ (y (t - s), y 0)
  have hψ : Measurable ψ := (measurable_pi_apply (t - s)).prodMk (measurable_pi_apply 0)
  have hid := (hX.identDistrib_shift s).comp hψ
  have hL : (ψ ∘ fun ω t_1 ↦ X (t_1 + s) ω) = fun ω ↦ (X t ω, X s ω) := by
    funext ω
    simp [ψ]
  have hR : (ψ ∘ fun ω t_1 ↦ X t_1 ω) = fun ω ↦ (X (t - s) ω, X 0 ω) := rfl
  rw [hL, hR] at hid
  let m₁ : ℝ := ∫ ω, X 0 ω ∂μ
  have hprod : IdentDistrib (fun ω ↦ (X t ω - m₁) * (X s ω - m₁))
      (fun ω ↦ (X (t - s) ω - m₁) * (X 0 ω - m₁)) μ μ :=
    hid.comp ((measurable_fst.sub measurable_const).mul (measurable_snd.sub measurable_const))
  rw [covariance, covariance]
  have h1 : μ[X t] = m₁ := hint t
  have h2 : μ[X s] = m₁ := hint s
  have h3 : μ[X (t - s)] = m₁ := hint (t - s)
  have h4 : μ[X 0] = m₁ := rfl
  rw [h1, h2, h3, h4]
  exact hprod.integral_eq

end StrictStationarity

/-! ### 4. Base-Case and Sharpness Witnesses -/

section Witnesses

/-- The MA(1) Rademacher coordinate process `maOneCoordProcess` on `ℤ → Bool` is strictly
stationary (`IsIntStationaryProcess`) under
`Measure.infinitePi (Function.const ℤ fairCoinMeasure)`. -/
theorem isIntStationaryProcess_maOneCoordProcess :
    IsIntStationaryProcess maOneCoordProcess
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hφ : Measurable φ := Measurable.of_discrete
  have hmeas : ∀ t : ℤ, Measurable (maOneCoordProcess t) := fun t ↦
    (hφ.comp (measurable_pi_apply t)).add (hφ.comp (measurable_pi_apply (t - 1)))
  refine ⟨fun t ↦ (hmeas t).aemeasurable, ?_⟩
  let F : (ℤ → Bool) → (ℤ → ℝ) := fun ω t ↦ maOneCoordProcess t ω
  have hF : Measurable F := Measurable.of_eval hmeas
  have hcomm : F ∘ intShift Bool = intShift ℝ ∘ F := by
    ext ω t
    simp only [Function.comp_apply, F, maOneCoordProcess_apply, rademacherCoordProcess_apply,
      intShift_apply, sub_add_cancel, add_sub_cancel_right]
    rfl
  have hmp := measurePreserving_intShift_infinitePi_const fairCoinMeasure
  refine ⟨measurable_intShift, ?_⟩
  change ((Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure).map F).map (intShift ℝ) =
    (Measure.infinitePi fun _ : ℤ ↦ fairCoinMeasure).map F
  rw [Measure.map_map measurable_intShift hF, ← hcomm,
    ← Measure.map_map hF measurable_intShift, hmp.map_eq]

/-- The MA(1) Rademacher coordinate process `maOneCoordProcess` is `1`-dependent under
`Measure.infinitePi (Function.const ℤ fairCoinMeasure)`. -/
theorem isMDependentProcess_maOneCoordProcess :
    IsMDependentProcess maOneCoordProcess
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) 1 := by
  rw [isMDependentProcess_iff]
  intro a b c d _ _ hsep
  let μ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let Z : ℤ → (ℤ → Bool) → Bool := fun s ω ↦ ω s
  have hZ_indep : iIndepFun Z μ :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairCoinMeasure) (fun _ : ℤ ↦ measurable_id)
  have hsub (u v : ℤ) :
      TauCeti.Probability.blockSigma maOneCoordProcess (Set.Icc u v) ≤
        TauCeti.Probability.blockSigma Z (Set.Icc (u - 1) v) := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro t ht
    simp only [Set.mem_Icc] at ht
    have ht0 : Measurable[TauCeti.Probability.blockSigma Z (Set.Icc (u - 1) v)] (Z t) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (Set.mem_Icc.mpr ⟨by omega, ht.2⟩)
    have ht1 : Measurable[TauCeti.Probability.blockSigma Z (Set.Icc (u - 1) v)] (Z (t - 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
        (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
    let φ : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hφ : Measurable φ := Measurable.of_discrete
    exact (hφ.comp ht0).add (hφ.comp ht1)
  have hdisj : Disjoint (Set.Icc (a - 1) b) (Set.Icc (c - 1) d) := by
    rw [Set.disjoint_left]
    intro s hs1 hs2
    simp only [Set.mem_Icc] at hs1 hs2
    omega
  exact indep_of_indep_of_le
    (TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
      (fun s ↦ measurable_pi_apply s) hdisj)
    (hsub a b) (hsub c d)

/-- The MA(1) Rademacher coordinate process `maOneCoordProcess` is not `0`-dependent. -/
theorem not_isMDependentProcess_zero_maOneCoordProcess :
    ¬ IsMDependentProcess maOneCoordProcess
        (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) 0 := by
  intro h0
  have hcov := h0.cov_eq_zero_of_lt
    (isWeaklyStationary_maOneCoordProcess.memLp 1)
    (isWeaklyStationary_maOneCoordProcess.memLp 0) (by norm_num : (0 : ℤ) < |(1 : ℤ) - 0|)
  rw [cov_maOneCoordProcess_one_zero] at hcov
  exact one_ne_zero hcov

end Witnesses

end ProbabilityTheory
