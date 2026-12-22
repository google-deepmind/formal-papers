module

public import PaperLib.Probability.IncreasingSubsequence.Basic
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.IncreasingSubsequence.InhomogeneousCoupling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Asymptotic Laws for Longest Increasing Subsequences

Unconditional standard Lean axioms proofs of the asymptotic laws for the longest increasing
subsequence of uniform random permutations and inhomogeneous planar point configurations in
$[0, 1]^2$:

1. **Deuschel–Zeitouni theorem** (`ProbabilityTheory.deuschelZeitouni_planar_lis_tendstoInProb`):
   proved under standard Lean axioms from
   `ProbabilityTheory.tendsto_pi_measureReal_abs_finPointLIS_div_sqrt_sub`
   (`InhomogeneousCoupling`) via `(hX_indep N).hasLaw_pi (hX_law N)`, showing
   $N^{-1/2} \mathrm{LIS}_{\mathrm{pt}}(X_0^{(N)}, \dots, X_{N - 1}^{(N)}) \to K_\rho$ in
   probability for any $C_b^1$ bounded-below probability density $\rho$ on $[0, 1]^2$, together
   with rank-permutation convergence, convergence in `MeasureTheory.TendstoInMeasure` on a common
   probability space, and the uniform permutation law $N^{-1/2}\mathrm{LIS}(\sigma_N) \to 2$ in
   probability.
2. **Joint-hypothesis witness (under standard Lean axioms)**: non-vacuous instantiation of
   `deuschelZeitouni_planar_lis_tendstoInProb` for the uniform density $\rho \equiv 1$ on
   $[0, 1]^2$ and standard i.i.d. coordinate projections.
3. **Vershik–Kerov and Logan–Shepp theorem** (`Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto`):
   derived from `ProbabilityTheory.deuschelZeitouni_planar_lis_tendstoInProb` specialized to the
   constant uniform density $\rho \equiv 1$ ($K_1 = 2$) by upgrading convergence in probability
   $N^{-1/2}\mathrm{LIS}(\sigma_N) \to 2$ to $L^1$ expectation $\ell_N / (2\sqrt{N}) \to 1$ via
   uniform integrability from the union bound $\mathbb{P}(\mathrm{LIS}(\sigma_N) \ge k) \le
   \binom{N}{k} / k! \le N^k / (k!)^2$, together with asymptotic equivalence
   $\ell_N \sim 2\sqrt{N}$, two-sided $(2 \pm \varepsilon)\sqrt{N}$ bounds, and the planar
   uniform square expectation limit.

## Main declarations

- `ProbabilityTheory.deuschelZeitouni_planar_lis_tendstoInProb`,
  `ProbabilityTheory.deuschelZeitouni_finPointPerm_lis_tendstoInProb`,
  `ProbabilityTheory.deuschelZeitouni_samplePerm_lis_tendstoInProb`,
  `ProbabilityTheory.deuschelZeitouni_tendstoInMeasure`,
  `ProbabilityTheory.deuschelZeitouni_finPointPerm_tendstoInMeasure`,
  `ProbabilityTheory.uniformPerm_lis_div_sqrt_tendstoInProb`.
- `ProbabilityTheory.isCb1PosSquareDensity_one_and_iIndepFun_eval`.
- `Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto`,
  `Equiv.Perm.isEquivalent_uniformExpectedLis`,
  `Equiv.Perm.tendsto_uniformExpectedLis_div_sqrt`,
  `Equiv.Perm.tendsto_uniformExpectedLis_sub_two_sqrt_div_sqrt`,
  `Equiv.Perm.eventually_uniformExpectedLis_bounds`,
  `ProbabilityTheory.tendsto_integral_finPointLIS_uniformSquare`.
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Topology

section DeuschelZeitouni

namespace ProbabilityTheory

open Set

/-- **Deuschel–Zeitouni theorem**: for any $C_b^1$ bounded-below probability density $\rho$ on
$[0, 1]^2$, any sequence of probability spaces $((\Omega_N, P_N))_{N \in \mathbb{N}}$, and any
family of independent random points $X^{(N)} = (X_0^{(N)}, \dots, X_{N - 1}^{(N)})$ in
$\mathbb{R}^2$ each having law $\mu_\rho = \mathrm{unitSquareDensityMeasure}\,\rho$ under $P_N$,
the rescaled planar longest increasing subsequence length $N^{-1/2} \mathrm{LIS}_{\mathrm{pt}}
(X^{(N)})$ converges in probability to the variational constant $K_\rho$. -/
@[nolint unusedArguments]
theorem deuschelZeitouni_planar_lis_tendstoInProb {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ)
    (Ω : ℕ → Type*) [mΩ : ∀ N : ℕ, MeasurableSpace (Ω N)]
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N : ℕ, IsProbabilityMeasure (P N)]
    (X : ∀ N : ℕ, Fin N → Ω N → ℝ × ℝ)
    (hX_indep : ∀ N : ℕ, iIndepFun (X N) (P N))
    (hX_law : ∀ N : ℕ, ∀ i : Fin N, HasLaw (X N i) (unitSquareDensityMeasure ρ) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (P N).real
      {ω : Ω N | ε ≤ |(finPointLIS (fun i ↦ X N i ω) : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|})
      atTop (𝓝 0) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  have heq : ∀ N : ℕ, (P N).real
      {ω : Ω N | ε ≤ |(finPointLIS (fun i ↦ X N i ω) : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|} =
      (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ).real
        {Y : Fin N → ℝ × ℝ | ε ≤ |(finPointLIS Y : ℝ) / Real.sqrt (N : ℝ) -
          variationalSquareLISConst ρ|} := fun N ↦ by
    have hpi : HasLaw (fun ω i ↦ X N i ω)
        (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ) (P N) :=
      (hX_indep N).hasLaw_pi (hX_law N)
    have hmeas_s : MeasurableSet
        {Y : Fin N → ℝ × ℝ | ε ≤ |(finPointLIS Y : ℝ) / Real.sqrt (N : ℝ) -
          variationalSquareLISConst ρ|} :=
      measurableSet_Ici.preimage
        (continuous_abs.measurable.comp ((measurable_real_finPointLIS.div_const _).sub_const _))
    rw [Measure.real_def, Measure.real_def, ← hpi.map_eq,
      Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas_s]
    rfl
  simp_rw [heq]
  exact tendsto_pi_measureReal_abs_finPointLIS_div_sqrt_sub hρ hε

private lemma ae_isDistinctCoords_of_iIndepFun {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Fin N → Ω → ℝ × ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ i : Fin N, HasLaw (X i) (unitSquareDensityMeasure ρ) P) :
    ∀ᵐ ω ∂P, IsDistinctCoords (fun i ↦ X i ω) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  have hpi : HasLaw (fun ω i ↦ X i ω) (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ) P :=
    hX_indep.hasLaw_pi hX_law
  have hmeas_set : MeasurableSet {Y : Fin N → ℝ × ℝ | IsDistinctCoords Y} := by
    have h1 : ∀ i j : Fin N, i ≠ j →
        MeasurableSet {Y : Fin N → ℝ × ℝ | (Y i).1 ≠ (Y j).1} := fun i j _ ↦
      (measurableSet_eq_fun (measurable_fst.comp (measurable_pi_apply i))
        (measurable_fst.comp (measurable_pi_apply j))).compl
    have h2 : ∀ i j : Fin N, i ≠ j →
        MeasurableSet {Y : Fin N → ℝ × ℝ | (Y i).2 ≠ (Y j).2} := fun i j _ ↦
      (measurableSet_eq_fun (measurable_snd.comp (measurable_pi_apply i))
        (measurable_snd.comp (measurable_pi_apply j))).compl
    have hinter : MeasurableSet
        ((⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {Y : Fin N → ℝ × ℝ | (Y i).1 ≠ (Y j).1}) ∩
          (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {Y : Fin N → ℝ × ℝ | (Y i).2 ≠ (Y j).2})) :=
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun hij ↦ h1 i j hij).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        MeasurableSet.iInter fun hij ↦ h2 i j hij)
    convert hinter using 1
    ext Y
    simp [isDistinctCoords_def, Function.Injective, not_imp_not]
  have hae : ∀ᵐ Y ∂(P.map fun ω i ↦ X i ω), IsDistinctCoords Y := by
    rw [hpi.map_eq]
    exact hρ.ae_isDistinctCoords N
  rw [eventually_iff, mem_ae_iff] at hae ⊢
  rwa [Measure.map_apply_of_aemeasurable hpi.aemeasurable hmeas_set.compl] at hae

/-- Rank-permutation convergence in probability under `deuschelZeitouni_planar_lis_tendstoInProb`:
$N^{-1/2} \mathrm{LIS}(\mathrm{Perm}(X^{(N)})) \to K_\rho$ in probability. -/
theorem deuschelZeitouni_finPointPerm_lis_tendstoInProb {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ)
    (Ω : ℕ → Type*) [mΩ : ∀ N : ℕ, MeasurableSpace (Ω N)]
    (P : ∀ N : ℕ, Measure (Ω N)) [∀ N : ℕ, IsProbabilityMeasure (P N)]
    (X : ∀ N : ℕ, Fin N → Ω N → ℝ × ℝ)
    (hX_indep : ∀ N : ℕ, iIndepFun (X N) (P N))
    (hX_law : ∀ N : ℕ, ∀ i : Fin N, HasLaw (X N i) (unitSquareDensityMeasure ρ) (P N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (P N).real
      {ω : Ω N | ε ≤ |((finPointPerm (fun i ↦ X N i ω)).lis : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|})
      atTop (𝓝 0) := by
  have heq : ∀ N : ℕ,
      (P N).real {ω : Ω N | ε ≤ |((finPointPerm (fun i ↦ X N i ω)).lis : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|} =
      (P N).real {ω : Ω N | ε ≤ |(finPointLIS (fun i ↦ X N i ω) : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|} := fun N ↦ by
    refine measureReal_congr ?_
    filter_upwards [ae_isDistinctCoords_of_iIndepFun hρ (hX_indep N) (hX_law N)] with ω hω
    simp [lis_finPointPerm_eq_finPointLIS hω]
  simp_rw [heq]
  exact deuschelZeitouni_planar_lis_tendstoInProb hρ Ω P X hX_indep hX_law hε

private lemma unitSquareSamplePerm_real_eq {N : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin N))] (μ : Measure (ℝ × ℝ))
    {s : Set (Equiv.Perm (Fin N))} (hs : MeasurableSet s) :
    (unitSquareSamplePerm N μ).real s =
      (Measure.pi fun _ : Fin N ↦ μ).real (finPointPerm ⁻¹' s) := by
  rw [unitSquareSamplePerm_def, map_measureReal_apply measurable_finPointPerm hs]

/-- Sampled permutation law version of Deuschel–Zeitouni: under `unitSquareSamplePerm N μ_ρ` on
`Equiv.Perm (Fin N)`, $N^{-1/2} \mathrm{LIS}(\sigma) \to K_\rho$ in probability. -/
theorem deuschelZeitouni_samplePerm_lis_tendstoInProb {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ)
    (mPerm : ∀ N : ℕ, MeasurableSpace (Equiv.Perm (Fin N)))
    (hsing : ∀ N : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin N)) (mPerm N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ (@unitSquareSamplePerm N (unitSquareDensityMeasure ρ) (mPerm N)).real
      {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|})
      atTop (𝓝 0) := by
  have := hρ.isProbabilityMeasure_unitSquareDensityMeasure
  let Ω : ℕ → Type := fun N ↦ Fin N → ℝ × ℝ
  let P : ∀ N : ℕ, Measure (Ω N) := fun N ↦ Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure ρ
  let X : ∀ N : ℕ, Fin N → Ω N → ℝ × ℝ := fun _ i ω ↦ ω i
  have hX_indep : ∀ N : ℕ, iIndepFun (X N) (P N) := fun N ↦
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hX_law : ∀ N : ℕ, ∀ i : Fin N, HasLaw (X N i) (unitSquareDensityMeasure ρ) (P N) :=
    fun N i ↦ (measurePreserving_eval (fun _ : Fin N ↦ unitSquareDensityMeasure ρ) i).hasLaw
  have hperm_eq : ∀ N : ℕ,
      (@unitSquareSamplePerm N (unitSquareDensityMeasure ρ) (mPerm N)).real
        {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) -
          variationalSquareLISConst ρ|} =
      (P N).real {ω : Ω N | ε ≤ |((finPointPerm (fun i ↦ X N i ω)).lis : ℝ) / Real.sqrt (N : ℝ) -
        variationalSquareLISConst ρ|} := fun N ↦ by
    let _ := mPerm N
    have _ := hsing N
    have hmeas_s : MeasurableSet
        {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) -
          variationalSquareLISConst ρ|} :=
      Set.Finite.measurableSet (Set.toFinite _)
    exact unitSquareSamplePerm_real_eq (unitSquareDensityMeasure ρ) hmeas_s
  simp_rw [hperm_eq]
  exact deuschelZeitouni_finPointPerm_lis_tendstoInProb hρ Ω P X hX_indep hX_law hε

/-- Fixed-space convergence in measure (`MeasureTheory.TendstoInMeasure`) of
$N^{-1/2} \mathrm{LIS}_{\mathrm{pt}}(X_0, \dots, X_{N - 1})$ to $K_\rho$ for an i.i.d. sequence
$(X_k)_{k \in \mathbb{N}}$ with marginal law $\mu_\rho$. -/
theorem deuschelZeitouni_tendstoInMeasure {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ × ℝ)
    (hX_indep : iIndepFun X P) (hX_law : ∀ k : ℕ, HasLaw (X k) (unitSquareDensityMeasure ρ) P) :
    TendstoInMeasure P (fun N ω ↦ (finPointLIS (fun i : Fin N ↦ X i ω) : ℝ) / Real.sqrt (N : ℝ))
      atTop (fun _ ↦ variationalSquareLISConst ρ) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h := deuschelZeitouni_planar_lis_tendstoInProb hρ (fun _ ↦ Ω) (fun _ ↦ P)
    (fun N i ω ↦ X i ω) (fun N ↦ hX_indep.precomp Fin.val_injective)
    (fun N i ↦ hX_law i) hε
  simpa [Real.norm_eq_abs] using h

/-- Fixed-space convergence in measure (`MeasureTheory.TendstoInMeasure`) of
$N^{-1/2} \mathrm{LIS}(\mathrm{Perm}(X_0, \dots, X_{N - 1}))$ to $K_\rho$ for an i.i.d. sequence
$(X_k)_{k \in \mathbb{N}}$ with marginal law $\mu_\rho$. -/
theorem deuschelZeitouni_finPointPerm_tendstoInMeasure {ρ : ℝ × ℝ → ℝ}
    (hρ : IsCb1PosSquareDensity ρ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ × ℝ)
    (hX_indep : iIndepFun X P) (hX_law : ∀ k : ℕ, HasLaw (X k) (unitSquareDensityMeasure ρ) P) :
    TendstoInMeasure P
      (fun N ω ↦ ((finPointPerm (fun i : Fin N ↦ X i ω)).lis : ℝ) / Real.sqrt (N : ℝ))
      atTop (fun _ ↦ variationalSquareLISConst ρ) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have h := deuschelZeitouni_finPointPerm_lis_tendstoInProb hρ (fun _ ↦ Ω) (fun _ ↦ P)
    (fun N i ω ↦ X i ω) (fun N ↦ hX_indep.precomp Fin.val_injective)
    (fun N i ↦ hX_law i) hε
  simpa [Real.norm_eq_abs] using h

section
open scoped ENNReal

private lemma unitSquareSamplePerm_one_apply_singleton (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤) {σ} =
      ((N.factorial : ℝ≥0∞)⁻¹) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  rw [unitSquareSamplePerm_one, Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]

private lemma samplePerm_one_real_eq_uniformMeasure_real (N : ℕ)
    (m : MeasurableSpace (Equiv.Perm (Fin N)))
    (hsing : @MeasurableSingletonClass (Equiv.Perm (Fin N)) m)
    (s : Set (Equiv.Perm (Fin N))) :
    @Measure.real (Equiv.Perm (Fin N)) ⊤
        (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤) s =
      @Measure.real (Equiv.Perm (Fin N)) m (@Equiv.Perm.uniformMeasure (Fin N) m) s := by
  have hmeas_eq : ∀ σ : Equiv.Perm (Fin N),
      (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤) {σ} =
        (@Equiv.Perm.uniformMeasure (Fin N) m) {σ} := fun σ ↦ by
    rw [unitSquareSamplePerm_one_apply_singleton]
    let _ := m
    have _ := hsing
    rw [Equiv.Perm.uniformMeasure_singleton, Fintype.card_fin]
  have hLHS : (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤) s =
      ∑' σ : s, (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤)
        {(σ : Equiv.Perm (Fin N))} := by
    let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
    conv_lhs => rw [← Set.biUnion_of_singleton s]
    exact measure_biUnion (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ trivial)
  have hRHS : (@Equiv.Perm.uniformMeasure (Fin N) m) s =
      ∑' σ : s, (@Equiv.Perm.uniformMeasure (Fin N) m) {(σ : Equiv.Perm (Fin N))} := by
    let _ := m
    have _ := hsing
    conv_lhs => rw [← Set.biUnion_of_singleton s]
    exact measure_biUnion (Set.to_countable s)
      (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ measurableSet_singleton _)
  have hset_eq : (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤) s =
      (@Equiv.Perm.uniformMeasure (Fin N) m) s := by
    rw [hLHS, hRHS]
    exact tsum_congr fun σ ↦ hmeas_eq σ.val
  simp only [@measureReal_def _ ⊤, @measureReal_def _ m, hset_eq]

private lemma deuschelZeitouni_samplePerm_one_top {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ @Measure.real (Equiv.Perm (Fin N)) ⊤
      (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1)) ⊤)
      {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|}) atTop (𝓝 0) := by
  let _ : ∀ N : ℕ, MeasurableSpace (Equiv.Perm (Fin N)) := fun _ ↦ ⊤
  have h : Tendsto (fun N : ℕ ↦
      (@unitSquareSamplePerm N (unitSquareDensityMeasure (fun _ ↦ 1))).real
        {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) -
          variationalSquareLISConst (fun _ ↦ 1)|}) atTop (𝓝 0) :=
    deuschelZeitouni_samplePerm_lis_tendstoInProb isCb1PosSquareDensity_one
      (fun _ ↦ ⊤) (fun _ ↦ ⟨fun _ ↦ trivial⟩) hε
  simpa only [variationalSquareLISConst_one] using h

/-- Uniform permutation law of large numbers in probability: for $\sigma_N \sim
\mathrm{Equiv.Perm.uniformMeasure}\,(\mathrm{Fin}\,N)$, $N^{-1/2}\mathrm{LIS}(\sigma_N) \to 2$
in probability as $N \to \infty$. -/
theorem uniformPerm_lis_div_sqrt_tendstoInProb
    (mPerm : ∀ N : ℕ, MeasurableSpace (Equiv.Perm (Fin N)))
    (hsing : ∀ N : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin N)) (mPerm N))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ @Measure.real (Equiv.Perm (Fin N)) (mPerm N)
      (@Equiv.Perm.uniformMeasure (Fin N) (mPerm N))
      {σ : Equiv.Perm (Fin N) | ε ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|}) atTop (𝓝 0) :=
  (deuschelZeitouni_samplePerm_one_top hε).congr fun N ↦
    samplePerm_one_real_eq_uniformMeasure_real N (mPerm N) (hsing N) _

end

/-- Witness (under standard Lean axioms): the constant unit density $\rho \equiv 1$ on $[0, 1]^2$
and the coordinate projections on $\prod_{i \in \mathrm{Fin}\,N} \mathbb{R}^2$ under `Measure.pi`
jointly satisfy all hypotheses of `deuschelZeitouni_planar_lis_tendstoInProb`. -/
theorem isCb1PosSquareDensity_one_and_iIndepFun_eval :
    IsCb1PosSquareDensity (fun _ ↦ 1) ∧
      (∀ N : ℕ, IsProbabilityMeasure (Measure.pi fun _ : Fin N ↦
        unitSquareDensityMeasure (fun _ ↦ 1))) ∧
      (∀ N : ℕ, iIndepFun (fun i (ω : Fin N → ℝ × ℝ) ↦ ω i)
        (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1))) ∧
      (∀ N : ℕ, ∀ i : Fin N, HasLaw (fun (ω : Fin N → ℝ × ℝ) ↦ ω i)
        (unitSquareDensityMeasure (fun _ ↦ 1))
        (Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1))) := by
  have := isCb1PosSquareDensity_one.isProbabilityMeasure_unitSquareDensityMeasure
  exact ⟨isCb1PosSquareDensity_one, fun _ ↦ inferInstance,
    fun _ ↦ iIndepFun_pi (fun _ ↦ aemeasurable_id),
    fun N i ↦ (measurePreserving_eval
      (fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1)) i).hasLaw⟩

end ProbabilityTheory

end DeuschelZeitouni

section VershikKerov

namespace Equiv.Perm

private lemma card_le_lis_div_factorial_le (N k : ℕ) :
    ((Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card : ℝ) / N.factorial ≤
      (N : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) := by
  by_cases hkN : k ≤ N
  · let S : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
    let f : {s // s ∈ S} → {t // t ∈ S} → Fin N → Fin N := fun s t x ↦
      if hx : x ∈ s.val then
        t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2
          ((s.val.orderIsoOfFin (Finset.mem_powersetCard.mp s.property).2).symm ⟨x, hx⟩)
      else x
    have hf_inj : ∀ s t : {u // u ∈ S}, Set.InjOn (f s t) (s.val : Set (Fin N)) := by
      intro s t x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_coe] at hx₁ hx₂
      simp only [f, hx₁, hx₂, ↓reduceDIte, EmbeddingLike.apply_eq_iff_eq,
        Subtype.mk.injEq] at heq
      exact heq
    let G : {s // s ∈ S} × {t // t ∈ S} → Finset (Perm (Fin N)) := fun p ↦
      Finset.univ.filter fun σ : Perm (Fin N) ↦ ∀ x ∈ p.1.val, σ x = f p.1 p.2 x
    have hsub : Finset.univ.filter (fun σ : Perm (Fin N) ↦ k ≤ σ.lis) ⊆
        (S.attach ×ˢ S.attach).biUnion G := by
      intro σ hσ
      obtain ⟨u, hu, hcard⟩ := σ.exists_card_eq_lis
      obtain ⟨s, hsu, hsk⟩ := Finset.exists_subset_card_eq (hcard ▸ (Finset.mem_filter.mp hσ).2)
      let t := s.image σ
      have htk : t.card = k := (Finset.card_image_of_injective s σ.injective).trans hsk
      let s' : {w // w ∈ S} := ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hsk⟩⟩
      let t' : {w // w ∈ S} := ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htk⟩⟩
      refine Finset.mem_biUnion.mpr ⟨(s', t'),
        Finset.mem_product.mpr ⟨Finset.mem_attach S s', Finset.mem_attach S t'⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun x hx ↦ ?_⟩⟩
      let es := s.orderIsoOfFin hsk
      have hemb : (fun r : Fin k ↦ σ (es r).val) = t.orderEmbOfFin htk :=
        Finset.orderEmbOfFin_unique htk (fun r ↦ Finset.mem_image_of_mem σ (es r).property)
          fun _ _ hab ↦ hu (hsu (es _).property) (hsu (es _).property) (es.strictMono hab)
      have happ := congrFun hemb (es.symm ⟨x, hx⟩)
      simpa [f, s', t', es, hx] using happ
    have hG_card : ∀ p ∈ S.attach ×ˢ S.attach, (G p).card = (N - k).factorial := fun p _ ↦ by
      have h := card_filter_eqOn_finset p.1.val (f p.1 p.2) (hf_inj p.1 p.2)
      rw [Fintype.card_fin, (Finset.mem_powersetCard.mp p.1.property).2] at h
      rw [← h]; congr 1; ext σ; simp [G]
    have hcard_le : (Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card ≤
        N.choose k ^ 2 * (N - k).factorial :=
      calc (Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card
          ≤ ((S.attach ×ˢ S.attach).biUnion G).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ S.attach ×ˢ S.attach, (G p).card := Finset.card_biUnion_le
        _ = ∑ _p ∈ S.attach ×ˢ S.attach, (N - k).factorial := Finset.sum_congr rfl hG_card
        _ = N.choose k ^ 2 * (N - k).factorial := by
            simp [S, Finset.card_product, Finset.card_attach, Finset.card_powersetCard, sq]
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N)) (by positivity)]
    exact_mod_cast
      (calc (Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card * k.factorial ^ 2
          ≤ (N.choose k ^ 2 * (N - k).factorial) * k.factorial ^ 2 :=
            Nat.mul_le_mul_right _ hcard_le
        _ = (k.factorial * N.choose k) * (N.choose k * k.factorial * (N - k).factorial) := by ring
        _ = N.descFactorial k * N.factorial := by
            rw [Nat.choose_mul_factorial_mul_factorial hkN,
              Nat.descFactorial_eq_factorial_mul_choose]
        _ ≤ N ^ k * N.factorial := Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow N k))
  · have hemp : (Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun σ _ hle ↦ hkN (hle.trans σ.lis_le_card)
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

private lemma pow_div_sq_factorial_le_geom {N k : ℕ} (hk : 4 * Real.sqrt (N : ℝ) ≤ k) :
    (N : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) ≤ (9 / 16 : ℝ) ^ k := by
  have hexp : (k : ℝ) ^ k ≤ 3 ^ k * (k.factorial : ℝ) := by
    have h1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp (k : ℝ) :=
      Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
    have hexp_eq : Real.exp (k : ℝ) = Real.exp 1 ^ k := by simp
    rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)), hexp_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k) (Nat.cast_nonneg _))
  have hsq : ((k : ℝ) ^ 2) ^ k ≤ 9 ^ k * (k.factorial : ℝ) ^ 2 := by
    have h2 := mul_self_le_mul_self (by positivity) hexp
    rwa [← mul_pow, ← sq, show (3 ^ k * (k.factorial : ℝ)) * (3 ^ k * (k.factorial : ℝ)) =
      9 ^ k * (k.factorial : ℝ) ^ 2 by rw [show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]; ring] at h2
  have hk2 : 16 * (N : ℝ) ≤ (k : ℝ) ^ 2 := by
    have h := mul_self_le_mul_self (by positivity) hk
    nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)]
  have hpow : 16 ^ k * (N : ℝ) ^ k ≤ 9 ^ k * (k.factorial : ℝ) ^ 2 := by
    calc 16 ^ k * (N : ℝ) ^ k = (16 * (N : ℝ)) ^ k := (mul_pow ..).symm
      _ ≤ ((k : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) hk2 k
      _ ≤ 9 ^ k * (k.factorial : ℝ) ^ 2 := hsq
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ) ^ 2), div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 16 ^ k)]
  linarith

private lemma abs_uniformExpectedLis_div_two_sqrt_sub_one_le {N : ℕ} (hN : 1 ≤ N)
    {η : ℝ} (hη : 0 < η) :
    |uniformExpectedLis N / (2 * Real.sqrt (N : ℝ)) - 1| ≤
      η / 2 + 2 * (@Measure.real (Perm (Fin N)) ⊤ (@uniformMeasure (Fin N) ⊤)
        {σ : Perm (Fin N) | η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|}) +
      3 / (2 * Real.sqrt (N : ℝ)) := by
  classical
  let mPerm : MeasurableSpace (Perm (Fin N)) := ⊤
  have hsing : @MeasurableSingletonClass (Perm (Fin N)) mPerm := ⟨fun _ ↦ trivial⟩
  let Fbad : Finset (Perm (Fin N)) :=
    Finset.univ.filter fun σ : Perm (Fin N) ↦ η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|
  let q : ℝ := @Measure.real (Perm (Fin N)) mPerm (@uniformMeasure (Fin N) mPerm)
    {σ : Perm (Fin N) | η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|}
  have hq_nonneg : 0 ≤ q := @measureReal_nonneg _ mPerm _ _
  have hq_eq : q = (Fbad.card : ℝ) / N.factorial := by
    have hset : {σ : Perm (Fin N) | η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|} =
        (Fbad : Set (Perm (Fin N))) := by ext σ; simp [Fbad]
    simpa [q, hset, Fintype.card_fin] using
      @uniformMeasure_real_finset (Fin N) _ mPerm hsing Fbad
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)
  have hfac_pos : (0 : ℝ) < N.factorial := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hq_mul : q * N.factorial = (Fbad.card : ℝ) := by
    rw [hq_eq, div_mul_cancel₀ _ hfac_pos.ne']
  have hlow_pt : ∀ σ : Perm (Fin N),
      (2 - η) * Real.sqrt (N : ℝ) - 2 * Real.sqrt (N : ℝ) * (if σ ∈ Fbad then 1 else 0) ≤
        (σ.lis : ℝ) := fun σ ↦ by
    split_ifs with h
    · have hle : (2 - η) * Real.sqrt (N : ℝ) - 2 * Real.sqrt (N : ℝ) * 1 ≤ 0 := by
        nlinarith [hsqrt_pos.le]
      exact hle.trans (Nat.cast_nonneg _)
    · have hlt : |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2| < η :=
        not_le.mp (by simpa [Fbad] using h)
      have hdiv : 2 - η < (σ.lis : ℝ) / Real.sqrt (N : ℝ) := by linarith [(abs_lt.mp hlt).1]
      simpa using ((lt_div_iff₀ hsqrt_pos).mp hdiv).le
  have hlow : (2 - η) * Real.sqrt (N : ℝ) - 2 * Real.sqrt (N : ℝ) * q ≤ uniformExpectedLis N := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Perm (Fin N))))
      fun σ _ ↦ hlow_pt σ
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    rw [uniformExpectedLis_eq_sum_div, le_div_iff₀ hfac_pos]
    have hq_mul2 : (2 * Real.sqrt (N : ℝ) * q) * N.factorial =
        2 * Real.sqrt (N : ℝ) * (Fbad.card : ℝ) :=
      calc (2 * Real.sqrt (N : ℝ) * q) * N.factorial
          = 2 * Real.sqrt (N : ℝ) * (q * N.factorial) := by ring
        _ = 2 * Real.sqrt (N : ℝ) * (Fbad.card : ℝ) := by rw [hq_mul]
    linarith
  let m : ℕ := ⌊4 * Real.sqrt (N : ℝ)⌋₊
  have hup_pt : ∀ σ : Perm (Fin N), (σ.lis : ℝ) ≤
      (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * (if σ ∈ Fbad then 1 else 0) +
        ∑ k ∈ Finset.Icc (m + 1) N, (if k ≤ σ.lis then (1 : ℝ) else 0) := fun σ ↦ by
    have hdecomp : (σ.lis : ℝ) ≤ (min σ.lis m : ℝ) +
        ∑ k ∈ Finset.Icc (m + 1) N, (if k ≤ σ.lis then (1 : ℝ) else 0) := by
      exact_mod_cast (show σ.lis ≤ min σ.lis m +
          ∑ k ∈ Finset.Icc (m + 1) N, (if k ≤ σ.lis then 1 else 0) from by
        by_cases hxm : σ.lis ≤ m
        · simp [Nat.min_eq_left hxm]
        · rw [Nat.min_eq_right (le_of_not_ge hxm), ← Finset.card_filter,
            show (Finset.Icc (m + 1) N).filter (fun k ↦ k ≤ σ.lis) =
              Finset.Icc (m + 1) σ.lis by
              ext k; simp only [Finset.mem_filter, Finset.mem_Icc]
              have := σ.lis_le_card; omega,
            Nat.card_Icc]
          omega)
    have hmin_le : (min σ.lis m : ℝ) ≤
        (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * (if σ ∈ Fbad then 1 else 0) := by
      split_ifs with h
      · calc (min σ.lis m : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.min_le_right σ.lis m
          _ ≤ 4 * Real.sqrt (N : ℝ) := Nat.floor_le (by positivity)
          _ ≤ (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * 1 := by
              have hnn : 0 ≤ (2 + η) * Real.sqrt (N : ℝ) := by positivity
              linarith
      · have hlt : |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2| < η :=
          not_le.mp (by simpa [Fbad] using h)
        have hdiv : (σ.lis : ℝ) / Real.sqrt (N : ℝ) < 2 + η := by linarith [(abs_lt.mp hlt).2]
        calc (min σ.lis m : ℝ) ≤ (σ.lis : ℝ) := by exact_mod_cast Nat.min_le_left σ.lis m
          _ ≤ (2 + η) * Real.sqrt (N : ℝ) := ((div_lt_iff₀ hsqrt_pos).mp hdiv).le
          _ ≤ (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * 0 := by linarith
    linarith
  have htail_le : ∑ k ∈ Finset.Icc (m + 1) N,
      ((Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card : ℝ) / N.factorial ≤ 3 := by
    have hm1 : 4 * Real.sqrt (N : ℝ) ≤ (m + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_floor_add_one (4 * Real.sqrt (N : ℝ))).le
    calc ∑ k ∈ Finset.Icc (m + 1) N,
          ((Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card : ℝ) / N.factorial
        ≤ ∑ k ∈ Finset.Icc (m + 1) N, (N : ℝ) ^ k / ((k.factorial : ℝ) ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ card_le_lis_div_factorial_le N k
      _ ≤ ∑ k ∈ Finset.Icc (m + 1) N, (9 / 16 : ℝ) ^ k :=
          Finset.sum_le_sum fun k hk ↦ pow_div_sq_factorial_le_geom
            (hm1.trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).1))
      _ ≤ ∑ k ∈ Finset.range (N + 1), (9 / 16 : ℝ) ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun _ _ _ ↦ by positivity
      _ = ((9 / 16 : ℝ) ^ (N + 1) - 1) / (9 / 16 - 1) := geom_sum_eq (by norm_num) _
      _ ≤ 3 := by
          rw [div_le_iff_of_neg (by norm_num)]
          have : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ (N + 1) := by positivity
          linarith
  have hup : uniformExpectedLis N ≤
      (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * q + 3 := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Perm (Fin N))))
      fun σ _ ↦ hup_pt σ
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_comm] at hsum
    have hsum_div : (∑ σ : Perm (Fin N), (σ.lis : ℝ)) / N.factorial ≤
        (2 + η) * Real.sqrt (N : ℝ) + 4 * Real.sqrt (N : ℝ) * q +
          ∑ k ∈ Finset.Icc (m + 1) N,
            ((Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card : ℝ) / N.factorial := by
      rw [div_le_iff₀ hfac_pos, add_mul, add_mul, Finset.sum_mul]
      have hq_mul4 : (4 * Real.sqrt (N : ℝ) * q) * N.factorial =
          4 * Real.sqrt (N : ℝ) * (Fbad.card : ℝ) :=
        calc (4 * Real.sqrt (N : ℝ) * q) * N.factorial
            = 4 * Real.sqrt (N : ℝ) * (q * N.factorial) := by ring
          _ = 4 * Real.sqrt (N : ℝ) * (Fbad.card : ℝ) := by rw [hq_mul]
      have htail_mul : ∑ k ∈ Finset.Icc (m + 1) N,
          (((Finset.univ.filter fun σ : Perm (Fin N) ↦ k ≤ σ.lis).card : ℝ) / N.factorial) *
            N.factorial =
          ∑ k ∈ Finset.Icc (m + 1) N, ∑ σ : Perm (Fin N), (if k ≤ σ.lis then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [div_mul_cancel₀ _ hfac_pos.ne', Finset.sum_boole]
      linarith
    rw [← uniformExpectedLis_eq_sum_div] at hsum_div
    linarith
  have h2sqrt_pos : 0 < 2 * Real.sqrt (N : ℝ) := mul_pos zero_lt_two hsqrt_pos
  rw [abs_le]
  constructor
  · have hdiv := (le_div_iff₀ h2sqrt_pos).mpr
      (show ((1 - η / 2 - q) * (2 * Real.sqrt (N : ℝ))) ≤ uniformExpectedLis N by
        linarith)
    have h3 : 0 ≤ 3 / (2 * Real.sqrt (N : ℝ)) := by positivity
    linarith
  · have hdiv := (div_le_iff₀ h2sqrt_pos).mpr
      (show uniformExpectedLis N ≤
          (1 + η / 2 + 2 * q + 3 / (2 * Real.sqrt (N : ℝ))) * (2 * Real.sqrt (N : ℝ)) by
        have h3eq : 3 / (2 * Real.sqrt (N : ℝ)) * (2 * Real.sqrt (N : ℝ)) = 3 :=
          div_mul_cancel₀ 3 h2sqrt_pos.ne'
        linarith)
    linarith

/-- **Vershik–Kerov and Logan–Shepp theorem**: the expected longest increasing subsequence length
$\ell_N = \mathbb{E}[\mathrm{LIS}(\sigma_N)]$ of a uniformly distributed random permutation
$\sigma_N \in \mathrm{Perm}(\mathrm{Fin}\,N)$ satisfies $\ell_N / (2\sqrt{N}) \to 1$ as
$N \to \infty$. -/
theorem vershikKerov_uniformExpectedLis_tendsto :
    Tendsto (fun N : ℕ ↦ uniformExpectedLis N / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 2
  have hη_pos : 0 < η := half_pos hε
  let _ : ∀ N : ℕ, MeasurableSpace (Perm (Fin N)) := fun _ ↦ ⊤
  have hprob : Tendsto (fun N : ℕ ↦ @Measure.real (Perm (Fin N)) ⊤ (@uniformMeasure (Fin N) ⊤)
      {σ : Perm (Fin N) | η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|}) atTop (𝓝 0) :=
    ProbabilityTheory.uniformPerm_lis_div_sqrt_tendstoInProb
      (fun _ ↦ ⊤) (fun _ ↦ ⟨fun _ ↦ trivial⟩) hη_pos
  have hrem : Tendsto (fun N : ℕ ↦ (3 : ℝ) / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two)
  have hsum : Tendsto (fun N : ℕ ↦
      2 * @Measure.real (Perm (Fin N)) ⊤ (@uniformMeasure (Fin N) ⊤)
        {σ : Perm (Fin N) | η ≤ |(σ.lis : ℝ) / Real.sqrt (N : ℝ) - 2|} +
      3 / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul hprob).add hrem
  have hev := (hsum.eventually (gt_mem_nhds (half_pos hε))).and
    (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)
  refine hev.mono fun N ⟨hlt, hN1⟩ ↦ ?_
  rw [Real.dist_eq]
  have hbound := abs_uniformExpectedLis_div_two_sqrt_sub_one_le hN1 hη_pos
  linarith [show η / 2 = ε / 4 by dsimp [η]; ring]

/-- Asymptotic equivalence $\ell_N \sim 2\sqrt{N}$ as $N \to \infty$ (Vershik–Kerov–Logan–Shepp). -/
theorem isEquivalent_uniformExpectedLis :
    uniformExpectedLis ~[atTop] fun N : ℕ ↦ 2 * Real.sqrt (N : ℝ) :=
  isEquivalent_of_tendsto_one vershikKerov_uniformExpectedLis_tendsto

/-- Normalized Vershik–Kerov limit $\ell_N / \sqrt{N} \to 2$ as $N \to \infty$. -/
theorem tendsto_uniformExpectedLis_div_sqrt :
    Tendsto (fun N : ℕ ↦ uniformExpectedLis N / Real.sqrt (N : ℝ)) atTop (𝓝 2) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).mul vershikKerov_uniformExpectedLis_tendsto
  have heq : (fun N : ℕ ↦ (2 : ℝ) * (uniformExpectedLis N / (2 * Real.sqrt (N : ℝ)))) =
      fun N : ℕ ↦ uniformExpectedLis N / Real.sqrt (N : ℝ) := by
    ext N
    ring
  simpa [heq] using h

/-- Centered normalized Vershik–Kerov limit $(\ell_N - 2\sqrt{N}) / \sqrt{N} \to 0$ as
$N \to \infty$. -/
theorem tendsto_uniformExpectedLis_sub_two_sqrt_div_sqrt :
    Tendsto (fun N : ℕ ↦ (uniformExpectedLis N - 2 * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ))
      atTop (𝓝 0) := by
  have hsub := tendsto_uniformExpectedLis_div_sqrt.sub (tendsto_const_nhds (x := (2 : ℝ)))
  have hev : (fun N : ℕ ↦ uniformExpectedLis N / Real.sqrt (N : ℝ) - 2) =ᶠ[atTop]
      fun N : ℕ ↦ (uniformExpectedLis N - 2 * Real.sqrt (N : ℝ)) / Real.sqrt (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have hpos : Real.sqrt (N : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hN))).ne'
    field_simp [hpos]
  simpa using hsub.congr' hev

/-- Two-sided asymptotic sandwich $(2 - \varepsilon)\sqrt{N} \le \ell_N \le (2 + \varepsilon)
\sqrt{N}$ for all sufficiently large $N$. -/
theorem eventually_uniformExpectedLis_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (2 - ε) * Real.sqrt (N : ℝ) ≤ uniformExpectedLis N ∧
        uniformExpectedLis N ≤ (2 + ε) * Real.sqrt (N : ℝ) := by
  have hmem : ∀ᶠ N : ℕ in atTop,
      uniformExpectedLis N / Real.sqrt (N : ℝ) ∈ Set.Ioo (2 - ε) (2 + ε) :=
    tendsto_uniformExpectedLis_div_sqrt
      (Ioo_mem_nhds (show 2 - ε < 2 by linarith) (show 2 < 2 + ε by linarith))
  refine (Filter.Eventually.and hmem (Filter.eventually_atTop.mpr ⟨1, fun _ h ↦ h⟩)).mono
    fun N ⟨hIoo, hN1⟩ ↦ ?_
  have hpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  have h1 : 2 - ε < uniformExpectedLis N / Real.sqrt (N : ℝ) := hIoo.1
  have h2 : uniformExpectedLis N / Real.sqrt (N : ℝ) < 2 + ε := hIoo.2
  exact ⟨((lt_div_iff₀ hpos).mp h1).le, ((div_lt_iff₀ hpos).mp h2).le⟩

end Equiv.Perm

namespace ProbabilityTheory

private lemma integral_finPointLIS_uniformSquare_eq (N : ℕ) :
    (∫ X, (finPointLIS X : ℝ)
      ∂(Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1))) =
      Equiv.Perm.uniformExpectedLis N := by
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  have hsing : MeasurableSingletonClass (Equiv.Perm (Fin N)) := ⟨fun _ ↦ trivial⟩
  have := isCb1PosSquareDensity_one.isProbabilityMeasure_unitSquareDensityMeasure
  have hae : (fun X : Fin N → ℝ × ℝ ↦ (finPointLIS X : ℝ)) =ᵐ[Measure.pi fun _ : Fin N ↦
      unitSquareDensityMeasure (fun _ ↦ 1)]
      fun X ↦ ((finPointPerm X).lis : ℝ) := by
    filter_upwards [isCb1PosSquareDensity_one.ae_isDistinctCoords N] with X hX
    rw [lis_finPointPerm_eq_finPointLIS hX]
  rw [integral_congr_ae hae]
  have hmap := integral_map (f := fun σ : Equiv.Perm (Fin N) ↦ (σ.lis : ℝ))
    (φ := finPointPerm) (μ := Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1))
    measurable_finPointPerm.aemeasurable (measurable_from_top.aestronglyMeasurable)
  change (∫ X : Fin N → ℝ × ℝ, (fun σ : Equiv.Perm (Fin N) ↦ (σ.lis : ℝ)) (finPointPerm X)
    ∂(Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1))) =
    Equiv.Perm.uniformExpectedLis N
  rw [← hmap, ← unitSquareSamplePerm_def, unitSquareSamplePerm_one,
    Equiv.Perm.integral_lis_uniformMeasure]

/-- For $N$ i.i.d. uniform points on $[0, 1]^2$ drawn from `unitSquareDensityMeasure (fun _ ↦ 1)`,
$\mathbb{E}[\mathrm{LIS}_{\mathrm{pt}}(X)] / (2\sqrt{N}) \to 1$ as $N \to \infty$. -/
theorem tendsto_integral_finPointLIS_uniformSquare :
    Tendsto (fun N : ℕ ↦
      (∫ X, (finPointLIS X : ℝ) ∂(Measure.pi fun _ : Fin N ↦ unitSquareDensityMeasure (fun _ ↦ 1)))
        / (2 * Real.sqrt (N : ℝ))) atTop (𝓝 1) := by
  simp_rw [integral_finPointLIS_uniformSquare_eq]
  exact Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto

end ProbabilityTheory

end VershikKerov
