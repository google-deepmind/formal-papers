module

public import PaperLib.Probability.Control.AverageOptimality
public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.FundamentalMatrix

/-!
# Unichain Average-Cost Markov Decision Processes

Infinite-horizon long-run average-cost Markov decision processes (MDPs) on finite state and action
spaces under the unichain MDP hypothesis, built over canonical kernels `P : S → A → S → ℝ`
(`IsMDPTransitionKernel P`), cost functions `c : S → A → ℝ`, stationary policies
`π : Matrix S A ℝ` (`IsStochasticMatrix π`), deterministic decision rules `d : S → A`
(`deterministicPolicyMatrix d`), and Markov strategies `σ : ℕ → Matrix S A ℝ`:

1. **Unichain MDP predicate (`ProbabilityTheory.IsUnichainMDP`)**: asserts `IsMDPTransitionKernel P`
   and `(mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain` for all `d`, with
   Puterman's equivalence extending unichainness to every randomized stationary policy `π`.
2. **Stationary distribution, average cost, and Cesàro ergodicity**: `policyStationary`,
   `policyAverageCost`, and state-independent Cesàro convergence in matrix-power, iterate,
   stationary-strategy, and `ProbabilityTheory.policyTransitionOp` forms.
3. **Policy bias, Poisson equations, and Laurent expansion**: `policyBias := D_π *ᵥ c_π`, shifted
   all-ones inverse formulas, `IsPolicyPoisson` and its bridge to `SatisfiesPolicyPoisson`,
   gain/bias uniqueness modulo additive constants, and $O(1 - \gamma)$ vanishing-discount bounds.
4. **ACOE existence, verification, and optimality**: `IsAvgBellmanSol` (bridged to
   `SatisfiesACOE`), existence via pigeonhole vanishing-discount selection, scalar gain uniqueness,
   `optimalAverageCost`, recurrent-class support characterizations, attainment over deterministic
   stationary, randomized stationary, and arbitrary nonstationary Markov strategies (`liminf`), and
   Cao–Howard's performance-difference formula and policy improvement monotonicity.
5. **Sharp `[Nontrivial]` witnesses**: `absorbentUnichainMDP` (non-irreducible unichain MDP with
   explicit ACOE solution and transient separation) and `twoClassMDP` (non-unichain MDP with
   state-dependent Cesàro average cost).

## Main declarations

* `ProbabilityTheory.IsUnichainMDP`,
  `ProbabilityTheory.isUnichainMDP_iff_forall_isStochasticMatrix`
* `ProbabilityTheory.policyStationary`, `ProbabilityTheory.policyAverageCost`,
  `ProbabilityTheory.tendsto_cesaro_pow_mulVec_policyAverageCost`
* `ProbabilityTheory.policyBias`, `ProbabilityTheory.IsPolicyPoisson`,
  `ProbabilityTheory.isPolicyPoisson_policyAverageCost_policyBias`,
  `ProbabilityTheory.eq_policyAverageCost_of_isPolicyPoisson`,
  `ProbabilityTheory.eq_policyBias_add_dotProduct_of_isPolicyPoisson`,
  `ProbabilityTheory.abs_mdpPolicyValue_sub_gain_div_sub_policyBias_le`,
  `ProbabilityTheory.tendsto_mdpPolicyValue_sub_gain_div_policyBias`
* `ProbabilityTheory.IsAvgBellmanSol`, `ProbabilityTheory.avgGreedyRule`,
  `ProbabilityTheory.exists_isAvgBellmanSol`, `ProbabilityTheory.eq_of_isAvgBellmanSol`,
  `ProbabilityTheory.optimalAverageCost`,
  `ProbabilityTheory.optimalAverageCost_le_policyAverageCost`,
  `ProbabilityTheory.policyAverageCost_eq_optimalAverageCost_iff`,
  `ProbabilityTheory.isLeast_policyAverageCost_stochastic`,
  `ProbabilityTheory.optimalAverageCost_le_liminf_mdpStrategy`,
  `ProbabilityTheory.isLeast_liminf_mdpStrategy`
* `ProbabilityTheory.policyAverageCost_sub_policyAverageCost`,
  `ProbabilityTheory.policyAverageCost_le_of_improve`,
  `ProbabilityTheory.policyAverageCost_lt_of_strict_improve`

## References

* Li Xia, Shuai Ma, *Global Algorithms for Mean-Variance Optimization in Markov Decision
  Processes*, arXiv:2302.13710 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Matrix Topology
open scoped BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Kernel Operator Bridges and Unichain MDP Predicate -/

section MdpKernelBridge

/-- An MDP transition kernel `P` induces action-indexed Markov expectation operators. -/
theorem isMarkovExpectationOp_mdpKernelOp {S A : Type*} [Fintype S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (a : A) :
    IsMarkovExpectationOp (Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) :=
  ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
      mul_le_mul_of_nonneg_left (huv s') (hP.nonneg s a s'),
    fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hP.sum_eq_one s a⟩

/-- Identification of `mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)`. -/
lemma mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq {S A : Type*} [Fintype A]
    (P : S → A → S → ℝ) (d : S → A) :
    mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) = Matrix.of fun s s' ↦ P s (d s) s' :=
  Matrix.ext fun s s' ↦ mdpPolicyTransitionMatrix_deterministicPolicyMatrix P d s s'

/-- Identification of `policyTransitionOp` for deterministic rule `d` with `Matrix.mulVecLin`. -/
theorem policyTransitionOp_deterministic_eq_mulVecLin {S A : Type*} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (d : S → A) :
    policyTransitionOp (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) d =
      Matrix.mulVecLin (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)) := by
  ext f s
  rw [policyTransitionOp_apply, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  simp_rw [Matrix.mulVec, dotProduct, Matrix.of_apply,
    mdpPolicyTransitionMatrix_deterministicPolicyMatrix]

private lemma isMarkovExpectationOp_policy {S A : Type*} [Fintype S] [Fintype A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) :
    IsMarkovExpectationOp (Matrix.mulVecLin (mdpPolicyTransitionMatrix P π)) :=
  let hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπ
  ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
    fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩

private lemma le_const_of_fixedPt_sub_bound {S : Type*} [Finite S]
    {P : (S → ℝ) →ₗ[ℝ] (S → ℝ)} (hP : IsMarkovExpectationOp P) {γ K : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (v f : S → ℝ) (hv : ∀ u, v u = f u + γ * P v u)
    (hf : ∀ u, f u ≤ (1 - γ) * K) (s : S) : v s ≤ K := by
  have := Fintype.ofFinite S
  refine le_of_sub_le_mul_markovExpectationOp hP hγ₀ hγ₁ (f := v) (g := fun _ ↦ K) (fun u ↦ ?_)
    (M := Finset.univ.sup' ⟨s, Finset.mem_univ s⟩ (fun w ↦ v w - K))
    (fun u ↦ Finset.le_sup' (fun w ↦ v w - K) (Finset.mem_univ u)) s
  have hsub := hP.map_sub_const v K u
  change v u - K ≤ γ * P (fun y ↦ v y - K) u
  rw [hsub]; linarith [hv u, hf u]

end MdpKernelBridge

section UnichainMDP

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- A transition family `P : S → A → S → ℝ` defines a **unichain MDP** if `P` is an MDP
transition kernel and every deterministic stationary policy induces a unichain transition matrix. -/
def IsUnichainMDP (P : S → A → S → ℝ) : Prop :=
  IsMDPTransitionKernel P ∧
    ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain

/-- Definitional equality for `ProbabilityTheory.IsUnichainMDP`. -/
lemma isUnichainMDP_def (P : S → A → S → ℝ) :
    IsUnichainMDP P = (IsMDPTransitionKernel P ∧
      ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsUnichainMDP`. -/
@[simp, grind =]
lemma isUnichainMDP_iff (P : S → A → S → ℝ) :
    IsUnichainMDP P ↔ IsMDPTransitionKernel P ∧
      ∀ d : S → A, (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain :=
  Iff.rfl

/-- Every unichain MDP has an MDP transition kernel. -/
lemma IsUnichainMDP.isMDPTransitionKernel {P : S → A → S → ℝ} (hU : IsUnichainMDP P) :
    IsMDPTransitionKernel P := hU.1

/-- In a unichain MDP, every deterministic policy induces a unichain transition matrix. -/
lemma IsUnichainMDP.isUnichain_deterministic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (d : S → A) :
    (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain := hU.2 d

/-- Every unichain MDP acts on a nonempty state space. -/
theorem IsUnichainMDP.nonempty_state {P : S → A → S → ℝ} (hU : IsUnichainMDP P) : Nonempty S := by
  by_contra hEmpty
  have : IsEmpty S := not_nonempty_iff.mp hEmpty
  exact absurd (hU.isUnichain_deterministic fun s ↦ isEmptyElim s).nonempty hEmpty

/-- Characterization of `IsUnichainMDP` via deterministic transition matrices. -/
theorem isUnichainMDP_iff_forall_deterministic_matrix (P : S → A → S → ℝ) :
    IsUnichainMDP P ↔ IsMDPTransitionKernel P ∧
      ∀ d : S → A, (Matrix.of fun s s' ↦ P s (d s) s').IsUnichain := by
  simp only [isUnichainMDP_iff, mdpPolicyTransitionMatrix_deterministicPolicyMatrix_eq]

/-- **Puterman's unichain permanence theorem:** in a unichain MDP, every randomized stationary
policy `π` (`IsStochasticMatrix π`) also induces a unichain transition matrix `P^π`. -/
theorem IsUnichainMDP.isUnichain_stochastic {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    (mdpPolicyTransitionMatrix P π).IsUnichain := by
  classical
  have : Nonempty S := hU.nonempty_state
  let _ : MeasurableSpace S := ⊤
  have _ : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let M : Matrix S S ℝ := mdpPolicyTransitionMatrix P π
  have hM : IsStochasticMatrix M :=
    isStochasticMatrix_mdpPolicyTransitionMatrix hU.isMDPTransitionKernel hπ
  let κ := rowStochastic.toKernel hM.toRowStochastic
  rw [Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix hM]
  by_contra hNotUnichain
  obtain ⟨y₁, hy₁_closed⟩ := κ.exists_isClosedSet_communicatingClass
  have hex₂ : ∃ y₂ : S, κ.IsClosedSet (κ.communicatingClass y₂) ∧
      κ.communicatingClass y₂ ≠ κ.communicatingClass y₁ := by
    by_contra hAllEq; push Not at hAllEq
    refine hNotUnichain ⟨κ.communicatingClass y₁, ⟨⟨y₁, rfl⟩, hy₁_closed⟩, ?_⟩
    rintro C ⟨⟨y, rfl⟩, hC⟩; exact hAllEq y hC
  obtain ⟨y₂, hy₂_closed, hC₂_ne⟩ := hex₂
  have hDisj : Disjoint (κ.communicatingClass y₁) (κ.communicatingClass y₂) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hInter
    obtain ⟨w, hw₁, hw₂⟩ := Set.ne_empty_iff_nonempty.mp hInter
    simp only [Kernel.mem_communicatingClass_iff] at hw₁ hw₂
    apply hC₂_ne; ext z; simp only [Kernel.mem_communicatingClass_iff]
    exact ⟨fun hz ↦ hw₁.trans (hw₂.symm.trans hz), fun hz ↦ hw₂.trans (hw₁.symm.trans hz)⟩
  have hex_act : ∀ s : S, ∃ a : A, 0 < π s a := fun s ↦ by
    by_contra hNo; push Not at hNo
    have hzero : ∑ a : A, π s a = 0 :=
      Finset.sum_eq_zero fun a _ ↦ le_antisymm (hNo a) (hπ.nonneg s a)
    linarith [hπ.row_sum s]
  choose d hd_pos using hex_act
  let Md : Matrix S S ℝ := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)
  have hMd_uni : Md.IsUnichain := hU.isUnichain_deterministic d
  let κd := rowStochastic.toKernel hMd_uni.isStochasticMatrix.toRowStochastic
  have hκd_uni : κd.IsUnichain :=
    (Matrix.isUnichain_iff_isUnichain_toKernel_of_isStochasticMatrix
      hMd_uni.isStochasticMatrix).mp hMd_uni
  have hClosed_of_κ : ∀ C : Set S, κ.IsClosedSet C → κd.IsClosedSet C := fun C hC ↦ by
    simp_rw [Kernel.isClosedSet_def,
      MeasureTheory.measure_null_iff_singleton (Set.to_countable Cᶜ)] at hC ⊢
    intro x hx z hz
    have hκxz := hC x hx z hz
    rw [rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hM] at hκxz
    have hMxz : ∑ a : A, P x a z * π x a = 0 := by
      simpa only [M, mdpPolicyTransitionMatrix_apply] using hκxz
    have hterm_zero : P x (d x) z * π x (d x) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hU.isMDPTransitionKernel.nonneg x a z) (hπ.nonneg x a)).mp hMxz
        (d x) (Finset.mem_univ _)
    have hPxz : P x (d x) z = 0 := (mul_eq_zero.mp hterm_zero).resolve_right (hd_pos x).ne'
    rw [rowStochastic.toKernel_apply_singleton, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero,
      IsStochasticMatrix.coe_toRowStochastic_apply hMd_uni.isStochasticMatrix]
    simpa only [Md, mdpPolicyTransitionMatrix_deterministicPolicyMatrix] using hPxz
  obtain ⟨w₁, hw₁_C₁, _, hw₁_closed, _⟩ :=
    (hClosed_of_κ _ hy₁_closed).exists_reaches_communicatingClass_subset
      (Set.toFinite _) ((Kernel.mem_communicatingClass_iff y₁ y₁).mpr (Kernel.Communicates.refl _))
  obtain ⟨w₂, _, _, hw₂_closed, hw₂_sub⟩ :=
    (hClosed_of_κ _ hy₂_closed).exists_reaches_communicatingClass_subset
      (Set.toFinite _) ((Kernel.mem_communicatingClass_iff y₂ y₂).mpr (Kernel.Communicates.refl _))
  have hEqClass : κd.communicatingClass w₁ = κd.communicatingClass w₂ :=
    (hκd_uni.communicatingClass_eq_uniqueClosedClass hw₁_closed).trans
      (hκd_uni.communicatingClass_eq_uniqueClosedClass hw₂_closed).symm
  have hw₁_C₂ : w₁ ∈ κ.communicatingClass y₂ := by
    have hw₁_in : w₁ ∈ κd.communicatingClass w₁ :=
      (Kernel.mem_communicatingClass_iff w₁ w₁).mpr (Kernel.Communicates.refl _)
    rw [hEqClass] at hw₁_in; exact hw₂_sub hw₁_in
  exact Set.disjoint_left.mp hDisj hw₁_C₁ hw₁_C₂

/-- Equivalence between `IsUnichainMDP P` and unichainness for every randomized stationary policy.
-/
theorem isUnichainMDP_iff_forall_isStochasticMatrix (P : S → A → S → ℝ) :
    IsUnichainMDP P ↔ IsMDPTransitionKernel P ∧
      ∀ π : Matrix S A ℝ, IsStochasticMatrix π → (mdpPolicyTransitionMatrix P π).IsUnichain :=
  ⟨fun hU ↦ ⟨hU.isMDPTransitionKernel, fun _ hπ ↦ hU.isUnichain_stochastic hπ⟩,
    fun ⟨hP, hStoch⟩ ↦ ⟨hP, fun d ↦ hStoch _ (isStochasticMatrix_deterministicPolicyMatrix d)⟩⟩

end UnichainMDP

/-! ### 2. Policy Stationary Distribution, Average Cost, and Cesàro Ergodicity -/

section PolicyStationaryAndAverageCost

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Unique stationary distribution of a unichain stationary policy `π`. -/
noncomputable def policyStationary {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : S → ℝ := hPπ.stationary

/-- Definitional equality for `ProbabilityTheory.policyStationary`. -/
lemma policyStationary_def {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyStationary hPπ = hPπ.stationary := rfl

/-- Pointwise evaluation of `ProbabilityTheory.policyStationary`. -/
@[simp, grind =]
lemma policyStationary_apply {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    policyStationary hPπ s = hPπ.stationary s := rfl

/-- `policyStationary hPπ` is a probability distribution on `S`. -/
theorem isProbDist_policyStationary {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : IsProbDist (policyStationary hPπ) :=
  hPπ.isProbDist_stationary

/-- `policyStationary hPπ` is stationary for `mdpPolicyTransitionMatrix P π`. -/
theorem isStationaryMeasure_policyStationary {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P π) (policyStationary hPπ) :=
  hPπ.isStationaryMeasure_stationary

/-- Uniqueness of the stationary probability distribution of a unichain policy. -/
theorem eq_policyStationary {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {ν : S → ℝ} (hν : IsProbDist ν)
    (hstat : IsStationaryMeasure (mdpPolicyTransitionMatrix P π) ν) : ν = policyStationary hPπ :=
  hPπ.eq_stationary hν hstat

/-- Positivity of `policyStationary hPπ s` characterizes `hPπ.uniqueClosedClass`. -/
theorem policyStationary_pos_iff_mem_uniqueClosedClass {P : S → A → S → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    0 < policyStationary hPπ s ↔ s ∈ hPπ.uniqueClosedClass :=
  hPπ.stationary_pos_iff_mem_uniqueClosedClass s

/-- Long-run average cost `∑ s, policyStationary hPπ s * mdpPolicyCost c π s`. -/
noncomputable def policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : ℝ :=
  ∑ s : S, policyStationary hPπ s * mdpPolicyCost c π s

/-- Definitional equality for `ProbabilityTheory.policyAverageCost`. -/
lemma policyAverageCost_def {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost c hPπ = ∑ s : S, policyStationary hPπ s * mdpPolicyCost c π s := rfl

/-- Dot-product formula for `ProbabilityTheory.policyAverageCost`. -/
lemma policyAverageCost_eq_dotProduct {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyAverageCost c hPπ = policyStationary hPπ ⬝ᵥ mdpPolicyCost c π := rfl

/-- Evaluation of `policyAverageCost` on a deterministic decision rule `d`. -/
lemma policyAverageCost_deterministic {P : S → A → S → ℝ} (c : S → A → ℝ) {d : S → A}
    (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain) :
    policyAverageCost c hPd = ∑ s : S, policyStationary hPd s * c s (d s) := by
  simp only [policyAverageCost_def, mdpPolicyCost_deterministicPolicyMatrix]

/-- **State-independent Cesàro ergodic theorem (matrix-power form)** for unichain policies. -/
theorem tendsto_cesaro_pow_mulVec_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s)
      atTop (𝓝 (policyAverageCost c hPπ)) := by
  have hid (N : ℕ) : (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, (((mdpPolicyTransitionMatrix P π) ^ t) *ᵥ mdpPolicyCost c π) s =
      ∑ s' : S, ((1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, ((mdpPolicyTransitionMatrix P π) ^ t) s s') *
        mdpPolicyCost c π s' := by
    simp_rw [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [← Finset.sum_mul, mul_assoc]
  simp_rw [hid]
  exact tendsto_finsetSum Finset.univ fun s' _ ↦
    (hPπ.tendsto_cesaro_pow s s').mul (tendsto_const_nhds (x := mdpPolicyCost c π s'))

/-- **State-independent Cesàro ergodic theorem (iterate form)** for unichain policies. -/
theorem tendsto_cesaro_iterate_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N,
        ((fun v ↦ mdpPolicyTransitionMatrix P π *ᵥ v)^[t] (mdpPolicyCost c π)) s)
      atTop (𝓝 (policyAverageCost c hPπ)) := by
  simpa only [← mdpStrategyTransitionOp_stationary,
    mdpStrategyTransitionOp_stationary_eq_pow_mulVec]
    using tendsto_cesaro_pow_mulVec_policyAverageCost c hPπ s

/-- **State-independent Cesàro ergodic theorem (stationary strategy form)** for unichain policies.
-/
theorem tendsto_cesaro_strategy_stationary_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P (fun _ ↦ π) t (mdpPolicyCost c π) s)
      atTop (𝓝 (policyAverageCost c hPπ)) := by
  simpa only [mdpStrategyTransitionOp_stationary_eq_pow_mulVec] using
    tendsto_cesaro_pow_mulVec_policyAverageCost c hPπ s

/-- Bridge between `policyTransitionOp` Cesàro convergence and `policyAverageCost`. -/
theorem tendsto_cesaro_policyTransitionOp_of_deterministic {P : S → A → S → ℝ} (c : S → A → ℝ)
    {d : S → A} (hPd : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)).IsUnichain)
    (s : S) :
    Tendsto (fun N : ℕ ↦ (∑ t ∈ Finset.range N, ((policyTransitionOp
      (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) d)^[t] (fun u ↦ c u (d u))) s) /
      (N : ℝ)) atTop (𝓝 (policyAverageCost c hPd)) := by
  refine (tendsto_cesaro_iterate_policyAverageCost c hPd s).congr fun N ↦ ?_
  have hcost : (fun u ↦ c u (d u)) = mdpPolicyCost c (deterministicPolicyMatrix d) :=
    funext fun u ↦ (mdpPolicyCost_deterministicPolicyMatrix c d u).symm
  have hit (t : ℕ) : ((policyTransitionOp (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v))
      d)^[t] (fun u ↦ c u (d u))) s =
      ((fun v ↦ mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ v)^[t]
        (mdpPolicyCost c (deterministicPolicyMatrix d))) s := by
    rw [policyTransitionOp_deterministic_eq_mulVecLin, hcost]; rfl
  simp_rw [hit, one_div, inv_mul_eq_div]

end PolicyStationaryAndAverageCost

/-! ### 3. Policy Bias, Policy Poisson Equation, and Laurent Expansion -/

section PolicyPoissonDef

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Cost-minimization policy Poisson equation `g + h(s) = c_π(s) + (P^π *ᵥ h)(s)`. -/
def IsPolicyPoisson (P : S → A → S → ℝ) (c : S → A → ℝ) (π : Matrix S A ℝ) (g : ℝ) (h : S → ℝ) :
    Prop :=
  ∀ s : S, g + h s = mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ h) s

/-- Definitional equality for `ProbabilityTheory.IsPolicyPoisson`. -/
lemma isPolicyPoisson_def (P : S → A → S → ℝ) (c : S → A → ℝ) (π : Matrix S A ℝ) (g : ℝ)
    (h : S → ℝ) :
    IsPolicyPoisson P c π g h =
      (∀ s : S, g + h s = mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ h) s) := rfl

/-- Pointwise characterization of `ProbabilityTheory.IsPolicyPoisson`. -/
@[simp, grind =]
lemma isPolicyPoisson_iff (P : S → A → S → ℝ) (c : S → A → ℝ) (π : Matrix S A ℝ) (g : ℝ)
    (h : S → ℝ) :
    IsPolicyPoisson P c π g h ↔
      ∀ s : S, g + h s = mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ h) s := Iff.rfl

/-- Matrix-vector characterization `(1 - P^π) *ᵥ h = c_π - g • 1` of `IsPolicyPoisson`. -/
theorem isPolicyPoisson_iff_one_sub_mulVec [DecidableEq S] (P : S → A → S → ℝ) (c : S → A → ℝ)
    (π : Matrix S A ℝ) (g : ℝ) (h : S → ℝ) :
    IsPolicyPoisson P c π g h ↔
      (1 - mdpPolicyTransitionMatrix P π) *ᵥ h = mdpPolicyCost c π - g • (1 : S → ℝ) := by
  rw [isPolicyPoisson_iff, funext_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact ⟨fun hs ↦ by linarith, fun hs ↦ by linarith⟩

/-- Bridge between `IsPolicyPoisson` and `SatisfiesPolicyPoisson` under reward negation `-c`. -/
theorem isPolicyPoisson_deterministic_iff_satisfiesPolicyPoisson (P : S → A → S → ℝ)
    (c : S → A → ℝ) (d : S → A) (g : ℝ) (h : S → ℝ) :
    IsPolicyPoisson P c (deterministicPolicyMatrix d) g h ↔
      SatisfiesPolicyPoisson (fun s a ↦ -c s a) (fun _ _ ↦ 0)
        (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) 0 d (-g) (-h) := by
  rw [isPolicyPoisson_iff, satisfiesPolicyPoisson_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [mdpPolicyCost_deterministicPolicyMatrix, averageQValue_apply, zero_mul, sub_zero,
    Pi.neg_apply, Matrix.mulVecLin_apply, Matrix.mulVec_neg]
  have hdot : (Matrix.of (fun u v ↦ P u (d s) v) *ᵥ h) s =
      (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d) *ᵥ h) s := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix,
      Matrix.of_apply]
  rw [hdot]; exact ⟨fun hs ↦ by linarith, fun hs ↦ by linarith⟩

end PolicyPoissonDef

section PolicyBiasAndLaurent

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- Canonical bias vector `h_π = D_π *ᵥ c_π` of a unichain policy `π`. -/
noncomputable def policyBias {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) : S → ℝ :=
  hPπ.deviationMatrix *ᵥ mdpPolicyCost c π

/-- Definitional equality for `ProbabilityTheory.policyBias`. -/
lemma policyBias_def {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyBias c hPπ = hPπ.deviationMatrix *ᵥ mdpPolicyCost c π := rfl

/-- Pointwise evaluation of `ProbabilityTheory.policyBias`. -/
@[simp, grind =]
lemma policyBias_apply {P : S → A → S → ℝ} (c : S → A → ℝ) {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    policyBias c hPπ s = (hPπ.deviationMatrix *ᵥ mdpPolicyCost c π) s := rfl

/-- The canonical policy bias is centered (`π_stat ⬝ᵥ policyBias c hPπ = 0`). -/
theorem policyStationary_dotProduct_policyBias {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    policyStationary hPπ ⬝ᵥ policyBias c hPπ = 0 := by
  rw [policyStationary_def, policyBias_def, Matrix.dotProduct_mulVec,
    hPπ.stationary_vecMul_deviationMatrix, zero_dotProduct]

/-- Shifted rank-one inverse representation of `policyBias` and `policyAverageCost`. -/
theorem policyBias_eq_one_sub_add_ones_inv_sub_const {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    let v := (1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
      mdpPolicyCost c π
    policyBias c hPπ = v - (policyStationary hPπ ⬝ᵥ v) • (1 : S → ℝ) ∧
      ∑ s : S, v s = policyAverageCost c hPπ := by
  dsimp only; constructor
  · rw [policyBias_def, hPπ.deviationMatrix_eq_one_sub_stationaryMatrix_mul_one_sub_add_ones_inv,
      ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    congr 1; ext s; simp [Matrix.mulVec, dotProduct]
  · rw [policyAverageCost_eq_dotProduct, policyStationary_def]
    exact hPπ.sum_one_sub_add_ones_inv_mulVec (mdpPolicyCost c π)

/-- Uncentered shifted-ones inverse Poisson identity. -/
theorem one_sub_mulVec_one_sub_add_ones_inv_eq_sub_policyAverageCost {P : S → A → S → ℝ}
    (c : S → A → ℝ) {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    (1 - mdpPolicyTransitionMatrix P π) *ᵥ
        ((1 - mdpPolicyTransitionMatrix P π + Matrix.of fun _ _ : S ↦ (1 : ℝ))⁻¹ *ᵥ
          mdpPolicyCost c π) =
      mdpPolicyCost c π - (policyAverageCost c hPπ) • (1 : S → ℝ) := by
  rw [policyAverageCost_eq_dotProduct, policyStationary_def]
  exact hPπ.one_sub_mulVec_one_sub_add_ones_inv_mulVec (mdpPolicyCost c π)

/-- `(policyAverageCost c hPπ, policyBias c hPπ)` solves `IsPolicyPoisson`. -/
theorem isPolicyPoisson_policyAverageCost_policyBias {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) :
    IsPolicyPoisson P c π (policyAverageCost c hPπ) (policyBias c hPπ) := by
  rw [isPolicyPoisson_iff_one_sub_mulVec, policyBias_def, policyAverageCost_eq_dotProduct,
    policyStationary_def]
  exact hPπ.one_sub_mulVec_deviationMatrix_mulVec (mdpPolicyCost c π)

/-- Uniqueness of scalar gain `g = policyAverageCost c hPπ` for `IsPolicyPoisson`. -/
theorem eq_policyAverageCost_of_isPolicyPoisson {P : S → A → S → ℝ} {c : S → A → ℝ}
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {g : ℝ} {h : S → ℝ}
    (hPoiss : IsPolicyPoisson P c π g h) : g = policyAverageCost c hPπ := by
  have hvec := (isPolicyPoisson_iff_one_sub_mulVec P c π g h).mp hPoiss
  have hdot := congrArg (fun v : S → ℝ ↦ policyStationary hPπ ⬝ᵥ v) hvec
  have hlhs : policyStationary hPπ ⬝ᵥ ((1 - mdpPolicyTransitionMatrix P π) *ᵥ h) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_one,
      isStationaryMeasure_policyStationary hPπ, sub_self, zero_dotProduct]
  have h1 : policyStationary hPπ ⬝ᵥ (1 : S → ℝ) = 1 := by
    simpa [dotProduct] using (isProbDist_policyStationary hPπ).sum_eq_one
  rw [hlhs, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, mul_one,
    ← policyAverageCost_eq_dotProduct] at hdot
  linarith

/-- Uniqueness of bias modulo additive constants for `IsPolicyPoisson`. -/
theorem eq_policyBias_add_dotProduct_of_isPolicyPoisson {P : S → A → S → ℝ} {c : S → A → ℝ}
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {g : ℝ} {h : S → ℝ}
    (hPoiss : IsPolicyPoisson P c π g h) :
    h = policyBias c hPπ + (policyStationary hPπ ⬝ᵥ h) • (1 : S → ℝ) := by
  have hg := eq_policyAverageCost_of_isPolicyPoisson hPπ hPoiss
  have hvec := (isPolicyPoisson_iff_one_sub_mulVec P c π g h).mp hPoiss
  rw [hg, policyAverageCost_eq_dotProduct, policyStationary_def] at hvec
  exact hPπ.eq_deviationMatrix_mulVec_add_smul_one_of_one_sub_mulVec hvec

/-- Any two `IsPolicyPoisson` solutions have equal gain and differ in bias by a constant. -/
theorem sub_eq_const_of_isPolicyPoisson {P : S → A → S → ℝ} {c : S → A → ℝ} {π : Matrix S A ℝ}
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ}
    (hPoiss₁ : IsPolicyPoisson P c π g₁ h₁) (hPoiss₂ : IsPolicyPoisson P c π g₂ h₂) :
    g₁ = g₂ ∧ ∃ α : ℝ, ∀ s : S, h₁ s - h₂ s = α := by
  refine ⟨(eq_policyAverageCost_of_isPolicyPoisson hPπ hPoiss₁).trans
      (eq_policyAverageCost_of_isPolicyPoisson hPπ hPoiss₂).symm,
    policyStationary hPπ ⬝ᵥ h₁ - policyStationary hPπ ⬝ᵥ h₂, fun s ↦ ?_⟩
  have h1 := congr_fun (eq_policyBias_add_dotProduct_of_isPolicyPoisson hPπ hPoiss₁) s
  have h2 := congr_fun (eq_policyBias_add_dotProduct_of_isPolicyPoisson hPπ hPoiss₂) s
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h1 h2; linarith

/-- **Non-asymptotic Laurent expansion bound:** for `γ ∈ [0, 1)`,
`|V^π_γ(s) - (g_π / (1 - γ) + h_π(s))| ≤ (1 - γ) * (‖w‖ + ‖P^π *ᵥ w‖)` with
`w = D_π *ᵥ (P^π *ᵥ h_π)`. -/
theorem abs_mdpPolicyValue_sub_gain_div_sub_policyBias_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (s : S) :
    let w : S → ℝ := hPπ.deviationMatrix *ᵥ (mdpPolicyTransitionMatrix P π *ᵥ policyBias c hPπ)
    |mdpPolicyValue P c γ π s - (policyAverageCost c hPπ / (1 - γ) + policyBias c hPπ s)| ≤
      (1 - γ) * (‖w‖ + ‖mdpPolicyTransitionMatrix P π *ᵥ w‖) := by
  have : Nonempty S := hPπ.nonempty
  let Pπ := mdpPolicyTransitionMatrix P π; let gπ := policyAverageCost c hPπ
  let hπ_vec := policyBias c hPπ; let w : S → ℝ := hPπ.deviationMatrix *ᵥ (Pπ *ᵥ hπ_vec)
  let δ : S → ℝ := fun u ↦ mdpPolicyValue P c γ π u - (gπ / (1 - γ) + hπ_vec u) + (1 - γ) * w u
  have hPop := isMarkovExpectationOp_policy hP hπ
  have hPw_dot : hPπ.stationary ⬝ᵥ (Pπ *ᵥ hπ_vec) = 0 := by
    rw [Matrix.dotProduct_mulVec,
      (hPπ.isStationaryMeasure_stationary : hPπ.stationary ᵥ* Pπ = hPπ.stationary),
      ← policyStationary_def hPπ, policyStationary_dotProduct_policyBias]
  have hw_eq : (1 - Pπ) *ᵥ w = Pπ *ᵥ hπ_vec := by
    simpa [w, hPw_dot] using hPπ.one_sub_mulVec_deviationMatrix_mulVec (Pπ *ᵥ hπ_vec)
  have hV_eq : ∀ u : S, mdpPolicyValue P c γ π u =
      mdpPolicyCost c π u + γ * (Pπ *ᵥ mdpPolicyValue P c γ π) u := fun u ↦ by
    simpa [mdpPolicyBellmanOp_apply, Pπ, Matrix.mulVec, dotProduct] using
      (congr_fun (mdpPolicyBellmanOp_mdpPolicyValue hP c hγ₀ hγ₁ hπ) u).symm
  have hPoiss := isPolicyPoisson_policyAverageCost_policyBias c hPπ
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  have hδ_eq : ∀ u : S, δ u = (1 - γ) ^ 2 * (Pπ *ᵥ w) u + γ * Pπ.mulVecLin δ u := fun u ↦ by
    have hP1 : (Pπ *ᵥ (fun _ ↦ (1 : ℝ))) u = 1 := hPop.map_one u
    have hPw_u : w u - (Pπ *ᵥ w) u = (Pπ *ᵥ hπ_vec) u := by
      simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using congr_fun hw_eq u
    have hlin : δ = mdpPolicyValue P c γ π - (gπ / (1 - γ)) • (fun _ : S ↦ (1 : ℝ)) -
        hπ_vec + (1 - γ) • w := by ext v; simp [δ]; ring
    have hPu : Pπ.mulVecLin δ u = (Pπ *ᵥ mdpPolicyValue P c γ π) u -
        (gπ / (1 - γ) + (Pπ *ᵥ hπ_vec) u) + (1 - γ) * (Pπ *ᵥ w) u := by
      rw [Matrix.mulVecLin_apply, hlin, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sub,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hP1, mul_one]; ring
    have hVu := hV_eq u; have hPoiss_u := hPoiss u
    rw [hPu]
    dsimp only [δ, Pπ, gπ, hπ_vec] at hVu hPoiss_u hPw_u ⊢
    rw [hVu, show mdpPolicyCost c π u = policyAverageCost c hPπ + policyBias c hPπ u -
      (mdpPolicyTransitionMatrix P π *ᵥ policyBias c hPπ) u by linarith [hPoiss_u], ← hPw_u]
    field_simp [h1γ]; ring
  let B : ℝ := ‖Pπ *ᵥ w‖
  have hPw_le : ∀ u : S, |(Pπ *ᵥ w) u| ≤ B := fun u ↦
    Real.norm_eq_abs ((Pπ *ᵥ w) u) ▸ norm_le_pi_norm (Pπ *ᵥ w) u
  have hδ_le : δ s ≤ (1 - γ) * B :=
    le_const_of_fixedPt_sub_bound hPop hγ₀ hγ₁ δ (fun u ↦ (1 - γ) ^ 2 * (Pπ *ᵥ w) u) hδ_eq
      (fun u ↦ by
        rw [show (1 - γ) * ((1 - γ) * B) = (1 - γ) ^ 2 * B by ring]
        exact mul_le_mul_of_nonneg_left (abs_le.mp (hPw_le u)).2 (sq_nonneg _)) s
  have hneg_δ_le : -δ s ≤ (1 - γ) * B :=
    le_const_of_fixedPt_sub_bound hPop hγ₀ hγ₁ (-δ) (fun u ↦ -((1 - γ) ^ 2 * (Pπ *ᵥ w) u))
      (fun u ↦ by rw [Pi.neg_apply, hδ_eq u, map_neg, Pi.neg_apply]; ring)
      (fun u ↦ by
        rw [show (1 - γ) * ((1 - γ) * B) = (1 - γ) ^ 2 * B by ring]
        linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hPw_le u)).1 (sq_nonneg (1 - γ))]) s
  have hδ_abs : |δ s| ≤ (1 - γ) * B := abs_le.mpr ⟨by linarith, hδ_le⟩
  have hw_abs : |w s| ≤ ‖w‖ := Real.norm_eq_abs (w s) ▸ norm_le_pi_norm w s
  rw [show mdpPolicyValue P c γ π s - (gπ / (1 - γ) + hπ_vec s) = δ s - (1 - γ) * w s by
    dsimp only [δ]; ring]
  calc |δ s - (1 - γ) * w s| ≤ |δ s| + |(1 - γ) * w s| := abs_sub _ _
    _ = |δ s| + (1 - γ) * |w s| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ₁.le)]
    _ ≤ (1 - γ) * B + (1 - γ) * ‖w‖ :=
        add_le_add hδ_abs (mul_le_mul_of_nonneg_left hw_abs (by linarith))
    _ = (1 - γ) * (‖w‖ + B) := by ring

/-- Vanishing-discount bias limit `V^π_γ(s) - g_π / (1 - γ) → policyBias c hPπ s` as
`γ → 1⁻`. -/
theorem tendsto_mdpPolicyValue_sub_gain_div_policyBias {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun γ : ℝ ↦ mdpPolicyValue P c γ π s - policyAverageCost c hPπ / (1 - γ))
      (𝓝[<] (1 : ℝ)) (𝓝 (policyBias c hPπ s)) := by
  let w : S → ℝ := hPπ.deviationMatrix *ᵥ (mdpPolicyTransitionMatrix P π *ᵥ policyBias c hPπ)
  let C : ℝ := ‖w‖ + ‖mdpPolicyTransitionMatrix P π *ᵥ w‖
  have hbound : ∀ᶠ γ in 𝓝[<] (1 : ℝ),
      |(mdpPolicyValue P c γ π s - policyAverageCost c hPπ / (1 - γ)) - policyBias c hPπ s| ≤
        (1 - γ) * C := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ ⟨hγ₀, hγ₁⟩
    simpa only [sub_add_eq_sub_sub] using
      abs_mdpPolicyValue_sub_gain_div_sub_policyBias_le hP c hπ hPπ hγ₀.le hγ₁ s
  have h1γ_lim : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa using h1γ_lim.mul_const C))

/-- Vanishing-discount gain limit `(1 - γ) * V^π_γ(s) → policyAverageCost c hPπ` as `γ → 1⁻`. -/
theorem tendsto_one_sub_mul_mdpPolicyValue {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (s : S) :
    Tendsto (fun γ : ℝ ↦ (1 - γ) * mdpPolicyValue P c γ π s)
      (𝓝[<] (1 : ℝ)) (𝓝 (policyAverageCost c hPπ)) := by
  have hlim := tendsto_mdpPolicyValue_sub_gain_div_policyBias hP c hπ hPπ s
  have h1γ : Tendsto (fun γ : ℝ ↦ 1 - γ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).mono_left nhdsWithin_le_nhds)
  have hprod := (h1γ.mul hlim).add (tendsto_const_nhds (x := policyAverageCost c hPπ))
  simp only [zero_mul, zero_add] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with γ ⟨_, hγ₁⟩
  have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ₁.ne'
  field_simp [hne]; ring

end PolicyBiasAndLaurent

/-! ### 4. ACOE Existence, Verification, and Nonstationary Strategy Optimality -/

section AvgBellmanDef

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

/-- Discrete cost-minimization Average-Cost Bellman Optimality Equation (ACOE). -/
def IsAvgBellmanSol (P : S → A → S → ℝ) (c : S → A → ℝ) (g : ℝ) (h : S → ℝ) : Prop :=
  ∀ s : S, g + h s =
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')

/-- Definitional equality for `ProbabilityTheory.IsAvgBellmanSol`. -/
lemma isAvgBellmanSol_def (P : S → A → S → ℝ) (c : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    IsAvgBellmanSol P c g h = (∀ s : S, g + h s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')) := rfl

/-- Pointwise characterization of `ProbabilityTheory.IsAvgBellmanSol`. -/
@[simp, grind =]
lemma isAvgBellmanSol_iff (P : S → A → S → ℝ) (c : S → A → ℝ) (g : ℝ) (h : S → ℝ) :
    IsAvgBellmanSol P c g h ↔ ∀ s : S, g + h s =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s' : S, P s a s' * h s') := Iff.rfl

private lemma neg_inf'_eq_sSup (f : A → ℝ) :
    -(Finset.univ.inf' Finset.univ_nonempty f) = sSup (Set.range fun a : A ↦ -f a) := by
  have hbdd : BddAbove (Set.range fun a : A ↦ -f a) := (Set.finite_range _).bddAbove
  refine le_antisymm ?_ (csSup_le (Set.range_nonempty _) fun _ ⟨a, ha⟩ ↦
    ha ▸ neg_le_neg (Finset.inf'_le f (Finset.mem_univ a)))
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [ha]
  exact le_csSup hbdd (Set.mem_range_self a)

/-- Bridge between `IsAvgBellmanSol` and `SatisfiesACOE` under reward negation `-c`. -/
theorem isAvgBellmanSol_iff_satisfiesACOE (P : S → A → S → ℝ) (c : S → A → ℝ) (g : ℝ)
    (h : S → ℝ) :
    IsAvgBellmanSol P c g h ↔
      SatisfiesACOE (fun s a ↦ -c s a) (fun _ _ ↦ 0)
        (fun a ↦ Matrix.mulVecLin (Matrix.of fun u v ↦ P u a v)) 0 (-g) (-h) := by
  rw [isAvgBellmanSol_iff, satisfiesACOE_iff]
  refine forall_congr' fun s ↦ ?_
  simp only [averageBellmanOp_apply, averageQValue_apply, zero_mul, sub_zero, Pi.neg_apply,
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  have hrng : (Set.range fun a : A ↦ -c s a + ∑ x : S, P s a x * (-h x)) =
      Set.range fun a : A ↦ -(c s a + ∑ x : S, P s a x * h x) := by
    ext y
    constructor <;> rintro ⟨a, rfl⟩ <;>
      exact ⟨a, by simp [mul_neg, Finset.sum_neg_distrib]; ring⟩
  rw [hrng, ← neg_inf'_eq_sSup]
  exact ⟨fun hs ↦ by linarith, fun hs ↦ by linarith⟩

/-- Actionwise Bellman inequality for an ACOE solution `(g, h)`. -/
lemma IsAvgBellmanSol.le_action {P : S → A → S → ℝ} {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) (s : S) (a : A) :
    g + h s ≤ c s a + ∑ s' : S, P s a s' * h s' :=
  (hsol s).symm ▸ Finset.inf'_le (fun b ↦ c s b + ∑ s' : S, P s b s' * h s') (Finset.mem_univ a)

/-- Policywise Bellman inequality for an ACOE solution `(g, h)` and any row-stochastic policy. -/
theorem IsAvgBellmanSol.le_policy {P : S → A → S → ℝ} {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (s : S) :
    g + h s ≤ mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ h) s := by
  calc g + h s = ∑ a : A, (g + h s) * π s a := by rw [← Finset.mul_sum, hπ.row_sum s, mul_one]
    _ ≤ ∑ a : A, (c s a + ∑ s' : S, P s a s' * h s') * π s a :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hsol.le_action s a) (hπ.nonneg s a)
    _ = mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ h) s := by
        simp only [mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply, Matrix.mulVec, dotProduct,
          add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Greedy deterministic decision rule selecting an action minimizing
`c(s, a) + ∑ s', P(s, a, s') * h(s')`. -/
noncomputable def avgGreedyRule (P : S → A → S → ℝ) (c : S → A → ℝ) (h : S → ℝ) (s : S) : A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')).choose

/-- Definitional equality for `ProbabilityTheory.avgGreedyRule`. -/
lemma avgGreedyRule_def (P : S → A → S → ℝ) (c : S → A → ℝ) (h : S → ℝ) :
    avgGreedyRule P c h = fun s ↦ (Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')).choose := rfl

/-- At every state `s : S`, `avgGreedyRule P c h s` attains the average-cost Bellman infimum. -/
theorem avgGreedyRule_spec (P : S → A → S → ℝ) (c : S → A → ℝ) (h : S → ℝ) (s : S) :
    c s (avgGreedyRule P c h s) + ∑ s' : S, P s (avgGreedyRule P c h s) s' * h s' =
      Finset.univ.inf' Finset.univ_nonempty (fun a ↦ c s a + ∑ s' : S, P s a s' * h s') :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a ↦ c s a + ∑ s' : S, P s a s' * h s')).choose_spec.2.symm

/-- For an ACOE solution `(g, h)`, `avgGreedyRule P c h` satisfies `IsPolicyPoisson`. -/
theorem isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol {P : S → A → S → ℝ} {c : S → A → ℝ}
    {g : ℝ} {h : S → ℝ} (hsol : IsAvgBellmanSol P c g h) :
    IsPolicyPoisson P c (deterministicPolicyMatrix (avgGreedyRule P c h)) g h := fun s ↦ by
  rw [mdpPolicyCost_deterministicPolicyMatrix]
  have hP : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix (avgGreedyRule P c h)) *ᵥ h) s =
      ∑ s' : S, P s (avgGreedyRule P c h s) s' * h s' := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [hP, avgGreedyRule_spec, ← hsol s]

/-- **Uniqueness of scalar ACOE gain** on any finite nonempty state-action MDP. -/
theorem eq_of_isAvgBellmanSol [Nonempty S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {c : S → A → ℝ} {g₁ g₂ : ℝ} {h₁ h₂ : S → ℝ} (hsol₁ : IsAvgBellmanSol P c g₁ h₁)
    (hsol₂ : IsAvgBellmanSol P c g₂ h₂) : g₁ = g₂ := by
  have heq := acoe_gain_unique_finite (isMarkovExpectationOp_mdpKernelOp hP)
    ((isAvgBellmanSol_iff_satisfiesACOE P c g₁ h₁).mp hsol₁)
    (B₁ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |(-h₁) s|))
    (fun s ↦ Finset.le_sup' (fun u ↦ |(-h₁) u|) (Finset.mem_univ s))
    ((isAvgBellmanSol_iff_satisfiesACOE P c g₂ h₂).mp hsol₂)
    (B₂ := Finset.univ.sup' Finset.univ_nonempty (fun s ↦ |(-h₂) s|))
    (fun s ↦ Finset.le_sup' (fun u ↦ |(-h₂) u|) (Finset.mem_univ s))
  linarith

omit [Nonempty A] in
private lemma isMarkovExpectationOp_mdpStrategyTransitionOp' {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    IsMarkovExpectationOp (mdpStrategyTransitionOp P σ t) := by
  induction t with
  | zero => exact IsMarkovExpectationOp.id
  | succ t ih => exact ih.comp (isMarkovExpectationOp_policy hP (hσ t))

/-- **Finite-horizon telescoping lower bound** for arbitrary nonstationary Markov strategies. -/
theorem sum_mdpStrategyTransitionOp_ge_of_isAvgBellmanSol {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ}
    (hsol : IsAvgBellmanSol P c g h) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ)
    (N : ℕ) (s : S) :
    (N : ℝ) * g + h s - mdpStrategyTransitionOp P σ N h s ≤
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
  have hstep (t : ℕ) : g + mdpStrategyTransitionOp P σ t h s -
      mdpStrategyTransitionOp P σ (t + 1) h s ≤
      mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
    have hpt : (fun _ : S ↦ g) + h - mdpPolicyTransitionMatrix P (σ t) *ᵥ h ≤
        mdpPolicyCost c (σ t) := fun u ↦ by
      have hle := hsol.le_policy (hσ t) u; simp only [Pi.sub_apply, Pi.add_apply]; linarith
    have hmono := (isMarkovExpectationOp_mdpStrategyTransitionOp' hP hσ t).mono hpt s
    have hconst : mdpStrategyTransitionOp P σ t (fun _ : S ↦ g) s = g :=
      (isMarkovExpectationOp_mdpStrategyTransitionOp' hP hσ t).map_const g s
    simpa only [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hconst,
      ← mdpStrategyTransitionOp_succ] using hmono
  have htel : ∑ t ∈ Finset.range N,
      (g + mdpStrategyTransitionOp P σ t h s - mdpStrategyTransitionOp P σ (t + 1) h s) =
      (N : ℝ) * g + h s - mdpStrategyTransitionOp P σ N h s := by
    have hsplit (t : ℕ) : g + mdpStrategyTransitionOp P σ t h s -
        mdpStrategyTransitionOp P σ (t + 1) h s =
        g + (mdpStrategyTransitionOp P σ t h s -
          mdpStrategyTransitionOp P σ (t + 1) h s) := by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_range_sub' (fun t ↦ mdpStrategyTransitionOp P σ t h s) N,
      mdpStrategyTransitionOp_zero]
    ring
  linarith [Finset.sum_le_sum fun t (_ : t ∈ Finset.range N) ↦ hstep t]

private lemma abs_cesaro_mdpStrategyTransitionOp_le {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (s : S) (N : ℕ) :
    |(1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s| ≤
      Finset.univ.sup' ⟨(s, Classical.arbitrary A), Finset.mem_univ _⟩
        (fun sa : S × A ↦ |c sa.1 sa.2|) := by
  let M : ℝ := Finset.univ.sup' ⟨(s, Classical.arbitrary A), Finset.mem_univ _⟩
    (fun sa : S × A ↦ |c sa.1 sa.2|)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans
    (Finset.le_sup' (fun sa : S × A ↦ |c sa.1 sa.2|) (Finset.mem_univ (s, Classical.arbitrary A)))
  have hcost_le (t : ℕ) (u : S) : |mdpPolicyCost c (σ t) u| ≤ M := by
    calc |mdpPolicyCost c (σ t) u| ≤ ∑ a : A, |c u a * σ t u a| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : A, |c u a| * σ t u a :=
          Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_nonneg ((hσ t).nonneg u a)]
      _ ≤ ∑ a : A, M * σ t u a := Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (Finset.le_sup' (fun sa : S × A ↦ |c sa.1 sa.2|)
            (Finset.mem_univ (u, a))) ((hσ t).nonneg u a)
      _ = M := by rw [← Finset.mul_sum, (hσ t).row_sum u, mul_one]
  by_cases hN : N = 0
  · subst hN; simp only [Nat.cast_zero, div_zero, zero_mul, abs_zero]; exact hM0
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hsum_le :
        |∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s| ≤
          (N : ℝ) * M := by
      calc |∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s|
          ≤ ∑ t ∈ Finset.range N, |mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t ∈ Finset.range N, M := Finset.sum_le_sum fun t _ ↦
            (isMarkovExpectationOp_mdpStrategyTransitionOp' hP hσ t).abs_apply_le (hcost_le t) s
        _ = (N : ℝ) * M := by simp
    calc (1 / (N : ℝ)) *
          |∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s|
        ≤ (1 / (N : ℝ)) * ((N : ℝ) * M) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = M := by field_simp [hNpos.ne']

/-- Boundedness of Cesàro average strategy costs, guarding `Filter.liminf`. -/
theorem isBoundedUnder_cesaro_mdpStrategyTransitionOp {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) {σ : ℕ → Matrix S A ℝ}
    (hσ : IsMarkovStrategy σ) (s : S) :
    let f : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s
    IsBoundedUnder (· ≤ ·) atTop f ∧ IsBoundedUnder (· ≥ ·) atTop f :=
  ⟨⟨_, eventually_map.mpr <| Eventually.of_forall fun N ↦
      (abs_le.mp (abs_cesaro_mdpStrategyTransitionOp_le hP c hσ s N)).2⟩,
    ⟨_, eventually_map.mpr <| Eventually.of_forall fun N ↦
      (abs_le.mp (abs_cesaro_mdpStrategyTransitionOp_le hP c hσ s N)).1⟩⟩

end AvgBellmanDef

section UnichainACOE

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

private lemma inf'_sub_const [Nonempty A] (f : A → ℝ) (K : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ f a - K) =
      Finset.univ.inf' Finset.univ_nonempty f - K := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun a _ ↦
    sub_le_sub_right (Finset.inf'_le f (Finset.mem_univ a)) K)
  rw [le_sub_iff_add_le]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  rw [ha]; linarith [Finset.inf'_le (fun b ↦ f b - K) (Finset.mem_univ a)]

private lemma tendsto_finset_inf' {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {f : ℕ → ι → ℝ} {l : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (fun n ↦ f n i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ s.inf' hs (fun i ↦ f n i)) atTop (𝓝 (s.inf' hs l)) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · simpa only [Finset.inf'_insert ht] using
        (hf a (Finset.mem_insert_self a t)).min
          (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      simp [ht, hf a (Finset.mem_insert_self a t)]

/-- **Existence of ACOE solutions for every finite unichain MDP:** via pigeonhole selection of a
discount-greedy deterministic policy along `γ_n → 1⁻` and its vanishing-discount Laurent bias. -/
theorem exists_isAvgBellmanSol [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) :
    ∃ (g : ℝ) (h : S → ℝ), IsAvgBellmanSol P c g h := by
  classical
  let γ : ℕ → ℝ := fun n ↦ 1 - (1 / 2 : ℝ) ^ (n + 1)
  have hγ₀ (n : ℕ) : 0 ≤ γ n := by
    have : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [γ]; linarith
  have hγ₁ (n : ℕ) : γ n < 1 := by
    have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    dsimp only [γ]; linarith
  let dseq : ℕ → (S → A) := fun n ↦ mdpGreedyRule P c (γ n)
  obtain ⟨dstar, hdstar_inf⟩ := Finite.exists_infinite_fiber dseq
  have hT_inf : (dseq ⁻¹' {dstar}).Infinite := Set.infinite_coe_iff.mp hdstar_inf
  let φ : ℕ → ℕ := Nat.nth (· ∈ dseq ⁻¹' {dstar})
  have hφ_mono : StrictMono φ := Nat.nth_strictMono hT_inf
  have hφ_eq : ∀ k : ℕ, dseq (φ k) = dstar := fun k ↦ Nat.nth_mem_of_infinite hT_inf k
  let πstar := deterministicPolicyMatrix dstar
  have hπstar := isStochasticMatrix_deterministicPolicyMatrix dstar
  have hPπstar := hU.isUnichain_deterministic dstar
  let gstar := policyAverageCost c hPπstar; let hstar := policyBias c hPπstar
  refine ⟨gstar, hstar, fun s ↦ ?_⟩
  let H : ℕ → S → ℝ := fun k u ↦ mdpPolicyValue P c (γ (φ k)) πstar u - gstar / (1 - γ (φ k))
  have hγ_lim1 : Tendsto (fun k : ℕ ↦ γ (φ k)) atTop (𝓝 1) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    have hγ_lim : Tendsto γ atTop (𝓝 1) := by
      simpa [γ] using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
    exact hγ_lim.comp hφ_mono.tendsto_atTop
  have hγ_tendsto : Tendsto (fun k : ℕ ↦ γ (φ k)) atTop (𝓝[<] (1 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hγ_lim1, Eventually.of_forall fun k ↦ hγ₁ (φ k)⟩
  have hH_lim (u : S) : Tendsto (fun k : ℕ ↦ H k u) atTop (𝓝 (hstar u)) :=
    (tendsto_mdpPolicyValue_sub_gain_div_policyBias hU.isMDPTransitionKernel c hπstar hPπstar
      u).comp hγ_tendsto
  have hstep_eq (k : ℕ) : gstar + H k s = Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ c s a + γ (φ k) * ∑ s' : S, P s a s' * H k s') := by
    have hVstar : mdpPolicyValue P c (γ (φ k)) πstar = mdpOptimalValue P c (γ (φ k)) := by
      simpa only [πstar, ← hφ_eq k, dseq] using
        mdpPolicyValue_mdpGreedyRule hU.isMDPTransitionKernel c (hγ₀ (φ k)) (hγ₁ (φ k))
    have hbell := congr_fun
      (mdpBellmanValueOp_mdpOptimalValue hU.isMDPTransitionKernel c (hγ₀ (φ k)) (hγ₁ (φ k))) s
    rw [← hVstar, mdpBellmanValueOp_apply] at hbell
    have h1γ : 1 - γ (φ k) ≠ 0 := sub_ne_zero.mpr (hγ₁ (φ k)).ne'
    have hterm (a : A) : c s a + γ (φ k) * ∑ s' : S, P s a s' * H k s' =
        (c s a + γ (φ k) * ∑ s' : S, P s a s' * mdpPolicyValue P c (γ (φ k)) πstar s') -
          γ (φ k) * gstar / (1 - γ (φ k)) := by
      simp only [H, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hU.isMDPTransitionKernel.sum_eq_one s a, one_mul]; ring
    simp_rw [hterm, inf'_sub_const, hbell]; dsimp only [H]; field_simp [h1γ]; ring
  have hlhs : Tendsto (fun k : ℕ ↦ gstar + H k s) atTop (𝓝 (gstar + hstar s)) :=
    tendsto_const_nhds.add (hH_lim s)
  have hrhs : Tendsto (fun k : ℕ ↦ Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ c s a + γ (φ k) * ∑ s' : S, P s a s' * H k s')) atTop
      (𝓝 (Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ c s a + ∑ s' : S, P s a s' * hstar s'))) :=
    tendsto_finset_inf' Finset.univ Finset.univ_nonempty fun a _ ↦ by
      simpa only [one_mul] using tendsto_const_nhds.add
        (hγ_lim1.mul (tendsto_finsetSum Finset.univ fun s' _ ↦ tendsto_const_nhds.mul (hH_lim s')))
  exact tendsto_nhds_unique (hlhs.congr hstep_eq) hrhs

/-- Optimal long-run average cost `g*` of a finite unichain MDP. -/
noncomputable def optimalAverageCost [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) : ℝ := (exists_isAvgBellmanSol hU c).choose

/-- Definitional equality for `ProbabilityTheory.optimalAverageCost`. -/
lemma optimalAverageCost_def [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) :
    optimalAverageCost hU c = (exists_isAvgBellmanSol hU c).choose := rfl

/-- Optimal relative value vector `h*` paired with `optimalAverageCost hU c`. -/
noncomputable def optimalAverageBias [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) : S → ℝ := (exists_isAvgBellmanSol hU c).choose_spec.choose

/-- Definitional equality for `ProbabilityTheory.optimalAverageBias`. -/
lemma optimalAverageBias_def [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) :
    optimalAverageBias hU c = (exists_isAvgBellmanSol hU c).choose_spec.choose := rfl

/-- `(optimalAverageCost hU c, optimalAverageBias hU c)` satisfies `IsAvgBellmanSol`. -/
theorem isAvgBellmanSol_optimalAverageCost [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) : IsAvgBellmanSol P c (optimalAverageCost hU c) (optimalAverageBias hU c) :=
  (exists_isAvgBellmanSol hU c).choose_spec.choose_spec

/-- Any ACOE solution `(g, h)` on a unichain MDP has `g = optimalAverageCost hU c`. -/
theorem eq_optimalAverageCost_of_isAvgBellmanSol [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) {c : S → A → ℝ} {g : ℝ} {h : S → ℝ} (hsol : IsAvgBellmanSol P c g h) :
    g = optimalAverageCost hU c :=
  have : Nonempty S := hU.nonempty_state
  eq_of_isAvgBellmanSol hU.isMDPTransitionKernel hsol (isAvgBellmanSol_optimalAverageCost hU c)

/-- Canonical greedy optimal deterministic policy `d* : S → A` for a unichain MDP. -/
noncomputable def optimalAvgGreedyRule [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) : S → A := avgGreedyRule P c (optimalAverageBias hU c)

/-- Definitional equality for `ProbabilityTheory.optimalAvgGreedyRule`. -/
lemma optimalAvgGreedyRule_def [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) :
    optimalAvgGreedyRule hU c = avgGreedyRule P c (optimalAverageBias hU c) := rfl

/-- **Master discrepancy identity:**
`policyAverageCost c hPπ - g = π_stat ⬝ᵥ (c_π + P^π *ᵥ h - (g • 1 + h))`. -/
theorem policyAverageCost_sub_eq_stationary_dotProduct {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π : Matrix S A ℝ} (hPπ : (mdpPolicyTransitionMatrix P π).IsUnichain) (g : ℝ) (h : S → ℝ) :
    policyAverageCost c hPπ - g = policyStationary hPπ ⬝ᵥ
      (mdpPolicyCost c π + mdpPolicyTransitionMatrix P π *ᵥ h - (g • (1 : S → ℝ) + h)) := by
  have h1 : policyStationary hPπ ⬝ᵥ (1 : S → ℝ) = 1 := by
    simpa [dotProduct] using (isProbDist_policyStationary hPπ).sum_eq_one
  have hPh : policyStationary hPπ ⬝ᵥ (mdpPolicyTransitionMatrix P π *ᵥ h) =
      policyStationary hPπ ⬝ᵥ h := by
    rw [Matrix.dotProduct_mulVec, isStationaryMeasure_policyStationary hPπ]
  rw [dotProduct_sub, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, h1, mul_one,
    hPh, ← policyAverageCost_eq_dotProduct]; ring

/-- **ACOE verification lower bound:** every stationary policy `π` has `g* ≤ g_π`. -/
theorem optimalAverageCost_le_policyAverageCost [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    optimalAverageCost hU c ≤ policyAverageCost c (hU.isUnichain_stochastic hπ) := by
  let hPπ := hU.isUnichain_stochastic hπ
  have hnn : 0 ≤ policyAverageCost c hPπ - optimalAverageCost hU c := by
    rw [policyAverageCost_sub_eq_stationary_dotProduct c hPπ
      (optimalAverageCost hU c) (optimalAverageBias hU c)]
    refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ((isProbDist_policyStationary hPπ).nonneg s) ?_
    have hle := (isAvgBellmanSol_optimalAverageCost hU c).le_policy hπ s
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith
  linarith

/-- **Recurrent-class optimality characterization (randomized stationary policies).** -/
theorem policyAverageCost_eq_optimalAverageCost_iff [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    let hPπ := hU.isUnichain_stochastic hπ
    policyAverageCost c hPπ = optimalAverageCost hU c ↔
      ∀ s ∈ hPπ.uniqueClosedClass, ∀ a : A, 0 < π s a →
        c s a + ∑ s' : S, P s a s' * optimalAverageBias hU c s' =
          optimalAverageCost hU c + optimalAverageBias hU c s := by
  dsimp only
  let hPπ := hU.isUnichain_stochastic hπ
  let gstar := optimalAverageCost hU c; let hstar := optimalAverageBias hU c
  let Δ : S → A → ℝ := fun s a ↦ c s a + (∑ s' : S, P s a s' * hstar s') - (gstar + hstar s)
  have hΔ_nonneg (s : S) (a : A) : 0 ≤ Δ s a :=
    sub_nonneg.mpr ((isAvgBellmanSol_optimalAverageCost hU c).le_action s a)
  have hrow_eq (s : S) : ∑ a : A, π s a * Δ s a =
      mdpPolicyCost c π s + (mdpPolicyTransitionMatrix P π *ᵥ hstar) s - (gstar + hstar s) := by
    have hrow1 : ∑ a : A, π s a * gstar + ∑ a : A, π s a * hstar s = gstar + hstar s := by
      simp_rw [← Finset.sum_mul, hπ.row_sum s, one_mul]
    have hP_eq : ∑ a : A, π s a * ∑ s' : S, P s a s' * hstar s' =
        (mdpPolicyTransitionMatrix P π *ᵥ hstar) s := by
      simp only [mdpPolicyTransitionMatrix_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    have hc_eq : ∑ a : A, π s a * c s a = mdpPolicyCost c π s := by
      simp only [mdpPolicyCost_apply]; exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    simp only [Δ, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hP_eq, hc_eq]
    linarith
  have hsum_eq : policyAverageCost c hPπ - gstar =
      ∑ s : S, policyStationary hPπ s * ∑ a : A, π s a * Δ s a := by
    rw [policyAverageCost_sub_eq_stationary_dotProduct c hPπ gstar hstar, dotProduct]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    rw [hrow_eq s]; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
  have hterm_nn : ∀ s ∈ (Finset.univ : Finset S),
      0 ≤ policyStationary hPπ s * ∑ a : A, π s a * Δ s a := fun s _ ↦
    mul_nonneg ((isProbDist_policyStationary hPπ).nonneg s)
      (Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπ.nonneg s a) (hΔ_nonneg s a))
  rw [← sub_eq_zero, hsum_eq, Finset.sum_eq_zero_iff_of_nonneg hterm_nn]
  constructor
  · intro hAll s hs a ha
    have hpos := (policyStationary_pos_iff_mem_uniqueClosedClass hPπ s).mpr hs
    have hsum0 := (mul_eq_zero.mp (hAll s (Finset.mem_univ s))).resolve_left hpos.ne'
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      mul_nonneg (hπ.nonneg s b) (hΔ_nonneg s b)).mp hsum0 a (Finset.mem_univ a)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left ha.ne')
  · intro hOpt s _
    by_cases hs : s ∈ hPπ.uniqueClosedClass
    · suffices ∑ a : A, π s a * Δ s a = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases ha : 0 < π s a
      · dsimp only [Δ, gstar, hstar]; rw [hOpt s hs a ha, sub_self, mul_zero]
      · simp [le_antisymm (not_lt.mp ha) (hπ.nonneg s a)]
    · rw [policyStationary_apply, hPπ.stationary_eq_zero_of_notMem_uniqueClosedClass hs, zero_mul]

/-- **Recurrent-class optimality characterization (deterministic stationary policies).** -/
theorem policyAverageCost_deterministic_eq_optimalAverageCost_iff [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) (d : S → A) :
    let hPd := hU.isUnichain_deterministic d
    policyAverageCost c hPd = optimalAverageCost hU c ↔
      ∀ s ∈ hPd.uniqueClosedClass,
        c s (d s) + ∑ s' : S, P s (d s) s' * optimalAverageBias hU c s' =
          optimalAverageCost hU c + optimalAverageBias hU c s := by
  dsimp only
  have hiff := policyAverageCost_eq_optimalAverageCost_iff hU c
    (isStochasticMatrix_deterministicPolicyMatrix d)
  dsimp only at hiff; rw [hiff]
  refine forall₂_congr fun s _ ↦ ⟨fun h ↦ h (d s) (by simp), fun h a ha ↦ ?_⟩
  have hda : d s = a := by
    by_contra hne; rw [deterministicPolicyMatrix_apply_of_ne d hne] at ha; exact lt_irrefl 0 ha
  exact hda ▸ h

/-- The canonical greedy rule `optimalAvgGreedyRule hU c` attains `optimalAverageCost hU c`. -/
theorem policyAverageCost_optimalAvgGreedyRule [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    policyAverageCost c (hU.isUnichain_deterministic (optimalAvgGreedyRule hU c)) =
      optimalAverageCost hU c :=
  (eq_policyAverageCost_of_isPolicyPoisson
    (hU.isUnichain_deterministic (optimalAvgGreedyRule hU c))
    (isPolicyPoisson_avgGreedyRule_of_isAvgBellmanSol
      (isAvgBellmanSol_optimalAverageCost hU c))).symm

/-- `optimalAverageCost hU c` is the minimum over all deterministic stationary policies. -/
theorem isLeast_policyAverageCost_deterministic [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    IsLeast ((fun d : S → A ↦ policyAverageCost c (hU.isUnichain_deterministic d)) '' Set.univ)
      (optimalAverageCost hU c) :=
  ⟨⟨optimalAvgGreedyRule hU c, Set.mem_univ _, policyAverageCost_optimalAvgGreedyRule hU c⟩,
    fun _ ⟨d, _, hd⟩ ↦ hd ▸ optimalAverageCost_le_policyAverageCost hU c
      (isStochasticMatrix_deterministicPolicyMatrix d)⟩

/-- `sInf` formula over deterministic stationary policies. -/
theorem optimalAverageCost_eq_sInf_deterministic [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    optimalAverageCost hU c = sInf
      ((fun d : S → A ↦ policyAverageCost c (hU.isUnichain_deterministic d)) '' Set.univ) :=
  (isLeast_policyAverageCost_deterministic hU c).csInf_eq.symm

/-- `optimalAverageCost hU c` is the minimum over all randomized stationary policies. -/
theorem isLeast_policyAverageCost_stochastic [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    IsLeast {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      g = policyAverageCost c (hU.isUnichain_stochastic hπ)} (optimalAverageCost hU c) :=
  ⟨⟨deterministicPolicyMatrix (optimalAvgGreedyRule hU c),
    isStochasticMatrix_deterministicPolicyMatrix _,
    (policyAverageCost_optimalAvgGreedyRule hU c).symm⟩,
    fun _ ⟨_, hπ, hg⟩ ↦ hg ▸ optimalAverageCost_le_policyAverageCost hU c hπ⟩

/-- `sInf` formula over all randomized stationary policies. -/
theorem optimalAverageCost_eq_sInf_stochastic [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) :
    optimalAverageCost hU c = sInf {g : ℝ | ∃ (π : Matrix S A ℝ) (hπ : IsStochasticMatrix π),
      g = policyAverageCost c (hU.isUnichain_stochastic hπ)} :=
  (isLeast_policyAverageCost_stochastic hU c).csInf_eq.symm

/-- Non-asymptotic `O(1 / N)` average-cost lower bound for arbitrary Markov strategies `σ`. -/
theorem cesaro_mdpStrategyTransitionOp_ge_sub_div [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ)
    {N : ℕ} (hN : 1 ≤ N) (s : S) :
    optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (N : ℝ) ≤
      (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
  have htel := sum_mdpStrategyTransitionOp_ge_of_isAvgBellmanSol hU.isMDPTransitionKernel
    (isAvgBellmanSol_optimalAverageCost hU c) hσ N s
  have hB (u : S) : |optimalAverageBias hU c u| ≤ ‖optimalAverageBias hU c‖ :=
    Real.norm_eq_abs (optimalAverageBias hU c u) ▸ norm_le_pi_norm (optimalAverageBias hU c) u
  have h2 := (isMarkovExpectationOp_mdpStrategyTransitionOp' hU.isMDPTransitionKernel hσ
    N).abs_apply_le hB s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlow : (N : ℝ) * optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ ≤
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s := by
    linarith [(abs_le.mp (hB s)).1, (abs_le.mp h2).2]
  calc optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (N : ℝ)
      = (1 / (N : ℝ)) * ((N : ℝ) * optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖) := by
        field_simp [hNpos.ne']
    _ ≤ (1 / (N : ℝ)) *
          ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

/-- **Optimality over all nonstationary Markov strategies (`liminf` lower bound).** -/
theorem optimalAverageCost_le_liminf_mdpStrategy [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {σ : ℕ → Matrix S A ℝ} (hσ : IsMarkovStrategy σ)
    (s : S) :
    optimalAverageCost hU c ≤ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
      ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s) atTop := by
  have hBdd := isBoundedUnder_cesaro_mdpStrategyTransitionOp hU.isMDPTransitionKernel c hσ s
  refine le_of_forall_lt fun b hb ↦ lt_of_lt_of_le (by linarith : b <
    optimalAverageCost hU c - (optimalAverageCost hU c - b) / 2) ?_
  refine le_liminf_of_le hBdd.1.isCoboundedUnder_ge ?_
  have hlim :
      Tendsto (fun N : ℕ ↦ optimalAverageCost hU c - 2 * ‖optimalAverageBias hU c‖ / (N : ℝ))
        atTop (𝓝 (optimalAverageCost hU c)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := optimalAverageCost hU c)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖optimalAverageBias hU c‖))
  filter_upwards [hlim.eventually (eventually_gt_nhds
    (by linarith : optimalAverageCost hU c - (optimalAverageCost hU c - b) / 2 <
      optimalAverageCost hU c)), eventually_ge_atTop 1] with N hN hN1
  exact hN.le.trans (cesaro_mdpStrategyTransitionOp_ge_sub_div hU c hσ hN1 s)

/-- `optimalAverageCost hU c` is attained as the minimum `liminf` over all Markov strategies. -/
theorem isLeast_liminf_mdpStrategy [Nonempty A] {P : S → A → S → ℝ} (hU : IsUnichainMDP P)
    (c : S → A → ℝ) (s : S) :
    IsLeast
      ((fun σ : ℕ → Matrix S A ℝ ↦ Filter.liminf (fun N : ℕ ↦ (1 / (N : ℝ)) *
        ∑ t ∈ Finset.range N, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s) atTop) ''
        {σ : ℕ → Matrix S A ℝ | IsMarkovStrategy σ})
      (optimalAverageCost hU c) := by
  let dstar := optimalAvgGreedyRule hU c
  let σstar : ℕ → Matrix S A ℝ := fun _ ↦ deterministicPolicyMatrix dstar
  have hσstar := IsMarkovStrategy.stationary (isStochasticMatrix_deterministicPolicyMatrix dstar)
  refine ⟨⟨σstar, hσstar, ?_⟩, fun _ ⟨σ, hσ, hlim⟩ ↦
    hlim ▸ optimalAverageCost_le_liminf_mdpStrategy hU c hσ s⟩
  have hlim := tendsto_cesaro_strategy_stationary_policyAverageCost c
    (hU.isUnichain_deterministic dstar) s
  rw [policyAverageCost_optimalAvgGreedyRule hU c] at hlim
  exact hlim.liminf_eq

end UnichainACOE

/-! ### 5. Performance-Difference Lemma and Policy Improvement -/

section PerformanceDifferenceAndPolicyImprovement

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]

/-- **Cao–Howard performance-difference formula:**
`g_{π₂} - g_{π₁} = π₂_stat ⬝ᵥ (c_{π₂} + P^{π₂} *ᵥ h_{π₁} - (g_{π₁} • 1 + h_{π₁}))`. -/
theorem policyAverageCost_sub_policyAverageCost {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π₁ π₂ : Matrix S A ℝ} (hP₁ : (mdpPolicyTransitionMatrix P π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P π₂).IsUnichain) :
    policyAverageCost c hP₂ - policyAverageCost c hP₁ = policyStationary hP₂ ⬝ᵥ
      (mdpPolicyCost c π₂ + mdpPolicyTransitionMatrix P π₂ *ᵥ policyBias c hP₁ -
        (policyAverageCost c hP₁ • (1 : S → ℝ) + policyBias c hP₁)) :=
  policyAverageCost_sub_eq_stationary_dotProduct c hP₂ (policyAverageCost c hP₁) (policyBias c hP₁)

/-- **Policy improvement monotonicity:** weak improvement everywhere implies `g_{π₂} ≤ g_{π₁}`. -/
theorem policyAverageCost_le_of_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π₁ π₂ : Matrix S A ℝ} (hP₁ : (mdpPolicyTransitionMatrix P π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P π₂).IsUnichain)
    (himp : ∀ s : S, mdpPolicyCost c π₂ s + (mdpPolicyTransitionMatrix P π₂ *ᵥ policyBias c hP₁) s ≤
      policyAverageCost c hP₁ + policyBias c hP₁ s) :
    policyAverageCost c hP₂ ≤ policyAverageCost c hP₁ := by
  have hsub : policyAverageCost c hP₂ - policyAverageCost c hP₁ ≤ 0 := by
    rw [policyAverageCost_sub_policyAverageCost c hP₁ hP₂, dotProduct]
    refine Finset.sum_nonpos fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos
      ((isProbDist_policyStationary hP₂).nonneg s) ?_
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    linarith [himp s]
  linarith

/-- **Strict policy improvement on the recurrent class:** strict improvement at `s₀ ∈ C_{π₂}`
implies `g_{π₂} < g_{π₁}`. -/
theorem policyAverageCost_lt_of_strict_improve {P : S → A → S → ℝ} (c : S → A → ℝ)
    {π₁ π₂ : Matrix S A ℝ} (hP₁ : (mdpPolicyTransitionMatrix P π₁).IsUnichain)
    (hP₂ : (mdpPolicyTransitionMatrix P π₂).IsUnichain)
    (himp : ∀ s : S, mdpPolicyCost c π₂ s + (mdpPolicyTransitionMatrix P π₂ *ᵥ policyBias c hP₁) s ≤
      policyAverageCost c hP₁ + policyBias c hP₁ s)
    {s₀ : S} (hs₀ : s₀ ∈ hP₂.uniqueClosedClass)
    (hstrict : mdpPolicyCost c π₂ s₀ + (mdpPolicyTransitionMatrix P π₂ *ᵥ policyBias c hP₁) s₀ <
      policyAverageCost c hP₁ + policyBias c hP₁ s₀) :
    policyAverageCost c hP₂ < policyAverageCost c hP₁ := by
  have hsub : policyAverageCost c hP₂ - policyAverageCost c hP₁ < 0 := by
    rw [policyAverageCost_sub_policyAverageCost c hP₁ hP₂, dotProduct]
    have hlt : ∑ s : S, policyStationary hP₂ s *
        (mdpPolicyCost c π₂ + mdpPolicyTransitionMatrix P π₂ *ᵥ policyBias c hP₁ -
          (policyAverageCost c hP₁ • (1 : S → ℝ) + policyBias c hP₁)) s < ∑ _s : S, (0 : ℝ) := by
      refine Finset.sum_lt_sum (fun s _ ↦ ?_) ⟨s₀, Finset.mem_univ s₀, ?_⟩
      · refine mul_nonpos_of_nonneg_of_nonpos ((isProbDist_policyStationary hP₂).nonneg s) ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith [himp s]
      · refine mul_neg_of_pos_of_neg
          ((policyStationary_pos_iff_mem_uniqueClosedClass hP₂ s₀).mpr hs₀) ?_
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
    simpa using hlt
  linarith

/-- Greedy Howard policy iteration `d' = avgGreedyRule P c (policyBias c hP₁)` reduces cost. -/
theorem policyAverageCost_avgGreedyRule_le [Nonempty A] {P : S → A → S → ℝ}
    (hU : IsUnichainMDP P) (c : S → A → ℝ) {π₁ : Matrix S A ℝ} (hπ₁ : IsStochasticMatrix π₁) :
    let hP₁ := hU.isUnichain_stochastic hπ₁
    let d' := avgGreedyRule P c (policyBias c hP₁)
    policyAverageCost c (hU.isUnichain_deterministic d') ≤ policyAverageCost c hP₁ := by
  dsimp only
  let hP₁ := hU.isUnichain_stochastic hπ₁; let d' := avgGreedyRule P c (policyBias c hP₁)
  refine policyAverageCost_le_of_improve c hP₁ (hU.isUnichain_deterministic d') fun s ↦ ?_
  have hPoiss := isPolicyPoisson_policyAverageCost_policyBias c hP₁ s
  rw [mdpPolicyCost_deterministicPolicyMatrix]
  have hP' : (mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d') *ᵥ policyBias c hP₁) s =
      ∑ s' : S, P s (d' s) s' * policyBias c hP₁ s' := by
    simp_rw [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  rw [hP', avgGreedyRule_spec]
  have hsum_le : Finset.univ.inf' Finset.univ_nonempty
      (fun a ↦ c s a + ∑ s' : S, P s a s' * policyBias c hP₁ s') ≤
      mdpPolicyCost c π₁ s + (mdpPolicyTransitionMatrix P π₁ *ᵥ policyBias c hP₁) s := by
    calc Finset.univ.inf' Finset.univ_nonempty
            (fun a ↦ c s a + ∑ s' : S, P s a s' * policyBias c hP₁ s')
        = ∑ a : A, π₁ s a * Finset.univ.inf' Finset.univ_nonempty
            (fun b ↦ c s b + ∑ s' : S, P s b s' * policyBias c hP₁ s') := by
          rw [← Finset.sum_mul, hπ₁.row_sum s, one_mul]
      _ ≤ ∑ a : A, π₁ s a * (c s a + ∑ s' : S, P s a s' * policyBias c hP₁ s') :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Finset.inf'_le _ (Finset.mem_univ a)) (hπ₁.nonneg s a)
      _ = mdpPolicyCost c π₁ s + (mdpPolicyTransitionMatrix P π₁ *ᵥ policyBias c hP₁) s := by
          simp only [mdpPolicyCost_apply, mdpPolicyTransitionMatrix_apply, Matrix.mulVec,
            dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  linarith

end PerformanceDifferenceAndPolicyImprovement

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Non-irreducible unichain MDP kernel on `Fin 2 × Bool`. -/
noncomputable def absorbentUnichainMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s a s' ↦ if s = 0 then (if a then (if s' = 1 then 1 else 0) else 1 / 2)
    else (if s' = 1 then 1 else 0)

/-- Definitional equality for `ProbabilityTheory.absorbentUnichainMDP`. -/
lemma absorbentUnichainMDP_def :
    absorbentUnichainMDP = fun s a s' ↦
      if s = 0 then (if a then (if s' = 1 then 1 else 0) else 1 / 2)
      else (if s' = 1 then 1 else 0) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.absorbentUnichainMDP`. -/
@[simp, grind =]
lemma absorbentUnichainMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    absorbentUnichainMDP s a s' =
      if s = 0 then (if a then (if s' = 1 then 1 else 0) else 1 / 2)
      else (if s' = 1 then 1 else 0) := rfl

/-- `absorbentUnichainMDP` is an MDP transition kernel. -/
theorem isMDPTransitionKernel_absorbentUnichainMDP :
    IsMDPTransitionKernel absorbentUnichainMDP := by
  rw [isMDPTransitionKernel_iff]
  refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [absorbentUnichainMDP]
  · fin_cases s <;> cases a <;> norm_num [absorbentUnichainMDP, Fin.sum_univ_two]

/-- Positive `[Nontrivial]` witness: `absorbentUnichainMDP` is a unichain MDP. -/
theorem isUnichainMDP_absorbentUnichainMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ IsUnichainMDP absorbentUnichainMDP := by
  refine ⟨inferInstance, inferInstance, isMDPTransitionKernel_absorbentUnichainMDP, fun d ↦ ?_⟩
  have hStoch := isStochasticMatrix_mdpPolicyTransitionMatrix
    isMDPTransitionKernel_absorbentUnichainMDP (isStochasticMatrix_deterministicPolicyMatrix d)
  rw [Matrix.isUnichain_iff_exists_forall_pow_pos hStoch]
  refine ⟨1, fun x ↦ ⟨1, ?_⟩⟩
  rw [pow_one, mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
  fin_cases x <;> cases hd0 : d 0 <;> norm_num [absorbentUnichainMDP, hd0]

private lemma absorbentUnichainMDP_pow_one_zero (d : Fin 2 → Bool) (k : ℕ) :
    ((mdpPolicyTransitionMatrix absorbentUnichainMDP
      (deterministicPolicyMatrix d)) ^ k) 1 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, ih]
    simp [absorbentUnichainMDP]

/-- Every deterministic policy in `absorbentUnichainMDP` induces a non-irreducible chain. -/
theorem not_isIrreducible_absorbentUnichainMDP (d : Fin 2 → Bool) :
    ¬ (mdpPolicyTransitionMatrix absorbentUnichainMDP
      (deterministicPolicyMatrix d)).IsIrreducible := fun hIrr ↦ by
  obtain ⟨n, _, hn⟩ := hIrr.hasAccess 1 0
  linarith [absorbentUnichainMDP_pow_one_zero d n]

/-- Test cost function on `absorbentUnichainMDP`. -/
def absorbentCost : Fin 2 → Bool → ℝ :=
  fun s a ↦ if s = 0 then (if a then 5 else 10) else (if a then 1 else 2)

/-- Definitional equality for `ProbabilityTheory.absorbentCost`. -/
lemma absorbentCost_def :
    absorbentCost = fun s a ↦
      if s = 0 then (if a then 5 else 10) else (if a then 1 else 2) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.absorbentCost`. -/
@[simp, grind =]
lemma absorbentCost_apply (s : Fin 2) (a : Bool) :
    absorbentCost s a = if s = 0 then (if a then 5 else 10) else (if a then 1 else 2) := rfl

private lemma inf'_univ_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f false) (f true) := by
  have huniv : (Finset.univ : Finset Bool) = insert true {false} := by decide
  simp only [huniv, Finset.inf'_insert (Finset.singleton_nonempty false), Finset.inf'_singleton]
  exact min_comm _ _

/-- Explicit ACOE solution `(1, (4, 0))` and `optimalAverageCost = 1` for `absorbentUnichainMDP`. -/
theorem absorbentUnichainMDP_acoe :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let hstar : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 else 0
    IsAvgBellmanSol absorbentUnichainMDP absorbentCost 1 hstar ∧
      optimalAverageCost hU absorbentCost = 1 := by
  dsimp only; let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let hstar : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 else 0
  have hsol : IsAvgBellmanSol absorbentUnichainMDP absorbentCost 1 hstar := fun s ↦ by
    rw [inf'_univ_bool]
    fin_cases s <;> norm_num [Fin.sum_univ_two, absorbentUnichainMDP, absorbentCost, hstar]
  exact ⟨hsol, (eq_optimalAverageCost_of_isAvgBellmanSol hU hsol).symm⟩

/-- Transient-state separation: `d' 0 = false` fails Bellman optimality yet still attains `1`. -/
theorem absorbentUnichainMDP_transient_separation :
    let hU := isUnichainMDP_absorbentUnichainMDP.2.2
    let d' : Fin 2 → Bool := fun s ↦ if s = 0 then false else true
    let hstar : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 else 0
    policyAverageCost absorbentCost (hU.isUnichain_deterministic d') = 1 ∧
      1 + hstar 0 <
        absorbentCost 0 (d' 0) + ∑ s', absorbentUnichainMDP 0 (d' 0) s' * hstar s' := by
  dsimp only; let hU := isUnichainMDP_absorbentUnichainMDP.2.2
  let d' : Fin 2 → Bool := fun s ↦ if s = 0 then false else true
  let hstar : Fin 2 → ℝ := fun s ↦ if s = 0 then 4 else 0
  have hstat : IsStationaryMeasure
      (mdpPolicyTransitionMatrix absorbentUnichainMDP (deterministicPolicyMatrix d'))
      (fun s : Fin 2 ↦ if s = 1 then 1 else 0) := by
    ext j; fin_cases j <;> norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      mdpPolicyTransitionMatrix_deterministicPolicyMatrix, absorbentUnichainMDP, d']
  have hprob : IsProbDist (fun s : Fin 2 ↦ if s = 1 then (1 : ℝ) else 0) :=
    isProbDist_iff.mpr ⟨fun s ↦ by fin_cases s <;> norm_num, by norm_num [Fin.sum_univ_two]⟩
  have hcost_d' : policyAverageCost absorbentCost (hU.isUnichain_deterministic d') = 1 := by
    rw [policyAverageCost_deterministic, ← eq_policyStationary (hU.isUnichain_deterministic d')
      hprob hstat]
    norm_num [Fin.sum_univ_two, absorbentCost, d']
  exact ⟨hcost_d', by norm_num [Fin.sum_univ_two, absorbentUnichainMDP, absorbentCost, d', hstar]⟩

/-- Two-class MDP on `Fin 2 × Bool` where `true` keeps state fixed and `false` resets to `0`. -/
def twoClassMDP : Fin 2 → Bool → Fin 2 → ℝ :=
  fun s a s' ↦ if a then (if s = s' then 1 else 0) else (if s' = 0 then 1 else 0)

/-- Definitional equality for `ProbabilityTheory.twoClassMDP`. -/
lemma twoClassMDP_def :
    twoClassMDP = fun s a s' ↦
      if a then (if s = s' then 1 else 0) else (if s' = 0 then 1 else 0) := rfl

/-- Pointwise evaluation of `ProbabilityTheory.twoClassMDP`. -/
@[simp, grind =]
lemma twoClassMDP_apply (s : Fin 2) (a : Bool) (s' : Fin 2) :
    twoClassMDP s a s' =
      if a then (if s = s' then 1 else 0) else (if s' = 0 then 1 else 0) := rfl

/-- `twoClassMDP` is an MDP transition kernel. -/
theorem isMDPTransitionKernel_twoClassMDP : IsMDPTransitionKernel twoClassMDP := by
  rw [isMDPTransitionKernel_iff]; refine fun a ↦ ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · fin_cases s <;> cases a <;> fin_cases s' <;> norm_num [twoClassMDP]
  · fin_cases s <;> cases a <;> norm_num [twoClassMDP, Fin.sum_univ_two]

/-- Negative `[Nontrivial]` witness: `twoClassMDP` is not unichain (`d ≡ true` induces `1`). -/
theorem not_isUnichainMDP_twoClassMDP :
    Nontrivial (Fin 2) ∧ Nontrivial Bool ∧ ¬ IsUnichainMDP twoClassMDP := by
  refine ⟨inferInstance, inferInstance, fun hU ↦ ?_⟩
  have hid :
      mdpPolicyTransitionMatrix twoClassMDP (deterministicPolicyMatrix fun _ : Fin 2 ↦ true) =
        1 := by
    ext i j; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    fin_cases i <;> fin_cases j <;> simp [twoClassMDP]
  have hUni := hU.isUnichain_deterministic (fun _ : Fin 2 ↦ true)
  rw [hid] at hUni; exact Matrix.not_isUnichain_one_fin_two.2 hUni

/-- State-dependent Cesàro average cost in `twoClassMDP` (`0` vs `1`). -/
theorem stateDependent_cesaro_twoClassMDP :
    let d : Fin 2 → Bool := fun _ ↦ true
    let c : Fin 2 → Bool → ℝ := fun s _ ↦ if s = 0 then 0 else 1
    let P_d := mdpPolicyTransitionMatrix twoClassMDP (deterministicPolicyMatrix d)
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((P_d ^ t) *ᵥ mdpPolicyCost c
      (deterministicPolicyMatrix d)) 0) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ t ∈ Finset.range N, ((P_d ^ t) *ᵥ mdpPolicyCost c
      (deterministicPolicyMatrix d)) 1) atTop (𝓝 1) := by
  dsimp only
  let d : Fin 2 → Bool := fun _ ↦ true
  let c : Fin 2 → Bool → ℝ := fun s _ ↦ if s = 0 then 0 else 1
  have hId : mdpPolicyTransitionMatrix twoClassMDP (deterministicPolicyMatrix d) = 1 := by
    ext i j; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    fin_cases i <;> fin_cases j <;> simp [twoClassMDP, d]
  have hval (s : Fin 2) (N : ℕ) (hN : 1 ≤ N) : (1 / (N : ℝ)) * ∑ t ∈ Finset.range N,
      (((mdpPolicyTransitionMatrix twoClassMDP (deterministicPolicyMatrix d)) ^ t) *ᵥ
        mdpPolicyCost c (deterministicPolicyMatrix d)) s = if s = 0 then 0 else 1 := by
    rw [hId]
    have hsum : ∑ t ∈ Finset.range N, (((1 : Matrix (Fin 2) (Fin 2) ℝ) ^ t) *ᵥ
        mdpPolicyCost c (deterministicPolicyMatrix d)) s = (N : ℝ) * (if s = 0 then 0 else 1) := by
      simp_rw [one_pow, Matrix.one_mulVec, mdpPolicyCost_deterministicPolicyMatrix]; simp [c]
    rw [hsum, one_div, inv_mul_cancel_left₀ (Nat.cast_pos.mpr hN).ne']
  dsimp only [d, c] at hval
  exact ⟨tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN; rw [hval 0 N hN]; simp),
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with N hN; rw [hval 1 N hN]; simp)⟩

/-- Negative witness for `IsPolicyPoisson` on `Fin 2 × Bool`. -/
theorem exists_not_isPolicyPoisson :
    ¬ IsPolicyPoisson twoClassMDP (fun _ _ ↦ 0) (deterministicPolicyMatrix fun _ ↦ true) 1 0 := by
  intro h; have h0 := h 0; rw [mdpPolicyCost_deterministicPolicyMatrix] at h0
  simp [Matrix.mulVec_zero] at h0

/-- Negative witness for `IsAvgBellmanSol` on `Fin 2 × Bool`. -/
theorem exists_not_isAvgBellmanSol : ¬ IsAvgBellmanSol twoClassMDP (fun _ _ ↦ 0) 1 0 := by
  intro h; have h0 := h 0; simp [Finset.inf'_const] at h0

end Witnesses

end ProbabilityTheory
