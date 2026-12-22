module

public import PaperLib.InformationTheory.Entropy.Conditional

/-!
# Directed Information, Information Matrix, and Causal Data Processing

Discrete directed information $I(X^n \to Z^n)$ for finite-alphabet stochastic processes, its
conditional entropy representation, Massey's conservation law relating mutual information and
directed information, the information matrix decomposition into instantaneous and inter-temporal
terms, and the causal data processing inequality.

## Main declarations

- `prefixTuple`, `prefixTupleSuccEquiv`, `directedInfoRVReal`, `directedInfoRVReal_def`,
  `directedInfoRVReal_zero`, `directedInfoRVReal_succ`, `directedInfoRVReal_nonneg`.
- `directedInfoRVReal_eq_sum_condEntropy`, `infoMatrixEntry`, `infoMatrixEntry_def`,
  `infoMatrixEntry_nonneg`.
- `toReal_mutualInfoRV_prefix_eq_directedInfo_add_reverse`,
  `directedInfoRVReal_le_toReal_mutualInfoRV`, `directedInfoRVReal_eq_diag_add_upper`,
  `sum_diag_infoMatrix_le_directedInfoRVReal`.
- `directedInfoRVReal_dataProcessing_le`, `exists_bool_directedInfo_strict_lt_mutualInfo`,
  `exists_bool_diag_strict_lt_directedInfo`.

## References

* Zhirun Zheng, Yiqin Deng, Phone Lin, Yuguang Fang, *More Interactions Make Communications More
  Efficient: A Directed Information Bottleneck Approach to Task-Oriented Communication*,
  arXiv:2610.16328 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

section PrefixTuples

variable {Ω α : Type*}

/-- The length-`k` prefix tuple `(X 0 ω, ..., X (k - 1) ω)` of a sequence `X : ℕ → Ω → α`. -/
@[expose] def prefixTuple (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) : Fin k → α :=
  fun i ↦ X i.val ω

/-- Definitional unfolding of `prefixTuple`. -/
lemma prefixTuple_apply (X : ℕ → Ω → α) (k : ℕ) (ω : Ω) (i : Fin k) :
    prefixTuple X k ω i = X i.val ω := rfl

/-- Measurability of `prefixTuple X k` from measurability of the first `k` coordinates. -/
lemma measurable_prefixTuple [MeasurableSpace Ω] [MeasurableSpace α] {X : ℕ → Ω → α} {k : ℕ}
    (hX : ∀ i < k, Measurable (X i)) : Measurable (prefixTuple X k) :=
  Measurable.of_eval fun i ↦ hX i.val i.isLt

/-- A.e.-measurability of `prefixTuple X k` from a.e.-measurability of the first `k` coordinates. -/
lemma aemeasurable_prefixTuple [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {X : ℕ → Ω → α} {k : ℕ} (hX : ∀ i < k, AEMeasurable (X i) P) :
    AEMeasurable (prefixTuple X k) P :=
  AEMeasurable.of_eval fun i ↦ hX i.val i.isLt

/-- Measurable equivalence splitting a `(k + 1)`-tuple into its last coordinate and `k`-prefix. -/
@[expose] def prefixTupleSuccEquiv (α : Type*) [MeasurableSpace α] (k : ℕ) :
    (Fin (k + 1) → α) ≃ᵐ α × (Fin k → α) where
  toFun f := (f (Fin.last k), fun i : Fin k ↦ f i.castSucc)
  invFun p := Fin.snoc p.2 p.1
  left_inv f := by
    ext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp
  right_inv p := by
    rcases p with ⟨a, g⟩
    ext <;> simp
  measurable_toFun :=
    (measurable_pi_apply (Fin.last k)).prodMk
      (Measurable.of_eval fun i : Fin k ↦ measurable_pi_apply i.castSucc)
  measurable_invFun := by
    refine Measurable.of_eval fun j : Fin (k + 1) ↦ ?_
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa using measurable_fst
    · simpa [Function.comp_def] using (measurable_pi_apply i).comp measurable_snd

/-- Evaluating `prefixTupleSuccEquiv` on `prefixTuple X (k + 1) ω` gives
`(X k ω, prefixTuple X k ω)`. -/
@[simp, grind =] lemma prefixTupleSuccEquiv_prefixTuple [MeasurableSpace α] (X : ℕ → Ω → α)
    (k : ℕ) (ω : Ω) :
    prefixTupleSuccEquiv α k (prefixTuple X (k + 1) ω) = (X k ω, prefixTuple X k ω) := rfl

/-- Evaluating `(prefixTupleSuccEquiv α k).symm (a, g)` at `Fin.last k` gives `a`. -/
@[simp, grind =] lemma prefixTupleSuccEquiv_symm_last [MeasurableSpace α] (k : ℕ) (a : α)
    (g : Fin k → α) :
    (prefixTupleSuccEquiv α k).symm (a, g) (Fin.last k) = a := by
  simp [prefixTupleSuccEquiv]

/-- Evaluating `(prefixTupleSuccEquiv α k).symm (a, g)` at `i.castSucc` gives `g i`. -/
@[simp, grind =] lemma prefixTupleSuccEquiv_symm_castSucc [MeasurableSpace α] (k : ℕ) (a : α)
    (g : Fin k → α) (i : Fin k) :
    (prefixTupleSuccEquiv α k).symm (a, g) i.castSucc = g i := by
  simp [prefixTupleSuccEquiv]

end PrefixTuples

section DirectedInfoDefinitions

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β]

/-- Discrete directed information $I_{P,\mathbb{R}}(X^n \to Z^n)$ over horizon `n`:
$\sum_{k=0}^{n-1} I_{P,\mathbb{R}}(X^{k+1}; Z_k \mid Z^k)$. -/
@[expose] def directedInfoRVReal (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω) : ℝ :=
  ∑ k ∈ Finset.range n, condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P

/-- Definitional unfolding of `directedInfoRVReal`. -/
lemma directedInfoRVReal_def (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω) :
    directedInfoRVReal X Z n P =
      ∑ k ∈ Finset.range n,
        condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P := rfl

/-- Directed information over horizon `0` vanishes. -/
@[simp, grind =] theorem directedInfoRVReal_zero (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (P : Measure Ω) :
    directedInfoRVReal X Z 0 P = 0 := by
  simp [directedInfoRVReal_def]

/-- Inductive recurrence for `directedInfoRVReal` at horizon `n + 1`. -/
theorem directedInfoRVReal_succ (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (n : ℕ) (P : Measure Ω) :
    directedInfoRVReal X Z (n + 1) P =
      directedInfoRVReal X Z n P +
        condMutualInfoRVReal (prefixTuple X (n + 1)) (Z n) (prefixTuple Z n) P := by
  simp [directedInfoRVReal_def, Finset.sum_range_succ]

/-- The `(j, k)`-entry $I_{j,k}^{X,Z} = I_{P,\mathbb{R}}(X_j; Z_k \mid X^j, Z^k)$ of the
information matrix between processes `X` and `Z`. -/
@[expose] def infoMatrixEntry (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (j k : ℕ) (P : Measure Ω) : ℝ :=
  condMutualInfoRVReal (X j) (Z k) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z k ω)) P

/-- Definitional unfolding of `infoMatrixEntry`. -/
lemma infoMatrixEntry_def (X : ℕ → Ω → α) (Z : ℕ → Ω → β) (j k : ℕ) (P : Measure Ω) :
    infoMatrixEntry X Z j k P =
      condMutualInfoRVReal (X j) (Z k) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z k ω)) P := rfl

section SingletonLemmas

variable [MeasurableSingletonClass α] [MeasurableSingletonClass β]

/-- Directed information over any horizon is nonnegative under a probability measure. -/
theorem directedInfoRVReal_nonneg {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    0 ≤ directedInfoRVReal X Z n P := by
  rw [directedInfoRVReal_def]
  refine Finset.sum_nonneg fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact condMutualInfoRVReal_nonneg
    (aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega))
    (hZ k hk)
    (aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega))

/-- Conditional entropy representation of directed information:
$I(X^n \to Z^n) = \sum_{k=0}^{n-1} (H(Z_k \mid Z^k) - H(Z_k \mid X^{k+1}, Z^k))$. -/
theorem directedInfoRVReal_eq_sum_condEntropy {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRVReal X Z n P =
      ∑ k ∈ Finset.range n,
        (condEntropyRVReal (Z k) (prefixTuple Z k) P -
          condEntropyRVReal (Z k)
            (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Z k ω)) P) := by
  rw [directedInfoRVReal_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hXk1 : AEMeasurable (prefixTuple X (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega)
  have hZk : AEMeasurable (prefixTuple Z k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  rw [condMutualInfoRVReal_comm hXk1 (hZ k hk) hZk]
  exact condMutualInfoRVReal_eq_cond_sub (hZ k hk) hXk1 hZk

/-- Every entry of the information matrix is nonnegative under a probability measure. -/
theorem infoMatrixEntry_nonneg {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {j k : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : ∀ i ≤ j, AEMeasurable (X i) P)
    (hZ : ∀ i ≤ k, AEMeasurable (Z i) P) :
    0 ≤ infoMatrixEntry X Z j k P :=
  condMutualInfoRVReal_nonneg
    (hX j le_rfl)
    (hZ k le_rfl)
    ((aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega)).prodMk
      (aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)))

end SingletonLemmas

end DirectedInfoDefinitions

section ConservationAndMatrix

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

private lemma condEntropyRVReal_prefix_eq_sum {X : ℕ → Ω → α} {W : Ω → γ} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hW : AEMeasurable W P) :
    condEntropyRVReal (prefixTuple X n) W P =
      ∑ k ∈ Finset.range n,
        condEntropyRVReal (X k) (fun ω ↦ (prefixTuple X k ω, W ω)) P := by
  induction n with
  | zero =>
    have hconst : prefixTuple X 0 = fun _ : Ω ↦ (fun i : Fin 0 ↦ Fin.elim0 i) := by
      ext ω i; exact Fin.elim0 i
    rw [hconst, condEntropyRVReal_const_left _ hW, Finset.sum_range_zero]
  | succ m ih =>
    have hX_m : ∀ i < m, AEMeasurable (X i) P := fun i hi ↦ hX i (by omega)
    have hXm_meas : AEMeasurable (prefixTuple X m) P := aemeasurable_prefixTuple (k := m) hX_m
    have hcomp : prefixTuple X (m + 1) =
        (prefixTupleSuccEquiv α m).symm ∘ fun ω ↦ (X m ω, prefixTuple X m ω) := by
      ext ω j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [prefixTupleSuccEquiv, prefixTuple]
      · simp [prefixTupleSuccEquiv, prefixTuple]
    rw [Finset.sum_range_succ, ← ih hX_m, hcomp,
      condEntropyRVReal_comp_equiv_left (prefixTupleSuccEquiv α m).symm
        ((hX m (Nat.lt_succ_self m)).prodMk hXm_meas) hW,
      condEntropyRVReal_prod_left (hX m (Nat.lt_succ_self m)) hXm_meas hW]

private lemma condMutualInfoRVReal_comp_equiv_cond {γ' : Type*} [Fintype γ']
    [MeasurableSpace γ'] [MeasurableSingletonClass γ'] (e : γ ≃ᵐ γ')
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U V (e ∘ W) P = condMutualInfoRVReal U V W P := by
  rw [condMutualInfoRVReal_eq_cond_sub hU hV (e.measurable.aemeasurable.comp_aemeasurable hW),
    condMutualInfoRVReal_eq_cond_sub hU hV hW,
    condEntropyRVReal_comp_equiv_right e hU hW]
  have heq : (fun ω ↦ (V ω, (e ∘ W) ω)) = (MeasurableEquiv.refl β).prodCongr e ∘
      fun ω ↦ (V ω, W ω) := rfl
  rw [heq, condEntropyRVReal_comp_equiv_right ((MeasurableEquiv.refl β).prodCongr e) hU
    (hV.prodMk hW)]

private lemma condMutualInfoRVReal_prefix_right_eq_sum {U : Ω → α} {Z : ℕ → Ω → β} {W : Ω → γ}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) (hW : AEMeasurable W P) :
    condMutualInfoRVReal U (prefixTuple Z n) W P =
      ∑ k ∈ Finset.range n,
        condMutualInfoRVReal U (Z k) (fun ω ↦ (prefixTuple Z k ω, W ω)) P := by
  induction n with
  | zero =>
    have hconst : prefixTuple Z 0 = fun _ : Ω ↦ (fun i : Fin 0 ↦ (Fin.elim0 i : β)) := by
      ext ω i; exact Fin.elim0 i
    have hconst_meas : AEMeasurable (fun _ : Ω ↦ (fun i : Fin 0 ↦ (Fin.elim0 i : β))) P :=
      aemeasurable_const
    rw [condMutualInfoRVReal_comm hU (aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega) hW,
      hconst, condMutualInfoRVReal_def, condEntropyRVReal_const_left _ hW]
    have hswap : condEntropyRVReal (fun ω ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : β)), U ω)) W P =
        condEntropyRVReal (MeasurableEquiv.prodComm ∘
          fun ω ↦ (U ω, (fun i : Fin 0 ↦ (Fin.elim0 i : β)))) W P := rfl
    have hdrop : condEntropyRVReal U
        (fun ω ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : β)), W ω)) P = condEntropyRVReal U W P := by
      let e : (Fin 0 → β) × γ ≃ᵐ γ :=
        { toFun := Prod.snd
          invFun := fun w ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : β)), w)
          left_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
          right_inv := fun _ ↦ rfl
          measurable_toFun := measurable_snd
          measurable_invFun := measurable_const.prodMk measurable_id }
      change condEntropyRVReal U
        (fun ω ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : β)), W ω)) P =
        condEntropyRVReal U
          (e ∘ fun ω ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : β)), W ω)) P
      exact (condEntropyRVReal_comp_equiv_right e hU (hconst_meas.prodMk hW)).symm
    rw [hswap, condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
        (hU.prodMk hconst_meas) hW,
      condEntropyRVReal_prod_left hU hconst_meas hW,
      condEntropyRVReal_const_left (fun i : Fin 0 ↦ (Fin.elim0 i : β)) hW,
      hdrop, Finset.sum_range_zero]
    ring
  | succ m ih =>
    have hZ_m : ∀ i < m, AEMeasurable (Z i) P := fun i hi ↦ hZ i (by omega)
    have hZm_meas : AEMeasurable (prefixTuple Z m) P := aemeasurable_prefixTuple (k := m) hZ_m
    have hZm1_meas : AEMeasurable (prefixTuple Z (m + 1)) P :=
      aemeasurable_prefixTuple (k := m + 1) hZ
    have hstep : condMutualInfoRVReal U (prefixTuple Z (m + 1)) W P -
        condMutualInfoRVReal U (prefixTuple Z m) W P =
        condMutualInfoRVReal U (Z m) (fun ω ↦ (prefixTuple Z m ω, W ω)) P := by
      rw [condMutualInfoRVReal_eq_cond_sub hU hZm1_meas hW,
        condMutualInfoRVReal_eq_cond_sub hU hZm_meas hW,
        condMutualInfoRVReal_eq_cond_sub hU (hZ m (Nat.lt_succ_self m)) (hZm_meas.prodMk hW)]
      have heq1 : condEntropyRVReal U (fun ω ↦ (prefixTuple Z (m + 1) ω, W ω)) P =
          condEntropyRVReal U (fun ω ↦ (Z m ω, (prefixTuple Z m ω, W ω))) P := by
        let e : (Fin (m + 1) → β) × γ ≃ᵐ β × ((Fin m → β) × γ) :=
          ((prefixTupleSuccEquiv β m).prodCongr (MeasurableEquiv.refl γ)).trans
            MeasurableEquiv.prodAssoc
        change condEntropyRVReal U (fun ω ↦ (prefixTuple Z (m + 1) ω, W ω)) P =
          condEntropyRVReal U (e ∘ fun ω ↦ (prefixTuple Z (m + 1) ω, W ω)) P
        exact (condEntropyRVReal_comp_equiv_right e hU (hZm1_meas.prodMk hW)).symm
      rw [heq1]; ring
    rw [Finset.sum_range_succ, ← ih hZ_m, ← hstep]; ring

private lemma condMutualInfoRVReal_prefix_succ_eq_sum_infoMatrix {X : ℕ → Ω → α} {Z : ℕ → Ω → β}
    {k : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i ≤ k, AEMeasurable (X i) P)
    (hZ : ∀ i ≤ k, AEMeasurable (Z i) P) :
    condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
      ∑ j ∈ Finset.range (k + 1), infoMatrixEntry X Z j k P := by
  have hXk1 : AEMeasurable (prefixTuple X (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega)
  have hZk : AEMeasurable (prefixTuple Z k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  rw [condMutualInfoRVReal_comm hXk1 (hZ k le_rfl) hZk,
    condMutualInfoRVReal_prefix_right_eq_sum (hZ k le_rfl)
      (fun i hi ↦ hX i (by omega)) hZk]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [infoMatrixEntry_def]
  exact condMutualInfoRVReal_comm (hZ k le_rfl) (hX j (by omega))
    ((aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega)).prodMk hZk)

/-- **Information matrix decomposition of directed information**:
$I(X^n \to Z^n) =
  \sum_{j=0}^{n-1} I_{j,j}^{X,Z} + \sum_{k=0}^{n-1} \sum_{j=0}^{k-1} I_{j,k}^{X,Z}$. -/
theorem directedInfoRVReal_eq_diag_add_upper {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRVReal X Z n P =
      (∑ j ∈ Finset.range n, infoMatrixEntry X Z j j P) +
        ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range k, infoMatrixEntry X Z j k P := by
  rw [directedInfoRVReal_def]
  have hsum : ∀ k ∈ Finset.range n,
      condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
        infoMatrixEntry X Z k k P + ∑ j ∈ Finset.range k, infoMatrixEntry X Z j k P := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [condMutualInfoRVReal_prefix_succ_eq_sum_infoMatrix
      (fun i hi ↦ hX i (by omega)) (fun i hi ↦ hZ i (by omega)),
      Finset.sum_range_succ, add_comm]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib]

/-- Instantaneous conditional mutual information lower-bounds directed information:
$\sum_{j=0}^{n-1} I(X_j; Z_j \mid X^j, Z^j) \le I(X^n \to Z^n)$. -/
theorem sum_diag_infoMatrix_le_directedInfoRVReal {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    (∑ j ∈ Finset.range n, infoMatrixEntry X Z j j P) ≤ directedInfoRVReal X Z n P := by
  rw [directedInfoRVReal_eq_diag_add_upper hX hZ]
  refine le_add_of_nonneg_right ?_
  refine Finset.sum_nonneg fun k hk ↦ Finset.sum_nonneg fun j hj ↦ ?_
  rw [Finset.mem_range] at hk hj
  exact infoMatrixEntry_nonneg (fun i hi ↦ hX i (by omega)) (fun i hi ↦ hZ i (by omega))

/-- **Massey's conservation identity for directed information** (Massey 1990 / Kramer 1998):
$I(X^n; Z^n) = I(X^n \to Z^n) + \sum_{j=0}^{n-1} I(Z^j; X_j \mid X^j)$. -/
theorem toReal_mutualInfoRV_prefix_eq_directedInfo_add_reverse {X : ℕ → Ω → α} {Z : ℕ → Ω → β}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    (mutualInfoRV (prefixTuple X n) (prefixTuple Z n) P).toReal =
      directedInfoRVReal X Z n P +
        ∑ j ∈ Finset.range n, condMutualInfoRVReal (prefixTuple Z j) (X j) (prefixTuple X j) P := by
  have hXn : AEMeasurable (prefixTuple X n) P := aemeasurable_prefixTuple (k := n) hX
  have hZn : AEMeasurable (prefixTuple Z n) P := aemeasurable_prefixTuple (k := n) hZ
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hXn hZn]
  have hHX : shannonEntropyRVReal (prefixTuple X n) P =
      ∑ j ∈ Finset.range n, condEntropyRVReal (X j) (prefixTuple X j) P := by
    rw [← condEntropyRVReal_const_right () hXn,
      condEntropyRVReal_prefix_eq_sum hX aemeasurable_const]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hXjpref : AEMeasurable (prefixTuple X j) P :=
      aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega)
    rw [← condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodPUnit (hX j hj)
      (hXjpref.prodMk aemeasurable_const)]
    rfl
  rw [hHX, condEntropyRVReal_prefix_eq_sum hX hZn, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ Finset.range n,
      condEntropyRVReal (X j) (prefixTuple X j) P -
        condEntropyRVReal (X j) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z n ω)) P =
      condMutualInfoRVReal (prefixTuple Z j) (X j) (prefixTuple X j) P +
        ∑ k ∈ Finset.Ico j n, infoMatrixEntry X Z j k P := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hXj : AEMeasurable (X j) P := hX j hj
    have hXpref : AEMeasurable (prefixTuple X j) P :=
      aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega)
    have hZjpref : AEMeasurable (prefixTuple Z j) P :=
      aemeasurable_prefixTuple (k := j) fun i hi ↦ hZ i (by omega)
    have h1 : condEntropyRVReal (X j) (prefixTuple X j) P -
        condEntropyRVReal (X j) (fun ω ↦ (prefixTuple Z j ω, prefixTuple X j ω)) P =
        condMutualInfoRVReal (prefixTuple Z j) (X j) (prefixTuple X j) P := by
      rw [condMutualInfoRVReal_comm hZjpref hXj hXpref]
      exact (condMutualInfoRVReal_eq_cond_sub hXj hZjpref hXpref).symm
    have h2 : condEntropyRVReal (X j) (fun ω ↦ (prefixTuple Z j ω, prefixTuple X j ω)) P -
        condEntropyRVReal (X j) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z n ω)) P =
        condMutualInfoRVReal (X j) (prefixTuple Z n) (prefixTuple X j) P -
          condMutualInfoRVReal (X j) (prefixTuple Z j) (prefixTuple X j) P := by
      have hswap : condEntropyRVReal (X j) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z n ω)) P =
          condEntropyRVReal (X j) (fun ω ↦ (prefixTuple Z n ω, prefixTuple X j ω)) P := by
        change condEntropyRVReal (X j) (fun ω ↦ (prefixTuple X j ω, prefixTuple Z n ω)) P =
          condEntropyRVReal (X j)
            (MeasurableEquiv.prodComm ∘ fun ω ↦ (prefixTuple X j ω, prefixTuple Z n ω)) P
        exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hXj
          (hXpref.prodMk hZn)).symm
      rw [hswap, condMutualInfoRVReal_eq_cond_sub hXj hZn hXpref,
        condMutualInfoRVReal_eq_cond_sub hXj hZjpref hXpref]
      ring
    have h3 : condMutualInfoRVReal (X j) (prefixTuple Z n) (prefixTuple X j) P -
        condMutualInfoRVReal (X j) (prefixTuple Z j) (prefixTuple X j) P =
        ∑ k ∈ Finset.Ico j n, infoMatrixEntry X Z j k P := by
      rw [condMutualInfoRVReal_prefix_right_eq_sum hXj hZ hXpref,
        condMutualInfoRVReal_prefix_right_eq_sum hXj (fun i hi ↦ hZ i (by omega)) hXpref,
        Finset.range_eq_Ico n, Finset.range_eq_Ico j,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le j) (Nat.le_of_lt hj), add_sub_cancel_left]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [infoMatrixEntry_def]
      have hZkpref : AEMeasurable (prefixTuple Z k) P :=
        aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
      change condMutualInfoRVReal (X j) (Z k)
          (fun ω ↦ (prefixTuple Z k ω, prefixTuple X j ω)) P =
        condMutualInfoRVReal (X j) (Z k)
          (MeasurableEquiv.prodComm ∘ fun ω ↦ (prefixTuple Z k ω, prefixTuple X j ω)) P
      exact (condMutualInfoRVReal_comp_equiv_cond MeasurableEquiv.prodComm hXj (hZ k hk.2)
        (hZkpref.prodMk hXpref)).symm
    linarith
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_comm]
  congr 1
  have hswap : ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Ico j n, infoMatrixEntry X Z j k P =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), infoMatrixEntry X Z j k P := by
    simp_rw [Finset.sum_Ico_eq_sum_range]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      (fun q : Σ _ : ℕ, ℕ ↦ (⟨q.2, q.1 - q.2⟩ : Σ _ : ℕ, ℕ))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨k, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
      exact ⟨by omega, by omega⟩
    · rintro ⟨j, d⟩ _
      dsimp
      rw [Nat.add_sub_cancel_left]
    · rintro ⟨k, j⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      dsimp
      rw [Nat.add_sub_of_le (Nat.le_of_lt_succ hq.2)]
    · rintro ⟨j, d⟩ _
      dsimp
  rw [hswap, directedInfoRVReal_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  exact (condMutualInfoRVReal_prefix_succ_eq_sum_infoMatrix
    (fun i hi ↦ hX i (by omega)) (fun i hi ↦ hZ i (by omega))).symm

/-- Directed information never exceeds ordinary Shannon mutual information:
$I(X^n \to Z^n) \le I(X^n; Z^n)$. -/
theorem directedInfoRVReal_le_toReal_mutualInfoRV {X : ℕ → Ω → α} {Z : ℕ → Ω → β} {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P) :
    directedInfoRVReal X Z n P ≤ (mutualInfoRV (prefixTuple X n) (prefixTuple Z n) P).toReal := by
  rw [toReal_mutualInfoRV_prefix_eq_directedInfo_add_reverse hX hZ]
  refine le_add_of_nonneg_right ?_
  refine Finset.sum_nonneg fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  exact condMutualInfoRVReal_nonneg
    (aemeasurable_prefixTuple (k := j) fun i hi ↦ hZ i (by omega))
    (hX j hj)
    (aemeasurable_prefixTuple (k := j) fun i hi ↦ hX i (by omega))

end ConservationAndMatrix

section DataProcessing

variable {Ω α β γ : Type*} [MeasurableSpace Ω]
  [Fintype α] [Fintype β] [Fintype γ]
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]
  [MeasurableSpace γ] [MeasurableSingletonClass γ]

/-- **Causal data processing inequality for directed information**:
if $Y^{k+1} \perp\!\!\!\perp Z_k \mid (X^{k+1}, Z^k)$ for all $k < n$, then
$I(Y^n \to Z^n) \le I(X^n \to Z^n)$. -/
theorem directedInfoRVReal_dataProcessing_le {Y : ℕ → Ω → γ} {X : ℕ → Ω → α} {Z : ℕ → Ω → β}
    {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : ∀ i < n, AEMeasurable (Y i) P)
    (hX : ∀ i < n, AEMeasurable (X i) P)
    (hZ : ∀ i < n, AEMeasurable (Z i) P)
    (hmarkov : ∀ k < n,
      condMutualInfoRVReal (prefixTuple Y (k + 1)) (Z k)
        (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Z k ω)) P = 0) :
    directedInfoRVReal Y Z n P ≤ directedInfoRVReal X Z n P := by
  rw [directedInfoRVReal_def, directedInfoRVReal_def]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hYk1 : AEMeasurable (prefixTuple Y (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hY i (by omega)
  have hXk1 : AEMeasurable (prefixTuple X (k + 1)) P :=
    aemeasurable_prefixTuple (k := k + 1) fun i hi ↦ hX i (by omega)
  have hZk : AEMeasurable (Z k) P := hZ k hk
  have hZpref : AEMeasurable (prefixTuple Z k) P :=
    aemeasurable_prefixTuple (k := k) fun i hi ↦ hZ i (by omega)
  have hY_le_XY : condMutualInfoRVReal (prefixTuple Y (k + 1)) (Z k) (prefixTuple Z k) P ≤
      condMutualInfoRVReal (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω))
        (Z k) (prefixTuple Z k) P := by
    rw [condMutualInfoRVReal_comm hYk1 hZk hZpref,
      condMutualInfoRVReal_comm (hXk1.prodMk hYk1) hZk hZpref,
      condMutualInfoRVReal_eq_cond_sub hZk hYk1 hZpref,
      condMutualInfoRVReal_eq_cond_sub hZk (hXk1.prodMk hYk1) hZpref]
    refine sub_le_sub_left ?_ _
    have heq : condEntropyRVReal (Z k)
        (fun ω ↦ ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P =
        condEntropyRVReal (Z k)
          (fun ω ↦ (prefixTuple X (k + 1) ω, (prefixTuple Y (k + 1) ω, prefixTuple Z k ω))) P := by
      change condEntropyRVReal (Z k)
        (fun ω ↦ ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P =
        condEntropyRVReal (Z k) (MeasurableEquiv.prodAssoc ∘
          fun ω ↦ ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P
      exact (condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodAssoc hZk
        ((hXk1.prodMk hYk1).prodMk hZpref)).symm
    rw [heq]
    exact condEntropyRVReal_prod_right_le hZk hXk1 (hYk1.prodMk hZpref)
  have hXY_eq_X :
      condMutualInfoRVReal (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω))
        (Z k) (prefixTuple Z k) P =
      condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P := by
    have hdiff : condMutualInfoRVReal
        (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω)) (Z k) (prefixTuple Z k) P -
        condMutualInfoRVReal (prefixTuple X (k + 1)) (Z k) (prefixTuple Z k) P =
        condMutualInfoRVReal (prefixTuple Y (k + 1)) (Z k)
          (fun ω ↦ (prefixTuple X (k + 1) ω, prefixTuple Z k ω)) P := by
      rw [condMutualInfoRVReal_comm (hXk1.prodMk hYk1) hZk hZpref,
        condMutualInfoRVReal_comm hXk1 hZk hZpref,
        condMutualInfoRVReal_comm hYk1 hZk (hXk1.prodMk hZpref),
        condMutualInfoRVReal_eq_cond_sub hZk (hXk1.prodMk hYk1) hZpref,
        condMutualInfoRVReal_eq_cond_sub hZk hXk1 hZpref,
        condMutualInfoRVReal_eq_cond_sub hZk hYk1 (hXk1.prodMk hZpref)]
      have heq : condEntropyRVReal (Z k)
          (fun ω ↦ ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P =
          condEntropyRVReal (Z k)
            (fun ω ↦
              (prefixTuple Y (k + 1) ω, (prefixTuple X (k + 1) ω, prefixTuple Z k ω))) P := by
        let e : ((Fin (k + 1) → α) × (Fin (k + 1) → γ)) × (Fin k → β) ≃ᵐ
            (Fin (k + 1) → γ) × ((Fin (k + 1) → α) × (Fin k → β)) :=
          ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl _)).trans
            MeasurableEquiv.prodAssoc
        change condEntropyRVReal (Z k)
          (fun ω ↦ ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P =
          condEntropyRVReal (Z k)
            (e ∘ fun ω ↦
              ((prefixTuple X (k + 1) ω, prefixTuple Y (k + 1) ω), prefixTuple Z k ω)) P
        exact (condEntropyRVReal_comp_equiv_right e hZk
          ((hXk1.prodMk hYk1).prodMk hZpref)).symm
      rw [heq]; ring
    linarith [hmarkov k hk]
  exact hY_le_XY.trans_eq hXY_eq_X

end DataProcessing

section Witnesses

private lemma shannonEntropyReal_uniformBoolMeasure_pos :
    0 < shannonEntropyReal uniformBoolMeasure := by
  rw [shannonEntropyReal_def, Fintype.sum_bool]
  simp only [Measure.real, uniformBoolMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    Real.negMulLog, Real.log_inv]
  linarith [Real.log_pos one_lt_two]

private lemma prefixTuple_bool_one_eq (f : ℕ → Bool × Bool → Bool) :
    prefixTuple f 1 = (MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘ f 0 := by
  ext ω i; fin_cases i; rfl

private lemma prefixTuple_bool_zero_eq (f : ℕ → Bool × Bool → Bool) :
    prefixTuple f 0 = fun _ : Bool × Bool ↦ (fun i : Fin 0 ↦ Fin.elim0 i) := by
  ext ω i; exact Fin.elim0 i

private def boolPairUnif : Measure (Bool × Bool) :=
  uniformBoolMeasure.prod uniformBoolMeasure

private instance instIsProbabilityMeasureBoolPairUnif : IsProbabilityMeasure boolPairUnif := by
  dsimp [boolPairUnif]; infer_instance

private def swapBoolSeq₀ : ℕ → Bool × Bool → Bool
  | 0, ω => ω.1
  | _ + 1, ω => ω.2

private def swapBoolSeq₁ : ℕ → Bool × Bool → Bool
  | 0, ω => ω.2
  | _ + 1, ω => ω.1

private def delayedBoolSeq : ℕ → Bool × Bool → Bool
  | 0, _ => false
  | _ + 1, ω => ω.1

/-- **Non-vacuity and sharpness witness for Massey's conservation law**:
there exists a two-step binary process `(X, Z)` with causal feedback ($X_1 = Z_0$ and $Z_1 = X_0$)
such that $0 < I(X^2 \to Z^2) < I(X^2; Z^2)$. -/
theorem exists_bool_directedInfo_strict_lt_mutualInfo :
    ∃ (P : Measure (Bool × Bool)) (X Z : ℕ → Bool × Bool → Bool),
      IsProbabilityMeasure P ∧
      (∀ i < 2, Measurable (X i)) ∧
      (∀ i < 2, Measurable (Z i)) ∧
      0 < directedInfoRVReal X Z 2 P ∧
      directedInfoRVReal X Z 2 P < (mutualInfoRV (prefixTuple X 2) (prefixTuple Z 2) P).toReal := by
  have hX : ∀ i < 2, Measurable (swapBoolSeq₀ i) := by
    intro i hi
    rcases i with _ | _ | i <;> [exact measurable_fst; exact measurable_snd; omega]
  have hZ : ∀ i < 2, Measurable (swapBoolSeq₁ i) := by
    intro i hi
    rcases i with _ | _ | i <;> [exact measurable_snd; exact measurable_fst; omega]
  have hcond_indep : condEntropyRVReal (fun ω : Bool × Bool ↦ ω.1)
      (fun ω : Bool × Bool ↦ ω.2) boolPairUnif = shannonEntropyReal uniformBoolMeasure := by
    rw [condEntropyRVReal_def]
    have hmap : boolPairUnif.map (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = boolPairUnif :=
      Measure.map_id
    rw [hmap]
    dsimp [boolPairUnif]
    rw [condEntropyReal_prod]
  refine ⟨boolPairUnif, swapBoolSeq₀, swapBoolSeq₁, inferInstance, hX, hZ, ?_, ?_⟩
  · rw [directedInfoRVReal_def, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : 0 ≤ condMutualInfoRVReal (prefixTuple swapBoolSeq₀ 1) (swapBoolSeq₁ 0)
        (prefixTuple swapBoolSeq₁ 0) boolPairUnif :=
      condMutualInfoRVReal_nonneg
        (aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hX i (by omega)).aemeasurable)
        (hZ 0 (by omega)).aemeasurable
        (aemeasurable_prefixTuple (k := 0) fun i hi ↦ (hZ i (by omega)).aemeasurable)
    have h1 : 0 < condMutualInfoRVReal (prefixTuple swapBoolSeq₀ 2) (swapBoolSeq₁ 1)
        (prefixTuple swapBoolSeq₁ 1) boolPairUnif := by
      have hZ1eq : swapBoolSeq₁ 1 = fun ω : Bool × Bool ↦ ω.1 := rfl
      have hZ0eq : swapBoolSeq₁ 0 = fun ω : Bool × Bool ↦ ω.2 := rfl
      have hX2 : AEMeasurable (prefixTuple swapBoolSeq₀ 2) boolPairUnif :=
        aemeasurable_prefixTuple (k := 2) fun i hi ↦ (hX i (by omega)).aemeasurable
      have hZ1_meas : AEMeasurable (prefixTuple swapBoolSeq₁ 1) boolPairUnif :=
        aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hZ i (by omega)).aemeasurable
      rw [condMutualInfoRVReal_comm hX2 (hZ 1 (by omega)).aemeasurable hZ1_meas,
        condMutualInfoRVReal_eq_cond_sub (hZ 1 (by omega)).aemeasurable hX2 hZ1_meas,
        hZ1eq, prefixTuple_bool_one_eq swapBoolSeq₁, hZ0eq,
        condEntropyRVReal_comp_equiv_right (MeasurableEquiv.funUnique (Fin 1) Bool).symm
          measurable_fst.aemeasurable measurable_snd.aemeasurable,
        hcond_indep]
      have hzero : condEntropyRVReal (fun ω : Bool × Bool ↦ ω.1)
          (fun ω : Bool × Bool ↦
            (prefixTuple swapBoolSeq₀ 2 ω,
              ((MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘
                fun ω : Bool × Bool ↦ ω.2) ω)) boolPairUnif = 0 := by
        let g : (Fin 2 → Bool) × (Fin 1 → Bool) → Bool := fun p ↦ p.1 ⟨0, by omega⟩
        have hfun : (fun ω : Bool × Bool ↦ ω.1) =
            g ∘ fun ω ↦ (prefixTuple swapBoolSeq₀ 2 ω,
              ((MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘
                fun ω : Bool × Bool ↦ ω.2) ω) := rfl
        rw [hfun]
        exact condEntropyRVReal_comp_self (g := g)
          ((measurable_pi_apply (⟨0, by omega⟩ : Fin 2)).comp measurable_fst)
          (hX2.prodMk ((MeasurableEquiv.funUnique (Fin 1) Bool).symm.measurable.comp
            measurable_snd).aemeasurable)
      rw [hzero, sub_zero]
      exact shannonEntropyReal_uniformBoolMeasure_pos
    linarith
  · rw [toReal_mutualInfoRV_prefix_eq_directedInfo_add_reverse
      (fun i hi ↦ (hX i hi).aemeasurable) (fun i hi ↦ (hZ i hi).aemeasurable),
      Finset.sum_range_succ, Finset.sum_range_one]
    have hrev0 : 0 ≤ condMutualInfoRVReal (prefixTuple swapBoolSeq₁ 0) (swapBoolSeq₀ 0)
        (prefixTuple swapBoolSeq₀ 0) boolPairUnif :=
      condMutualInfoRVReal_nonneg
        (aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega)
        (hX 0 (by omega)).aemeasurable
        (aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega)
    have hrev1 : 0 < condMutualInfoRVReal (prefixTuple swapBoolSeq₁ 1) (swapBoolSeq₀ 1)
        (prefixTuple swapBoolSeq₀ 1) boolPairUnif := by
      have hX1eq : swapBoolSeq₀ 1 = fun ω : Bool × Bool ↦ ω.2 := rfl
      have hX0eq : swapBoolSeq₀ 0 = fun ω : Bool × Bool ↦ ω.1 := rfl
      have hZ1_meas : AEMeasurable (prefixTuple swapBoolSeq₁ 1) boolPairUnif :=
        aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hZ i (by omega)).aemeasurable
      have hX1_meas : AEMeasurable (prefixTuple swapBoolSeq₀ 1) boolPairUnif :=
        aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hX i (by omega)).aemeasurable
      rw [condMutualInfoRVReal_comm hZ1_meas (hX 1 (by omega)).aemeasurable hX1_meas,
        condMutualInfoRVReal_eq_cond_sub (hX 1 (by omega)).aemeasurable hZ1_meas hX1_meas,
        hX1eq, prefixTuple_bool_one_eq swapBoolSeq₀, hX0eq,
        condEntropyRVReal_comp_equiv_right (MeasurableEquiv.funUnique (Fin 1) Bool).symm
          measurable_snd.aemeasurable measurable_fst.aemeasurable]
      have hcond_indep2 : condEntropyRVReal (fun ω : Bool × Bool ↦ ω.2)
          (fun ω : Bool × Bool ↦ ω.1) boolPairUnif = shannonEntropyReal uniformBoolMeasure := by
        have hswap_map : (boolPairUnif.map fun ω : Bool × Bool ↦ (ω.2, ω.1)) =
            uniformBoolMeasure.prod uniformBoolMeasure := by
          change boolPairUnif.map Prod.swap = uniformBoolMeasure.prod uniformBoolMeasure
          exact Measure.prod_swap
        rw [condEntropyRVReal_def, hswap_map, condEntropyReal_prod]
      rw [hcond_indep2]
      have hzero : condEntropyRVReal (fun ω : Bool × Bool ↦ ω.2)
          (fun ω : Bool × Bool ↦
            (prefixTuple swapBoolSeq₁ 1 ω,
              ((MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘
                fun ω : Bool × Bool ↦ ω.1) ω)) boolPairUnif = 0 := by
        let g : (Fin 1 → Bool) × (Fin 1 → Bool) → Bool := fun p ↦ p.1 ⟨0, by omega⟩
        have hfun : (fun ω : Bool × Bool ↦ ω.2) =
            g ∘ fun ω ↦ (prefixTuple swapBoolSeq₁ 1 ω,
              ((MeasurableEquiv.funUnique (Fin 1) Bool).symm ∘
                fun ω : Bool × Bool ↦ ω.1) ω) := rfl
        rw [hfun]
        exact condEntropyRVReal_comp_self (g := g)
          ((measurable_pi_apply (⟨0, by omega⟩ : Fin 1)).comp measurable_fst)
          (hZ1_meas.prodMk ((MeasurableEquiv.funUnique (Fin 1) Bool).symm.measurable.comp
            measurable_fst).aemeasurable)
      rw [hzero, sub_zero]
      exact shannonEntropyReal_uniformBoolMeasure_pos
    linarith

/-- **Non-vacuity and sharpness witness for inter-temporal directed information**:
there exists a two-step binary process `(X, Z)` with delayed dependence ($Z_1 = X_0$) such that
$\sum_{j=0}^{1} I_{j,j}^{X,Z} < I(X^2 \to Z^2)$. -/
theorem exists_bool_diag_strict_lt_directedInfo :
    ∃ (P : Measure (Bool × Bool)) (X Z : ℕ → Bool × Bool → Bool),
      IsProbabilityMeasure P ∧
      (∀ i < 2, Measurable (X i)) ∧
      (∀ i < 2, Measurable (Z i)) ∧
      (∑ j ∈ Finset.range 2, infoMatrixEntry X Z j j P) < directedInfoRVReal X Z 2 P := by
  have hX : ∀ i < 2, Measurable (swapBoolSeq₀ i) := by
    intro i hi
    rcases i with _ | _ | i <;> [exact measurable_fst; exact measurable_snd; omega]
  have hZ : ∀ i < 2, Measurable (delayedBoolSeq i) := by
    intro i hi
    rcases i with _ | _ | i <;> [exact measurable_const; exact measurable_fst; omega]
  refine ⟨boolPairUnif, swapBoolSeq₀, delayedBoolSeq, inferInstance, hX, hZ, ?_⟩
  rw [directedInfoRVReal_eq_diag_add_upper
    (fun i hi ↦ (hX i hi).aemeasurable) (fun i hi ↦ (hZ i hi).aemeasurable)]
  refine lt_add_of_pos_right _ ?_
  have hX0eq : swapBoolSeq₀ 0 = fun ω : Bool × Bool ↦ ω.1 := rfl
  have hZ1eq : delayedBoolSeq 1 = fun ω : Bool × Bool ↦ ω.1 := rfl
  have hconst_cond :
      (fun ω : Bool × Bool ↦
        (prefixTuple swapBoolSeq₀ 0 ω, prefixTuple delayedBoolSeq 1 ω)) =
      fun _ ↦ ((fun i : Fin 0 ↦ (Fin.elim0 i : Bool)),
        (MeasurableEquiv.funUnique (Fin 1) Bool).symm false) := by
    funext ω
    refine Prod.ext ?_ ?_
    · ext i; exact Fin.elim0 i
    · ext i; fin_cases i; rfl
  have hconst_cond2 :
      (fun ω : Bool × Bool ↦
        (delayedBoolSeq 1 ω,
          (prefixTuple swapBoolSeq₀ 0 ω, prefixTuple delayedBoolSeq 1 ω))) =
      fun ω : Bool × Bool ↦
        (ω.1, ((fun i : Fin 0 ↦ (Fin.elim0 i : Bool)),
          (MeasurableEquiv.funUnique (Fin 1) Bool).symm false)) := by
    funext ω
    exact Prod.ext rfl (congrFun hconst_cond ω)
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_zero, zero_add,
    Finset.sum_range_one, infoMatrixEntry_def,
    condMutualInfoRVReal_eq_cond_sub
      (hX 0 (by omega)).aemeasurable (hZ 1 (by omega)).aemeasurable
      ((aemeasurable_prefixTuple (k := 0) fun i hi ↦ by omega).prodMk
        (aemeasurable_prefixTuple (k := 1) fun i hi ↦ (hZ i (by omega)).aemeasurable)),
    hconst_cond, hconst_cond2, hX0eq,
    condEntropyRVReal_const_right _ measurable_fst.aemeasurable]
  let g : Bool × ((Fin 0 → Bool) × (Fin 1 → Bool)) → Bool := fun p ↦ p.1
  have hfun : (fun ω : Bool × Bool ↦ ω.1) =
      g ∘ fun ω : Bool × Bool ↦
        (ω.1, ((fun i : Fin 0 ↦ (Fin.elim0 i : Bool)),
          (MeasurableEquiv.funUnique (Fin 1) Bool).symm false)) := rfl
  have hzero : condEntropyRVReal (fun ω : Bool × Bool ↦ ω.1)
      (fun ω : Bool × Bool ↦
        (ω.1, ((fun i : Fin 0 ↦ (Fin.elim0 i : Bool)),
          (MeasurableEquiv.funUnique (Fin 1) Bool).symm false))) boolPairUnif = 0 := by
    rw [hfun]
    exact condEntropyRVReal_comp_self (g := g) measurable_fst
      (measurable_fst.prodMk measurable_const).aemeasurable
  have hfst_ent : shannonEntropyRVReal (fun ω : Bool × Bool ↦ ω.1) boolPairUnif =
      shannonEntropyReal uniformBoolMeasure := by
    rw [shannonEntropyRVReal_def]
    congr 1
    change (uniformBoolMeasure.prod uniformBoolMeasure).map Prod.fst = uniformBoolMeasure
    exact Measure.fst_prod
  rw [hzero, sub_zero, hfst_ent]
  exact shannonEntropyReal_uniformBoolMeasure_pos

end Witnesses

end InformationTheory
