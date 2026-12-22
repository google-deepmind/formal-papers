module

public import PaperLib.Probability.RandomMatrix.Discrete.RelativeAntiConcentration
public import PaperLib.Probability.RandomMatrix.Discrete.SubspaceAntiConcentration
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Projection

/-!
# Hybrid Row Replacement and the Three-Point Cube Singularity Theorem

This module proves the uniform exponential singularity bound
`ProbabilityTheory.exists_threePointCube_singularity_bound` for arbitrary non-identically
distributed $n \times n$ three-point random matrices with strictly positive step sizes
($A_{i,j} < C_{i,j}$). Combining the subspace codimension and Odlyzko sparsity bounds from
`PaperLib.Probability.RandomMatrix.Discrete.SubspaceAntiConcentration` with the multi-dimensional
relative anti-concentration theorem from
`PaperLib.Probability.RandomMatrix.Discrete.RelativeAntiConcentration`, we establish a one-step
hybrid row-replacement inequality and close the Pascal-tree recursion via an exact geometric
potential in the number of dropped rows and lazy-replaced rows.

## Main declarations

- `ProbabilityTheory.hybridDepProb`: linear dependence probability on a disjoint pair of lazy rows
  $W_{\mathrm{set}}$ and original rows $X_{\mathrm{set}}$ in the coupled hybrid ensemble.
- `ProbabilityTheory.exists_threePointCube_singularity_bound`: for any $\alpha_0 \in (0, 1/2)$,
  there exist $\delta \in (0, 1)$ and $n_0 \ge 1$ such that for all $n \ge n_0$ and all matrices
  $Z, A, C \in \mathbb{R}^{n \times n}$ with $A_{i,j} < C_{i,j}$,
  $\tau_{\alpha_0}^{\otimes ([n] \times [n])}(\det M = 0) \le \delta^n$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology Matrix

namespace ProbabilityTheory

/-! ### Stopping-Boundary Exposure and One-Step Hybrid Row Replacement -/

section RowReplacement

/-- Dependence probability on `(W_set, X_set)` in the coupled hybrid space. -/
noncomputable def hybridDepProb {n : ℕ} (α α₀ : ℝ)
    (Z A C : Matrix (Fin n) (Fin n) ℝ) (W_set X_set : Finset (Fin n)) : ℝ :=
  coupledProb α α₀
    {ω | ¬ LinearIndependent ℝ (fun i : ↥(W_set ∪ X_set) ↦ hybridRowVec Z A C W_set ω i.val)}

private lemma hybridDepProb_le_one {n : ℕ} {α α₀ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (Z A C : Matrix (Fin n) (Fin n) ℝ) (W_set X_set : Finset (Fin n)) :
    hybridDepProb α α₀ Z A C W_set X_set ≤ 1 :=
  coupledProb_le_one hα0 hα1 hα₀0 hα₀1 _

private lemma hybridRowVec_of_mem {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    {W_set : Finset (Fin n)} (ω : RowCube n × RowCube n) {i : Fin n} (hi : i ∈ W_set) :
    hybridRowVec Z A C W_set ω i =
      fun j ↦ threePointEval 0 (-(C i j - A i j)) (C i j - A i j) (ω.1 i j) := by
  rw [hybridRowVec_def]
  simp only [hi, ↓reduceIte]

private lemma hybridRowVec_of_notMem {n : ℕ} (Z A C : Matrix (Fin n) (Fin n) ℝ)
    {W_set : Finset (Fin n)} (ω : RowCube n × RowCube n) {i : Fin n} (hi : i ∉ W_set) :
    hybridRowVec Z A C W_set ω i =
      fun j ↦ threePointEval (Z i j) (A i j) (C i j) (ω.2 i j) := by
  rw [hybridRowVec_def]
  simp only [hi, ↓reduceIte]

/-- Sequential exposure bound at the dropped-row stopping boundary `d = d_max`. -/
private lemma hybridDepProb_stopping_le {n : ℕ} {α α₀ qMax : ℝ}
    (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (hqW : 1 - α ≤ qMax)
    {Z A C : Matrix (Fin n) (Fin n) ℝ} (hAC : ∀ i j : Fin n, A i j < C i j)
    {W_set X_set : Finset (Fin n)} (hdisj : Disjoint W_set X_set)
    {k_min d_max : ℕ} (hk : W_set.card ≤ k_min) (hd : (W_set ∪ X_set).card ≤ n - d_max) :
    hybridDepProb α α₀ Z A C W_set X_set ≤
      (n : ℝ) * qMax ^ (n - k_min) + (n : ℝ) * (1 - α₀) ^ d_max := by
  classical
  have hqMax0 : 0 ≤ qMax := by linarith
  have h1α₀_0 : 0 ≤ 1 - α₀ := by linarith
  have hW_dep : ∀ U : Finset (Fin n), U ⊆ W_set →
      coupledProb α α₀
        {ω | ¬ LinearIndependent ℝ (fun i : ↥U ↦ hybridRowVec Z A C W_set ω i.val)} ≤
      (U.card : ℝ) * qMax ^ (n - k_min) := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      have hemp : {ω : RowCube n × RowCube n |
          ¬ LinearIndependent ℝ (fun i : ↥(∅ : Finset (Fin n)) ↦
            hybridRowVec Z A C W_set ω i.val)} = ∅ := by
        ext ω; simp
      rw [hemp]
      simp [coupledProb_def]
    | insert i₀ U' hi₀ ih =>
      intro hU_sub
      have hi₀W : i₀ ∈ W_set := hU_sub (Finset.mem_insert_self i₀ U')
      have hU'_sub : U' ⊆ W_set := (Finset.subset_insert i₀ U').trans hU_sub
      have hU'_lt : U'.card < W_set.card := by
        have hlt := Finset.card_le_card hU_sub
        rw [Finset.card_insert_of_notMem hi₀] at hlt
        omega
      let E_li : Set (RowCube n × RowCube n) :=
        {ω | LinearIndependent ℝ (fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val)}
      let S_U' : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ) :=
        fun ω ↦ Submodule.span ℝ (Set.range fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val)
      have hsub_split :
          {ω | ¬ LinearIndependent ℝ (fun i : ↥(insert i₀ U') ↦ hybridRowVec Z A C W_set ω i.val)} ⊆
          {ω | ¬ LinearIndependent ℝ (fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val)} ∪
            {ω | ω ∈ E_li ∧
              (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈
                S_U' ω} := by
        intro ω hω
        rcases not_linearIndependent_insert_imp hi₀ (hybridRowVec Z A C W_set ω) hω with h1 | h2
        · exact Or.inl h1
        · right
          refine ⟨h2.1, ?_⟩
          rw [← hybridRowVec_of_mem Z A C ω hi₀W]
          exact h2.2
      have hEli_inv : ∀ ω κ, (Function.update ω.1 i₀ κ, ω.2) ∈ E_li ↔ ω ∈ E_li := by
        intro ω κ
        have hfn : (fun i : ↥U' ↦ hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i.val) =
            (fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val) := by
          ext ⟨i, _⟩ j
          have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ ‹i ∈ U'›)
          simp [hybridRowVec_def, Function.update_of_ne hne]
        simp [E_li, hfn]
      have hSU'_inv : ∀ ω κ, S_U' (Function.update ω.1 i₀ κ, ω.2) = S_U' ω := by
        intro ω κ
        have hfn : (fun i : ↥U' ↦ hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i.val) =
            (fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val) := by
          ext ⟨i, _⟩ j
          have hne : i ≠ i₀ := fun h ↦ hi₀ (h ▸ ‹i ∈ U'›)
          simp [hybridRowVec_def, Function.update_of_ne hne]
        simp [S_U', hfn]
      have hcodim : ∀ ω ∈ E_li, n - k_min ≤ n - Module.finrank ℝ (S_U' ω) := by
        intro ω hω
        have hdim_eq : Module.finrank ℝ (S_U' ω) = U'.card := by
          simpa [S_U', Fintype.card_coe] using finrank_span_eq_card hω
        omega
      have hhit_le := coupledProb_mem_subspace_fst_le hα0 hα1 hα₀0 hα₀1 hqW hAC
        hEli_inv S_U' hSU'_inv hcodim
      have hEli_le1 := coupledProb_le_one hα0 hα1 hα₀0 hα₀1 E_li
      rw [Finset.card_insert_of_notMem hi₀]
      push_cast
      calc
        coupledProb α α₀
            {ω | ¬ LinearIndependent ℝ (fun i : ↥(insert i₀ U') ↦ hybridRowVec Z A C W_set ω i.val)}
          ≤ coupledProb α α₀
              {ω | ¬ LinearIndependent ℝ (fun i : ↥U' ↦ hybridRowVec Z A C W_set ω i.val)} +
            coupledProb α α₀
              {ω | ω ∈ E_li ∧
                (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈
                  S_U' ω} :=
              (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hsub_split).trans
                (coupledProb_union_le hα0 hα1 hα₀0 hα₀1 _ _)
        _ ≤ (U'.card : ℝ) * qMax ^ (n - k_min) + qMax ^ (n - k_min) * 1 :=
            add_le_add (ih hU'_sub)
              (hhit_le.trans (mul_le_mul_of_nonneg_left hEli_le1 (by positivity)))
        _ = ((U'.card : ℝ) + 1) * qMax ^ (n - k_min) := by ring
  have hX_dep : ∀ V_set : Finset (Fin n), V_set ⊆ X_set →
      coupledProb α α₀
        {ω | ¬ LinearIndependent ℝ (fun i : ↥(W_set ∪ V_set) ↦ hybridRowVec Z A C W_set ω i.val)} ≤
      coupledProb α α₀
        {ω | ¬ LinearIndependent ℝ (fun i : ↥W_set ↦ hybridRowVec Z A C W_set ω i.val)} +
        (V_set.card : ℝ) * (1 - α₀) ^ d_max := by
    intro V_set
    induction V_set using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.union_empty]
      simp
    | insert i₀ V' hi₀V ih =>
      intro hV_sub
      have hi₀X : i₀ ∈ X_set := hV_sub (Finset.mem_insert_self i₀ V')
      have hi₀W : i₀ ∉ W_set := Finset.disjoint_right.mp hdisj hi₀X
      have hi₀WV : i₀ ∉ W_set ∪ V' := by simp [hi₀W, hi₀V]
      have hV'_sub : V' ⊆ X_set := (Finset.subset_insert i₀ V').trans hV_sub
      have hcard_WV' : (W_set ∪ V').card < (W_set ∪ X_set).card := by
        have hsub : insert i₀ (W_set ∪ V') ⊆ W_set ∪ X_set := by
          rw [← Finset.union_insert]
          exact Finset.union_subset_union le_rfl hV_sub
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hi₀WV] at hle
        omega
      let I_prev : Finset (Fin n) := W_set ∪ V'
      let E_li : Set (RowCube n × RowCube n) :=
        {ω | LinearIndependent ℝ (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val)}
      let S_prev : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ) :=
        fun ω ↦ Submodule.span ℝ (Set.range fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val)
      have hunion_ins : W_set ∪ insert i₀ V' = insert i₀ I_prev := Finset.union_insert i₀ W_set V'
      have hsub_split :
          {ω | ¬ LinearIndependent ℝ
            (fun i : ↥(insert i₀ I_prev) ↦ hybridRowVec Z A C W_set ω i.val)} ⊆
          {ω | ¬ LinearIndependent ℝ (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val)} ∪
            {ω | ω ∈ E_li ∧
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_prev ω} := by
        intro ω hω
        rcases not_linearIndependent_insert_imp hi₀WV (hybridRowVec Z A C W_set ω) hω with h1 | h2
        · exact Or.inl h1
        · right
          refine ⟨h2.1, ?_⟩
          rw [← hybridRowVec_of_notMem Z A C ω hi₀W]
          exact h2.2
      have hEli_inv : ∀ ω κ, (ω.1, Function.update ω.2 i₀ κ) ∈ E_li ↔ ω ∈ E_li := by
        intro ω κ
        have hfn :
            (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i.val) =
            (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val) := by
          ext ⟨i, hi⟩ j
          have hne : i ≠ i₀ := fun h ↦ hi₀WV (h ▸ hi)
          rw [hybridRowVec_update_snd_of_ne Z A C W_set ω hne κ]
        simp [E_li, hfn]
      have hS_inv : ∀ ω κ, S_prev (ω.1, Function.update ω.2 i₀ κ) = S_prev ω := by
        intro ω κ
        have hfn :
            (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i.val) =
            (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val) := by
          ext ⟨i, hi⟩ j
          have hne : i ≠ i₀ := fun h ↦ hi₀WV (h ▸ hi)
          rw [hybridRowVec_update_snd_of_ne Z A C W_set ω hne κ]
        simp [S_prev, hfn]
      have hcodim : ∀ ω ∈ E_li, d_max ≤ n - Module.finrank ℝ (S_prev ω) := by
        intro ω hω
        have hdim_eq : Module.finrank ℝ (S_prev ω) = I_prev.card := by
          simpa [S_prev, Fintype.card_coe] using finrank_span_eq_card hω
        dsimp only [I_prev] at hdim_eq
        omega
      have hhit_le := coupledProb_mem_subspace_snd_le (Z := Z) hα0 hα1 hα₀0 hα₀1 le_rfl hAC
        hEli_inv S_prev hS_inv hcodim
      have hEli_le1 := coupledProb_le_one hα0 hα1 hα₀0 hα₀1 E_li
      rw [hunion_ins, Finset.card_insert_of_notMem hi₀V]
      push_cast
      calc
        coupledProb α α₀
            {ω | ¬ LinearIndependent ℝ
              (fun i : ↥(insert i₀ I_prev) ↦ hybridRowVec Z A C W_set ω i.val)}
          ≤ coupledProb α α₀
              {ω | ¬ LinearIndependent ℝ (fun i : ↥I_prev ↦ hybridRowVec Z A C W_set ω i.val)} +
            coupledProb α α₀
              {ω | ω ∈ E_li ∧
                (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_prev ω} :=
              (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hsub_split).trans
                (coupledProb_union_le hα0 hα1 hα₀0 hα₀1 _ _)
        _ ≤ (coupledProb α α₀
              {ω | ¬ LinearIndependent ℝ (fun i : ↥W_set ↦ hybridRowVec Z A C W_set ω i.val)} +
              (V'.card : ℝ) * (1 - α₀) ^ d_max) + (1 - α₀) ^ d_max * 1 :=
            add_le_add (ih hV'_sub)
              (hhit_le.trans (mul_le_mul_of_nonneg_left hEli_le1 (by positivity)))
        _ = coupledProb α α₀
              {ω | ¬ LinearIndependent ℝ (fun i : ↥W_set ↦ hybridRowVec Z A C W_set ω i.val)} +
              ((V'.card : ℝ) + 1) * (1 - α₀) ^ d_max := by ring
  have hW_le_n : (W_set.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ W_set).trans_eq (Fintype.card_fin n)
  have hX_le_n : (X_set.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ X_set).trans_eq (Fintype.card_fin n)
  calc
    hybridDepProb α α₀ Z A C W_set X_set
      ≤ coupledProb α α₀
          {ω | ¬ LinearIndependent ℝ (fun i : ↥W_set ↦ hybridRowVec Z A C W_set ω i.val)} +
        (X_set.card : ℝ) * (1 - α₀) ^ d_max := hX_dep X_set le_rfl
    _ ≤ (W_set.card : ℝ) * qMax ^ (n - k_min) + (X_set.card : ℝ) * (1 - α₀) ^ d_max :=
        add_le_add (hW_dep W_set le_rfl) le_rfl
    _ ≤ (n : ℝ) * qMax ^ (n - k_min) + (n : ℝ) * (1 - α₀) ^ d_max :=
        add_le_add
          (mul_le_mul_of_nonneg_right hW_le_n (by positivity))
          (mul_le_mul_of_nonneg_right hX_le_n (by positivity))

private lemma exists_nonzero_orth_of_finrank_lt {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (hlt : Module.finrank ℝ S < n) :
    ∃ w : Fin n → ℝ, w ≠ 0 ∧ ∀ x ∈ S, ∑ j : Fin n, w j * x j = 0 := by
  let evalS : (Fin n → ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
    { toFun := fun w ↦
        { toFun := fun x ↦ ∑ j : Fin n, w j * x.val j
          map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by
            change (∑ j : Fin n, w j * (c * x.val j)) = c * ∑ j : Fin n, w j * x.val j
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring }
      map_add' := fun u v ↦ by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        ext x
        change (∑ j : Fin n, (c * u j) * x.val j) = c * ∑ j : Fin n, u j * x.val j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker_ne : LinearMap.ker evalS ≠ ⊥ := by
    intro hker_bot
    have hinj : Function.Injective evalS := LinearMap.ker_eq_bot.mp hker_bot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi, Fintype.card_fin, Module.finrank_linearMap_self] at hle
    omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨w, hw_ne, fun x hx ↦ ?_⟩
  have h0 : evalS w ⟨x, hx⟩ = 0 := by rw [LinearMap.mem_ker.mp hw_ker]; rfl
  exact h0

private noncomputable def kernelWitnessLinearMap {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (w : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  let hcompl := Classical.choose_spec (Submodule.exists_isCompl S)
  let Q := Classical.choose (Submodule.exists_isCompl S)
  let projQ : (Fin n → ℝ) →ₗ[ℝ] Q :=
    LinearMap.linearProjOfIsCompl S Q.subtype Q.injective_subtype
      ((Submodule.range_subtype Q).symm ▸ hcompl.symm)
  { toFun := fun x l ↦
      if hl : l = Fin.last n then ∑ j : Fin n, w j * x j
      else (projQ x : Fin n → ℝ) (l.castPred hl)
    map_add' := fun x y ↦ by
      ext l
      by_cases hl : l = Fin.last n
      · simp [hl, mul_add, Finset.sum_add_distrib]
      · simp [hl]
    map_smul' := fun c x ↦ by
      ext l
      by_cases hl : l = Fin.last n
      · simp only [Pi.smul_apply, hl, ↓reduceDIte]
        change (∑ j : Fin n, w j * (c * x j)) = c * ∑ j : Fin n, w j * x j
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [hl] }

private lemma kernelWitnessLinearMap_eq_zero_iff {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    {w : Fin n → ℝ} (hw : ∀ x ∈ S, ∑ j : Fin n, w j * x j = 0) (x : Fin n → ℝ) :
    kernelWitnessLinearMap S w x = 0 ↔ x ∈ S := by
  let hcompl := Classical.choose_spec (Submodule.exists_isCompl S)
  let Q := Classical.choose (Submodule.exists_isCompl S)
  let projQ : (Fin n → ℝ) →ₗ[ℝ] Q :=
    LinearMap.linearProjOfIsCompl S Q.subtype Q.injective_subtype
      ((Submodule.range_subtype Q).symm ▸ hcompl.symm)
  have hker : LinearMap.ker projQ = S :=
    LinearMap.ker_linearProjOfIsCompl S Q.subtype Q.injective_subtype
      ((Submodule.range_subtype Q).symm ▸ hcompl.symm)
  constructor
  · intro h0
    have hproj0 : projQ x = 0 := by
      ext j
      have hj := congr_fun h0 j.castSucc
      have hne : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      simpa [kernelWitnessLinearMap, hne, projQ, Q, hcompl] using hj
    rw [← hker]
    exact hproj0
  · intro hxS
    have hproj0 : projQ x = 0 := by
      rw [← LinearMap.mem_ker, hker]
      exact hxS
    ext l
    by_cases hl : l = Fin.last n
    · simp [kernelWitnessLinearMap, hl, hw x hxS]
    · have : (projQ x : Fin n → ℝ) (l.castPred hl) = 0 := by rw [hproj0]; rfl
      simpa [kernelWitnessLinearMap, hl, projQ, Q, hcompl] using this

private lemma kernelWitnessLinearMap_transpose_last {n : ℕ} (S : Submodule ℝ (Fin n → ℝ))
    (w : Fin n → ℝ) (j : Fin n) :
    (∑ l : Fin (n + 1), (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) l *
      kernelWitnessLinearMap S w (Pi.single j 1) l) = w j := by
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp [kernelWitnessLinearMap, Pi.single_apply]
  · intro l _ hl
    simp [hl]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- **One-step hybrid row replacement inequality**: replacing one original row $i_0 \in
X_{\mathrm{set}}$ splits into rank deficiency on $I' = W_{\mathrm{set}} \cup (X_{\mathrm{set}}
\setminus \{i_0\})$, $\varepsilon_0$ times hybrid dependence with $i_0$ moved to $W_{\mathrm{set}}$,
plus the Odlyzko sparse-orthogonal error. -/
private lemma hybridDepProb_step_le {n s₀ : ℕ} (hn1 : 1 ≤ n) (hs₀ : 1 ≤ s₀)
    {α α₀ ε₀ qMax : ℝ} (hα0 : 0 ≤ α) (hα1 : 2 * α ≤ 1) (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1)
    (hε₀0 : 0 ≤ ε₀)
    (hqW : 1 - α ≤ qMax) (hqX : 1 - α₀ ≤ qMax) (hq1 : qMax ≤ 1)
    (hrel_ac : ∀ {r : ℕ}, 1 ≤ r →
      ∀ (L_map : (Fin n → ℝ) →ₗ[ℝ] (Fin r → ℝ)),
        (∃ ξ₀ : Fin r → ℝ,
          s₀ ≤ (Finset.univ.filter
            fun j : Fin n ↦ ∑ l : Fin r, ξ₀ l * L_map (Pi.single j 1) l ≠ 0).card) →
        ∀ (z a c : Fin n → ℝ), (∀ j : Fin n, a j < c j) →
          (threePointCubeMeasure (Fin n) α₀).real
            {κ : Fin n → Fin 3 |
              L_map (fun j ↦ threePointEval (z j) (a j) (c j) (κ j)) = 0} ≤
            ε₀ * (threePointCubeMeasure (Fin n) α).real
              {κ : Fin n → Fin 3 |
                L_map (fun j ↦ threePointEval 0 (-(c j - a j)) (c j - a j) (κ j)) = 0})
    {Z A C : Matrix (Fin n) (Fin n) ℝ} (hAC : ∀ i j : Fin n, A i j < C i j)
    {W_set X_set : Finset (Fin n)} (hdisj : Disjoint W_set X_set)
    {i₀ : Fin n} (hi₀X : i₀ ∈ X_set)
    (hm'_ge : s₀ ≤ (W_set ∪ X_set.erase i₀).card)
    (hm'_lt : (W_set ∪ X_set.erase i₀).card < n) :
    hybridDepProb α α₀ Z A C W_set X_set ≤
      hybridDepProb α α₀ Z A C W_set (X_set.erase i₀) +
      ε₀ * hybridDepProb α α₀ Z A C (insert i₀ W_set) (X_set.erase i₀) +
      (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ ((W_set ∪ X_set.erase i₀).card - s₀) := by
  classical
  let X' : Finset (Fin n) := X_set.erase i₀
  let I' : Finset (Fin n) := W_set ∪ X'
  have hi₀W : i₀ ∉ W_set := Finset.disjoint_right.mp hdisj hi₀X
  have hi₀X' : i₀ ∉ X' := Finset.notMem_erase i₀ X_set
  have hi₀I' : i₀ ∉ I' := by simp [I', hi₀W, hi₀X']
  have hunion_orig : W_set ∪ X_set = insert i₀ I' := by
    dsimp [I', X']
    rw [← Finset.union_insert, Finset.insert_erase hi₀X]
  have hunion_lazy : insert i₀ W_set ∪ X' = insert i₀ I' := Finset.insert_union i₀ W_set X'
  let Dep' : Set (RowCube n × RowCube n) :=
    {ω | ¬ LinearIndependent ℝ (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val)}
  let Sparse : Set (RowCube n × RowCube n) :=
    {ω | ∃ w : Fin n → ℝ, w ≠ 0 ∧
      (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0).card < s₀ ∧
      ∀ i ∈ I', ∑ j : Fin n, w j * hybridRowVec Z A C W_set ω i j = 0}
  let Good : Set (RowCube n × RowCube n) :=
    {ω | LinearIndependent ℝ (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) ∧ ω ∉ Sparse}
  let S_I' : RowCube n × RowCube n → Submodule ℝ (Fin n → ℝ) :=
    fun ω ↦ Submodule.span ℝ (Set.range fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val)
  have hsub_three :
      {ω | ¬ LinearIndependent ℝ (fun i : ↥(W_set ∪ X_set) ↦ hybridRowVec Z A C W_set ω i.val)} ⊆
      Dep' ∪ Sparse ∪
        {ω | ω ∈ Good ∧
          (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω} := by
    intro ω hω
    rw [hunion_orig] at hω
    rcases not_linearIndependent_insert_imp hi₀I' (hybridRowVec Z A C W_set ω) hω with hdep | hhit
    · exact Or.inl (Or.inl hdep)
    · by_cases hsp : ω ∈ Sparse
      · exact Or.inl (Or.inr hsp)
      · right
        refine ⟨⟨hhit.1, hsp⟩, ?_⟩
        rw [← hybridRowVec_of_notMem Z A C ω hi₀W]
        exact hhit.2
  have hvec_inv_snd : ∀ ω κ (i : Fin n), i ∈ I' →
      hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i =
        hybridRowVec Z A C W_set ω i := fun ω κ i hi ↦
    hybridRowVec_update_snd_of_ne Z A C W_set ω (fun h ↦ by subst h; exact hi₀I' hi) κ
  have hvec_inv_fst : ∀ ω κ (i : Fin n), i ∈ I' →
      hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i =
        hybridRowVec Z A C W_set ω i := fun ω κ i _ ↦
    hybridRowVec_update_fst_of_notMem Z A C W_set ω hi₀W κ
  have hGood_inv_snd : ∀ ω κ, (ω.1, Function.update ω.2 i₀ κ) ∈ Good ↔ ω ∈ Good := by
    intro ω κ
    have hfn : (fun i : ↥I' ↦ hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i.val) =
        (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) :=
      funext fun i ↦ hvec_inv_snd ω κ i.val i.property
    have hsp_iff : (ω.1, Function.update ω.2 i₀ κ) ∈ Sparse ↔ ω ∈ Sparse := by
      dsimp [Sparse]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun i hi ↦ ?_
      rw [hvec_inv_snd ω κ i hi]
    simp [Good, hfn, hsp_iff]
  have hGood_inv_fst : ∀ ω κ, (Function.update ω.1 i₀ κ, ω.2) ∈ Good ↔ ω ∈ Good := by
    intro ω κ
    have hfn : (fun i : ↥I' ↦ hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i.val) =
        (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) :=
      funext fun i ↦ hvec_inv_fst ω κ i.val i.property
    have hsp_iff : (Function.update ω.1 i₀ κ, ω.2) ∈ Sparse ↔ ω ∈ Sparse := by
      dsimp [Sparse]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun i hi ↦ ?_
      rw [hvec_inv_fst ω κ i hi]
    simp [Good, hfn, hsp_iff]
  have hSI'_inv_snd : ∀ ω κ, S_I' (ω.1, Function.update ω.2 i₀ κ) = S_I' ω := by
    intro ω κ
    have hfn : (fun i : ↥I' ↦ hybridRowVec Z A C W_set (ω.1, Function.update ω.2 i₀ κ) i.val) =
        (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) :=
      funext fun i ↦ hvec_inv_snd ω κ i.val i.property
    simp [S_I', hfn]
  have hSI'_inv_fst : ∀ ω κ, S_I' (Function.update ω.1 i₀ κ, ω.2) = S_I' ω := by
    intro ω κ
    have hfn : (fun i : ↥I' ↦ hybridRowVec Z A C W_set (Function.update ω.1 i₀ κ, ω.2) i.val) =
        (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) :=
      funext fun i ↦ hvec_inv_fst ω κ i.val i.property
    simp [S_I', hfn]
  have hGood_rel : ∀ ω ∈ Good,
      (threePointCubeMeasure (Fin n) α₀).real
        {κ : Fin n → Fin 3 |
          (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S_I' ω} ≤
      ε₀ * (threePointCubeMeasure (Fin n) α).real
        {κ : Fin n → Fin 3 |
          (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) ∈ S_I' ω} := by
    intro ω ⟨hli, hnot_sp⟩
    have hdim_lt : Module.finrank ℝ (S_I' ω) < n := by
      have hdim_eq : Module.finrank ℝ (S_I' ω) = I'.card := by
        simpa [S_I', Fintype.card_coe] using finrank_span_eq_card hli
      dsimp only [I', X'] at hdim_eq
      omega
    obtain ⟨w, hw_ne, hw_orth_S⟩ := exists_nonzero_orth_of_finrank_lt (S_I' ω) hdim_lt
    have hw_supp_ge : s₀ ≤ (Finset.univ.filter fun j : Fin n ↦ w j ≠ 0).card := by
      by_contra hlt_s₀
      push Not at hlt_s₀
      apply hnot_sp
      refine ⟨w, hw_ne, hlt_s₀, fun i hi ↦ ?_⟩
      exact hw_orth_S _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    let L_map := kernelWitnessLinearMap (S_I' ω) w
    have hex_ξ₀ : ∃ ξ₀ : Fin (n + 1) → ℝ,
        s₀ ≤ (Finset.univ.filter
          fun j : Fin n ↦ ∑ l : Fin (n + 1), ξ₀ l * L_map (Pi.single j 1) l ≠ 0).card := by
      refine ⟨Pi.single (Fin.last n) 1, ?_⟩
      simpa [L_map, kernelWitnessLinearMap_transpose_last] using hw_supp_ge
    have h1 := hrel_ac (Nat.le_add_left 1 n) L_map hex_ξ₀ (Z i₀) (A i₀) (C i₀) (hAC i₀)
    have hset1 : {κ : Fin n → Fin 3 |
        L_map (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) = 0} =
        {κ : Fin n → Fin 3 |
          (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S_I' ω} := by
      ext κ
      exact kernelWitnessLinearMap_eq_zero_iff (S_I' ω) hw_orth_S _
    have hset2 : {κ : Fin n → Fin 3 |
        L_map (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) = 0} =
        {κ : Fin n → Fin 3 |
          (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) ∈ S_I' ω} := by
      ext κ
      exact kernelWitnessLinearMap_eq_zero_iff (S_I' ω) hw_orth_S _
    rwa [hset1, hset2] at h1
  have hGood_prob_le :
      coupledProb α α₀ {ω | ω ∈ Good ∧
        (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω} ≤
      ε₀ * coupledProb α α₀ {ω | ω ∈ Good ∧
        (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈ S_I' ω} := by
    let FX : RowCube n × RowCube n → ℝ := fun ω ↦
      if ω ∈ Good ∧ (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω
        then 1 else 0
    let FW : RowCube n × RowCube n → ℝ := fun ω ↦
      if ω ∈ Good ∧
          (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈ S_I' ω
        then 1 else 0
    have hlhs : coupledProb α α₀ {ω | ω ∈ Good ∧
        (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω} =
        ∑ ω, coupledWeight α α₀ ω * FX ω := by
      rw [coupledProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [FX]
      split_ifs with h
      · have hm : ω ∈ {ω | ω ∈ Good ∧
            (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω} := h
        rw [Set.indicator_of_mem hm, mul_one]
      · have hm : ω ∉ {ω | ω ∈ Good ∧
            (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (ω.2 i₀ j)) ∈ S_I' ω} := h
        rw [Set.indicator_of_notMem hm, mul_zero]
    have hrhs : coupledProb α α₀ {ω | ω ∈ Good ∧
        (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈ S_I' ω} =
        ∑ ω, coupledWeight α α₀ ω * FW ω := by
      rw [coupledProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      dsimp only [FW]
      split_ifs with h
      · have hm : ω ∈ {ω | ω ∈ Good ∧
            (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈
              S_I' ω} := h
        rw [Set.indicator_of_mem hm, mul_one]
      · have hm : ω ∉ {ω | ω ∈ Good ∧
            (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈
              S_I' ω} := h
        rw [Set.indicator_of_notMem hm, mul_zero]
    rw [hlhs, hrhs, sum_coupledWeight_resample_snd hα₀0 hα₀1 i₀ FX,
      sum_coupledWeight_resample_fst hα0 hα1 i₀ FW, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [← mul_assoc, mul_comm ε₀ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (coupledWeight_nonneg hα0 hα1 hα₀0 hα₀1 ω)
    by_cases hωG : ω ∈ Good
    · have hX_eq : (∑ κ, (threePointCubeMeasure (Fin n) α₀).real {κ} *
          FX (ω.1, Function.update ω.2 i₀ κ)) =
          (threePointCubeMeasure (Fin n) α₀).real
            {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S_I' ω} := by
        rw [threePointCubeMeasure_real_apply_eq_sum hα₀0 hα₀1]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [threePointCubeMeasure_real_singleton hα₀0 hα₀1]
        have hG' : (ω.1, Function.update ω.2 i₀ κ) ∈ Good := (hGood_inv_snd ω κ).mpr hωG
        have hS' : S_I' (ω.1, Function.update ω.2 i₀ κ) = S_I' ω := hSI'_inv_snd ω κ
        dsimp only [FX]
        split_ifs with hcond
        · have hm' : κ ∈ {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S_I' ω} := by
            have h2 := hcond.2
            rwa [Function.update_self, hS'] at h2
          rw [Set.indicator_of_mem hm', mul_one]
        · have hm' : κ ∉ {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval (Z i₀ j) (A i₀ j) (C i₀ j) (κ j)) ∈ S_I' ω} := fun hm ↦
            hcond ⟨hG', by rwa [Function.update_self, hS']⟩
          rw [Set.indicator_of_notMem hm', mul_zero]
      have hW_eq : (∑ κ, (threePointCubeMeasure (Fin n) α).real {κ} *
          FW (Function.update ω.1 i₀ κ, ω.2)) =
          (threePointCubeMeasure (Fin n) α).real
            {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) ∈
                S_I' ω} := by
        rw [threePointCubeMeasure_real_apply_eq_sum hα0 hα1]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [threePointCubeMeasure_real_singleton hα0 hα1]
        have hG' : (Function.update ω.1 i₀ κ, ω.2) ∈ Good := (hGood_inv_fst ω κ).mpr hωG
        have hS' : S_I' (Function.update ω.1 i₀ κ, ω.2) = S_I' ω := hSI'_inv_fst ω κ
        dsimp only [FW]
        split_ifs with hcond
        · have hm' : κ ∈ {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) ∈
                S_I' ω} := by
            have h2 := hcond.2
            rwa [Function.update_self, hS'] at h2
          rw [Set.indicator_of_mem hm', mul_one]
        · have hm' : κ ∉ {κ : Fin n → Fin 3 |
              (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (κ j)) ∈
                S_I' ω} := fun hm ↦
            hcond ⟨hG', by rwa [Function.update_self, hS']⟩
          rw [Set.indicator_of_notMem hm', mul_zero]
      rw [hX_eq, hW_eq]
      exact hGood_rel ω hωG
    · have hX0 : (∑ κ, (threePointCubeMeasure (Fin n) α₀).real {κ} *
          FX (ω.1, Function.update ω.2 i₀ κ)) = 0 :=
        Finset.sum_eq_zero fun κ _ ↦ by
          have hnot : (ω.1, Function.update ω.2 i₀ κ) ∉ Good :=
            fun h ↦ hωG ((hGood_inv_snd ω κ).mp h)
          simp only [FX, hnot, false_and, ↓reduceIte, mul_zero]
      have hW0 : (∑ κ, (threePointCubeMeasure (Fin n) α).real {κ} *
          FW (Function.update ω.1 i₀ κ, ω.2)) = 0 :=
        Finset.sum_eq_zero fun κ _ ↦ by
          have hnot : (Function.update ω.1 i₀ κ, ω.2) ∉ Good :=
            fun h ↦ hωG ((hGood_inv_fst ω κ).mp h)
          simp only [FW, hnot, false_and, ↓reduceIte, mul_zero]
      rw [hX0, hW0, mul_zero]
  have hlazy_sub_dep :
      {ω | ω ∈ Good ∧
        (fun j ↦ threePointEval 0 (-(C i₀ j - A i₀ j)) (C i₀ j - A i₀ j) (ω.1 i₀ j)) ∈ S_I' ω} ⊆
      {ω | ¬ LinearIndependent ℝ
        (fun i : ↥(insert i₀ W_set ∪ X') ↦ hybridRowVec Z A C (insert i₀ W_set) ω i.val)} := by
    rintro ω ⟨_, hmem_W⟩
    rw [hunion_lazy]
    have hsame_I' : (Set.range fun i : ↥I' ↦ hybridRowVec Z A C (insert i₀ W_set) ω i.val) =
        (Set.range fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) := by
      have hfn : (fun i : ↥I' ↦ hybridRowVec Z A C (insert i₀ W_set) ω i.val) =
          (fun i : ↥I' ↦ hybridRowVec Z A C W_set ω i.val) := by
        ext i j
        have hne : i.val ≠ i₀ := fun h ↦ hi₀I' (h ▸ i.property)
        simp [hybridRowVec_def, hne]
      rw [hfn]
    have hmem_ins : hybridRowVec Z A C (insert i₀ W_set) ω i₀ ∈
        Submodule.span ℝ (Set.range fun i : ↥I' ↦ hybridRowVec Z A C
            (insert i₀ W_set) ω i.val) := by
      rw [hsame_I', hybridRowVec_of_mem Z A C ω (Finset.mem_insert_self i₀ W_set)]
      exact hmem_W
    exact linearIndependent_insert_notMem_imp hi₀I' (hybridRowVec Z A C (insert i₀ W_set) ω)
      hmem_ins
  have hSparse_le : coupledProb α α₀ Sparse ≤
      (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ (I'.card - s₀) :=
    coupledProb_exists_sparse_orth_le hn1 hs₀ hα0 hα1 hα₀0 hα₀1 hqW hqX hq1 hAC W_set hm'_ge
  have hunion12 := (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hsub_three).trans
    (coupledProb_union_le hα0 hα1 hα₀0 hα₀1 _ _)
  have hunion1 := coupledProb_union_le hα0 hα1 hα₀0 hα₀1 Dep' Sparse
  have hlazy_mono := mul_le_mul_of_nonneg_left
    (coupledProb_mono hα0 hα1 hα₀0 hα₀1 hlazy_sub_dep) hε₀0
  dsimp only [hybridDepProb, Dep', I', X'] at hunion12 hunion1 hSparse_le hlazy_mono ⊢
  linarith only [hunion12, hunion1, hSparse_le, hGood_prob_le, hlazy_mono]

/-- Identification of `hybridDepProb α α₀ Z A C ∅ Finset.univ` with the exact determinant-vanishing
probability on `threePointCubeMeasure (Fin n × Fin n) α₀`. -/
private lemma measureReal_det_eq_zero_eq_hybridDepProb_empty_univ {n : ℕ} {α α₀ : ℝ}
    (hα₀0 : 0 ≤ α₀) (hα₀1 : 2 * α₀ ≤ 1) (Z A C : Matrix (Fin n) (Fin n) ℝ) :
    (threePointCubeMeasure (Fin n × Fin n) α₀).real
      {κ : (Fin n × Fin n) → Fin 3 |
        (Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} =
      hybridDepProb α α₀ Z A C ∅ Finset.univ := by
  classical
  let matOf : RowCube n → Matrix (Fin n) (Fin n) ℝ :=
    fun u₂ ↦ Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (u₂ i j)
  have hdet_iff : ∀ u₂ : RowCube n,
      (matOf u₂).det = 0 ↔
        ¬ LinearIndependent ℝ (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ ((fun _ _ ↦ 0), u₂) i.val) := by
    intro u₂
    rw [← Matrix.exists_vecMul_eq_zero_iff]
    have hli_equiv :
        LinearIndependent ℝ (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ ((fun _ _ ↦ 0), u₂) i.val) ↔
        LinearIndependent ℝ (fun i : Fin n ↦ matOf u₂ i) := by
      let eqv : Fin n ≃ ↥((∅ : Finset (Fin n)) ∪ Finset.univ) :=
        { toFun := fun i ↦ ⟨i, by simp⟩
          invFun := fun i ↦ i.val
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [← linearIndependent_equiv eqv]
      rfl
    rw [hli_equiv, Fintype.linearIndependent_iff]
    push Not
    refine exists_congr fun v ↦ ?_
    have hvmul : v ᵥ* matOf u₂ = ∑ i : Fin n, v i • matOf u₂ i := by
      ext j
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hvmul]
    exact ⟨fun ⟨hv, hsum⟩ ↦ ⟨hsum, Function.ne_iff.mp hv⟩,
      fun ⟨hsum, hv⟩ ↦ ⟨Function.ne_iff.mpr hv, hsum⟩⟩
  let curryEqv : ((Fin n × Fin n) → Fin 3) ≃ RowCube n :=
    { toFun := fun κ i j ↦ κ (i, j)
      invFun := fun u ij ↦ u ij.1 ij.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [threePointCubeMeasure_real_apply_eq_sum hα₀0 hα₀1, ← Equiv.sum_comp curryEqv.symm]
  unfold hybridDepProb
  rw [coupledProb_def, coupledWeight_def]
  rw [Fintype.sum_prod_type]
  have hrhs_fact : (∑ u₁ : RowCube n, ∑ u₂ : RowCube n,
      {ω : RowCube n × RowCube n |
        ¬ LinearIndependent ℝ (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ ω i.val)}.indicator
        (fun ω ↦ (∏ i, ∏ j, threePointWeight α (ω.1 i j)) *
          ∏ i, ∏ j, threePointWeight α₀ (ω.2 i j)) (u₁, u₂)) =
      (∑ u₁ : RowCube n, ∏ i, ∏ j, threePointWeight α (u₁ i j)) *
        ∑ u₂ : RowCube n,
          if (matOf u₂).det = 0 then ∏ i, ∏ j, threePointWeight α₀ (u₂ i j) else 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
    have hindep_u₁ :
        (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦ hybridRowVec Z A C ∅ (u₁, u₂) i.val) =
        (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ ((fun _ _ ↦ 0), u₂) i.val) := rfl
    by_cases hdet : (matOf u₂).det = 0
    · have hdep : ¬ LinearIndependent ℝ (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ (u₁, u₂) i.val) := by
        rw [hindep_u₁]; exact (hdet_iff u₂).mp hdet
      simp [hdet, hdep]
    · have hndep : ¬ ¬ LinearIndependent ℝ (fun i : ↥((∅ : Finset (Fin n)) ∪ Finset.univ) ↦
          hybridRowVec Z A C ∅ (u₁, u₂) i.val) := by
        rw [hindep_u₁]; exact mt (hdet_iff u₂).mpr hdet
      simp [hdet, hndep]
  rw [hrhs_fact, sum_rowCube_weight n α, one_mul]
  refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
  have hprod_curry : (∏ ij : Fin n × Fin n, threePointWeight α₀ (curryEqv.symm u₂ ij)) =
      ∏ i : Fin n, ∏ j : Fin n, threePointWeight α₀ (u₂ i j) := by
    rw [Fintype.prod_prod_type]
    rfl
  by_cases hdet : (matOf u₂).det = 0
  · have hm : curryEqv.symm u₂ ∈ {κ : (Fin n × Fin n) → Fin 3 |
        (Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} := hdet
    simp only [Set.indicator_of_mem hm, hdet, ↓reduceIte, hprod_curry]
  · have hm : curryEqv.symm u₂ ∉ {κ : (Fin n × Fin n) → Fin 3 |
        (Matrix.of fun i j ↦ threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} := hdet
    simp [hm, hdet]

end RowReplacement

/-! ### Geometric Potential Induction and Uniform Three-Point Singularity Bound -/

section MainThreePointBound

/-- **Uniform exponential singularity bound on three-point matrix ensembles**: for any
$\alpha_0 \in (0, 1/2)$, there exist $\delta \in (0, 1)$ and $n_0 \ge 1$ such that for all
$n \ge n_0$ and all deterministic matrices $Z, A, C \in \mathbb{R}^{n \times n}$ satisfying
$A_{i,j} < C_{i,j}$ for all $i, j$, the determinant-vanishing probability under
`threePointCubeMeasure (Fin n × Fin n) α₀` is at most $\delta^n$. -/
theorem exists_threePointCube_singularity_bound {α₀ : ℝ}
    (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1 / 2) :
    ∃ (δ : ℝ) (n₀ : ℕ), 0 < δ ∧ δ < 1 ∧ 1 ≤ n₀ ∧
      ∀ {n : ℕ}, n₀ ≤ n →
        ∀ (Z A C : Matrix (Fin n) (Fin n) ℝ), (∀ i j : Fin n, A i j < C i j) →
          (threePointCubeMeasure (Fin n × Fin n) α₀).real
            {κ : (Fin n × Fin n) → Fin 3 |
              (Matrix.of fun i j ↦
                threePointEval (Z i j) (A i j) (C i j) (κ (i, j))).det = 0} ≤ δ ^ n := by
  obtain ⟨qX, hqX_def⟩ : ∃ qX : ℝ, qX = 1 - α₀ := ⟨_, rfl⟩
  have hqX_pos : 0 < qX := by linarith only [hqX_def, hα₀_lt]
  have hqX_lt : qX < 1 := by linarith only [hqX_def, hα₀_pos]
  obtain ⟨r₁, hr₁_def⟩ : ∃ r₁ : ℝ, r₁ = Real.sqrt qX := ⟨_, rfl⟩
  have hr₁_pos : 0 < r₁ := hr₁_def ▸ Real.sqrt_pos.mpr hqX_pos
  have hr₁_lt : r₁ < 1 := by
    rw [hr₁_def, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hqX_pos.le hqX_lt
  have hr₁_sq : r₁ ^ 2 = 1 - α₀ := by rw [hr₁_def, Real.sq_sqrt hqX_pos.le, hqX_def]
  obtain ⟨ε₀, hε₀_def⟩ : ∃ ε₀ : ℝ, ε₀ = (1 - r₁) / 2 := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ := by linarith only [hε₀_def, hr₁_lt]
  have hε₀_lt : ε₀ < 1 := by linarith only [hε₀_def, hr₁_pos]
  have hr₁_ε₀ : r₁ + 2 * ε₀ = 1 := by linarith only [hε₀_def]
  obtain ⟨s₀, α, hs₀_ge1, hα_pos, hα_le16, hrel_ac⟩ :=
    exists_relative_antiConcentration_params hα₀_pos hα₀_lt hε₀_pos hε₀_lt
  have h2α_le1 : 2 * α ≤ 1 := by linarith only [hα_le16]
  have h2α₀_le1 : 2 * α₀ ≤ 1 := by linarith only [hα₀_lt]
  obtain ⟨qMax, hqMax_def⟩ : ∃ qMax : ℝ, qMax = max qX (1 - α) := ⟨_, rfl⟩
  have hqW : 1 - α ≤ qMax := hqMax_def ▸ le_max_right _ _
  have hqX_le_qMax : qX ≤ qMax := hqMax_def ▸ le_max_left _ _
  have hqX_le : 1 - α₀ ≤ qMax := hqX_def ▸ hqX_le_qMax
  have hqMax_pos : 0 < qMax := lt_of_lt_of_le hqX_pos hqX_le_qMax
  have hqMax_lt : qMax < 1 := hqMax_def ▸ max_lt hqX_lt (by linarith only [hα_pos])
  -- Choose `M₂ ≥ 8` with `qMax ^ M₂ ≤ 1 / 32`
  obtain ⟨m₂_raw, hm₂_raw⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hqMax_pos.le hqMax_lt).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨M₂, hM₂_def⟩ : ∃ M₂ : ℕ, M₂ = max 8 m₂_raw := ⟨_, rfl⟩
  have hM₂_ge8 : 8 ≤ M₂ := hM₂_def ▸ le_max_left 8 m₂_raw
  have hqMax_M₂ : qMax ^ M₂ ≤ 1 / 32 :=
    (hm₂_raw M₂ (hM₂_def ▸ le_max_right 8 m₂_raw)).le
  -- Choose `A₁ ≥ 2` with `(1 / 2) ^ A₁ ≤ r₁`
  obtain ⟨a₁_raw, ha₁_raw⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).eventually
      (Iio_mem_nhds hr₁_pos))
  obtain ⟨A₁, hA₁_def⟩ : ∃ A₁ : ℕ, A₁ = max 2 a₁_raw := ⟨_, rfl⟩
  have hA₁_ge2 : 2 ≤ A₁ := hA₁_def ▸ le_max_left 2 a₁_raw
  have hr₁_inv_le : r₁⁻¹ ≤ (2 : ℝ) ^ A₁ := by
    have hlt : (1 / 2 : ℝ) ^ A₁ ≤ r₁ := (ha₁_raw A₁ (hA₁_def ▸ le_max_right 2 a₁_raw)).le
    have hinv_pow : (1 / 2 : ℝ) ^ A₁ = ((2 : ℝ) ^ A₁)⁻¹ := by rw [one_div, inv_pow]
    rw [hinv_pow] at hlt
    exact (inv_le_inv₀ hr₁_pos (by positivity)).mpr hlt |>.trans_eq (inv_inv _)
  obtain ⟨M₁, hM₁_def⟩ : ∃ M₁ : ℕ, M₁ = 4 * A₁ * M₂ := ⟨_, rfl⟩
  have hM₁_ge64 : 64 ≤ M₁ := by
    rw [hM₁_def]
    calc
      64 = 4 * 2 * 8 := by norm_num
      _ ≤ 4 * A₁ * M₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA₁_ge2) hM₂_ge8
  have hM₁_pos : 0 < M₁ := by omega
  have hM₁_pos_real : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr hM₁_pos
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ : ℝ, ρ = max (1 / 2) r₁ := ⟨_, rfl⟩
  have hhalf_le_ρ : (1 / 2 : ℝ) ≤ ρ := hρ_def ▸ le_max_left _ _
  have hr₁_le_ρ : r₁ ≤ ρ := hρ_def ▸ le_max_right _ _
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) hhalf_le_ρ
  have hρ_lt : ρ < 1 := hρ_def ▸ max_lt (by norm_num) hr₁_lt
  obtain ⟨β_exp, hβ_def⟩ : ∃ β_exp : ℝ, β_exp = -Real.log ρ / (2 * (M₁ : ℝ)) := ⟨_, rfl⟩
  have hlog_ρ_neg : Real.log ρ < 0 := Real.log_neg hρ_pos hρ_lt
  have hβ_pos : 0 < β_exp := by
    rw [hβ_def]
    exact div_pos (neg_pos.mpr hlog_ρ_neg) (by positivity)
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = Real.exp (-β_exp) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := hδ_def ▸ Real.exp_pos _
  have hδ_lt : δ < 1 := hδ_def ▸ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ_pos)
  obtain ⟨D_deg, hD_def⟩ : ∃ D_deg : ℕ, D_deg = 2 * s₀ + 2 := ⟨_, rfl⟩
  obtain ⟨polyBound, hpoly_def⟩ : ∃ polyBound : ℝ,
      polyBound = 4 * (s₀ : ℝ) ^ 2 * ((D_deg.factorial : ℝ) / (β_exp / 2) ^ D_deg) := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀_def⟩ : ∃ n₀ : ℕ,
      n₀ = max (M₁ * (s₀ + 4) + 1) (Nat.ceil polyBound + 1) := ⟨_, rfl⟩
  have hn₀_ge1 : 1 ≤ n₀ := by
    rw [hn₀_def]
    exact (Nat.le_add_left 1 _).trans (le_max_left _ _)
  refine ⟨δ, n₀, hδ_pos, hδ_lt, hn₀_ge1, ?_⟩
  intro n hn Z A C hAC
  have hn1 : 1 ≤ n := hn₀_ge1.trans hn
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_M₁ : M₁ * (s₀ + 4) < n := lt_of_lt_of_le (Nat.lt_succ_self _)
    ((hn₀_def ▸ le_max_left _ _).trans hn)
  have hn_poly : polyBound < (n : ℝ) := by
    have hceil_lt : Nat.ceil polyBound < n := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((hn₀_def ▸ le_max_right _ _).trans hn)
    calc
      polyBound ≤ (Nat.ceil polyBound : ℝ) := Nat.le_ceil _
      _ < (n : ℝ) := by exact_mod_cast hceil_lt
  obtain ⟨Q, hQ_def⟩ : ∃ Q : ℕ, Q = n / M₁ := ⟨_, rfl⟩
  have hQ_ge : s₀ + 4 ≤ Q := by
    rw [hQ_def]
    exact (Nat.le_div_iff_mul_le hM₁_pos).mpr (by rw [Nat.mul_comm]; exact hn_M₁.le)
  have hQM₁_le_n : Q * M₁ ≤ n := hQ_def ▸ Nat.div_mul_le_self n M₁
  have hlt_div : n < M₁ * (Q + 1) := hQ_def ▸ Nat.lt_mul_div_succ n hM₁_pos
  obtain ⟨k_min, hk_min_def⟩ : ∃ k_min : ℕ, k_min = 4 * A₁ * Q := ⟨_, rfl⟩
  -- Block size `B_blk = 2 * A₁ * M₂ * Q` satisfies `2 * B_blk ≤ n`, `k_min ≤ B_blk`,
  -- and `Q + 1 + s₀ ≤ B_blk` by pure multiplication monotonicity
  obtain ⟨B_blk, hB_def⟩ : ∃ B_blk : ℕ, B_blk = 2 * A₁ * M₂ * Q := ⟨_, rfl⟩
  have h2B_le_n : 2 * B_blk ≤ n := by
    have h2B_eq : 2 * B_blk = Q * M₁ := by rw [hB_def, hM₁_def]; ring
    omega
  have hk_min_le_B : k_min ≤ B_blk := by
    rw [hk_min_def, hB_def]
    calc
      4 * A₁ * Q = 2 * A₁ * 2 * Q := by ring
      _ ≤ 2 * A₁ * M₂ * Q :=
        Nat.mul_le_mul_right Q (Nat.mul_le_mul_left (2 * A₁) (by omega))
  have hQs_le_B : Q + 1 + s₀ ≤ B_blk := by
    rw [hB_def]
    have h1 : Q + 1 + s₀ ≤ 2 * Q := by omega
    have h2 : 2 ≤ 2 * A₁ * M₂ := by
      calc
        2 ≤ 2 * 2 * 8 := by norm_num
        _ ≤ 2 * A₁ * M₂ := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hA₁_ge2) hM₂_ge8
    exact h1.trans (Nat.mul_le_mul_right Q h2)
  obtain ⟨E_err, hE_def⟩ : ∃ E_err : ℝ,
      E_err = (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ (n - Q - 1 - s₀) := ⟨_, rfl⟩
  have hE_nonneg : 0 ≤ E_err := by rw [hE_def]; positivity
  obtain ⟨C_pot, hC_def⟩ : ∃ C_pot : ℝ,
      C_pot = r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min +
        (n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q +
        (n : ℝ) * r₁ ^ Q := ⟨_, rfl⟩
  have hC_pos : 0 < C_pot := by rw [hC_def]; positivity
  have hC_ge_first : r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min ≤ C_pot := by
    have h2 : 0 ≤ (n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q := by positivity
    have h3 : 0 ≤ (n : ℝ) * r₁ ^ Q := by positivity
    linarith only [hC_def, h2, h3]
  have hcancel_C : (r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min) * r₁ ^ Q * (2 : ℝ) ^ k_min = 1 := by
    have h_r : r₁⁻¹ ^ Q * r₁ ^ Q = 1 := by rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    have h_2 : (2 : ℝ)⁻¹ ^ k_min * (2 : ℝ) ^ k_min = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (by positivity)]
    calc
      (r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min) * r₁ ^ Q * (2 : ℝ) ^ k_min
        = (r₁⁻¹ ^ Q * r₁ ^ Q) * ((2 : ℝ)⁻¹ ^ k_min * (2 : ℝ) ^ k_min) := by ring
      _ = 1 := by rw [h_r, h_2, mul_one]
  -- Potential induction over `t = (Q - d) + (k_min - k)`
  have hpot_ind : ∀ (t : ℕ) (W_set X_set : Finset (Fin n)),
      Disjoint W_set X_set →
      ∀ (d k : ℕ),
        d ≤ Q → k ≤ k_min →
        W_set.card = k →
        (W_set ∪ X_set).card = n - d →
        (Q - d) + (k_min - k) = t →
        hybridDepProb α α₀ Z A C W_set X_set ≤
          C_pot * r₁ ^ d * (2 : ℝ) ^ k + ((2 : ℝ) ^ t - 1) * E_err := by
    intro t
    induction t with
    | zero =>
      intro W_set X_set _ d k hd_le hk_le _ _ ht0
      have hk_eq : k = k_min := by omega
      have hd_eq : d = Q := by omega
      rw [hk_eq, hd_eq]
      have h1 : (1 : ℝ) ≤ C_pot * r₁ ^ Q * (2 : ℝ) ^ k_min := by
        calc
          (1 : ℝ) = (r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min) * r₁ ^ Q * (2 : ℝ) ^ k_min := hcancel_C.symm
          _ ≤ C_pot * r₁ ^ Q * (2 : ℝ) ^ k_min := by gcongr
      have hp_le1 := hybridDepProb_le_one hα_pos.le h2α_le1 hα₀_pos.le h2α₀_le1
        Z A C W_set X_set
      simp only [pow_zero, sub_self, zero_mul, add_zero]
      exact hp_le1.trans h1
    | succ t ih =>
      intro W_set X_set hdisj d k hd_le hk_le hW_card hWX_card ht_succ
      have herr_nonneg : 0 ≤ ((2 : ℝ) ^ (t + 1) - 1) * E_err :=
        mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) hE_nonneg
      by_cases hk_eq : k = k_min
      · rw [hk_eq]
        have h1 : (1 : ℝ) ≤ C_pot * r₁ ^ d * (2 : ℝ) ^ k_min := by
          have hd_pow : r₁ ^ Q ≤ r₁ ^ d := pow_le_pow_of_le_one hr₁_pos.le hr₁_lt.le hd_le
          calc
            (1 : ℝ) = (r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min) * r₁ ^ Q * (2 : ℝ) ^ k_min :=
                hcancel_C.symm
            _ ≤ C_pot * r₁ ^ Q * (2 : ℝ) ^ k_min := by gcongr
            _ ≤ C_pot * r₁ ^ d * (2 : ℝ) ^ k_min := by gcongr
        have hp_le1 := hybridDepProb_le_one hα_pos.le h2α_le1 hα₀_pos.le h2α₀_le1
          Z A C W_set X_set
        have hp_pot := hp_le1.trans h1
        linarith only [hp_pot, herr_nonneg]
      · by_cases hd_eq : d = Q
        · rw [hd_eq] at hWX_card ⊢
          have hstop := hybridDepProb_stopping_le (Z := Z) hα_pos.le h2α_le1 hα₀_pos.le h2α₀_le1
            hqW hAC hdisj (hW_card ▸ hk_le) hWX_card.le
          have hstop_le_C :
              (n : ℝ) * qMax ^ (n - k_min) + (n : ℝ) * (1 - α₀) ^ Q ≤ C_pot * r₁ ^ Q := by
            have h1_nonneg : 0 ≤ r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min * r₁ ^ Q := by positivity
            have h2_eq : ((n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q) * r₁ ^ Q =
                (n : ℝ) * qMax ^ (n - k_min) := by
              rw [mul_assoc, inv_pow, inv_mul_cancel₀ (by positivity), mul_one]
            have h3_eq : ((n : ℝ) * r₁ ^ Q) * r₁ ^ Q = (n : ℝ) * (1 - α₀) ^ Q := by
              have hsq : r₁ ^ Q * r₁ ^ Q = (r₁ ^ 2) ^ Q := by ring
              rw [mul_assoc, hsq, hr₁_sq]
            have hC_mul : C_pot * r₁ ^ Q =
                r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min * r₁ ^ Q +
                  ((n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q) * r₁ ^ Q +
                  ((n : ℝ) * r₁ ^ Q) * r₁ ^ Q := by
              rw [hC_def]; ring
            linarith only [hC_mul, h1_nonneg, h2_eq, h3_eq]
          have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          have hmul_2k : C_pot * r₁ ^ Q ≤ C_pot * r₁ ^ Q * (2 : ℝ) ^ k :=
            le_mul_of_one_le_right (by positivity) h2k_ge1
          have hstop_pot := hstop.trans (hstop_le_C.trans hmul_2k)
          linarith only [hstop_pot, herr_nonneg]
        · -- Interior recursive step: `d < Q` and `k < k_min`
          have hd_lt : d < Q := lt_of_le_of_ne hd_le hd_eq
          have hk_lt : k < k_min := lt_of_le_of_ne hk_le hk_eq
          have hX_card_pos : 0 < X_set.card := by
            have hunion_card : (W_set ∪ X_set).card = W_set.card + X_set.card :=
              Finset.card_union_of_disjoint hdisj
            omega
          obtain ⟨i₀, hi₀X⟩ := Finset.card_pos.mp hX_card_pos
          let X' : Finset (Fin n) := X_set.erase i₀
          have hi₀W : i₀ ∉ W_set := Finset.disjoint_right.mp hdisj hi₀X
          have hWX'_card : (W_set ∪ X').card = n - (d + 1) := by
            have hunion1 : (W_set ∪ X_set).card = W_set.card + X_set.card :=
              Finset.card_union_of_disjoint hdisj
            have hunion2 : (W_set ∪ X').card = W_set.card + X'.card :=
              Finset.card_union_of_disjoint (hdisj.mono_right (Finset.erase_subset i₀ X_set))
            have her : X'.card = X_set.card - 1 := Finset.card_erase_of_mem hi₀X
            omega
          have hm'_ge_s₀ : s₀ ≤ (W_set ∪ X').card := by omega
          have hm'_lt_n : (W_set ∪ X').card < n := by omega
          have hstep := hybridDepProb_step_le (Z := Z) hn1 hs₀_ge1 hα_pos.le h2α_le1
            hα₀_pos.le h2α₀_le1 hε₀_pos.le hqW hqX_le hqMax_lt.le
            (fun hr L hex z a c hac ↦ hrel_ac hr L hex z a c hac)
            hAC hdisj hi₀X hm'_ge_s₀ hm'_lt_n
          have herr_step_le :
              (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ ((W_set ∪ X').card - s₀) ≤ E_err := by
            rw [hE_def]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine pow_le_pow_of_le_one hqMax_pos.le hqMax_lt.le ?_
            omega
          have hbranch1 := ih W_set X' (hdisj.mono_right (Finset.erase_subset i₀ X_set))
            (d + 1) k hd_lt hk_le hW_card hWX'_card (by omega)
          have hdisj2 : Disjoint (insert i₀ W_set) X' := by
            rw [Finset.disjoint_insert_left]
            exact ⟨Finset.notMem_erase i₀ X_set, hdisj.mono_right (Finset.erase_subset i₀ X_set)⟩
          have hins_card : (insert i₀ W_set ∪ X').card = n - d := by
            have heq : insert i₀ W_set ∪ X' = W_set ∪ X_set := by
              dsimp [X']
              rw [Finset.insert_union, ← Finset.union_insert, Finset.insert_erase hi₀X]
            rw [heq, hWX_card]
          have hbranch2 := ih (insert i₀ W_set) X' hdisj2 d (k + 1) hd_le hk_lt
            (by rw [Finset.card_insert_of_notMem hi₀W, hW_card]) hins_card (by omega)
          have hpot_eq :
              C_pot * r₁ ^ (d + 1) * (2 : ℝ) ^ k +
                ε₀ * (C_pot * r₁ ^ d * (2 : ℝ) ^ (k + 1)) =
              C_pot * r₁ ^ d * (2 : ℝ) ^ k := by
            calc
              C_pot * r₁ ^ (d + 1) * (2 : ℝ) ^ k + ε₀ * (C_pot * r₁ ^ d * (2 : ℝ) ^ (k + 1))
                = C_pot * r₁ ^ d * (2 : ℝ) ^ k * (r₁ + 2 * ε₀) := by ring
              _ = C_pot * r₁ ^ d * (2 : ℝ) ^ k := by rw [hr₁_ε₀, mul_one]
          have herr_rec :
              ((2 : ℝ) ^ t - 1) * E_err + ε₀ * (((2 : ℝ) ^ t - 1) * E_err) + E_err ≤
                ((2 : ℝ) ^ (t + 1) - 1) * E_err := by
            have h2t_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
            have h2t_sub : 0 ≤ (2 : ℝ) ^ t - 1 := sub_nonneg.mpr h2t_ge1
            have hε_term : ε₀ * (((2 : ℝ) ^ t - 1) * E_err) ≤ ((2 : ℝ) ^ t - 1) * E_err :=
              mul_le_of_le_one_left (mul_nonneg h2t_sub hE_nonneg) hε₀_lt.le
            have hsum_eq : ((2 : ℝ) ^ t - 1) * E_err + ((2 : ℝ) ^ t - 1) * E_err + E_err =
                ((2 : ℝ) ^ (t + 1) - 1) * E_err := by
              rw [pow_succ]; ring
            linarith only [hε_term, hsum_eq]
          have hmul_b2 := mul_le_mul_of_nonneg_left hbranch2 hε₀_pos.le
          dsimp only [X'] at herr_step_le hbranch1 hmul_b2
          linarith only [hstep, herr_step_le, hbranch1, hmul_b2, hpot_eq, herr_rec]
  -- Evaluate at `(∅, Finset.univ)` (`d = 0, k = 0`)
  have h00 := hpot_ind (Q + k_min) ∅ Finset.univ (by simp) 0 0
    (Nat.zero_le _) (Nat.zero_le _) Finset.card_empty (by simp) (by omega)
  simp only [pow_zero, mul_one] at h00
  rw [measureReal_det_eq_zero_eq_hybridDepProb_empty_univ (α := α) hα₀_pos.le h2α₀_le1]
  -- Bound each of the four terms in `C_pot + (2 ^ (Q + k_min) - 1) * E_err` by `ρ ^ Q` multiples
  have hterm1 : r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min ≤ ρ ^ Q := by
    have h1 : r₁⁻¹ ^ Q ≤ ((2 : ℝ) ^ A₁) ^ Q := pow_le_pow_left₀ (by positivity) hr₁_inv_le Q
    have h2 : ((2 : ℝ) ^ A₁) ^ Q * (2 : ℝ)⁻¹ ^ (4 * A₁ * Q) = ((1 / 2 : ℝ) ^ (3 * A₁)) ^ Q := by
      rw [← pow_mul, inv_pow, one_div, inv_pow, inv_pow, ← pow_mul]
      have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
      field_simp
      rw [← pow_add]
      congr 1
      ring
    have h3 : (1 / 2 : ℝ) ^ (3 * A₁) ≤ 1 / 2 := by
      have : 1 ≤ 3 * A₁ := by omega
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
    calc
      r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min
        = r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ (4 * A₁ * Q) := by rw [hk_min_def]
      _ ≤ ((2 : ℝ) ^ A₁) ^ Q * (2 : ℝ)⁻¹ ^ (4 * A₁ * Q) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 / 2 : ℝ) ^ (3 * A₁)) ^ Q := h2
      _ ≤ (1 / 2 : ℝ) ^ Q := pow_le_pow_left₀ (by positivity) h3 Q
      _ ≤ ρ ^ Q := pow_le_pow_left₀ (by norm_num) hhalf_le_ρ Q
  have hnk_ge : B_blk ≤ n - k_min := by omega
  have hqMax_block : qMax ^ B_blk ≤ ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q := by
    have heq : B_blk = M₂ * (2 * A₁ * Q) := by rw [hB_def]; ring
    rw [heq, pow_mul]
    calc
      (qMax ^ M₂) ^ (2 * A₁ * Q) ≤ (1 / 32 : ℝ) ^ (2 * A₁ * Q) :=
        pow_le_pow_left₀ (by positivity) hqMax_M₂ _
      _ = ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q := pow_mul _ _ _
  have hterm2 : (n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q ≤ (n : ℝ) * ρ ^ Q := by
    have hq_le : qMax ^ (n - k_min) ≤ ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q :=
      (pow_le_pow_of_le_one hqMax_pos.le hqMax_lt.le hnk_ge).trans hqMax_block
    have hr_le : r₁⁻¹ ^ Q ≤ ((2 : ℝ) ^ A₁) ^ Q :=
      pow_le_pow_left₀ (by positivity) hr₁_inv_le Q
    have hprod_base : (1 / 32 : ℝ) ^ (2 * A₁) * (2 : ℝ) ^ A₁ ≤ 1 / 2 := by
      have h32 : (1 / 32 : ℝ) ^ (2 * A₁) = ((2 : ℝ) ^ (10 * A₁))⁻¹ := by
        have : (1 / 32 : ℝ) = ((2 : ℝ) ^ 5)⁻¹ := by norm_num
        rw [this, inv_pow, ← pow_mul, show 5 * (2 * A₁) = 10 * A₁ by ring]
      rw [h32, show 10 * A₁ = A₁ + 9 * A₁ by ring, pow_add, mul_inv_rev, mul_assoc,
        inv_mul_cancel₀ (by positivity), mul_one, ← inv_pow, ← one_div]
      have : 1 ≤ 9 * A₁ := by omega
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
    have hprod_Q : qMax ^ (n - k_min) * r₁⁻¹ ^ Q ≤ ρ ^ Q := by
      calc
        qMax ^ (n - k_min) * r₁⁻¹ ^ Q
          ≤ ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q * ((2 : ℝ) ^ A₁) ^ Q :=
            mul_le_mul hq_le hr_le (by positivity) (by positivity)
        _ = ((1 / 32 : ℝ) ^ (2 * A₁) * (2 : ℝ) ^ A₁) ^ Q := (mul_pow _ _ Q).symm
        _ ≤ (1 / 2 : ℝ) ^ Q := pow_le_pow_left₀ (by positivity) hprod_base Q
        _ ≤ ρ ^ Q := pow_le_pow_left₀ (by norm_num) hhalf_le_ρ Q
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hprod_Q (by positivity)
  have hterm3 : (n : ℝ) * r₁ ^ Q ≤ (n : ℝ) * ρ ^ Q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁_pos.le hr₁_le_ρ Q) (by positivity)
  have hterm4 : ((2 : ℝ) ^ (Q + k_min) - 1) * E_err ≤
      (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * ρ ^ Q := by
    have hnd_ge : B_blk ≤ n - Q - 1 - s₀ := by omega
    have hdk_le : Q + k_min ≤ 5 * A₁ * Q := by
      rw [hk_min_def]
      calc
        Q + 4 * A₁ * Q = 1 * Q + 4 * A₁ * Q := by ring
        _ ≤ A₁ * Q + 4 * A₁ * Q :=
            Nat.add_le_add_right (Nat.mul_le_mul_right Q (by omega)) _
        _ = 5 * A₁ * Q := by ring
    have h2_pow : (2 : ℝ) ^ (Q + k_min) - 1 ≤ ((2 : ℝ) ^ (5 * A₁)) ^ Q := by
      have hsub : (2 : ℝ) ^ (Q + k_min) - 1 ≤ (2 : ℝ) ^ (Q + k_min) := sub_le_self _ zero_le_one
      calc
        (2 : ℝ) ^ (Q + k_min) - 1 ≤ (2 : ℝ) ^ (Q + k_min) := hsub
        _ ≤ (2 : ℝ) ^ (5 * A₁ * Q) := pow_le_pow_right₀ (by norm_num) hdk_le
        _ = ((2 : ℝ) ^ (5 * A₁)) ^ Q := pow_mul 2 (5 * A₁) Q
    have hq_pow : qMax ^ (n - Q - 1 - s₀) ≤ ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q :=
      (pow_le_pow_of_le_one hqMax_pos.le hqMax_lt.le hnd_ge).trans hqMax_block
    have hbase_le : (2 : ℝ) ^ (5 * A₁) * (1 / 32 : ℝ) ^ (2 * A₁) ≤ 1 / 2 := by
      have h32 : (1 / 32 : ℝ) ^ (2 * A₁) = ((2 : ℝ) ^ (10 * A₁))⁻¹ := by
        have : (1 / 32 : ℝ) = ((2 : ℝ) ^ 5)⁻¹ := by norm_num
        rw [this, inv_pow, ← pow_mul, show 5 * (2 * A₁) = 10 * A₁ by ring]
      rw [h32, show 10 * A₁ = 5 * A₁ + 5 * A₁ by ring, pow_add, mul_inv_rev, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, ← inv_pow, ← one_div]
      have : 1 ≤ 5 * A₁ := by omega
      simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) this
    have hcomb_Q : ((2 : ℝ) ^ (Q + k_min) - 1) * qMax ^ (n - Q - 1 - s₀) ≤ ρ ^ Q := by
      have h2_ge0 : 0 ≤ (2 : ℝ) ^ (Q + k_min) - 1 :=
        sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      calc
        ((2 : ℝ) ^ (Q + k_min) - 1) * qMax ^ (n - Q - 1 - s₀)
          ≤ ((2 : ℝ) ^ (5 * A₁)) ^ Q * ((1 / 32 : ℝ) ^ (2 * A₁)) ^ Q :=
            mul_le_mul h2_pow hq_pow (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (5 * A₁) * (1 / 32 : ℝ) ^ (2 * A₁)) ^ Q := (mul_pow _ _ Q).symm
        _ ≤ (1 / 2 : ℝ) ^ Q := pow_le_pow_left₀ (by positivity) hbase_le Q
        _ ≤ ρ ^ Q := pow_le_pow_left₀ (by norm_num) hhalf_le_ρ Q
    rw [hE_def]
    calc
      ((2 : ℝ) ^ (Q + k_min) - 1) *
          ((s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * qMax ^ (n - Q - 1 - s₀))
        = (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) *
            (((2 : ℝ) ^ (Q + k_min) - 1) * qMax ^ (n - Q - 1 - s₀)) := by ring
      _ ≤ (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * ρ ^ Q :=
          mul_le_mul_of_nonneg_left hcomb_Q (by positivity)
  have hsum_4 : C_pot + ((2 : ℝ) ^ (Q + k_min) - 1) * E_err ≤
      4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * ρ ^ Q := by
    have hs1 : (1 : ℝ) ≤ (s₀ : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.mpr hs₀_ge1)
    have hn_ge1_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * s₀) := one_le_pow₀ hn_ge1_real
    have hpow_ge1' : (1 : ℝ) ≤ (n : ℝ) ^ (2 * s₀ + 1) := one_le_pow₀ hn_ge1_real
    have hc1 : (1 : ℝ) ≤ (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) :=
      one_le_mul_of_one_le_of_one_le hs1 hpow_ge1'
    have hc2 : (n : ℝ) ≤ (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) := by
      calc
        (n : ℝ) = 1 * (1 * (n : ℝ)) := by ring
        _ ≤ (s₀ : ℝ) ^ 2 * ((n : ℝ) ^ (2 * s₀) * (n : ℝ)) :=
            mul_le_mul hs1 (mul_le_mul_of_nonneg_right hpow_ge1 (by positivity))
              (by positivity) (by positivity)
        _ = (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) := by rw [pow_succ]; ring
    have hc3 : (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) ≤ (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) := by
      rw [pow_succ (n : ℝ) (2 * s₀), ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) hn_ge1_real
    have hcoef : 1 + (n : ℝ) + (n : ℝ) + (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) ≤
        4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) := by
      linarith only [hc1, hc2, hc3]
    calc
      C_pot + ((2 : ℝ) ^ (Q + k_min) - 1) * E_err
        = r₁⁻¹ ^ Q * (2 : ℝ)⁻¹ ^ k_min +
            (n : ℝ) * qMax ^ (n - k_min) * r₁⁻¹ ^ Q +
            (n : ℝ) * r₁ ^ Q +
            ((2 : ℝ) ^ (Q + k_min) - 1) * E_err := by rw [hC_def]
      _ ≤ ρ ^ Q + (n : ℝ) * ρ ^ Q + (n : ℝ) * ρ ^ Q +
            (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀) * ρ ^ Q := by
            linarith only [hterm1, hterm2, hterm3, hterm4]
      _ = (1 + (n : ℝ) + (n : ℝ) + (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀)) * ρ ^ Q := by ring
      _ ≤ 4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * ρ ^ Q := by
            rw [mul_assoc (4 * (s₀ : ℝ) ^ 2) ((n : ℝ) ^ (2 * s₀ + 1)) (ρ ^ Q)]
            -- Note associative grouping:
            calc
              (1 + (n : ℝ) + (n : ℝ) + (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀)) * ρ ^ Q
                ≤ (4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1)) * ρ ^ Q :=
                  mul_le_mul_of_nonneg_right hcoef (by positivity)
              _ = 4 * (s₀ : ℝ) ^ 2 * ((n : ℝ) ^ (2 * s₀ + 1) * ρ ^ Q) := by ring
  -- Compare `4 * s₀^2 * n^(2*s₀+1) * ρ^Q` with `δ ^ n`
  have hρQ_le_exp : ρ ^ Q ≤ Real.exp (-(n : ℝ) * (β_exp / 2)) * δ ^ n := by
    have hn_lt_real : (n : ℝ) < (M₁ : ℝ) * ((Q : ℝ) + 1) := by exact_mod_cast hlt_div
    have hQ_ge3 : (3 : ℝ) ≤ (Q : ℝ) := by
      have : 3 ≤ Q := by omega
      exact_mod_cast this
    have h2MQ : (3 / 2 : ℝ) * (n : ℝ) ≤ 2 * (M₁ : ℝ) * (Q : ℝ) := by
      have h3Q : (3 / 2 : ℝ) * ((Q : ℝ) + 1) ≤ 2 * (Q : ℝ) := by linarith only [hQ_ge3]
      have h1 : (M₁ : ℝ) * ((3 / 2 : ℝ) * ((Q : ℝ) + 1)) ≤ (M₁ : ℝ) * (2 * (Q : ℝ)) :=
        mul_le_mul_of_nonneg_left h3Q hM₁_pos_real.le
      have h1' : (3 / 2 : ℝ) * ((M₁ : ℝ) * ((Q : ℝ) + 1)) ≤ 2 * (M₁ : ℝ) * (Q : ℝ) := by
        calc
          (3 / 2 : ℝ) * ((M₁ : ℝ) * ((Q : ℝ) + 1))
            = (M₁ : ℝ) * ((3 / 2 : ℝ) * ((Q : ℝ) + 1)) := by ring
          _ ≤ (M₁ : ℝ) * (2 * (Q : ℝ)) := h1
          _ = 2 * (M₁ : ℝ) * (Q : ℝ) := by ring
      linarith only [hn_lt_real, h1']
    have hρQ_eq : ρ ^ Q = Real.exp (-2 * (M₁ : ℝ) * (Q : ℝ) * β_exp) := by
      have hlog_eq : (Q : ℝ) * Real.log ρ = -2 * (M₁ : ℝ) * (Q : ℝ) * β_exp := by
        rw [hβ_def]
        have hM₁_ne : (M₁ : ℝ) ≠ 0 := hM₁_pos_real.ne'
        field_simp [hM₁_ne]
      calc
        ρ ^ Q = (Real.exp (Real.log ρ)) ^ Q := by rw [Real.exp_log hρ_pos]
        _ = Real.exp ((Q : ℝ) * Real.log ρ) := (Real.exp_natCast_mul Q _).symm
        _ = Real.exp (-2 * (M₁ : ℝ) * (Q : ℝ) * β_exp) := by rw [hlog_eq]
    have hδn_eq : Real.exp (-(n : ℝ) * (β_exp / 2)) * δ ^ n =
        Real.exp (-(3 / 2 : ℝ) * (n : ℝ) * β_exp) := by
      rw [hδ_def, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    rw [hρQ_eq, hδn_eq]
    refine Real.exp_le_exp.mpr ?_
    have hmul_β := mul_le_mul_of_nonneg_right h2MQ hβ_pos.le
    linarith only [hmul_β]
  have hpoly_exp_le1 : 4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) *
      Real.exp (-(n : ℝ) * (β_exp / 2)) ≤ 1 := by
    obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = (n : ℝ) * (β_exp / 2) := ⟨_, rfl⟩
    have hx_pos : 0 < x := by rw [hx_def]; positivity
    have hterm_mem : D_deg ∈ Finset.range (D_deg + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have htaylor : x ^ D_deg / (D_deg.factorial : ℝ) ≤ Real.exp x := by
      calc
        x ^ D_deg / (D_deg.factorial : ℝ)
          ≤ ∑ i ∈ Finset.range (D_deg + 1), x ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ x ^ i / (i.factorial : ℝ))
              (fun _ _ ↦ by positivity) hterm_mem
        _ ≤ Real.exp x := Real.sum_le_exp_of_nonneg hx_pos.le (D_deg + 1)
    have hexp_inv : Real.exp (-(n : ℝ) * (β_exp / 2)) ≤ (D_deg.factorial : ℝ) / x ^ D_deg := by
      have hneg_x : -(n : ℝ) * (β_exp / 2) = -x := by rw [hx_def]; ring
      rw [hneg_x, Real.exp_neg]
      have hpos_lhs : 0 < x ^ D_deg / (D_deg.factorial : ℝ) := by positivity
      have := (inv_le_inv₀ (Real.exp_pos x) hpos_lhs).mpr htaylor
      simpa [inv_div] using this
    have hprod_le :
        4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * ((D_deg.factorial : ℝ) / x ^ D_deg) =
          polyBound / (n : ℝ) := by
      rw [hpoly_def, hx_def, hD_def]
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos_real.ne'
      have hβ_ne : β_exp / 2 ≠ 0 := by positivity
      rw [mul_pow, show 2 * s₀ + 2 = (2 * s₀ + 1) + 1 by ring, pow_succ (n : ℝ)]
      field_simp [hn_ne, hβ_ne]
      ring
    calc
      4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * Real.exp (-(n : ℝ) * (β_exp / 2))
        ≤ 4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * ((D_deg.factorial : ℝ) / x ^ D_deg) :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = polyBound / (n : ℝ) := hprod_le
      _ ≤ 1 := (div_le_one hn_pos_real).mpr hn_poly.le
  calc
    hybridDepProb α α₀ Z A C ∅ Finset.univ
      ≤ C_pot + ((2 : ℝ) ^ (Q + k_min) - 1) * E_err := h00
    _ ≤ 4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * ρ ^ Q := hsum_4
    _ ≤ 4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) *
          (Real.exp (-(n : ℝ) * (β_exp / 2)) * δ ^ n) :=
        mul_le_mul_of_nonneg_left hρQ_le_exp (by positivity)
    _ = (4 * (s₀ : ℝ) ^ 2 * (n : ℝ) ^ (2 * s₀ + 1) * Real.exp (-(n : ℝ) * (β_exp / 2))) *
          δ ^ n := by ring
    _ ≤ 1 * δ ^ n := mul_le_mul_of_nonneg_right hpoly_exp_le1 (by positivity)
    _ = δ ^ n := one_mul _

end MainThreePointBound

end ProbabilityTheory
