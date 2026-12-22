module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Feedforward Neural Networks on Hilbert Spaces and Nonexpansiveness Criteria

This module develops feedforward neural networks across real inner product spaces and sufficient
conditions ensuring global nonexpansiveness ($1$-Lipschitz continuity) under averaged activation
operators:

- `NeuralNetwork.HilbertNNLayer` and `NeuralNetwork.HilbertNN`: $M$-layer feedforward neural
  networks $Q = T_M \cdots T_1$ across real inner product spaces $(\mathcal{H}_m)_{0 \le m \le M}$
  with $T_m(x) = R_m(W_m x + b_m)$, together with prefix evaluation `HilbertNN.evalUpTo` and full
  evaluation `HilbertNN.eval`.
- `NeuralNetwork.IsNonexpansiveAveraged`: broad nonexpansive $\alpha$-averaging
  ($\alpha \in [0, 1]$) on real normed spaces, bridging both `IsAveraged` ($\alpha \in (0, 1)$) and
  arbitrary $1$-Lipschitz maps ($\alpha = 1$).
- `NeuralNetwork.HilbertNN.lipschitzWith_one_of_prod_opNorm_le`: submultiplicative weight-norm
  criterion ($\prod_{m=1}^M \|W_m\| \le 1$).
- `NeuralNetwork.HilbertNN.lipschitzWith_one_of_separable_signDiag`: separable interior activation
  criterion via extreme diagonal sign matrices $\Lambda_m \in \mathcal{D}_{m, \{1 - 2\alpha_m, 1\}}$
  with $\|W_M \Lambda_{M-1} \cdots \Lambda_1 W_1\| \le 1$.
- `NeuralNetwork.HilbertNN.lipschitzWith_one_of_nonneg_weights`: nonnegative weight-matrix
  criterion ($W_m \ge 0$ entrywise and $\|W_M \cdots W_1\| \le 1$).

## Main declarations

- `NeuralNetwork.HilbertNNLayer`, `NeuralNetwork.HilbertNNLayer.eval`
- `NeuralNetwork.HilbertNN`, `NeuralNetwork.HilbertNN.evalUpTo`, `NeuralNetwork.HilbertNN.eval`
- `NeuralNetwork.IsNonexpansiveAveraged`, `NeuralNetwork.IsNonexpansiveAveraged.lipschitzWith_one`
- `NeuralNetwork.euclidDiagCLM`,
  `NeuralNetwork.exists_diag_sub_eq_of_separable_isNonexpansiveAveraged`,
  `NeuralNetwork.HilbertNN.diagWeightedCLMUpTo`, `NeuralNetwork.HilbertNN.diagWeightedCLM`
- `NeuralNetwork.HilbertNN.lipschitzWith_one_of_prod_opNorm_le`,
  `NeuralNetwork.HilbertNN.lipschitzWith_one_of_separable_signDiag`,
  `NeuralNetwork.matrixToEuclideanCLM`,
  `NeuralNetwork.HilbertNN.lipschitzWith_one_of_nonneg_weights`

## References

* Jean-Christophe Pesquet, Audrey Repetti, Matthieu Terris, Yves Wiaux, *Learning Maximally
  Monotone Operators for Image Recovery*, arXiv:2012.13247 (2020) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Matrix NNReal

namespace NeuralNetwork

/-! ### Feedforward Neural Networks on Hilbert Spaces -/

section HilbertFeedforward

/-- A single layer $T : E \to F$ of a feedforward neural network on real inner product spaces,
acting by $T(x) = R(W x + b)$. -/
@[ext]
structure HilbertNNLayer (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  /-- Bounded linear weight operator $W : E \to_L F$. -/
  weight : E →L[ℝ] F
  /-- Bias vector $b \in F$. -/
  bias : F
  /-- Activation operator $R : F \to F$. -/
  activation : F → F

namespace HilbertNNLayer

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Evaluation map $x \mapsto R(W x + b)$ of a `HilbertNNLayer`. -/
def eval (L : HilbertNNLayer E F) (x : E) : F :=
  L.activation (L.weight x + L.bias)

/-- Definitional unfolding of `HilbertNNLayer.eval`. -/
theorem eval_def (L : HilbertNNLayer E F) (x : E) :
    L.eval x = L.activation (L.weight x + L.bias) :=
  rfl

@[simp, grind =]
theorem eval_apply (L : HilbertNNLayer E F) (x : E) :
    L.eval x = L.activation (L.weight x + L.bias) :=
  rfl

end HilbertNNLayer

/-- An $M$-layer feedforward neural network $Q = T_M \cdots T_1$ across real inner product
spaces $(\mathcal{H}_m)_{0 \le m \le M}$. -/
@[ext]
structure HilbertNN (M : ℕ) (H : Fin (M + 1) → Type*)
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)] where
  /-- Sequence of layers $(T_m)_{1 \le m \le M}$. -/
  layers : (m : Fin M) → HilbertNNLayer (H m.castSucc) (H m.succ)

namespace HilbertNN

/-- Prefix evaluation of a `HilbertNN` through layer $m \le M$. -/
def evalUpTo {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H) : (m : ℕ) → (hm : m ≤ M) → H 0 → H ⟨m, Nat.lt_succ_of_le hm⟩
  | 0, _, x => x
  | m + 1, hm, x => (Q.layers ⟨m, hm⟩).eval (Q.evalUpTo m (Nat.le_of_succ_le hm) x)

@[simp]
theorem evalUpTo_zero {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H) (h0 : 0 ≤ M) (x : H 0) :
    Q.evalUpTo 0 h0 x = x :=
  rfl

@[simp]
theorem evalUpTo_succ {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H) (m : ℕ) (hm : m + 1 ≤ M) (x : H 0) :
    Q.evalUpTo (m + 1) hm x =
      (Q.layers ⟨m, hm⟩).eval (Q.evalUpTo m (Nat.le_of_succ_le hm) x) :=
  rfl

/-- Full input-to-output evaluation map $Q : \mathcal{H}_0 \to \mathcal{H}_M$. -/
def eval {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H) (x : H 0) : H ⟨M, Nat.lt_succ_self M⟩ :=
  Q.evalUpTo M le_rfl x

/-- Definitional unfolding of `HilbertNN.eval`. -/
theorem eval_def {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H) (x : H 0) :
    Q.eval x = Q.evalUpTo M le_rfl x :=
  rfl

end HilbertNN

end HilbertFeedforward

/-! ### Averaged Activations and Nonexpansiveness Criteria -/

section NonexpansiveCriteria

/-- An operator $R : F \to F$ is *$\alpha$-averaged in the broad nonexpansive sense*
($\alpha \in [0, 1]$) if $\alpha \in [0, 1]$ and there exists a $1$-Lipschitz map $N : F \to F$
such that $R(x) = (1 - \alpha) x + \alpha N(x)$ for all $x \in F$. -/
def IsNonexpansiveAveraged {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (R : F → F) : Prop :=
  α ∈ Set.Icc 0 1 ∧ ∃ N : F → F, LipschitzWith 1 N ∧ ∀ x : F, R x = (1 - α) • x + α • N x

/-- Definitional unfolding of `IsNonexpansiveAveraged`. -/
theorem isNonexpansiveAveraged_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (α : ℝ) (R : F → F) :
    IsNonexpansiveAveraged α R =
      (α ∈ Set.Icc 0 1 ∧ ∃ N : F → F, LipschitzWith 1 N ∧ ∀ x : F, R x = (1 - α) • x + α • N x) :=
  rfl

/-- Characterization of `IsNonexpansiveAveraged`. -/
@[simp, grind =]
theorem isNonexpansiveAveraged_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} {R : F → F} :
    IsNonexpansiveAveraged α R ↔
      α ∈ Set.Icc 0 1 ∧ ∃ N : F → F, LipschitzWith 1 N ∧ ∀ x : F, R x = (1 - α) • x + α • N x :=
  Iff.rfl

/-- The identity map is `α`-averaged for any `α ∈ [0, 1]`. -/
theorem isNonexpansiveAveraged_id {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsNonexpansiveAveraged α (id : F → F) :=
  ⟨hα, id, LipschitzWith.id, fun x ↦ by simp [sub_smul]⟩

/-- Every `IsAveraged α R` ($\alpha \in (0, 1)$) satisfies `IsNonexpansiveAveraged α R`. -/
theorem IsAveraged.isNonexpansiveAveraged {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {α : ℝ} {R : F → F} (hR : IsAveraged α R) :
    IsNonexpansiveAveraged α R :=
  ⟨Set.Ioo_subset_Icc_self hR.1, hR.2⟩

/-- Every `1`-Lipschitz operator satisfies `IsNonexpansiveAveraged 1 R`. -/
theorem isNonexpansiveAveraged_one_of_lipschitzWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {R : F → F} (hR : LipschitzWith 1 R) :
    IsNonexpansiveAveraged 1 R :=
  ⟨⟨zero_le_one, le_rfl⟩, R, hR, fun x ↦ by simp⟩

/-- Every `IsNonexpansiveAveraged α R` operator ($\alpha \in [0, 1]$) is $1$-Lipschitz. -/
theorem IsNonexpansiveAveraged.lipschitzWith_one {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {α : ℝ} {R : F → F} (hR : IsNonexpansiveAveraged α R) :
    LipschitzWith 1 R := by
  rcases hR with ⟨⟨hα0, hα1⟩, N, hN, hRN⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [hRN x, hRN y, show ((1 - α) • x + α • N x) - ((1 - α) • y + α • N y) =
    (1 - α) • (x - y) + α • (N x - N y) by rw [smul_sub, smul_sub]; abel]
  calc ‖(1 - α) • (x - y) + α • (N x - N y)‖
      ≤ ‖(1 - α) • (x - y)‖ + ‖α • (N x - N y)‖ := norm_add_le _ _
    _ = (1 - α) * ‖x - y‖ + α * ‖N x - N y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα1),
          Real.norm_of_nonneg hα0]
    _ ≤ (1 - α) * ‖x - y‖ + α * ‖x - y‖ := by
        gcongr
        simpa [dist_eq_norm] using hN.dist_le_mul x y
    _ = ‖x - y‖ := by ring

/-- **Submultiplicative weight-norm nonexpansiveness criterion** for a `HilbertNN`:
if each activation $R_m$ is $\alpha_m$-averaged ($\alpha_m \in [0, 1]$) and
$\prod_{m=1}^M \|W_m\| \le 1$, then $Q$ is $1$-Lipschitz. -/
theorem HilbertNN.lipschitzWith_one_of_prod_opNorm_le {M : ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (Q : HilbertNN M H)
    (hact : ∀ m : Fin M, ∃ α : ℝ, IsNonexpansiveAveraged α (Q.layers m).activation)
    (hnorm : ∏ m : Fin M, ‖(Q.layers m).weight‖ ≤ 1) :
    LipschitzWith 1 Q.eval := by
  have hprefix : ∀ (m : ℕ) (hm : m ≤ M),
      ∃ C : ℝ≥0, (C : ℝ) = (∏ k : Fin M, if (k : ℕ) < m then ‖(Q.layers k).weight‖ else 1) ∧
        LipschitzWith C (Q.evalUpTo m hm) := by
    intro m
    induction m with
    | zero =>
      intro h0
      refine ⟨1, ?_, ?_⟩
      · simp
      · change LipschitzWith 1 (id : H 0 → H 0)
        exact LipschitzWith.id
    | succ m ih =>
      intro hm
      have hm' : m ≤ M := Nat.le_of_succ_le hm
      obtain ⟨C, hC, hLip⟩ := ih hm'
      obtain ⟨α, hα⟩ := hact ⟨m, hm⟩
      have hactLip : LipschitzWith 1 (Q.layers ⟨m, hm⟩).activation := hα.lipschitzWith_one
      have hlayerLip : LipschitzWith (1 * ‖(Q.layers ⟨m, hm⟩).weight‖₊)
          (Q.layers ⟨m, hm⟩).eval := by
        refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
        simp only [one_mul, coe_nnNorm, dist_eq_norm, HilbertNNLayer.eval_apply]
        calc ‖(Q.layers ⟨m, hm⟩).activation
                ((Q.layers ⟨m, hm⟩).weight u + (Q.layers ⟨m, hm⟩).bias) -
              (Q.layers ⟨m, hm⟩).activation
                ((Q.layers ⟨m, hm⟩).weight v + (Q.layers ⟨m, hm⟩).bias)‖
            ≤ ‖((Q.layers ⟨m, hm⟩).weight u + (Q.layers ⟨m, hm⟩).bias) -
                ((Q.layers ⟨m, hm⟩).weight v + (Q.layers ⟨m, hm⟩).bias)‖ := by
              simpa [dist_eq_norm] using hactLip.dist_le_mul
                ((Q.layers ⟨m, hm⟩).weight u + (Q.layers ⟨m, hm⟩).bias)
                ((Q.layers ⟨m, hm⟩).weight v + (Q.layers ⟨m, hm⟩).bias)
          _ = ‖(Q.layers ⟨m, hm⟩).weight (u - v)‖ := by
              rw [add_sub_add_right_eq_sub, map_sub]
          _ ≤ ‖(Q.layers ⟨m, hm⟩).weight‖ * ‖u - v‖ :=
              (Q.layers ⟨m, hm⟩).weight.le_opNorm (u - v)
      refine ⟨(1 * ‖(Q.layers ⟨m, hm⟩).weight‖₊) * C, ?_, ?_⟩
      · simp only [NNReal.coe_mul, one_mul, coe_nnNorm]
        rw [hC]
        have hsplit : ∀ k : Fin M,
            (if (k : ℕ) < m + 1 then ‖(Q.layers k).weight‖ else 1) =
              (if (k : ℕ) < m then ‖(Q.layers k).weight‖ else 1) *
                (if k = ⟨m, hm⟩ then ‖(Q.layers ⟨m, hm⟩).weight‖ else 1) := fun k ↦ by
          by_cases hkm : (k : ℕ) < m
          · have hne : k ≠ ⟨m, hm⟩ := fun h ↦ by simp [h] at hkm
            simp [hkm, Nat.lt_succ_of_lt hkm, hne]
          · by_cases hkeq : (k : ℕ) = m
            · have hkfin : k = ⟨m, hm⟩ := Fin.ext hkeq
              subst hkfin
              simp
            · have hkgt : ¬ (k : ℕ) < m + 1 := by omega
              have hne : k ≠ ⟨m, hm⟩ := fun h ↦ hkeq (congrArg Fin.val h)
              simp [hkm, hkgt, hne]
        have hprod_eq : (∏ k : Fin M, if (k : ℕ) < m + 1 then ‖(Q.layers k).weight‖ else 1) =
            (∏ k : Fin M, if (k : ℕ) < m then ‖(Q.layers k).weight‖ else 1) *
              (∏ k : Fin M, if k = ⟨m, hm⟩ then ‖(Q.layers ⟨m, hm⟩).weight‖ else 1) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ ↦ hsplit k
        rw [hprod_eq, Finset.prod_ite_eq']
        simp [mul_comm]
      · exact hlayerLip.comp hLip
  obtain ⟨C, hC, hLip⟩ := hprefix M le_rfl
  have hC_le : C ≤ 1 := by
    rw [← NNReal.coe_le_coe, hC, NNReal.coe_one]
    have hprod : (∏ k : Fin M, if (k : ℕ) < M then ‖(Q.layers k).weight‖ else 1) =
        ∏ k : Fin M, ‖(Q.layers k).weight‖ :=
      Finset.prod_congr rfl fun k _ ↦ by simp [k.isLt]
    rw [hprod]
    exact hnorm
  exact hLip.weaken hC_le

/-- Construct a bounded diagonal linear operator on `EuclideanSpace ℝ (Fin d)` from a vector of
diagonal multipliers `dvec : Fin d → ℝ`. -/
noncomputable def euclidDiagCLM {d : ℕ} (dvec : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp
    ((LinearMap.pi fun i ↦ dvec i • LinearMap.proj i).comp
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)
    |>.toContinuousLinearMap

@[simp]
theorem euclidDiagCLM_apply {d : ℕ} (dvec : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    euclidDiagCLM dvec x i = dvec i * x i :=
  rfl

@[simp]
theorem euclidDiagCLM_one {d : ℕ} :
    euclidDiagCLM (fun _ : Fin d ↦ (1 : ℝ)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i
  simp

private lemma euclidDiagCLM_update {d : ℕ} (dvec : Fin d → ℝ) (k₀ : Fin d) (t : ℝ) :
    euclidDiagCLM (Function.update dvec k₀ t) =
      euclidDiagCLM (Function.update dvec k₀ 0) +
        t • euclidDiagCLM (Pi.single k₀ (1 : ℝ)) := by
  ext x i
  simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclidDiagCLM_apply]
  by_cases hik : i = k₀
  · subst hik
    simp
  · simp [Function.update_of_ne hik, Pi.single_eq_of_ne hik]

private lemma opNorm_affine_le_max_endpoints {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A B : E →L[ℝ] F) {a b t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    ‖A + t • B‖ ≤ max ‖A + a • B‖ ‖A + b • B‖ := by
  rcases eq_or_lt_of_le (ht.1.trans ht.2) with hab | hab
  · subst hab
    have hta : t = a := le_antisymm ht.2 ht.1
    subst hta
    exact le_max_left _ _
  · have hba : 0 < b - a := sub_pos.mpr hab
    set θ : ℝ := (t - a) / (b - a)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
    have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
    have hdecomp : A + t • B = (1 - θ) • (A + a • B) + θ • (A + b • B) := by
      have ht_eq : t = (1 - θ) * a + θ * b := by
        dsimp [θ]
        field_simp [hba.ne']
        ring
      ext x
      simp only [add_apply, smul_apply, smul_add, smul_smul]
      have hA : (1 - θ) • A x + θ • A x = A x := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have hB : ((1 - θ) * a + θ * b) • B x = t • B x := by rw [← ht_eq]
      rw [show (1 - θ) • A x + ((1 - θ) * a) • B x + (θ • A x + (θ * b) • B x) =
        ((1 - θ) • A x + θ • A x) + (((1 - θ) * a + θ * b) • B x) by
        rw [add_smul]; abel, hA, hB]
    rw [hdecomp]
    calc ‖(1 - θ) • (A + a • B) + θ • (A + b • B)‖
        ≤ ‖(1 - θ) • (A + a • B)‖ + ‖θ • (A + b • B)‖ := norm_add_le _ _
      _ = (1 - θ) * ‖A + a • B‖ + θ * ‖A + b • B‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ1),
            Real.norm_of_nonneg hθ0]
      _ ≤ (1 - θ) * max ‖A + a • B‖ ‖A + b • B‖ + θ * max ‖A + a • B‖ ‖A + b • B‖ := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
      _ = max ‖A + a • B‖ ‖A + b • B‖ := by ring

/-- A separable activation operator $R : \mathbb{R}^K \to \mathbb{R}^K$ that is
$\alpha$-averaged ($\alpha \in [0, 1]$) satisfies $R(x) - R(y) = D (x - y)$ for some diagonal
operator $D$ with diagonal entries in $[1 - 2\alpha, 1]$. -/
theorem exists_diag_sub_eq_of_separable_isNonexpansiveAveraged {K : ℕ}
    {R : EuclideanSpace ℝ (Fin K) → EuclideanSpace ℝ (Fin K)} {α : ℝ}
    (hR : IsNonexpansiveAveraged α R)
    (hsep : ∃ ρ : Fin K → ℝ → ℝ, ∀ x k, R x k = ρ k (x k))
    (x y : EuclideanSpace ℝ (Fin K)) :
    ∃ dvec : Fin K → ℝ, (∀ k, dvec k ∈ Set.Icc (1 - 2 * α) 1) ∧
      R x - R y = euclidDiagCLM dvec (x - y) := by
  classical
  rcases hR with ⟨⟨hα0, hα1⟩, N, hN, hRN⟩
  rcases hsep with ⟨ρ, hρ⟩
  let u : Fin K → EuclideanSpace ℝ (Fin K) := fun k ↦ x k • EuclideanSpace.single k (1 : ℝ)
  let v : Fin K → EuclideanSpace ℝ (Fin K) := fun k ↦ y k • EuclideanSpace.single k (1 : ℝ)
  have hu_apply : ∀ k : Fin K, u k k = x k := fun k ↦ by simp [u]
  have hv_apply : ∀ k : Fin K, v k k = y k := fun k ↦ by simp [v]
  have huv_norm : ∀ k : Fin K, ‖u k - v k‖ = |x k - y k| := fun k ↦ by
    rw [← sub_smul, norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one,
      mul_one]
  have hN_coord : ∀ k : Fin K, |(N (u k) - N (v k)) k| ≤ |x k - y k| := fun k ↦ by
    calc |(N (u k) - N (v k)) k|
        = ‖(N (u k) - N (v k)) k‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖N (u k) - N (v k)‖ := PiLp.norm_apply_le _ k
      _ ≤ ‖u k - v k‖ := by simpa [dist_eq_norm] using hN.dist_le_mul (u k) (v k)
      _ = |x k - y k| := huv_norm k
  have hR_coord : ∀ k : Fin K,
      (R x - R y) k = (1 - α) * (x k - y k) + α * (N (u k) - N (v k)) k := fun k ↦ by
    have hx_eq : R x k = R (u k) k := by rw [hρ x k, hρ (u k) k, hu_apply k]
    have hy_eq : R y k = R (v k) k := by rw [hρ y k, hρ (v k) k, hv_apply k]
    rw [PiLp.sub_apply, hx_eq, hy_eq, hRN (u k), hRN (v k)]
    simp [hu_apply k, hv_apply k]
    ring
  refine ⟨fun k ↦ if x k = y k then 1 else (1 - α) + α * ((N (u k) - N (v k)) k / (x k - y k)),
    fun k ↦ ?_, ?_⟩
  · by_cases hxy : x k = y k
    · simp only [hxy, ↓reduceIte, Set.mem_Icc, tsub_le_iff_right, le_add_iff_nonneg_right,
        le_refl, and_true]
      linarith
    · simp only [hxy, ↓reduceIte, Set.mem_Icc]
      have hne : x k - y k ≠ 0 := sub_ne_zero.mpr hxy
      have habs : |(N (u k) - N (v k)) k / (x k - y k)| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.mpr hne)]
        exact hN_coord k
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs
      constructor <;> nlinarith
  · ext k
    rw [euclidDiagCLM_apply, hR_coord k]
    by_cases hxy : x k = y k
    · have h0 : (N (u k) - N (v k)) k = 0 := by
        have hk := hN_coord k
        rw [hxy, sub_self, abs_zero, abs_nonpos_iff] at hk
        exact hk
      rw [h0, hxy, sub_self, PiLp.sub_apply, hxy, sub_self]
      simp
    · have hne : x k - y k ≠ 0 := sub_ne_zero.mpr hxy
      have hxy_sub : (x - y).ofLp k = x.ofLp k - y.ofLp k := rfl
      rw [hxy_sub]
      simp only [hxy, ↓reduceIte]
      field_simp [hne]

/-- Prefix linear composite $W_m D_{m-1} \cdots D_1 W_1 : \mathcal{H}_0 \to_L \mathcal{H}_m$
for $1 \le m \le M$ associated with a `HilbertNN M H` and diagonal multipliers `dvec` on the
interior spaces $\mathcal{H}_1, \ldots, \mathcal{H}_{M-1}$. -/
noncomputable def HilbertNN.diagWeightedCLMUpTo {M : ℕ}
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ) :
    (m : ℕ) → (hm1 : 1 ≤ m) → (hmM : m ≤ M) → H 0 →L[ℝ] H ⟨m, Nat.lt_succ_of_le hmM⟩
  | 0, hm1, _ => absurd hm1 (by omega)
  | 1, _, hmM => (Q.layers ⟨0, hmM⟩).weight
  | m + 2, _, hmM =>
      let m' : Fin (M - 1) := ⟨m, by omega⟩
      let diagCLM : H ⟨m + 1, by omega⟩ →L[ℝ] H ⟨m + 1, by omega⟩ :=
        (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((euclidDiagCLM (dvec m')).comp (e m').toContinuousLinearEquiv.toContinuousLinearMap)
      (Q.layers ⟨m + 1, hmM⟩).weight.comp
        (diagCLM.comp (Q.diagWeightedCLMUpTo e dvec (m + 1) (by omega) (Nat.le_of_succ_le hmM)))

@[simp]
theorem HilbertNN.diagWeightedCLMUpTo_one {M : ℕ}
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ)
    (hm1 : 1 ≤ 1) (hmM : 1 ≤ M) :
    Q.diagWeightedCLMUpTo e dvec 1 hm1 hmM = (Q.layers ⟨0, hmM⟩).weight :=
  rfl

@[simp]
theorem HilbertNN.diagWeightedCLMUpTo_add_two {M : ℕ}
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ)
    (m : ℕ) (hm1 : 1 ≤ m + 2) (hmM : m + 2 ≤ M) :
    Q.diagWeightedCLMUpTo e dvec (m + 2) hm1 hmM =
      let m' : Fin (M - 1) := ⟨m, by omega⟩
      let diagCLM : H ⟨m + 1, by omega⟩ →L[ℝ] H ⟨m + 1, by omega⟩ :=
        (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((euclidDiagCLM (dvec m')).comp (e m').toContinuousLinearEquiv.toContinuousLinearMap)
      (Q.layers ⟨m + 1, hmM⟩).weight.comp
        (diagCLM.comp (Q.diagWeightedCLMUpTo e dvec (m + 1) (by omega) (Nat.le_of_succ_le hmM))) :=
  rfl

/-- Full diagonal-weighted linear composite $W_M D_{M-1} \cdots D_1 W_1 :
\mathcal{H}_0 \to_L \mathcal{H}_M$ for $1 \le M$. -/
noncomputable def HilbertNN.diagWeightedCLM {M : ℕ} (hM : 1 ≤ M)
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ) :
    H 0 →L[ℝ] H ⟨M, Nat.lt_succ_self M⟩ :=
  Q.diagWeightedCLMUpTo e dvec M hM le_rfl

/-- Definitional unfolding of `HilbertNN.diagWeightedCLM`. -/
theorem HilbertNN.diagWeightedCLM_def {M : ℕ} (hM : 1 ≤ M)
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ) :
    Q.diagWeightedCLM hM e dvec = Q.diagWeightedCLMUpTo e dvec M hM le_rfl :=
  rfl

private lemma diagWeightedCLMUpTo_update_eq {M : ℕ}
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ)
    (m₀ : Fin (M - 1)) (v : Fin (K m₀) → ℝ) (n : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ m₀.val + 1)
    (hnM' : n ≤ M) :
    Q.diagWeightedCLMUpTo e (Function.update dvec m₀ v) n hn1 hnM' =
      Q.diagWeightedCLMUpTo e dvec n hn1 hnM' := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · rfl
    · have hn_lt : n < M - 1 := by omega
      have hn1_pos : 1 ≤ n + 1 := by omega
      have hn_le : n + 1 ≤ m₀.val + 1 := by omega
      have hne : (⟨n, hn_lt⟩ : Fin (M - 1)) ≠ m₀ := fun h ↦ by
        have hval : n = m₀.val := congrArg Fin.val h
        omega
      rw [HilbertNN.diagWeightedCLMUpTo_add_two, HilbertNN.diagWeightedCLMUpTo_add_two]
      have hupd : Function.update dvec m₀ v ⟨n, hn_lt⟩ = dvec ⟨n, hn_lt⟩ :=
        Function.update_of_ne hne _ _
      simp_rw [hupd]
      rw [ih hn1_pos hn_le (Nat.le_of_succ_le hnM')]

private lemma diagWeightedCLMUpTo_affine {M : ℕ}
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (dvec : (m : Fin (M - 1)) → Fin (K m) → ℝ)
    (m₀ : Fin (M - 1)) (k₀ : Fin (K m₀)) (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    ∃ A B : H 0 →L[ℝ] H ⟨m, Nat.lt_succ_of_le hmM⟩,
      ∀ t : ℝ, Q.diagWeightedCLMUpTo e
        (Function.update dvec m₀ (Function.update (dvec m₀) k₀ t)) m hm1 hmM = A + t • B := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · refine ⟨(Q.layers ⟨0, hmM⟩).weight, 0, fun t ↦ ?_⟩
      ext x
      change (Q.layers ⟨0, hmM⟩).weight x =
        (Q.layers ⟨0, hmM⟩).weight x + t • (0 : H (⟨0, hmM⟩ : Fin M).succ)
      simp
    · have hm_lt : m < M - 1 := by omega
      have hm1_le : m + 1 ≤ M := Nat.le_of_succ_le hmM
      have hm1_pos : 1 ≤ m + 1 := by omega
      obtain ⟨A₀, B₀, hAB⟩ := ih hm1_pos hm1_le
      let m' : Fin (M - 1) := ⟨m, hm_lt⟩
      let W : H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ →L[ℝ] H ⟨m + 2, Nat.lt_succ_of_le hmM⟩ :=
        (Q.layers ⟨m + 1, hmM⟩).weight
      by_cases hm_eq : m' = m₀
      · let k₀' : Fin (K m') := Fin.cast (congrArg K hm_eq.symm) k₀
        have hm_val : m = m₀.val := congrArg Fin.val hm_eq
        have hupd : ∀ t : ℝ, Function.update dvec m₀ (Function.update (dvec m₀) k₀ t) m' =
            Function.update (dvec m') k₀' t := fun t ↦ by
          ext i
          dsimp [k₀']
          rcases hm_eq with rfl
          simp [Function.update_self]
        let D₀ : H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ →L[ℝ]
            H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ :=
          (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((euclidDiagCLM (Function.update (dvec m') k₀' 0)).comp
              (e m').toContinuousLinearEquiv.toContinuousLinearMap)
        let D₁ : H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ →L[ℝ]
            H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ :=
          (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((euclidDiagCLM (Pi.single k₀' (1 : ℝ))).comp
              (e m').toContinuousLinearEquiv.toContinuousLinearMap)
        have hD_eq : ∀ t : ℝ,
            (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
              ((euclidDiagCLM (Function.update (dvec m') k₀' t)).comp
                (e m').toContinuousLinearEquiv.toContinuousLinearMap) = D₀ + t • D₁ := fun t ↦ by
          rw [euclidDiagCLM_update]
          ext x
          simp [D₀, D₁]
        have hindep : ∀ t : ℝ, Q.diagWeightedCLMUpTo e
            (Function.update dvec m₀ (Function.update (dvec m₀) k₀ t))
            (m + 1) hm1_pos hm1_le =
            Q.diagWeightedCLMUpTo e dvec (m + 1) hm1_pos hm1_le := fun t ↦
          diagWeightedCLMUpTo_update_eq e Q dvec m₀ (Function.update (dvec m₀) k₀ t)
            (m + 1) hm1_pos (by omega) hm1_le
        let X := Q.diagWeightedCLMUpTo e dvec (m + 1) hm1_pos hm1_le
        refine ⟨W.comp (D₀.comp X), W.comp (D₁.comp X), fun t ↦ ?_⟩
        rw [HilbertNN.diagWeightedCLMUpTo_add_two]
        dsimp only
        rw [hupd t, hindep t, hD_eq t]
        ext x
        simp [W, X]
      · let D : H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ →L[ℝ] H ⟨m + 1, Nat.lt_succ_of_le hm1_le⟩ :=
          (e m').symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((euclidDiagCLM (dvec m')).comp (e m').toContinuousLinearEquiv.toContinuousLinearMap)
        refine ⟨W.comp (D.comp A₀), W.comp (D.comp B₀), fun t ↦ ?_⟩
        rw [HilbertNN.diagWeightedCLMUpTo_add_two]
        dsimp only
        have hupd : Function.update dvec m₀ (Function.update (dvec m₀) k₀ t) m' = dvec m' :=
          Function.update_of_ne hm_eq _ _
        rw [hupd, hAB t]
        ext x
        simp [W, D, m']

private lemma opNorm_diagWeightedCLM_le {M : ℕ} (hM : 1 ≤ M)
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (lo hi : Fin (M - 1) → ℝ)
    (hbound : ∀ Λ : (m : Fin (M - 1)) → Fin (K m) → ℝ,
      (∀ m k, Λ m k = lo m ∨ Λ m k = hi m) →
      ‖Q.diagWeightedCLM hM e Λ‖ ≤ 1)
    (D : (m : Fin (M - 1)) → Fin (K m) → ℝ)
    (hD : ∀ m k, D m k ∈ Set.Icc (lo m) (hi m)) :
    ‖Q.diagWeightedCLM hM e D‖ ≤ 1 := by
  classical
  let badSet : ((m : Fin (M - 1)) → Fin (K m) → ℝ) → Finset (Σ m : Fin (M - 1), Fin (K m)) :=
    fun f ↦ Finset.univ.filter fun p ↦ f p.1 p.2 ≠ lo p.1 ∧ f p.1 p.2 ≠ hi p.1
  suffices hmain : ∀ (n : ℕ) (f : (m : Fin (M - 1)) → Fin (K m) → ℝ),
      (badSet f).card ≤ n → (∀ m k, f m k ∈ Set.Icc (lo m) (hi m)) →
      ‖Q.diagWeightedCLM hM e f‖ ≤ 1 from
    hmain (badSet D).card D le_rfl hD
  intro n
  induction n with
  | zero =>
    intro f hcard hf
    have hempty : badSet f = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine hbound f fun m k ↦ ?_
    have hnot : (⟨m, k⟩ : Σ m : Fin (M - 1), Fin (K m)) ∉ badSet f := by
      rw [hempty]
      exact Finset.notMem_empty _
    simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot
    exact or_iff_not_imp_left.mpr hnot
  | succ n ih =>
    intro f hcard hf
    by_cases hempty : badSet f = ∅
    · refine hbound f fun m k ↦ ?_
      have hnot : (⟨m, k⟩ : Σ m : Fin (M - 1), Fin (K m)) ∉ badSet f := by
        rw [hempty]
        exact Finset.notMem_empty _
      simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot
      exact or_iff_not_imp_left.mpr hnot
    · obtain ⟨⟨m₀, k₀⟩, hp⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      let f_lo := Function.update f m₀ (Function.update (f m₀) k₀ (lo m₀))
      let f_hi := Function.update f m₀ (Function.update (f m₀) k₀ (hi m₀))
      have hsub_lo : badSet f_lo ⊆ (badSet f).erase ⟨m₀, k₀⟩ := by
        intro q hq
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq
          subst heq
          simp [f_lo] at hq
        · simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hqm : q.1 = m₀
          · cases q with
            | mk qm qk =>
              dsimp only at hqm
              subst hqm
              have hqk : qk ≠ k₀ := fun h ↦ by subst h; simp [f_lo] at hq
              simpa [f_lo, hqk] using hq
          · simpa [f_lo, hqm] using hq
      have hsub_hi : badSet f_hi ⊆ (badSet f).erase ⟨m₀, k₀⟩ := by
        intro q hq
        simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · intro heq
          subst heq
          simp [f_hi] at hq
        · simp only [badSet, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hqm : q.1 = m₀
          · cases q with
            | mk qm qk =>
              dsimp only at hqm
              subst hqm
              have hqk : qk ≠ k₀ := fun h ↦ by subst h; simp [f_hi] at hq
              simpa [f_hi, hqk] using hq
          · simpa [f_hi, hqm] using hq
      have hcard_lo : (badSet f_lo).card ≤ n := by
        have := (Finset.card_le_card hsub_lo).trans_eq (Finset.card_erase_of_mem hp)
        omega
      have hcard_hi : (badSet f_hi).card ≤ n := by
        have := (Finset.card_le_card hsub_hi).trans_eq (Finset.card_erase_of_mem hp)
        omega
      have hlohi : lo m₀ ≤ hi m₀ := (hf m₀ k₀).1.trans (hf m₀ k₀).2
      have hf_lo : ∀ m k, f_lo m k ∈ Set.Icc (lo m) (hi m) := fun m k ↦ by
        by_cases hm : m = m₀
        · subst hm
          by_cases hk : k = k₀
          · subst hk
            simp [f_lo, hlohi]
          · simpa [f_lo, hk] using hf m k
        · simpa [f_lo, hm] using hf m k
      have hf_hi : ∀ m k, f_hi m k ∈ Set.Icc (lo m) (hi m) := fun m k ↦ by
        by_cases hm : m = m₀
        · subst hm
          by_cases hk : k = k₀
          · subst hk
            simp [f_hi, hlohi]
          · simpa [f_hi, hk] using hf m k
        · simpa [f_hi, hm] using hf m k
      have hnorm_lo : ‖Q.diagWeightedCLM hM e f_lo‖ ≤ 1 := ih f_lo hcard_lo hf_lo
      have hnorm_hi : ‖Q.diagWeightedCLM hM e f_hi‖ ≤ 1 := ih f_hi hcard_hi hf_hi
      obtain ⟨A, B, hAB⟩ := diagWeightedCLMUpTo_affine e Q f m₀ k₀ M hM le_rfl
      have hf_eq : f = Function.update f m₀ (Function.update (f m₀) k₀ (f m₀ k₀)) := by
        ext m k
        by_cases hm : m = m₀
        · subst hm
          by_cases hk : k = k₀
          · subst hk
            simp only [Function.update_self]
          · simp
        · simp [hm]
      have hle_max : ‖Q.diagWeightedCLM hM e f‖ ≤
          max ‖Q.diagWeightedCLM hM e f_lo‖ ‖Q.diagWeightedCLM hM e f_hi‖ := by
        simp only [HilbertNN.diagWeightedCLM]
        conv_lhs => rw [hf_eq, hAB (f m₀ k₀)]
        rw [hAB (lo m₀), hAB (hi m₀)]
        exact opNorm_affine_le_max_endpoints A B (hf m₀ k₀)
      exact hle_max.trans (max_le hnorm_lo hnorm_hi)

/-- **Separable activation sign-matrix nonexpansiveness criterion**:
for an $M$-layer network ($M \ge 1$) with interior spaces isometric to $\mathbb{R}^{K_m}$,
$\alpha_m$-averaged activations ($\alpha_m \in [0, 1]$, separable on interior layers), and
$\|W_M \Lambda_{M-1} \cdots \Lambda_1 W_1\| \le 1$ for every choice of diagonal sign matrices
$\Lambda_m$ with entries in $\{1 - 2\alpha_m, 1\}$, the network is $1$-Lipschitz. -/
theorem HilbertNN.lipschitzWith_one_of_separable_signDiag {M : ℕ} (hM : 1 ≤ M)
    {K : Fin (M - 1) → ℕ} {H : Fin (M + 1) → Type*}
    [∀ m, NormedAddCommGroup (H m)] [∀ m, InnerProductSpace ℝ (H m)]
    (e : (m : Fin (M - 1)) → H ⟨m + 1, by omega⟩ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (K m)))
    (Q : HilbertNN M H) (α : Fin M → ℝ)
    (hact : ∀ m : Fin M, IsNonexpansiveAveraged (α m) (Q.layers m).activation)
    (hsep : ∀ m : Fin (M - 1), ∃ ρ : Fin (K m) → ℝ → ℝ, ∀ z k,
      (e m ((Q.layers ⟨m, by omega⟩).activation ((e m).symm z))) k = ρ k (z k))
    (hbound : ∀ Λ : (m : Fin (M - 1)) → Fin (K m) → ℝ,
      (∀ m k, Λ m k = 1 - 2 * α ⟨m, by omega⟩ ∨ Λ m k = 1) →
      ‖Q.diagWeightedCLM hM e Λ‖ ≤ 1) :
    LipschitzWith 1 Q.eval := by
  have hprefix : ∀ (m : ℕ) (hm : m + 1 ≤ M) (x y : H 0),
      ∃ dvec : (i : Fin (M - 1)) → Fin (K i) → ℝ,
        (∀ i k, dvec i k ∈ Set.Icc (1 - 2 * α ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) 1) ∧
        (Q.layers ⟨m, hm⟩).weight (Q.evalUpTo m (Nat.le_of_succ_le hm) x) -
          (Q.layers ⟨m, hm⟩).weight (Q.evalUpTo m (Nat.le_of_succ_le hm) y) =
          Q.diagWeightedCLMUpTo e dvec (m + 1) (Nat.succ_pos m) hm (x - y) := by
    intro m
    induction m with
    | zero =>
      intro hm x y
      refine ⟨fun _ _ ↦ 1, fun i _ ↦ ?_, ?_⟩
      · have hα := (hact ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩).1
        exact ⟨by linarith [hα.1], le_rfl⟩
      · rw [HilbertNN.diagWeightedCLMUpTo_one]
        exact (map_sub (Q.layers ⟨0, hm⟩).weight x y).symm
    | succ m ih =>
      intro hm x y
      have hm_lt : m < M - 1 := by omega
      have hm_lt_M : m < M := Nat.lt_of_succ_lt hm
      have hm1_le : m + 1 ≤ M := Nat.le_of_succ_le hm
      obtain ⟨dvec₀, hdvec₀, hprev⟩ := ih hm1_le x y
      let m' : Fin (M - 1) := ⟨m, hm_lt⟩
      let R_euclid : EuclideanSpace ℝ (Fin (K m')) → EuclideanSpace ℝ (Fin (K m')) :=
        fun z ↦ e m' ((Q.layers ⟨m, hm_lt_M⟩).activation ((e m').symm z))
      have hR_avg : IsNonexpansiveAveraged (α ⟨m, hm_lt_M⟩) R_euclid := by
        rcases hact ⟨m, hm_lt_M⟩ with ⟨hα, N, hN, hRN⟩
        refine ⟨hα, fun z ↦ e m' (N ((e m').symm z)), ?_, fun z ↦ ?_⟩
        · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
          have h1 := hN.dist_le_mul ((e m').symm z₁) ((e m').symm z₂)
          simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub,
            LinearIsometryEquiv.norm_map] at h1 ⊢
          exact h1
        · simp [R_euclid, hRN]
      let u := (Q.layers ⟨m, hm_lt_M⟩).weight (Q.evalUpTo m (Nat.le_of_succ_le hm1_le) x) +
        (Q.layers ⟨m, hm_lt_M⟩).bias
      let v := (Q.layers ⟨m, hm_lt_M⟩).weight (Q.evalUpTo m (Nat.le_of_succ_le hm1_le) y) +
        (Q.layers ⟨m, hm_lt_M⟩).bias
      obtain ⟨d_m, hd_m, hdiag_eq⟩ := exists_diag_sub_eq_of_separable_isNonexpansiveAveraged
        hR_avg (hsep m') (e m' u) (e m' v)
      refine ⟨Function.update dvec₀ m' d_m, fun i k ↦ ?_, ?_⟩
      · by_cases him : i = m'
        · subst him
          simpa using hd_m k
        · simpa [him] using hdvec₀ i k
      · have huv_eq : e m' u - e m' v =
            e m' (Q.diagWeightedCLMUpTo e dvec₀ (m + 1) (Nat.succ_pos m) hm1_le (x - y)) := by
          rw [← map_sub, ← hprev]
          congr 1
          simp only [u, v, add_sub_add_right_eq_sub]
        have hact_sub : (Q.layers ⟨m, hm_lt_M⟩).activation u -
            (Q.layers ⟨m, hm_lt_M⟩).activation v =
            (e m').symm (euclidDiagCLM d_m (e m' (Q.diagWeightedCLMUpTo e dvec₀ (m + 1)
              (Nat.succ_pos m) hm1_le (x - y)))) := by
          rw [← huv_eq, ← hdiag_eq]
          simp [R_euclid]
        have hindep : Q.diagWeightedCLMUpTo e (Function.update dvec₀ m' d_m) (m + 1)
            (Nat.succ_pos m) hm1_le =
            Q.diagWeightedCLMUpTo e dvec₀ (m + 1) (Nat.succ_pos m) hm1_le :=
          diagWeightedCLMUpTo_update_eq e Q dvec₀ m' d_m (m + 1) (Nat.succ_pos m) le_rfl hm1_le
        rw [HilbertNN.diagWeightedCLMUpTo_add_two]
        dsimp only
        rw [Function.update_self, hindep]
        change (Q.layers ⟨m + 1, hm⟩).weight ((Q.layers ⟨m, hm_lt_M⟩).activation u) -
            (Q.layers ⟨m + 1, hm⟩).weight ((Q.layers ⟨m, hm_lt_M⟩).activation v) =
          (Q.layers ⟨m + 1, hm⟩).weight ((e m').symm (euclidDiagCLM d_m (e m'
            (Q.diagWeightedCLMUpTo e dvec₀ (m + 1) (Nat.succ_pos m) hm1_le (x - y)))))
        rw [← map_sub, hact_sub]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  obtain ⟨m', rfl⟩ : ∃ m', M = m' + 1 := ⟨M - 1, (Nat.sub_add_cancel hM).symm⟩
  have hlastLip : LipschitzWith 1 (Q.layers ⟨m', Nat.lt_succ_self m'⟩).activation :=
    (hact ⟨m', Nat.lt_succ_self m'⟩).lipschitzWith_one
  obtain ⟨dvec, hdvec, hpre⟩ := hprefix m' le_rfl x y
  have hnorm_op : ‖Q.diagWeightedCLM hM e dvec‖ ≤ 1 :=
    opNorm_diagWeightedCLM_le hM e Q (fun m ↦ 1 - 2 * α ⟨m, by omega⟩) (fun _ ↦ 1)
      hbound dvec (fun i k ↦ by simpa using hdvec i k)
  calc ‖Q.eval x - Q.eval y‖
      = ‖(Q.layers ⟨m', Nat.lt_succ_self m'⟩).activation
            ((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') x) +
              (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias) -
          (Q.layers ⟨m', Nat.lt_succ_self m'⟩).activation
            ((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') y) +
              (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias)‖ := rfl
    _ ≤ ‖((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') x) +
            (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias) -
          ((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') y) +
            (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias)‖ := by
        simpa [dist_eq_norm] using hlastLip.dist_le_mul
          ((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') x) +
            (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias)
          ((Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') y) +
            (Q.layers ⟨m', Nat.lt_succ_self m'⟩).bias)
    _ = ‖(Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') x) -
          (Q.layers ⟨m', Nat.lt_succ_self m'⟩).weight (Q.evalUpTo m' (Nat.le_succ m') y)‖ := by
        rw [add_sub_add_right_eq_sub]
    _ = ‖Q.diagWeightedCLM hM e dvec (x - y)‖ := by
        rw [HilbertNN.diagWeightedCLM, hpre]
    _ ≤ ‖Q.diagWeightedCLM hM e dvec‖ * ‖x - y‖ :=
        (Q.diagWeightedCLM hM e dvec).le_opNorm (x - y)
    _ ≤ 1 * ‖x - y‖ := mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _)
    _ = ‖x - y‖ := one_mul _

/-- Bounded linear operator on `EuclideanSpace` induced by a matrix `W : Matrix (Fin r) (Fin c) ℝ`.
-/
noncomputable def matrixToEuclideanCLM {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ) :
    EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap.comp
    (W.mulVecLin.comp (WithLp.linearEquiv 2 ℝ (Fin c → ℝ)).toLinearMap)).toContinuousLinearMap

@[simp]
theorem matrixToEuclideanCLM_apply {r c : ℕ} (W : Matrix (Fin r) (Fin c) ℝ)
    (x : EuclideanSpace ℝ (Fin c)) (i : Fin r) :
    matrixToEuclideanCLM W x i = ∑ j : Fin c, W i j * x j :=
  rfl

private lemma opNorm_matrixToEuclideanCLM_le_of_abs_le {r c : ℕ}
    (A B : Matrix (Fin r) (Fin c) ℝ) (hAB : ∀ i j, |A i j| ≤ B i j) :
    ‖matrixToEuclideanCLM A‖ ≤ ‖matrixToEuclideanCLM B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (matrixToEuclideanCLM A) (norm_nonneg _) fun x ↦ ?_
  let xabs : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (fun j ↦ |x j|)
  have hxabs_norm : ‖xabs‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [xabs]
  have hcoord : ∀ i : Fin r, ‖(matrixToEuclideanCLM A x) i‖ ^ 2 ≤
      ‖(matrixToEuclideanCLM B xabs) i‖ ^ 2 := fun i ↦ by
    simp only [Real.norm_eq_abs, sq_abs, matrixToEuclideanCLM_apply, xabs]
    have h1 : |∑ j : Fin c, A i j * x j| ≤ ∑ j : Fin c, B i j * |x j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
    have h2 : 0 ≤ ∑ j : Fin c, B i j * |x j| :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg ((abs_nonneg (A i j)).trans (hAB i j)) (abs_nonneg _)
    rw [← abs_of_nonneg h2] at h1
    exact sq_le_sq.mpr h1
  have hsq : ‖matrixToEuclideanCLM A x‖ ^ 2 ≤ ‖matrixToEuclideanCLM B xabs‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun i _ ↦ hcoord i
  have hle : ‖matrixToEuclideanCLM A x‖ ≤ ‖matrixToEuclideanCLM B xabs‖ :=
    le_of_sq_le_sq hsq (norm_nonneg _)
  exact hle.trans ((matrixToEuclideanCLM B).le_opNorm xabs |>.trans_eq (by rw [hxabs_norm]))

private lemma matrixToEuclideanCLM_mul_diag_mul {p q s : ℕ}
    (W : Matrix (Fin p) (Fin q) ℝ) (d : Fin q → ℝ) (A : Matrix (Fin q) (Fin s) ℝ)
    (x : EuclideanSpace ℝ (Fin s)) (i : Fin p) :
    ∑ r, W i r * (d r * ∑ j, A r j * x j) =
      matrixToEuclideanCLM ((W * Matrix.diagonal d) * A) x i := by
  simp only [matrixToEuclideanCLM_apply, Matrix.mul_apply, Matrix.diagonal_apply]
  have hdiag : ∀ l : Fin q,
      (∑ r : Fin q, W i r * if r = l then d r else 0) = W i l * d l := fun l ↦ by
    rw [Finset.sum_eq_single l]
    · simp
    · intro r _ hrl; simp [hrl]
    · intro hl; exact (hl (Finset.mem_univ l)).elim
  simp_rw [hdiag, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Nonnegative-weight matrix nonexpansiveness criterion**:
for an $M$-layer Euclidean network ($M \ge 1$) with nonnegative weight matrices $W_m \ge 0$,
$\alpha_m$-averaged activations ($\alpha_m \in [0, 1]$, separable on interior layers), and
$\|W_M \cdots W_1\| \le 1$, the network is $1$-Lipschitz. -/
theorem HilbertNN.lipschitzWith_one_of_nonneg_weights {M : ℕ} (hM : 1 ≤ M)
    {K : Fin (M + 1) → ℕ}
    (W : (m : Fin M) → Matrix (Fin (K m.succ)) (Fin (K m.castSucc)) ℝ)
    (hW_nonneg : ∀ m i j, 0 ≤ W m i j)
    (b : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)))
    (R : (m : Fin M) → EuclideanSpace ℝ (Fin (K m.succ)) → EuclideanSpace ℝ (Fin (K m.succ)))
    (α : Fin M → ℝ)
    (hact : ∀ m : Fin M, IsNonexpansiveAveraged (α m) (R m))
    (hsep : ∀ m : Fin (M - 1),
      ∃ ρ : Fin (K (⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ : Fin M).succ) → ℝ → ℝ,
        ∀ z k, R ⟨m.val, Nat.lt_of_lt_pred m.isLt⟩ z k = ρ k (z k))
    (hprod : ‖(⟨fun m ↦ ⟨matrixToEuclideanCLM (W m), b m, R m⟩⟩ :
      HilbertNN M (fun m ↦ EuclideanSpace ℝ (Fin (K m)))).diagWeightedCLM hM
        (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ _ ↦ 1)‖ ≤ 1) :
    LipschitzWith 1
      (⟨fun m ↦ ⟨matrixToEuclideanCLM (W m), b m, R m⟩⟩ :
        HilbertNN M (fun m ↦ EuclideanSpace ℝ (Fin (K m)))).eval := by
  let Q : HilbertNN M (fun m ↦ EuclideanSpace ℝ (Fin (K m))) :=
    ⟨fun m ↦ ⟨matrixToEuclideanCLM (W m), b m, R m⟩⟩
  refine Q.lipschitzWith_one_of_separable_signDiag hM (fun _ ↦ LinearIsometryEquiv.refl ℝ _)
    α hact ?_ fun Λ hΛ ↦ ?_
  · intro m
    obtain ⟨ρ, hρ⟩ := hsep m
    exact ⟨ρ, fun z k ↦ hρ z k⟩
  · have hmatrix : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmM : m ≤ M),
        ∃ A B : Matrix (Fin (K ⟨m, Nat.lt_succ_of_le hmM⟩)) (Fin (K 0)) ℝ,
          Q.diagWeightedCLMUpTo (fun _ ↦ LinearIsometryEquiv.refl ℝ _) Λ m hm1 hmM =
            matrixToEuclideanCLM A ∧
          Q.diagWeightedCLMUpTo (fun _ ↦ LinearIsometryEquiv.refl ℝ _) (fun _ _ ↦ 1) m hm1 hmM =
            matrixToEuclideanCLM B ∧
          ∀ i j, |A i j| ≤ B i j := by
      intro m
      induction m with
      | zero => omega
      | succ m ih =>
        intro _ hmM
        rcases m with _ | m
        · refine ⟨W ⟨0, hmM⟩, W ⟨0, hmM⟩, rfl, rfl, fun i j ↦ ?_⟩
          rw [abs_of_nonneg (hW_nonneg ⟨0, hmM⟩ i j)]
        · have hm_lt : m < M - 1 := by omega
          have hm1_le : m + 1 ≤ M := Nat.le_of_succ_le hmM
          have hm1_pos : 1 ≤ m + 1 := by omega
          obtain ⟨A₀, B₀, hA₀, hB₀, hAB₀⟩ := ih hm1_pos hm1_le
          let idxMid : Fin (M + 1) := (⟨m + 1, hmM⟩ : Fin M).castSucc
          let A₀' : Matrix (Fin (K idxMid)) (Fin (K 0)) ℝ := A₀
          let B₀' : Matrix (Fin (K idxMid)) (Fin (K 0)) ℝ := B₀
          let d_Λ : Fin (K idxMid) → ℝ := Λ ⟨m, hm_lt⟩
          refine ⟨(W ⟨m + 1, hmM⟩ * Matrix.diagonal d_Λ) * A₀',
              W ⟨m + 1, hmM⟩ * B₀', ?_, ?_, ?_⟩
          · rw [HilbertNN.diagWeightedCLMUpTo_add_two]
            dsimp only
            rw [hA₀]
            ext x i
            change ∑ r, W ⟨m + 1, hmM⟩ i r * (d_Λ r * ∑ j, A₀' r j * x j) =
              matrixToEuclideanCLM ((W ⟨m + 1, hmM⟩ * Matrix.diagonal d_Λ) * A₀') x i
            exact matrixToEuclideanCLM_mul_diag_mul (W ⟨m + 1, hmM⟩) d_Λ A₀' x i
          · rw [HilbertNN.diagWeightedCLMUpTo_add_two]
            dsimp only
            rw [hB₀]
            ext x i
            have h1 : (W ⟨m + 1, hmM⟩ * Matrix.diagonal (fun _ : Fin (K idxMid) ↦ (1 : ℝ))) * B₀' =
                W ⟨m + 1, hmM⟩ * B₀' := by
              rw [Matrix.diagonal_one, Matrix.mul_one]
            rw [← h1]
            change ∑ r, W ⟨m + 1, hmM⟩ i r * ((1 : ℝ) * ∑ j, B₀' r j * x j) =
              matrixToEuclideanCLM ((W ⟨m + 1, hmM⟩ *
                Matrix.diagonal (fun _ : Fin (K idxMid) ↦ (1 : ℝ))) * B₀') x i
            exact matrixToEuclideanCLM_mul_diag_mul (W ⟨m + 1, hmM⟩) (fun _ ↦ 1) B₀' x i
          · intro i j
            have hΛ_abs : ∀ k, |d_Λ k| ≤ 1 := fun k ↦ by
              have hm_ltM : m < M := by omega
              have hα := (hact ⟨m, hm_ltM⟩).1
              rcases hΛ ⟨m, hm_lt⟩ k with hk | hk
              · rw [show d_Λ k = Λ ⟨m, hm_lt⟩ k from rfl, hk]
                exact abs_le.mpr ⟨by linarith [hα.2], by linarith [hα.1]⟩
              · rw [show d_Λ k = Λ ⟨m, hm_lt⟩ k from rfl, hk]
                simp
            simp only [Matrix.mul_apply, Matrix.diagonal_apply]
            calc |∑ l, (∑ r, W ⟨m + 1, hmM⟩ i r * if r = l then d_Λ r else 0) * A₀ l j|
                = |∑ l, W ⟨m + 1, hmM⟩ i l * d_Λ l * A₀ l j| := by
                  congr 1
                  refine Finset.sum_congr rfl fun l _ ↦ ?_
                  rw [Finset.sum_eq_single l]
                  · simp
                  · intro r _ hrl; simp [hrl]
                  · intro hl; exact (hl (Finset.mem_univ l)).elim
              _ ≤ ∑ l, |W ⟨m + 1, hmM⟩ i l * d_Λ l * A₀ l j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ l, W ⟨m + 1, hmM⟩ i l * B₀ l j := by
                  refine Finset.sum_le_sum fun l _ ↦ ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg (hW_nonneg ⟨m + 1, hmM⟩ i l)]
                  have hmul1 : W ⟨m + 1, hmM⟩ i l * |d_Λ l| ≤ W ⟨m + 1, hmM⟩ i l * 1 :=
                    mul_le_mul_of_nonneg_left (hΛ_abs l) (hW_nonneg ⟨m + 1, hmM⟩ i l)
                  calc W ⟨m + 1, hmM⟩ i l * |d_Λ l| * |A₀ l j|
                      ≤ W ⟨m + 1, hmM⟩ i l * 1 * B₀ l j :=
                        mul_le_mul hmul1 (hAB₀ l j) (abs_nonneg _)
                          (mul_nonneg (hW_nonneg ⟨m + 1, hmM⟩ i l) zero_le_one)
                    _ = W ⟨m + 1, hmM⟩ i l * B₀ l j := by ring
    obtain ⟨A, B, hA, hB, hAB⟩ := hmatrix M hM le_rfl
    rw [HilbertNN.diagWeightedCLM, hA]
    rw [HilbertNN.diagWeightedCLM, hB] at hprod
    exact (opNorm_matrixToEuclideanCLM_le_of_abs_le A B hAB).trans hprod

end NonexpansiveCriteria

end NeuralNetwork
