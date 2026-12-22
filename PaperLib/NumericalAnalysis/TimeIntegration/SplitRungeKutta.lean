module

public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta

/-!
# Split Mixed-Precision Runge–Kutta Methods

Additive high- and low-precision splitting of Runge–Kutta Butcher matrices
$A = A^{\mathrm{high}} + A^{\mathrm{low}}$ (`SplitButcherTableau`), module-level split stage
equations, Banach contraction well-posedness (`splitStages`, `splitStep`), Grant-type
$\mathcal{O}(\varepsilon h^2)$ perturbation bounds without differentiability of
$f_{\mathrm{pert}} - f$, $\mathcal{O}(\varepsilon |h|^3)$ perturbation amplification under the
quadrature-stage decoupling condition $b_i \, a^{\mathrm{low}}_{ij} = 0$, and concrete two-stage
separation witnesses.

## Main declarations

- `SplitButcherTableau`, `SplitButcherTableau.toButcherTableau`,
  `SplitButcherTableau.highRowSumNorm`, `SplitButcherTableau.lowRowSumNorm`,
  `SplitButcherTableau.rowSumNorm_toButcherTableau_le`: split Butcher tableau structure,
  combined classical Butcher tableau, componentwise $\ell^\infty$ row-sum norms, and triangle
  inequality.
- `SplitButcherTableau.splitStageMap`, `SplitButcherTableau.IsSplitStageSolution`,
  `SplitButcherTableau.splitStageMap_self`, `SplitButcherTableau.isSplitStageSolution_self_iff`:
  split stage fixed-point map over arbitrary real modules and agreement at
  $f_{\mathrm{pert}} = f$.
- `SplitButcherTableau.contractingWith_splitStageMap`, `SplitButcherTableau.splitStages`,
  `SplitButcherTableau.isSplitStageSolution_splitStages`,
  `SplitButcherTableau.eq_splitStages_of_isSplitStageSolution`,
  `SplitButcherTableau.existsUnique_isSplitStageSolution`, `SplitButcherTableau.splitStages_self`,
  `SplitButcherTableau.splitStep`, `SplitButcherTableau.splitStep_self`,
  `SplitButcherTableau.splitStep_eq_perturbedStep_of_highMatrix_eq_zero`: Banach-space contraction
  solvability and consistency with `ButcherTableau.rkStep` and `ButcherTableau.perturbedStep`.
- `SplitButcherTableau.norm_isSplitStageSolution_sub_le`,
  `SplitButcherTableau.norm_stageOut_isSplitStageSolution_sub_le`,
  `SplitButcherTableau.norm_splitStages_sub_stages_le`,
  `SplitButcherTableau.norm_splitStep_sub_rkStep_le`,
  `SplitButcherTableau.norm_splitStep_local_error_le`: general Grant-type
  $\mathcal{O}(\varepsilon h^2)$ perturbation and
  $\mathcal{O}(|h|^{p+1}) + \mathcal{O}(\varepsilon h^2)$ local truncation error estimates.
- `SplitButcherTableau.norm_isSplitStageSolution_apply_sub_le_of_weight_ne_zero`,
  `SplitButcherTableau.norm_stageOut_isSplitStageSolution_sub_le_order_three`,
  `SplitButcherTableau.norm_splitStages_apply_sub_le_of_weight_ne_zero`,
  `SplitButcherTableau.norm_splitStep_sub_rkStep_order_three_le`,
  `SplitButcherTableau.norm_splitStep_local_error_order_three_le`:
  $\mathcal{O}(\varepsilon h^2)$ weighted-stage bound and $\mathcal{O}(\varepsilon |h|^3)$ step
  perturbation and local truncation error estimates under $b_i \, a^{\mathrm{low}}_{ij} = 0$.
- `decoupledMidpointSplitTableau`, `decoupledMidpointSplitTableau_decoupled`,
  `norm_decoupledMidpointSplitTableau_splitStep_sub_rkStep_le`,
  `decoupledMidpointSplitTableau_splitStep_sub_rkStep_cubic_witness`,
  `coupledMidpointSplitTableau`, `not_coupledMidpointSplitTableau_decoupled`,
  `exists_coupledMidpointSplitTableau_quadratic_lower_bound`,
  `exists_splitStep_decoupled_vs_coupled_witness`: concrete two-stage positive (cubic) and
  negative (strictly quadratic) witnesses.

## References

* Ivo Dravins, Marcel Koch, Victoria Griehl, Katharina Kormann, *Performance evaluation of
  mixed-precision Runge-Kutta methods for the solution of partial differential equations*,
  arXiv:2412.16638 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Split Butcher Tableaus and Row-Sum Norms -/

/-- An `s`-stage split mixed-precision Runge–Kutta Butcher tableau `(A^{(h)}, A^{(ε)}, b, c)`
decomposing the stage matrix additively into a high-precision part `highMatrix` and a
low-precision part `lowMatrix`. -/
@[ext]
structure SplitButcherTableau (s : ℕ) where
  /-- The `s × s` high-precision stage coefficient matrix `A^{(h)} = (a^{(h)}_{ij})`. -/
  highMatrix : Matrix (Fin s) (Fin s) ℝ
  /-- The `s × s` low-precision stage coefficient matrix `A^{(ε)} = (a^{(ε)}_{ij})`. -/
  lowMatrix : Matrix (Fin s) (Fin s) ℝ
  /-- The `s`-component quadrature weight vector `b = (b_i)`. -/
  weights : Fin s → ℝ
  /-- The `s`-component stage abscissa (node) vector `c = (c_i)`. -/
  nodes : Fin s → ℝ

namespace SplitButcherTableau

section StructureAndNorms
variable {s : ℕ}

/-- The combined classical `s`-stage Butcher tableau `(A^{(h)} + A^{(ε)}, b, c)` associated with
a split Butcher tableau `T`. -/
def toButcherTableau (T : SplitButcherTableau s) : ButcherTableau s :=
  ⟨T.highMatrix + T.lowMatrix, T.weights, T.nodes⟩

/-- Definitional unfolding of `SplitButcherTableau.toButcherTableau`. -/
lemma toButcherTableau_def (T : SplitButcherTableau s) :
    T.toButcherTableau = ⟨T.highMatrix + T.lowMatrix, T.weights, T.nodes⟩ := rfl

/-- The coefficient matrix of `T.toButcherTableau` equals `T.highMatrix + T.lowMatrix`. -/
@[simp, grind =] lemma toButcherTableau_matrix (T : SplitButcherTableau s) :
    T.toButcherTableau.matrix = T.highMatrix + T.lowMatrix := rfl

/-- The quadrature weights of `T.toButcherTableau` equal `T.weights`. -/
@[simp, grind =] lemma toButcherTableau_weights (T : SplitButcherTableau s) :
    T.toButcherTableau.weights = T.weights := rfl

/-- The stage nodes of `T.toButcherTableau` equal `T.nodes`. -/
@[simp, grind =] lemma toButcherTableau_nodes (T : SplitButcherTableau s) :
    T.toButcherTableau.nodes = T.nodes := rfl

/-- The `ℓ^∞` row-sum norm `‖A^{(h)}‖_∞ = max_i ∑_j |a^{(h)}_{ij}|` (`0` when `s = 0`) of the
high-precision matrix `T.highMatrix`. -/
noncomputable def highRowSumNorm (T : SplitButcherTableau s) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.highMatrix i j‖₊)

/-- Definitional unfolding of `SplitButcherTableau.highRowSumNorm`. -/
lemma highRowSumNorm_def (T : SplitButcherTableau s) :
    T.highRowSumNorm =
      ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.highMatrix i j‖₊) := rfl

/-- The high-precision row-sum norm `T.highRowSumNorm` is non-negative. -/
theorem highRowSumNorm_nonneg (T : SplitButcherTableau s) : 0 ≤ T.highRowSumNorm :=
  NNReal.coe_nonneg _

/-- Every row's absolute entry sum of `T.highMatrix` is bounded above by `T.highRowSumNorm`. -/
theorem sum_abs_highMatrix_le_highRowSumNorm (T : SplitButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, |T.highMatrix i j|) ≤ T.highRowSumNorm := by
  have hsup : ((∑ j : Fin s, ‖T.highMatrix i j‖₊ : NNReal) : ℝ) ≤ T.highRowSumNorm :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.highMatrix k j‖₊)
        (Finset.mem_univ i))
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- When `T.highMatrix = 0`, `T.highRowSumNorm` vanishes. -/
theorem highRowSumNorm_eq_zero_of_eq_zero {T : SplitButcherTableau s} (h : T.highMatrix = 0) :
    T.highRowSumNorm = 0 := by
  simp [highRowSumNorm_def, h]

/-- The `ℓ^∞` row-sum norm `‖A^{(ε)}‖_∞ = max_i ∑_j |a^{(ε)}_{ij}|` (`0` when `s = 0`) of the
low-precision matrix `T.lowMatrix`. -/
noncomputable def lowRowSumNorm (T : SplitButcherTableau s) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.lowMatrix i j‖₊)

/-- Definitional unfolding of `SplitButcherTableau.lowRowSumNorm`. -/
lemma lowRowSumNorm_def (T : SplitButcherTableau s) :
    T.lowRowSumNorm =
      ↑(Finset.univ.sup fun i : Fin s ↦ ∑ j : Fin s, ‖T.lowMatrix i j‖₊) := rfl

/-- The low-precision row-sum norm `T.lowRowSumNorm` is non-negative. -/
theorem lowRowSumNorm_nonneg (T : SplitButcherTableau s) : 0 ≤ T.lowRowSumNorm :=
  NNReal.coe_nonneg _

/-- Every row's absolute entry sum of `T.lowMatrix` is bounded above by `T.lowRowSumNorm`. -/
theorem sum_abs_lowMatrix_le_lowRowSumNorm (T : SplitButcherTableau s) (i : Fin s) :
    (∑ j : Fin s, |T.lowMatrix i j|) ≤ T.lowRowSumNorm := by
  have hsup : ((∑ j : Fin s, ‖T.lowMatrix i j‖₊ : NNReal) : ℝ) ≤ T.lowRowSumNorm :=
    NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.lowMatrix k j‖₊)
        (Finset.mem_univ i))
  simpa [NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs] using hsup

/-- When `T.lowMatrix = 0`, `T.lowRowSumNorm` vanishes. -/
theorem lowRowSumNorm_eq_zero_of_eq_zero {T : SplitButcherTableau s} (h : T.lowMatrix = 0) :
    T.lowRowSumNorm = 0 := by
  simp [lowRowSumNorm_def, h]

/-- Triangle inequality for the combined `ℓ^∞` row-sum norm:
`T.toButcherTableau.rowSumNorm ≤ T.highRowSumNorm + T.lowRowSumNorm`. -/
theorem rowSumNorm_toButcherTableau_le (T : SplitButcherTableau s) :
    T.toButcherTableau.rowSumNorm ≤ T.highRowSumNorm + T.lowRowSumNorm := by
  rw [ButcherTableau.rowSumNorm_def, highRowSumNorm_def, lowRowSumNorm_def, ← NNReal.coe_add]
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
  calc
    ∑ j : Fin s, ‖T.toButcherTableau.matrix i j‖₊
        = ∑ j : Fin s, ‖T.highMatrix i j + T.lowMatrix i j‖₊ := by simp
    _ ≤ ∑ j : Fin s, (‖T.highMatrix i j‖₊ + ‖T.lowMatrix i j‖₊) :=
        Finset.sum_le_sum fun j _ ↦ nnNorm_add_le _ _
    _ = (∑ j : Fin s, ‖T.highMatrix i j‖₊) + (∑ j : Fin s, ‖T.lowMatrix i j‖₊) :=
        Finset.sum_add_distrib
    _ ≤ (Finset.univ.sup fun k : Fin s ↦ ∑ j : Fin s, ‖T.highMatrix k j‖₊) +
          (Finset.univ.sup fun k : Fin s ↦ ∑ j : Fin s, ‖T.lowMatrix k j‖₊) :=
        add_le_add
          (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.highMatrix k j‖₊)
            (Finset.mem_univ i))
          (Finset.le_sup (f := fun k : Fin s ↦ ∑ j : Fin s, ‖T.lowMatrix k j‖₊)
            (Finset.mem_univ i))

/-- Contraction-bound transfer from the split row-sum bound to the combined Butcher tableau. -/
theorem contraction_toButcherTableau_le (T : SplitButcherTableau s) {L θ h : ℝ} (hL : 0 ≤ L)
    (hh : |h| * (T.highRowSumNorm + T.lowRowSumNorm) * L ≤ θ) :
    |h| * T.toButcherTableau.rowSumNorm * L ≤ θ :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left T.rowSumNorm_toButcherTableau_le (abs_nonneg h)) hL).trans hh

/-- When `T.highMatrix = 0`, `T.toButcherTableau.rowSumNorm` equals `T.lowRowSumNorm`. -/
theorem rowSumNorm_toButcherTableau_eq_lowRowSumNorm {T : SplitButcherTableau s}
    (h : T.highMatrix = 0) : T.toButcherTableau.rowSumNorm = T.lowRowSumNorm := by
  simp [ButcherTableau.rowSumNorm_def, lowRowSumNorm_def, h]

/-- When `T.lowMatrix = 0`, `T.toButcherTableau.rowSumNorm` equals `T.highRowSumNorm`. -/
theorem rowSumNorm_toButcherTableau_eq_highRowSumNorm {T : SplitButcherTableau s}
    (h : T.lowMatrix = 0) : T.toButcherTableau.rowSumNorm = T.highRowSumNorm := by
  simp [ButcherTableau.rowSumNorm_def, highRowSumNorm_def, h]

end StructureAndNorms

/-! ### Split Stage Equations on Real Modules -/

section SplitStageEquations
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The split mixed-precision Runge–Kutta stage fixed-point map
`G^{split}_{T,f,f_pert,h,y₀} : (Fin s → E) → (Fin s → E)` evaluating `T.highMatrix` on `f` and
`T.lowMatrix` on `fPert`. -/
def splitStageMap (T : SplitButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) (i : Fin s) : E :=
  y₀ + h • ∑ j : Fin s, (T.highMatrix i j • f (Y j) + T.lowMatrix i j • fPert (Y j))

/-- Definitional unfolding of `SplitButcherTableau.splitStageMap`. -/
lemma splitStageMap_def (T : SplitButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.splitStageMap f fPert h y₀ Y = fun i ↦
      y₀ + h • ∑ j : Fin s, (T.highMatrix i j • f (Y j) + T.lowMatrix i j • fPert (Y j)) := rfl

/-- Componentwise evaluation of `SplitButcherTableau.splitStageMap` at stage `i : Fin s`. -/
@[simp, grind =] lemma splitStageMap_apply (T : SplitButcherTableau s) (f fPert : E → E) (h : ℝ)
    (y₀ : E) (Y : Fin s → E) (i : Fin s) :
    T.splitStageMap f fPert h y₀ Y i =
      y₀ + h • ∑ j : Fin s, (T.highMatrix i j • f (Y j) + T.lowMatrix i j • fPert (Y j)) := rfl

/-- A stage tuple `Y : Fin s → E` solves the split mixed-precision stage system at `(h, y₀)` if
`T.splitStageMap f fPert h y₀ Y = Y`. -/
def IsSplitStageSolution (T : SplitButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) : Prop :=
  T.splitStageMap f fPert h y₀ Y = Y

/-- Definitional equality unfolding `SplitButcherTableau.IsSplitStageSolution`. -/
lemma isSplitStageSolution_def (T : SplitButcherTableau s) (f fPert : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.IsSplitStageSolution f fPert h y₀ Y = (T.splitStageMap f fPert h y₀ Y = Y) := rfl

/-- Characterization of `SplitButcherTableau.IsSplitStageSolution` as a fixed point of
`splitStageMap`. -/
@[simp, grind =] lemma isSplitStageSolution_iff {T : SplitButcherTableau s} {f fPert : E → E}
    {h : ℝ} {y₀ : E} {Y : Fin s → E} :
    T.IsSplitStageSolution f fPert h y₀ Y ↔ T.splitStageMap f fPert h y₀ Y = Y := Iff.rfl

/-- Componentwise characterization of a split Runge–Kutta stage solution. -/
theorem isSplitStageSolution_iff_forall {T : SplitButcherTableau s} {f fPert : E → E} {h : ℝ}
    {y₀ : E} {Y : Fin s → E} :
    T.IsSplitStageSolution f fPert h y₀ Y ↔
      ∀ i : Fin s,
        y₀ + h • ∑ j : Fin s, (T.highMatrix i j • f (Y j) + T.lowMatrix i j • fPert (Y j)) =
          Y i :=
  funext_iff

/-- When the low-precision right-hand side matches `f`, `splitStageMap` reduces to
`T.toButcherTableau.stageMap`. -/
@[grind =] theorem splitStageMap_self (T : SplitButcherTableau s) (f : E → E) (h : ℝ) (y₀ : E)
    (Y : Fin s → E) :
    T.splitStageMap f f h y₀ Y = T.toButcherTableau.stageMap f h y₀ Y := by
  ext i
  rw [splitStageMap_apply, ButcherTableau.stageMap_apply, toButcherTableau_matrix]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.add_apply, add_smul]

/-- When `fPert = f`, split stage solutions coincide with classical stage solutions of
`T.toButcherTableau`. -/
theorem isSplitStageSolution_self_iff {T : SplitButcherTableau s} {f : E → E} {h : ℝ} {y₀ : E}
    {Y : Fin s → E} :
    T.IsSplitStageSolution f f h y₀ Y ↔ T.toButcherTableau.IsStageSolution f h y₀ Y := by
  rw [isSplitStageSolution_iff, ButcherTableau.isStageSolution_iff, splitStageMap_self]

/-- When `T.lowMatrix = 0`, `splitStageMap` reduces to `T.toButcherTableau.stageMap f`. -/
theorem splitStageMap_of_lowMatrix_eq_zero {T : SplitButcherTableau s} (hzero : T.lowMatrix = 0)
    (f fPert : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.splitStageMap f fPert h y₀ Y = T.toButcherTableau.stageMap f h y₀ Y := by
  ext i
  simp [splitStageMap_apply, hzero]

/-- When `T.highMatrix = 0`, `splitStageMap` reduces to `T.toButcherTableau.stageMap fPert`. -/
theorem splitStageMap_of_highMatrix_eq_zero {T : SplitButcherTableau s} (hzero : T.highMatrix = 0)
    (f fPert : E → E) (h : ℝ) (y₀ : E) (Y : Fin s → E) :
    T.splitStageMap f fPert h y₀ Y = T.toButcherTableau.stageMap fPert h y₀ Y := by
  ext i
  simp [splitStageMap_apply, hzero]

end SplitStageEquations

/-! ### Banach Contraction Solvability of Split Stage Systems -/

section SplitContractionSolvability
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_smul_sum_matrix_smul_le (M : Matrix (Fin s) (Fin s) ℝ) {v : Fin s → E}
    (h : ℝ) {C : ℝ} (hv : ∀ j : Fin s, ‖v j‖ ≤ C) (i : Fin s) :
    ‖h • ∑ j : Fin s, M i j • v j‖ ≤ |h| * (∑ j : Fin s, |M i j|) * C := by
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ j : Fin s, M i j • v j‖
        ≤ |h| * ∑ j : Fin s, ‖M i j • v j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ j : Fin s, |M i j| * ‖v j‖ := by simp [norm_smul]
    _ ≤ |h| * ∑ j : Fin s, |M i j| * C :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))
            (abs_nonneg h)
    _ = |h| * (∑ j : Fin s, |M i j|) * C := by rw [← Finset.sum_mul]; ring

private lemma norm_splitStageMap_sub_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L Lp θ h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hL : 0 ≤ L) (hLp : 0 ≤ Lp)
    (hh : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θ) (y₀ : E)
    (Y Z : Fin s → E) (i : Fin s) :
    ‖T.splitStageMap f fPert h y₀ Y i - T.splitStageMap f fPert h y₀ Z i‖ ≤ θ * ‖Y - Z‖ := by
  have hdiff :
      T.splitStageMap f fPert h y₀ Y i - T.splitStageMap f fPert h y₀ Z i =
        h • ∑ j : Fin s, T.highMatrix i j • (f (Y j) - f (Z j)) +
          h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y j) - fPert (Z j)) := by
    rw [splitStageMap_apply, splitStageMap_apply, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib,
      show (h • ∑ j : Fin s, T.highMatrix i j • (f (Y j) - f (Z j)) +
          h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y j) - fPert (Z j))) =
        h • ∑ j : Fin s, (T.highMatrix i j • (f (Y j) - f (Z j)) +
          T.lowMatrix i j • (fPert (Y j) - fPert (Z j))) by
        rw [← smul_add, ← Finset.sum_add_distrib]]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    module
  have hhigh := norm_smul_sum_matrix_smul_le T.highMatrix h
    (fun j ↦ (hf (Y j) (Z j)).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hL)) i
  have hlow := norm_smul_sum_matrix_smul_le T.lowMatrix h
    (fun j ↦ (hfPert (Y j) (Z j)).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y - Z) j) hLp)) i
  have hhigh_norm : |h| * (∑ j : Fin s, |T.highMatrix i j|) * (L * ‖Y - Z‖) ≤
      |h| * T.highRowSumNorm * (L * ‖Y - Z‖) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_highMatrix_le_highRowSumNorm i) (abs_nonneg h))
      (mul_nonneg hL (norm_nonneg _))
  have hlow_norm : |h| * (∑ j : Fin s, |T.lowMatrix i j|) * (Lp * ‖Y - Z‖) ≤
      |h| * T.lowRowSumNorm * (Lp * ‖Y - Z‖) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_lowMatrix_le_lowRowSumNorm i) (abs_nonneg h))
      (mul_nonneg hLp (norm_nonneg _))
  calc
    ‖T.splitStageMap f fPert h y₀ Y i - T.splitStageMap f fPert h y₀ Z i‖
        ≤ ‖h • ∑ j : Fin s, T.highMatrix i j • (f (Y j) - f (Z j))‖ +
            ‖h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y j) - fPert (Z j))‖ :=
          hdiff ▸ norm_add_le _ _
    _ ≤ |h| * T.highRowSumNorm * (L * ‖Y - Z‖) + |h| * T.lowRowSumNorm * (Lp * ‖Y - Z‖) :=
        add_le_add (hhigh.trans hhigh_norm) (hlow.trans hlow_norm)
    _ = (|h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp)) * ‖Y - Z‖ := by ring
    _ ≤ θ * ‖Y - Z‖ := mul_le_mul_of_nonneg_right hh (norm_nonneg _)

/-- Under `L`-Lipschitz continuity of `f` (`0 ≤ L`), `Lp`-Lipschitz continuity of `fPert`
(`0 ≤ Lp`), `θ ∈ [0, 1)`, and `|h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θ`,
`T.splitStageMap f fPert h y₀` is a `θ`-contraction on `Fin s → E` with the supremum norm. -/
theorem contractingWith_splitStageMap (T : SplitButcherTableau s) {f fPert : E → E}
    {L Lp θ h : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hL : 0 ≤ L) (hLp : 0 ≤ Lp)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θ)
    (y₀ : E) :
    ContractingWith ⟨θ, hθ.1⟩ (T.splitStageMap f fPert h y₀) := by
  refine ⟨by exact_mod_cast hθ.2, LipschitzWith.of_dist_le_mul fun Y Z ↦ ?_⟩
  change dist (T.splitStageMap f fPert h y₀ Y) (T.splitStageMap f fPert h y₀ Z) ≤ θ * dist Y Z
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ.1 (norm_nonneg _))).2 fun i ↦
    T.norm_splitStageMap_sub_le hf hfPert hL hLp hh y₀ Y Z i

section Complete
variable [CompleteSpace E] (T : SplitButcherTableau s) {f fPert : E → E} {L Lp θ h : ℝ}
  (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
  (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hL : 0 ≤ L) (hLp : 0 ≤ Lp)
  (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hh : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θ)

/-- The unique split Runge–Kutta stage tuple solving `T.splitStageMap f fPert h y₀ Y = Y` on a
Banach space `E` under `|h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θ < 1`. -/
noncomputable def splitStages (y₀ : E) : Fin s → E :=
  (T.contractingWith_splitStageMap hf hfPert hL hLp hθ hh y₀).fixedPoint
    (T.splitStageMap f fPert h y₀)

/-- Definitional unfolding of `SplitButcherTableau.splitStages`. -/
lemma splitStages_def (y₀ : E) :
    T.splitStages hf hfPert hL hLp hθ hh y₀ =
      (T.contractingWith_splitStageMap hf hfPert hL hLp hθ hh y₀).fixedPoint
        (T.splitStageMap f fPert h y₀) := rfl

/-- The contraction fixed point `T.splitStages` solves the split stage equation. -/
theorem isSplitStageSolution_splitStages (y₀ : E) :
    T.IsSplitStageSolution f fPert h y₀ (T.splitStages hf hfPert hL hLp hθ hh y₀) :=
  (T.contractingWith_splitStageMap hf hfPert hL hLp hθ hh y₀).fixedPoint_isFixedPt

/-- Fixed-point identity for `T.splitStages`. -/
@[simp, grind =] lemma splitStageMap_splitStages (y₀ : E) :
    T.splitStageMap f fPert h y₀ (T.splitStages hf hfPert hL hLp hθ hh y₀) =
      T.splitStages hf hfPert hL hLp hθ hh y₀ :=
  T.isSplitStageSolution_splitStages hf hfPert hL hLp hθ hh y₀

/-- Componentwise fixed-point equation satisfied by `T.splitStages`. -/
theorem splitStages_apply_eq (y₀ : E) (i : Fin s) :
    T.splitStages hf hfPert hL hLp hθ hh y₀ i =
      y₀ + h • ∑ j : Fin s,
        (T.highMatrix i j • f (T.splitStages hf hfPert hL hLp hθ hh y₀ j) +
          T.lowMatrix i j • fPert (T.splitStages hf hfPert hL hLp hθ hh y₀ j)) := by
  simpa [splitStageMap_apply] using
    (congrFun (T.splitStageMap_splitStages hf hfPert hL hLp hθ hh y₀) i).symm

/-- Uniqueness of split Runge–Kutta stage solutions under the contraction step-size bound. -/
theorem eq_splitStages_of_isSplitStageSolution {y₀ : E} {Y : Fin s → E}
    (hY : T.IsSplitStageSolution f fPert h y₀ Y) :
    Y = T.splitStages hf hfPert hL hLp hθ hh y₀ :=
  (T.contractingWith_splitStageMap hf hfPert hL hLp hθ hh y₀).fixedPoint_unique hY

include hf hfPert hL hLp hθ hh in
/-- Existence and uniqueness (`∃!`) of split Runge–Kutta stage solutions under the contraction
bound. -/
theorem existsUnique_isSplitStageSolution (y₀ : E) :
    ∃! Y : Fin s → E, T.IsSplitStageSolution f fPert h y₀ Y :=
  ⟨_, T.isSplitStageSolution_splitStages hf hfPert hL hLp hθ hh y₀,
    fun _ ↦ T.eq_splitStages_of_isSplitStageSolution hf hfPert hL hLp hθ hh⟩

/-- Lipschitz stability of `T.splitStages` with respect to the initial state `y₀`:
`‖splitStages u - splitStages v‖ ≤ (1 - θ)⁻¹ * ‖u - v‖`. -/
theorem norm_splitStages_sub_le (u v : E) :
    ‖T.splitStages hf hfPert hL hLp hθ hh u - T.splitStages hf hfPert hL hLp hθ hh v‖ ≤
      (1 - θ)⁻¹ * ‖u - v‖ := by
  let Y := T.splitStages hf hfPert hL hLp hθ hh u
  let Z := T.splitStages hf hfPert hL hLp hθ hh v
  have hcomp : ∀ i : Fin s, ‖Y i - Z i‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ := fun i ↦ by
    have hYi : Y i = T.splitStageMap f fPert h u Y i :=
      (congrFun (T.splitStageMap_splitStages hf hfPert hL hLp hθ hh u) i).symm
    have hZi : Z i = T.splitStageMap f fPert h v Z i :=
      (congrFun (T.splitStageMap_splitStages hf hfPert hL hLp hθ hh v) i).symm
    have hsplit : T.splitStageMap f fPert h u Y i - T.splitStageMap f fPert h v Z i =
        (u - v) + (T.splitStageMap f fPert h v Y i - T.splitStageMap f fPert h v Z i) := by
      simp [splitStageMap_apply]; abel
    rw [hYi, hZi, hsplit]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (T.norm_splitStageMap_sub_le hf hfPert hL hLp hh v Y Z i))
  have hsup : ‖Y - Z‖ ≤ ‖u - v‖ + θ * ‖Y - Z‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (mul_nonneg hθ.1 (norm_nonneg _)))).2
      hcomp
  rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hθ.2)]; linarith

/-- When `fPert = f`, `T.splitStages` coincides with `T.toButcherTableau.stages`. -/
theorem splitStages_self {f : E → E} {L θ θrk h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθrk : θrk ∈ Set.Ico (0 : ℝ) 1)
    (hhs : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * L) ≤ θ)
    (hhrk : |h| * T.toButcherTableau.rowSumNorm * L ≤ θrk) (y₀ : E) :
    T.splitStages hf hf hL hL hθ hhs y₀ = T.toButcherTableau.stages hf hL hθrk hhrk y₀ :=
  (T.eq_splitStages_of_isSplitStageSolution hf hf hL hL hθ hhs
    (isSplitStageSolution_self_iff.mpr
      (T.toButcherTableau.isStageSolution_stages hf hL hθrk hhrk y₀))).symm

/-- When `T.highMatrix = 0`, `T.splitStages` coincides with `T.toButcherTableau.stages` for
`fPert`. -/
theorem splitStages_eq_stages_of_highMatrix_eq_zero (hzero : T.highMatrix = 0)
    {θrk : ℝ} (hθrk : θrk ∈ Set.Ico (0 : ℝ) 1)
    (hhrk : |h| * T.toButcherTableau.rowSumNorm * Lp ≤ θrk) (y₀ : E) :
    T.splitStages hf hfPert hL hLp hθ hh y₀ =
      T.toButcherTableau.stages hfPert hLp hθrk hhrk y₀ := by
  refine (T.eq_splitStages_of_isSplitStageSolution hf hfPert hL hLp hθ hh ?_).symm
  rw [isSplitStageSolution_iff, splitStageMap_of_highMatrix_eq_zero hzero]
  exact T.toButcherTableau.isStageSolution_stages hfPert hLp hθrk hhrk y₀

/-- The split mixed-precision Runge–Kutta one-step map
`T.toButcherTableau.stageOut f h y₀ (T.splitStages ... y₀)` on a Banach space `E`. -/
noncomputable def splitStep (y₀ : E) : E :=
  T.toButcherTableau.stageOut f h y₀ (T.splitStages hf hfPert hL hLp hθ hh y₀)

/-- Definitional unfolding of `SplitButcherTableau.splitStep`. -/
lemma splitStep_def :
    T.splitStep hf hfPert hL hLp hθ hh =
      fun y₀ ↦ T.toButcherTableau.stageOut f h y₀ (T.splitStages hf hfPert hL hLp hθ hh y₀) :=
  rfl

/-- Evaluation formula for `SplitButcherTableau.splitStep`. -/
@[simp, grind =] lemma splitStep_apply (y₀ : E) :
    T.splitStep hf hfPert hL hLp hθ hh y₀ =
      y₀ + h • ∑ i : Fin s, T.weights i • f (T.splitStages hf hfPert hL hLp hθ hh y₀ i) := rfl

/-- When `fPert = f`, `T.splitStep` coincides with `T.toButcherTableau.rkStep`. -/
theorem splitStep_self {f : E → E} {L θ θrk h : ℝ}
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθrk : θrk ∈ Set.Ico (0 : ℝ) 1)
    (hhs : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * L) ≤ θ)
    (hhrk : |h| * T.toButcherTableau.rowSumNorm * L ≤ θrk) (y₀ : E) :
    T.splitStep hf hf hL hL hθ hhs y₀ = T.toButcherTableau.rkStep hf hL hθrk hhrk y₀ := by
  change T.toButcherTableau.stageOut f h y₀ (T.splitStages hf hf hL hL hθ hhs y₀) =
    T.toButcherTableau.stageOut f h y₀ (T.toButcherTableau.stages hf hL hθrk hhrk y₀)
  rw [T.splitStages_self hf hL hθ hθrk hhs hhrk y₀]

/-- When `T.highMatrix = 0`, `T.splitStep` coincides with `T.toButcherTableau.perturbedStep`. -/
theorem splitStep_eq_perturbedStep_of_highMatrix_eq_zero (hzero : T.highMatrix = 0)
    {θrk : ℝ} (hθrk : θrk ∈ Set.Ico (0 : ℝ) 1)
    (hhrk : |h| * T.toButcherTableau.rowSumNorm * Lp ≤ θrk) (y₀ : E) :
    T.splitStep hf hfPert hL hLp hθ hh y₀ =
      T.toButcherTableau.perturbedStep f hfPert hLp hθrk hhrk y₀ := by
  change T.toButcherTableau.stageOut f h y₀ (T.splitStages hf hfPert hL hLp hθ hh y₀) =
    T.toButcherTableau.stageOut f h y₀ (T.toButcherTableau.stages hfPert hLp hθrk hhrk y₀)
  rw [T.splitStages_eq_stages_of_highMatrix_eq_zero hf hfPert hL hLp hθ hh hzero hθrk hhrk y₀]

end Complete
end SplitContractionSolvability

/-! ### Grant-Type Mixed-Precision Split Perturbation Bounds -/

section SplitPerturbationBounds
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper bound for `stageOut` differences using only stages with nonzero quadrature weights. -/
private lemma norm_stageOut_sub_le_of_forall_weight_ne_zero (T : SplitButcherTableau s)
    {f : E → E} {L B : ℝ} (h : ℝ) (hL : 0 ≤ L)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖) {y₀ : E} {Y Z : Fin s → E}
    (hYZ : ∀ i : Fin s, T.weights i ≠ 0 → ‖Y i - Z i‖ ≤ B) :
    ‖T.toButcherTableau.stageOut f h y₀ Y - T.toButcherTableau.stageOut f h y₀ Z‖ ≤
      |h| * T.toButcherTableau.weightNorm * L * B := by
  have hsub : T.toButcherTableau.stageOut f h y₀ Y - T.toButcherTableau.stageOut f h y₀ Z =
      h • ∑ i : Fin s, T.weights i • (f (Y i) - f (Z i)) := by
    rw [ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply, toButcherTableau_weights,
      add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs]
  calc
    |h| * ‖∑ i : Fin s, T.weights i • (f (Y i) - f (Z i))‖
        ≤ |h| * ∑ i : Fin s, ‖T.weights i • (f (Y i) - f (Z i))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg h)
    _ = |h| * ∑ i : Fin s, |T.weights i| * ‖f (Y i) - f (Z i)‖ := by simp [norm_smul]
    _ ≤ |h| * ∑ i : Fin s, |T.weights i| * (L * B) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (abs_nonneg h)
          by_cases hwi : T.weights i = 0
          · simp [hwi]
          · exact mul_le_mul_of_nonneg_left
              ((hf (Y i) (Z i)).trans (mul_le_mul_of_nonneg_left (hYZ i hwi) hL)) (abs_nonneg _)
    _ = |h| * (T.toButcherTableau.weightNorm * (L * B)) := by
          rw [← Finset.sum_mul, ButcherTableau.weightNorm_def, toButcherTableau_weights]
    _ = |h| * T.toButcherTableau.weightNorm * L * B := by ring

/-- **General split stage perturbation bound** (without smoothness assumptions on `fPert - f`): if
`Y_split` solves the split stage equation and `Y_exact` solves the combined unperturbed stage
equation under `|h| * T.toButcherTableau.rowSumNorm * L ≤ θ < 1`, `L`-Lipschitz `f`, and
`‖fPert y - f y‖ ≤ ε`, then `‖Y_split - Y_exact‖ ≤ (1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε`. -/
theorem norm_isSplitStageSolution_sub_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L θ ε h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) {y₀ : E} {Y_split Y_exact : Fin s → E}
    (hYs : T.IsSplitStageSolution f fPert h y₀ Y_split)
    (hYe : T.toButcherTableau.IsStageSolution f h y₀ Y_exact) :
    ‖Y_split - Y_exact‖ ≤ (1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε := by
  have hcomp : ∀ i : Fin s,
      ‖Y_split i - Y_exact i‖ ≤ |h| * T.lowRowSumNorm * ε + θ * ‖Y_split - Y_exact‖ := fun i ↦ by
    have hsi : Y_split i = y₀ + h • ∑ j : Fin s,
        (T.highMatrix i j • f (Y_split j) + T.lowMatrix i j • fPert (Y_split j)) :=
      (isSplitStageSolution_iff_forall.mp hYs i).symm
    have hei : Y_exact i =
        y₀ + h • ∑ j : Fin s, T.toButcherTableau.matrix i j • f (Y_exact j) :=
      (ButcherTableau.isStageSolution_iff_forall.mp hYe i).symm
    have hdiff : Y_split i - Y_exact i =
        h • ∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Y_split j) - f (Y_exact j)) +
          h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y_split j) - f (Y_split j)) := by
      rw [hsi, hei, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib,
        show (h • ∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Y_split j) - f (Y_exact j)) +
            h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y_split j) - f (Y_split j))) =
          h • ∑ j : Fin s, (T.toButcherTableau.matrix i j • (f (Y_split j) - f (Y_exact j)) +
            T.lowMatrix i j • (fPert (Y_split j) - f (Y_split j))) by
          rw [← smul_add, ← Finset.sum_add_distrib]]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [toButcherTableau_matrix, Matrix.add_apply]
      module
    have hcomb := norm_smul_sum_matrix_smul_le T.toButcherTableau.matrix h
      (fun j ↦ (hf (Y_split j) (Y_exact j)).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Y_split - Y_exact) j) hL)) i
    have hcomb_row : |h| * (∑ j : Fin s, |T.toButcherTableau.matrix i j|) *
          (L * ‖Y_split - Y_exact‖) ≤
        θ * ‖Y_split - Y_exact‖ := by
      have h1 : |h| * (∑ j : Fin s, |T.toButcherTableau.matrix i j|) *
            (L * ‖Y_split - Y_exact‖) ≤
          |h| * T.toButcherTableau.rowSumNorm * L * ‖Y_split - Y_exact‖ := by
        calc
          |h| * (∑ j : Fin s, |T.toButcherTableau.matrix i j|) * (L * ‖Y_split - Y_exact‖)
              = |h| * (∑ j : Fin s, |T.toButcherTableau.matrix i j|) * L *
                  ‖Y_split - Y_exact‖ := by ring
          _ ≤ |h| * T.toButcherTableau.rowSumNorm * L * ‖Y_split - Y_exact‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (T.toButcherTableau.sum_abs_matrix_le_rowSumNorm i)
                  (abs_nonneg h)) hL) (norm_nonneg _)
      exact h1.trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
    have hlow := norm_smul_sum_matrix_smul_le T.lowMatrix h (fun j ↦ hpert (Y_split j)) i
    have hlow_row : |h| * (∑ j : Fin s, |T.lowMatrix i j|) * ε ≤ |h| * T.lowRowSumNorm * ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (T.sum_abs_lowMatrix_le_lowRowSumNorm i) (abs_nonneg h)) hε
    calc
      ‖Y_split i - Y_exact i‖
          ≤ ‖h • ∑ j : Fin s, T.toButcherTableau.matrix i j • (f (Y_split j) - f (Y_exact j))‖ +
              ‖h • ∑ j : Fin s, T.lowMatrix i j • (fPert (Y_split j) - f (Y_split j))‖ :=
            hdiff ▸ norm_add_le _ _
      _ ≤ θ * ‖Y_split - Y_exact‖ + |h| * T.lowRowSumNorm * ε :=
          add_le_add (hcomb.trans hcomb_row) (hlow.trans hlow_row)
      _ = |h| * T.lowRowSumNorm * ε + θ * ‖Y_split - Y_exact‖ := by ring
  have hsup : ‖Y_split - Y_exact‖ ≤ |h| * T.lowRowSumNorm * ε + θ * ‖Y_split - Y_exact‖ :=
    (pi_norm_le_iff_of_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (abs_nonneg h) T.lowRowSumNorm_nonneg) hε)
      (mul_nonneg hθ.1 (norm_nonneg _)))).2 hcomp
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hmul : (1 - θ) * ‖Y_split - Y_exact‖ ≤ |h| * T.lowRowSumNorm * ε := by linarith
  calc
    ‖Y_split - Y_exact‖ ≤ (|h| * T.lowRowSumNorm * ε) / (1 - θ) :=
      (le_div_iff₀ h1θ).mpr (by linarith)
    _ = (1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε := by ring

/-- General `O(ε h^2)` readout perturbation bound for any split stage solution `Y_split` and
combined unperturbed stage solution `Y_exact`. -/
theorem norm_stageOut_isSplitStageSolution_sub_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L θ ε h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) {y₀ : E} {Y_split Y_exact : Fin s → E}
    (hYs : T.IsSplitStageSolution f fPert h y₀ Y_split)
    (hYe : T.toButcherTableau.IsStageSolution f h y₀ Y_exact) :
    ‖T.toButcherTableau.stageOut f h y₀ Y_split -
        T.toButcherTableau.stageOut f h y₀ Y_exact‖ ≤
      (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.lowRowSumNorm * L * ε * h ^ 2 := by
  have hstage := T.norm_isSplitStageSolution_sub_le hL hε hθ hh hf hpert hYs hYe
  have hout := T.norm_stageOut_sub_le_of_forall_weight_ne_zero h hL hf (y₀ := y₀)
    (fun i _ ↦ (norm_le_pi_norm (Y_split - Y_exact) i).trans hstage)
  have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
  refine hout.trans_eq ?_
  calc
    |h| * T.toButcherTableau.weightNorm * L * ((1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε)
        = (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.lowRowSumNorm * L * ε *
            (|h| * |h|) := by ring
    _ = (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.lowRowSumNorm * L * ε * h ^ 2 := by
        rw [hsq]

/-- Under the decoupling condition `∀ i j, T.weights i * T.lowMatrix i j = 0`, every stage `i`
carrying nonzero quadrature weight `T.weights i ≠ 0` enjoys an improved `O(ε h^2)` stage
perturbation bound `(1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * h ^ 2`. -/
theorem norm_isSplitStageSolution_apply_sub_le_of_weight_ne_zero (T : SplitButcherTableau s)
    {f fPert : E → E} {L θ ε h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hdec : ∀ i j : Fin s, T.weights i * T.lowMatrix i j = 0)
    {y₀ : E} {Y_split Y_exact : Fin s → E}
    (hYs : T.IsSplitStageSolution f fPert h y₀ Y_split)
    (hYe : T.toButcherTableau.IsStageSolution f h y₀ Y_exact)
    {i : Fin s} (hi : T.weights i ≠ 0) :
    ‖Y_split i - Y_exact i‖ ≤
      (1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * h ^ 2 := by
  have hlow0 : ∀ j : Fin s, T.lowMatrix i j = 0 :=
    fun j ↦ (mul_eq_zero.mp (hdec i j)).resolve_left hi
  have hsi : Y_split i = y₀ + h • ∑ j : Fin s, T.highMatrix i j • f (Y_split j) := by
    have hraw := (isSplitStageSolution_iff_forall.mp hYs i).symm
    simpa [hlow0] using hraw
  have hei : Y_exact i = y₀ + h • ∑ j : Fin s, T.highMatrix i j • f (Y_exact j) := by
    have hraw := (ButcherTableau.isStageSolution_iff_forall.mp hYe i).symm
    simpa [hlow0] using hraw
  have hdiff : Y_split i - Y_exact i =
      h • ∑ j : Fin s, T.highMatrix i j • (f (Y_split j) - f (Y_exact j)) := by
    rw [hsi, hei, add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_sub]
  have hstage := T.norm_isSplitStageSolution_sub_le hL hε hθ hh hf hpert hYs hYe
  have h1θ : 0 ≤ (1 - θ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hθ.2).le
  have hC : 0 ≤ L * ((1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε) :=
    mul_nonneg hL
      (mul_nonneg (mul_nonneg (mul_nonneg h1θ (abs_nonneg h)) T.lowRowSumNorm_nonneg) hε)
  have hnorm := norm_smul_sum_matrix_smul_le T.highMatrix h
    (fun j ↦ (hf (Y_split j) (Y_exact j)).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (Y_split - Y_exact) j).trans hstage) hL)) i
  have hrow : |h| * (∑ j : Fin s, |T.highMatrix i j|) *
        (L * ((1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε)) ≤
      |h| * T.highRowSumNorm * (L * ((1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (T.sum_abs_highMatrix_le_highRowSumNorm i) (abs_nonneg h)) hC
  have hsq : |h| * |h| = h ^ 2 := by rw [← sq, sq_abs]
  rw [hdiff]
  refine (hnorm.trans hrow).trans_eq ?_
  calc
    |h| * T.highRowSumNorm * (L * ((1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε))
        = (1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * (|h| * |h|) := by ring
    _ = (1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * h ^ 2 := by rw [hsq]

/-- Under the decoupling condition `∀ i j, T.weights i * T.lowMatrix i j = 0`, the stage readout
perturbation scales cubically in `|h|`:
`(1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm * L ^ 2 * ε *
|h| ^ 3`. -/
theorem norm_stageOut_isSplitStageSolution_sub_le_order_three (T : SplitButcherTableau s)
    {f fPert : E → E} {L θ ε h : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hθ : θ ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hdec : ∀ i j : Fin s, T.weights i * T.lowMatrix i j = 0)
    {y₀ : E} {Y_split Y_exact : Fin s → E}
    (hYs : T.IsSplitStageSolution f fPert h y₀ Y_split)
    (hYe : T.toButcherTableau.IsStageSolution f h y₀ Y_exact) :
    ‖T.toButcherTableau.stageOut f h y₀ Y_split -
        T.toButcherTableau.stageOut f h y₀ Y_exact‖ ≤
      (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm *
        L ^ 2 * ε * |h| ^ 3 := by
  have hout := T.norm_stageOut_sub_le_of_forall_weight_ne_zero h hL hf (y₀ := y₀)
    (fun i hi ↦ T.norm_isSplitStageSolution_apply_sub_le_of_weight_ne_zero
      hL hε hθ hh hf hpert hdec hYs hYe hi)
  have hcube : |h| * h ^ 2 = |h| ^ 3 := by rw [← sq_abs]; ring
  refine hout.trans_eq ?_
  calc
    |h| * T.toButcherTableau.weightNorm * L *
          ((1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * h ^ 2)
        = (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm *
            L ^ 2 * ε * (|h| * h ^ 2) := by ring
    _ = (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm *
          L ^ 2 * ε * |h| ^ 3 := by rw [hcube]

section Complete
variable [CompleteSpace E]

/-- Stage perturbation bound for Banach contraction solutions `T.splitStages` against
`T.toButcherTableau.stages`: `‖Y_split - Y_exact‖ ≤ (1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε`. -/
theorem norm_splitStages_sub_stages_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖T.splitStages hf hfPert hL hLp hθp hhp y₀ -
        T.toButcherTableau.stages hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * |h| * T.lowRowSumNorm * ε :=
  T.norm_isSplitStageSolution_sub_le hL hε hθ hh hf hpert
    (T.isSplitStageSolution_splitStages hf hfPert hL hLp hθp hhp y₀)
    (T.toButcherTableau.isStageSolution_stages hf hL hθ hh y₀)

/-- General Grant-type `O(ε h^2)` split Runge–Kutta one-step perturbation bound on a Banach
space `E`, scaling as `(1 - θ)⁻¹ * ‖b‖₁ * ‖A^{(ε)}‖_∞ * L * ε * h ^ 2` with no smoothness
assumptions on `fPert - f`. -/
theorem norm_splitStep_sub_rkStep_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ -
        T.toButcherTableau.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.lowRowSumNorm * L * ε * h ^ 2 :=
  T.norm_stageOut_isSplitStageSolution_sub_le hL hε hθ hh hf hpert
    (T.isSplitStageSolution_splitStages hf hfPert hL hLp hθp hhp y₀)
    (T.toButcherTableau.isStageSolution_stages hf hL hθ hh y₀)

/-- Combined Grant-type local truncation error bound for general contracting split Runge–Kutta
schemes: `O(|h|^{p+1}) + O(ε h^2)`. -/
theorem norm_splitStep_local_error_le (T : SplitButcherTableau s) {f fPert : E → E}
    {φ : ℝ → E → E} {L Lp θ θp ε h C_rk : ℝ} {p : ℕ}
    (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E)
    (hlte : ‖T.toButcherTableau.rkStep hf hL hθ hh y₀ - φ h y₀‖ ≤ C_rk * |h| ^ (p + 1)) :
    ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ - φ h y₀‖ ≤
      C_rk * |h| ^ (p + 1) +
        (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.lowRowSumNorm * L * ε * h ^ 2 := by
  have htri : ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ - φ h y₀‖ ≤
      ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ -
          T.toButcherTableau.rkStep hf hL hθ hh y₀‖ +
        ‖T.toButcherTableau.rkStep hf hL hθ hh y₀ - φ h y₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [T.norm_splitStep_sub_rkStep_le hL hLp hε hθ hθp hh hhp hf hfPert hpert y₀]

/-- Stagewise `O(ε h^2)` bound on `T.splitStages` at every stage `i` carrying nonzero weight
`T.weights i ≠ 0` under the decoupling condition `∀ i j, T.weights i * T.lowMatrix i j = 0`. -/
theorem norm_splitStages_apply_sub_le_of_weight_ne_zero (T : SplitButcherTableau s)
    {f fPert : E → E} {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hdec : ∀ i j : Fin s, T.weights i * T.lowMatrix i j = 0)
    (y₀ : E) {i : Fin s} (hi : T.weights i ≠ 0) :
    ‖T.splitStages hf hfPert hL hLp hθp hhp y₀ i -
        T.toButcherTableau.stages hf hL hθ hh y₀ i‖ ≤
      (1 - θ)⁻¹ * T.highRowSumNorm * T.lowRowSumNorm * L * ε * h ^ 2 :=
  T.norm_isSplitStageSolution_apply_sub_le_of_weight_ne_zero hL hε hθ hh hf hpert hdec
    (T.isSplitStageSolution_splitStages hf hfPert hL hLp hθp hhp y₀)
    (T.toButcherTableau.isStageSolution_stages hf hL hθ hh y₀) hi

/-- **Decoupled cubic split perturbation bound**: when `∀ i j, T.weights i * T.lowMatrix i j = 0`,
the split Runge–Kutta one-step perturbation improves from `O(ε h^2)` to `O(ε |h|^3)`:
`(1 - θ)⁻¹ * ‖b‖₁ * ‖A^{(h)}‖_∞ * ‖A^{(ε)}‖_∞ * L^2 * ε * |h|^3`, without assuming
differentiability of `fPert - f`. -/
theorem norm_splitStep_sub_rkStep_order_three_le (T : SplitButcherTableau s) {f fPert : E → E}
    {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hdec : ∀ i j : Fin s, T.weights i * T.lowMatrix i j = 0) (y₀ : E) :
    ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ -
        T.toButcherTableau.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm *
        L ^ 2 * ε * |h| ^ 3 :=
  T.norm_stageOut_isSplitStageSolution_sub_le_order_three hL hε hθ hh hf hpert hdec
    (T.isSplitStageSolution_splitStages hf hfPert hL hLp hθp hhp y₀)
    (T.toButcherTableau.isStageSolution_stages hf hL hθ hh y₀)

/-- Combined Grant-type local truncation error bound for decoupled split Runge–Kutta schemes:
`O(|h|^{p+1}) + O(ε |h|^3)` when `∀ i j, T.weights i * T.lowMatrix i j = 0`. -/
theorem norm_splitStep_local_error_order_three_le (T : SplitButcherTableau s) {f fPert : E → E}
    {φ : ℝ → E → E} {L Lp θ θp ε h C_rk : ℝ} {p : ℕ}
    (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * T.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (T.highRowSumNorm * L + T.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε)
    (hdec : ∀ i j : Fin s, T.weights i * T.lowMatrix i j = 0) (y₀ : E)
    (hlte : ‖T.toButcherTableau.rkStep hf hL hθ hh y₀ - φ h y₀‖ ≤ C_rk * |h| ^ (p + 1)) :
    ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ - φ h y₀‖ ≤
      C_rk * |h| ^ (p + 1) +
        (1 - θ)⁻¹ * T.toButcherTableau.weightNorm * T.highRowSumNorm * T.lowRowSumNorm *
          L ^ 2 * ε * |h| ^ 3 := by
  have htri : ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ - φ h y₀‖ ≤
      ‖T.splitStep hf hfPert hL hLp hθp hhp y₀ -
          T.toButcherTableau.rkStep hf hL hθ hh y₀‖ +
        ‖T.toButcherTableau.rkStep hf hL hθ hh y₀ - φ h y₀‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith [T.norm_splitStep_sub_rkStep_order_three_le hL hLp hε hθ hθp hh hhp hf hfPert hpert
    hdec y₀]

end Complete
end SplitPerturbationBounds

end SplitButcherTableau

/-! ### Concrete `Fin 2` Decoupled and Coupled Witnesses -/

section ConcreteWitnesses

private lemma fin2_coe_sup_rowSum_eq (M : Matrix (Fin 2) (Fin 2) ℝ) {c : ℝ}
    (h0 : |M 0 0| + |M 0 1| ≤ c) (h1 : |M 1 0| + |M 1 1| ≤ c)
    (hex : |M 0 0| + |M 0 1| = c ∨ |M 1 0| + |M 1 1| = c) :
    (↑(Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) : ℝ) = c := by
  have hrow : ∀ i : Fin 2, ((∑ j : Fin 2, ‖M i j‖₊ : NNReal) : ℝ) = |M i 0| + |M i 1| := by
    intro i
    simp [coe_nnNorm, Real.norm_eq_abs, Fin.sum_univ_two]
  have hc0 : 0 ≤ c := by
    rcases hex with h | h <;>
      linarith [abs_nonneg (M 0 0), abs_nonneg (M 0 1), abs_nonneg (M 1 0), abs_nonneg (M 1 1)]
  have hle : (↑(Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) : ℝ) ≤ c := by
    have hnn : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) ≤ Real.toNNReal c := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, hrow i, Real.coe_toNNReal c hc0]
      fin_cases i
      · exact h0
      · exact h1
    exact (NNReal.coe_le_coe.mpr hnn).trans_eq (Real.coe_toNNReal c hc0)
  have hge : c ≤ (↑(Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) : ℝ) := by
    rcases hex with h | h
    · exact h ▸ (hrow 0).symm ▸ NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (0 : Fin 2)))
    · exact h ▸ (hrow 1).symm ▸ NNReal.coe_le_coe.mpr
        (Finset.le_sup (f := fun i : Fin 2 ↦ ∑ j : Fin 2, ‖M i j‖₊) (Finset.mem_univ (1 : Fin 2)))
  exact le_antisymm hle hge

/-- The canonical 2-stage decoupled mixed-precision implicit midpoint tableau with one
high-precision explicit correction step: `A^{(h)} = [[0, 0], [1/2, 0]]`,
`A^{(ε)} = [[1/2, 0], [0, 0]]`, `b = [0, 1]`, and `c = [1/2, 1/2]`. -/
noncomputable def decoupledMidpointSplitTableau : SplitButcherTableau 2 where
  highMatrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | _, _ => 0
  lowMatrix := Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 / 2 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 0 | _ => 1
  nodes := fun _ ↦ 1 / 2

/-- Definitional unfolding of `decoupledMidpointSplitTableau`. -/
lemma decoupledMidpointSplitTableau_def :
    decoupledMidpointSplitTableau =
      ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 2 | _, _ => 0,
       Matrix.of fun i j ↦ match i.val, j.val with | 0, 0 => 1 / 2 | _, _ => 0,
       fun i ↦ match i.val with | 0 => 0 | _ => 1, fun _ ↦ 1 / 2⟩ := rfl

@[simp, grind =] lemma decoupledMidpointSplitTableau_highMatrix_apply (i j : Fin 2) :
    decoupledMidpointSplitTableau.highMatrix i j =
      match i.val, j.val with | 1, 0 => 1 / 2 | _, _ => 0 := rfl

@[simp, grind =] lemma decoupledMidpointSplitTableau_lowMatrix_apply (i j : Fin 2) :
    decoupledMidpointSplitTableau.lowMatrix i j =
      match i.val, j.val with | 0, 0 => 1 / 2 | _, _ => 0 := rfl

@[simp, grind =] lemma decoupledMidpointSplitTableau_weights_apply (i : Fin 2) :
    decoupledMidpointSplitTableau.weights i = match i.val with | 0 => 0 | _ => 1 := rfl

@[simp, grind =] lemma decoupledMidpointSplitTableau_nodes_apply (i : Fin 2) :
    decoupledMidpointSplitTableau.nodes i = 1 / 2 := rfl

/-- The high-precision row-sum norm of `decoupledMidpointSplitTableau` equals `1 / 2`. -/
@[simp, grind =] lemma decoupledMidpointSplitTableau_highRowSumNorm :
    decoupledMidpointSplitTableau.highRowSumNorm = 1 / 2 := by
  rw [SplitButcherTableau.highRowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq decoupledMidpointSplitTableau.highMatrix
    (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- The low-precision row-sum norm of `decoupledMidpointSplitTableau` equals `1 / 2`. -/
@[simp, grind =] lemma decoupledMidpointSplitTableau_lowRowSumNorm :
    decoupledMidpointSplitTableau.lowRowSumNorm = 1 / 2 := by
  rw [SplitButcherTableau.lowRowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq decoupledMidpointSplitTableau.lowMatrix
    (by norm_num) (by norm_num) (Or.inl (by norm_num))

/-- The combined row-sum norm of `decoupledMidpointSplitTableau.toButcherTableau` equals
`1 / 2`. -/
@[simp, grind =] lemma decoupledMidpointSplitTableau_toButcherTableau_rowSumNorm :
    decoupledMidpointSplitTableau.toButcherTableau.rowSumNorm = 1 / 2 := by
  rw [ButcherTableau.rowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq decoupledMidpointSplitTableau.toButcherTableau.matrix
    (by simp) (by simp) (Or.inl (by simp))

/-- The weight norm of `decoupledMidpointSplitTableau.toButcherTableau` equals `1`. -/
@[simp, grind =] lemma decoupledMidpointSplitTableau_toButcherTableau_weightNorm :
    decoupledMidpointSplitTableau.toButcherTableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def]
  simp

/-- The combined Butcher tableau of `decoupledMidpointSplitTableau` is node-consistent. -/
theorem decoupledMidpointSplitTableau_toButcherTableau_isNodeConsistent :
    decoupledMidpointSplitTableau.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The combined Butcher tableau of `decoupledMidpointSplitTableau` is diagonally implicit. -/
theorem decoupledMidpointSplitTableau_toButcherTableau_isDiagonallyImplicit :
    decoupledMidpointSplitTableau.toButcherTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The combined Butcher tableau of `decoupledMidpointSplitTableau` satisfies order 2. -/
theorem decoupledMidpointSplitTableau_toButcherTableau_isOrderTwo :
    decoupledMidpointSplitTableau.toButcherTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp [Fin.sum_univ_two]

/-- `decoupledMidpointSplitTableau` satisfies the decoupling condition
`∀ i j : Fin 2, weights i * lowMatrix i j = 0`. -/
theorem decoupledMidpointSplitTableau_decoupled :
    ∀ i j : Fin 2,
      decoupledMidpointSplitTableau.weights i *
        decoupledMidpointSplitTableau.lowMatrix i j = 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- Specialization of the decoupled cubic perturbation bound to
`decoupledMidpointSplitTableau`. -/
theorem norm_decoupledMidpointSplitTableau_splitStep_sub_rkStep_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f fPert : E → E} {L Lp θ θp ε h : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hh : |h| * decoupledMidpointSplitTableau.toButcherTableau.rowSumNorm * L ≤ θ)
    (hhp : |h| * (decoupledMidpointSplitTableau.highRowSumNorm * L +
      decoupledMidpointSplitTableau.lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (y₀ : E) :
    ‖decoupledMidpointSplitTableau.splitStep hf hfPert hL hLp hθp hhp y₀ -
        decoupledMidpointSplitTableau.toButcherTableau.rkStep hf hL hθ hh y₀‖ ≤
      (1 - θ)⁻¹ / 4 * L ^ 2 * ε * |h| ^ 3 := by
  have hbound := decoupledMidpointSplitTableau.norm_splitStep_sub_rkStep_order_three_le
    hL hLp hε hθ hθp hh hhp hf hfPert hpert decoupledMidpointSplitTableau_decoupled y₀
  simp only [decoupledMidpointSplitTableau_toButcherTableau_weightNorm,
    decoupledMidpointSplitTableau_highRowSumNorm,
    decoupledMidpointSplitTableau_lowRowSumNorm] at hbound
  exact hbound.trans_eq (by ring)

/-- Concrete Banach-space witness for `decoupledMidpointSplitTableau` showing both the exact
cubic perturbation vector `(h ^ 3 / (4 * (1 - h / 2))) • v` and the sharp cubic bound
`(1 / 3) * ε * |h| ^ 3` for `h ∈ (0, 1 / 2]`. -/
theorem decoupledMidpointSplitTableau_splitStep_sub_rkStep_cubic_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (f fPert : E → E) (v y₀ : E)
      (hf : ∀ u w : E, ‖f u - f w‖ ≤ 1 * ‖u - w‖)
      (hfPert : ∀ u w : E, ‖fPert u - fPert w‖ ≤ 1 * ‖u - w‖),
      (∀ y : E, ‖fPert y - f y‖ ≤ ε) ∧
      ‖v‖ = ε ∧
      ∀ (h : ℝ), h ∈ Set.Ioc (0 : ℝ) (1 / 2) →
        |h| * decoupledMidpointSplitTableau.toButcherTableau.rowSumNorm * 1 ≤ 1 / 4 ∧
        |h| * (decoupledMidpointSplitTableau.highRowSumNorm * 1 +
          decoupledMidpointSplitTableau.lowRowSumNorm * 1) ≤ 1 / 2 ∧
        ∀ (hθ : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
          (hθp : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
          (hh : |h| * decoupledMidpointSplitTableau.toButcherTableau.rowSumNorm * 1 ≤ 1 / 4)
          (hhp : |h| * (decoupledMidpointSplitTableau.highRowSumNorm * 1 +
            decoupledMidpointSplitTableau.lowRowSumNorm * 1) ≤ 1 / 2),
          ‖decoupledMidpointSplitTableau.splitStep hf hfPert zero_le_one zero_le_one hθp hhp y₀ -
              decoupledMidpointSplitTableau.toButcherTableau.rkStep hf zero_le_one hθ hh y₀‖ ≤
            (1 / 3 : ℝ) * ε * |h| ^ 3 ∧
          decoupledMidpointSplitTableau.splitStep hf hfPert zero_le_one zero_le_one hθp hhp y₀ -
              decoupledMidpointSplitTableau.toButcherTableau.rkStep hf zero_le_one hθ hh y₀ =
            (h ^ 3 / (4 * (1 - h / 2))) • v := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (ε / ‖u‖) • u
  have hv_norm : ‖v‖ = ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hε, abs_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  have hf_lip : ∀ a b : E, ‖id a - id b‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by simp
  have hfp_lip : ∀ a b : E, ‖(a + v) - (b + v)‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by simp
  refine ⟨id, fun y ↦ y + v, v, 0, hf_lip, hfp_lip, fun y ↦ by simp [hv_norm], hv_norm,
    fun h hh_mem ↦ ?_⟩
  refine ⟨?_, ?_, fun hθ hθp hh hhp ↦ ?_⟩
  · rw [abs_of_pos hh_mem.1, decoupledMidpointSplitTableau_toButcherTableau_rowSumNorm]
    linarith [hh_mem.2]
  · rw [abs_of_pos hh_mem.1, decoupledMidpointSplitTableau_highRowSumNorm,
      decoupledMidpointSplitTableau_lowRowSumNorm]
    linarith [hh_mem.2]
  have hbound := norm_decoupledMidpointSplitTableau_splitStep_sub_rkStep_le
    zero_le_one zero_le_one hε hθ hθp hh hhp hf_lip hfp_lip (fun y ↦ by simp [hv_norm]) 0
  have h12 : 1 - h / 2 ≠ 0 := by linarith [hh_mem.2]
  have h2h : 2 - h ≠ 0 := by linarith [hh_mem.2]
  let Ys : Fin 2 → E := fun i ↦ match i.val with
    | 0 => ((h / 2) / (1 - h / 2)) • v
    | _ => (h / 2) • (((h / 2) / (1 - h / 2)) • v)
  have hYs_sol : decoupledMidpointSplitTableau.IsSplitStageSolution id (fun y ↦ y + v) h 0 Ys := by
    rw [SplitButcherTableau.isSplitStageSolution_iff_forall]
    intro i
    fin_cases i
    · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.sum_univ_two,
        decoupledMidpointSplitTableau_highMatrix_apply,
        decoupledMidpointSplitTableau_lowMatrix_apply,
        id_eq, zero_mul, zero_smul, zero_add, add_zero, smul_add, smul_smul, Ys]
      rw [← add_smul]
      congr 1
      field_simp [h2h]
      ring
    · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.sum_univ_two,
        decoupledMidpointSplitTableau_highMatrix_apply,
        decoupledMidpointSplitTableau_lowMatrix_apply,
        id_eq, zero_mul, zero_smul, zero_add, add_zero, smul_add, smul_smul, Ys]
      congr 1
      ring
  let Ye : Fin 2 → E := fun _ ↦ 0
  have hYe_sol : decoupledMidpointSplitTableau.toButcherTableau.IsStageSolution id h 0 Ye := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    fin_cases i <;> simp [Ye]
  have hYs_eq := decoupledMidpointSplitTableau.eq_splitStages_of_isSplitStageSolution
    hf_lip hfp_lip zero_le_one zero_le_one hθp hhp hYs_sol
  have hYe_eq := decoupledMidpointSplitTableau.toButcherTableau.eq_stages_of_isStageSolution
    hf_lip zero_le_one hθ hh hYe_sol
  have hdiff_eq :
      decoupledMidpointSplitTableau.splitStep hf_lip hfp_lip zero_le_one zero_le_one hθp hhp 0 -
          decoupledMidpointSplitTableau.toButcherTableau.rkStep hf_lip zero_le_one hθ hh 0 =
        (h ^ 3 / (4 * (1 - h / 2))) • v := by
    rw [SplitButcherTableau.splitStep_def, ButcherTableau.rkStep_def]
    dsimp only
    rw [← hYs_eq, ← hYe_eq, ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply]
    simp only [SplitButcherTableau.toButcherTableau_weights, Fin.sum_univ_two, Fin.isValue,
      Fin.val_zero, Fin.val_one, decoupledMidpointSplitTableau_weights_apply, id_eq, zero_mul,
      one_mul, zero_smul, zero_add, smul_zero, sub_zero, Ys, Ye, smul_smul]
    congr 1
    field_simp
    ring
  exact ⟨hbound.trans_eq (by norm_num), hdiff_eq⟩

/-- A coupled 2-stage split explicit midpoint Butcher tableau violating the decoupling condition:
`A^{(h)} = [[0, 0], [1/4, 0]]`, `A^{(ε)} = [[0, 0], [1/4, 0]]`, `b = [0, 1]`, `c = [0, 1/2]`. -/
noncomputable def coupledMidpointSplitTableau : SplitButcherTableau 2 where
  highMatrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0
  lowMatrix := Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0
  weights := fun i ↦ match i.val with | 0 => 0 | _ => 1
  nodes := fun i ↦ match i.val with | 0 => 0 | _ => 1 / 2

/-- Definitional unfolding of `coupledMidpointSplitTableau`. -/
lemma coupledMidpointSplitTableau_def :
    coupledMidpointSplitTableau =
      ⟨Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0,
       Matrix.of fun i j ↦ match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0,
       fun i ↦ match i.val with | 0 => 0 | _ => 1,
       fun i ↦ match i.val with | 0 => 0 | _ => 1 / 2⟩ := rfl

@[simp, grind =] lemma coupledMidpointSplitTableau_highMatrix_apply (i j : Fin 2) :
    coupledMidpointSplitTableau.highMatrix i j =
      match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0 := rfl

@[simp, grind =] lemma coupledMidpointSplitTableau_lowMatrix_apply (i j : Fin 2) :
    coupledMidpointSplitTableau.lowMatrix i j =
      match i.val, j.val with | 1, 0 => 1 / 4 | _, _ => 0 := rfl

@[simp, grind =] lemma coupledMidpointSplitTableau_weights_apply (i : Fin 2) :
    coupledMidpointSplitTableau.weights i = match i.val with | 0 => 0 | _ => 1 := rfl

@[simp, grind =] lemma coupledMidpointSplitTableau_nodes_apply (i : Fin 2) :
    coupledMidpointSplitTableau.nodes i = match i.val with | 0 => 0 | _ => 1 / 2 := rfl

/-- The high-precision row-sum norm of `coupledMidpointSplitTableau` equals `1 / 4`. -/
@[simp, grind =] lemma coupledMidpointSplitTableau_highRowSumNorm :
    coupledMidpointSplitTableau.highRowSumNorm = 1 / 4 := by
  rw [SplitButcherTableau.highRowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq coupledMidpointSplitTableau.highMatrix
    (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- The low-precision row-sum norm of `coupledMidpointSplitTableau` equals `1 / 4`. -/
@[simp, grind =] lemma coupledMidpointSplitTableau_lowRowSumNorm :
    coupledMidpointSplitTableau.lowRowSumNorm = 1 / 4 := by
  rw [SplitButcherTableau.lowRowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq coupledMidpointSplitTableau.lowMatrix
    (by norm_num) (by norm_num) (Or.inr (by norm_num))

/-- The combined row-sum norm of `coupledMidpointSplitTableau.toButcherTableau` equals `1 / 2`. -/
@[simp, grind =] lemma coupledMidpointSplitTableau_toButcherTableau_rowSumNorm :
    coupledMidpointSplitTableau.toButcherTableau.rowSumNorm = 1 / 2 := by
  rw [ButcherTableau.rowSumNorm_def]
  exact fin2_coe_sup_rowSum_eq coupledMidpointSplitTableau.toButcherTableau.matrix
    (by simp) (by simp; norm_num) (Or.inr (by simp; norm_num))

/-- The weight norm of `coupledMidpointSplitTableau.toButcherTableau` equals `1`. -/
@[simp, grind =] lemma coupledMidpointSplitTableau_toButcherTableau_weightNorm :
    coupledMidpointSplitTableau.toButcherTableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def]
  simp

/-- The combined Butcher tableau of `coupledMidpointSplitTableau` is node-consistent. -/
theorem coupledMidpointSplitTableau_toButcherTableau_isNodeConsistent :
    coupledMidpointSplitTableau.toButcherTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i
  fin_cases i
  · simp
  · simp; norm_num

/-- The combined Butcher tableau of `coupledMidpointSplitTableau` is explicit. -/
theorem coupledMidpointSplitTableau_toButcherTableau_isExplicit :
    coupledMidpointSplitTableau.toButcherTableau.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- The combined Butcher tableau of `coupledMidpointSplitTableau` satisfies order 2. -/
theorem coupledMidpointSplitTableau_toButcherTableau_isOrderTwo :
    coupledMidpointSplitTableau.toButcherTableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  simp [Fin.sum_univ_two]

/-- `coupledMidpointSplitTableau` violates the decoupling condition `weights i * lowMatrix i j = 0`
at `(i, j) = (1, 0)`. -/
theorem not_coupledMidpointSplitTableau_decoupled :
    ¬ ∀ i j : Fin 2,
      coupledMidpointSplitTableau.weights i * coupledMidpointSplitTableau.lowMatrix i j = 0 := by
  intro h
  have h10 := h 1 0
  norm_num at h10

/-- **Negative quadratic scaling witness**: for `coupledMidpointSplitTableau` on any nontrivial
real Banach space `E` and any `ε ≥ 0`, there exist `1`-Lipschitz `f, fPert : E → E` with
`‖fPert y - f y‖ ≤ ε` and `y₀ : E` such that on `h ∈ (0, 1]`, the split step error satisfies
`‖splitStep - rkStep‖ ≥ (1 / 4) * ε * h ^ 2`. -/
theorem exists_coupledMidpointSplitTableau_quadratic_lower_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ (f fPert : E → E) (y₀ : E)
      (hf : ∀ u w : E, ‖f u - f w‖ ≤ 1 * ‖u - w‖)
      (hfPert : ∀ u w : E, ‖fPert u - fPert w‖ ≤ 1 * ‖u - w‖),
      (∀ y : E, ‖fPert y - f y‖ ≤ ε) ∧
      ∀ (h : ℝ), h ∈ Set.Ioc (0 : ℝ) 1 →
        |h| * coupledMidpointSplitTableau.toButcherTableau.rowSumNorm * 1 ≤ 1 / 2 ∧
        |h| * (coupledMidpointSplitTableau.highRowSumNorm * 1 +
          coupledMidpointSplitTableau.lowRowSumNorm * 1) ≤ 1 / 2 ∧
        ∀ (hθ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
          (hh : |h| * coupledMidpointSplitTableau.toButcherTableau.rowSumNorm * 1 ≤ 1 / 2)
          (hhp : |h| * (coupledMidpointSplitTableau.highRowSumNorm * 1 +
            coupledMidpointSplitTableau.lowRowSumNorm * 1) ≤ 1 / 2),
          (1 / 4 : ℝ) * ε * h ^ 2 ≤
            ‖coupledMidpointSplitTableau.splitStep hf hfPert zero_le_one zero_le_one hθ hhp y₀ -
              coupledMidpointSplitTableau.toButcherTableau.rkStep
                hf zero_le_one hθ hh y₀‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  let v : E := (ε / ‖u‖) • u
  have hv_norm : ‖v‖ = ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg hε, abs_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  have hf_lip : ∀ a b : E, ‖id a - id b‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by simp
  have hfp_lip : ∀ a b : E, ‖(a + v) - (b + v)‖ ≤ 1 * ‖a - b‖ := fun a b ↦ by simp
  refine ⟨id, fun y ↦ y + v, 0, hf_lip, hfp_lip, fun y ↦ by simp [hv_norm],
    fun h hh_mem ↦ ?_⟩
  refine ⟨?_, ?_, fun hθ hh hhp ↦ ?_⟩
  · rw [abs_of_pos hh_mem.1, coupledMidpointSplitTableau_toButcherTableau_rowSumNorm]
    linarith [hh_mem.2]
  · rw [abs_of_pos hh_mem.1, coupledMidpointSplitTableau_highRowSumNorm,
      coupledMidpointSplitTableau_lowRowSumNorm]
    linarith [hh_mem.2]
  let Ys : Fin 2 → E := fun i ↦ match i.val with | 0 => 0 | _ => (h / 4) • v
  have hYs_sol : coupledMidpointSplitTableau.IsSplitStageSolution id (fun y ↦ y + v) h 0 Ys := by
    rw [SplitButcherTableau.isSplitStageSolution_iff_forall]
    intro i
    fin_cases i
    · simp [Ys]
    · simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.sum_univ_two,
        coupledMidpointSplitTableau_highMatrix_apply, coupledMidpointSplitTableau_lowMatrix_apply,
        id_eq, zero_mul, zero_add, zero_smul, add_zero, smul_zero, smul_smul, Ys]
      congr 1
      ring
  let Ye : Fin 2 → E := fun _ ↦ 0
  have hYe_sol : coupledMidpointSplitTableau.toButcherTableau.IsStageSolution id h 0 Ye := by
    rw [ButcherTableau.isStageSolution_iff_forall]
    intro i
    fin_cases i <;> simp [Ye]
  have hYs_eq := coupledMidpointSplitTableau.eq_splitStages_of_isSplitStageSolution
    hf_lip hfp_lip zero_le_one zero_le_one hθ hhp hYs_sol
  have hYe_eq := coupledMidpointSplitTableau.toButcherTableau.eq_stages_of_isStageSolution
    hf_lip zero_le_one hθ hh hYe_sol
  rw [SplitButcherTableau.splitStep_def, ButcherTableau.rkStep_def]
  dsimp only
  rw [← hYs_eq, ← hYe_eq, ButcherTableau.stageOut_apply, ButcherTableau.stageOut_apply]
  simp only [SplitButcherTableau.toButcherTableau_weights, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, coupledMidpointSplitTableau_weights_apply, id_eq,
    one_mul, zero_add, smul_zero, sub_zero, Ys, Ye, smul_smul, norm_smul,
    Real.norm_eq_abs, hv_norm]
  rw [show h * (h / 4) = h ^ 2 / 4 by ring, abs_div, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- Combined `Fin 2` decoupling separation witness: `decoupledMidpointSplitTableau` satisfies
the decoupling criterion (hence its perturbation is `O(ε |h|^3)`), whereas
`coupledMidpointSplitTableau` violates decoupling and exhibits a strictly quadratic
`≥ (1 / 4) * ε * h ^ 2` perturbation lower bound on `h ∈ (0, 1]`. -/
theorem exists_splitStep_decoupled_vs_coupled_witness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ T : SplitButcherTableau 2,
      T.toButcherTableau.IsOrderTwo ∧
      (∀ i j : Fin 2, T.weights i * T.lowMatrix i j = 0)) ∧
    (∃ T : SplitButcherTableau 2,
      T.toButcherTableau.IsOrderTwo ∧
      ¬ (∀ i j : Fin 2, T.weights i * T.lowMatrix i j = 0) ∧
      ∃ (f fPert : E → E) (y₀ : E)
        (hf : ∀ u w : E, ‖f u - f w‖ ≤ 1 * ‖u - w‖)
        (hfPert : ∀ u w : E, ‖fPert u - fPert w‖ ≤ 1 * ‖u - w‖),
        (∀ y : E, ‖fPert y - f y‖ ≤ ε) ∧
        ∀ (h : ℝ), h ∈ Set.Ioc (0 : ℝ) 1 →
          |h| * T.toButcherTableau.rowSumNorm * 1 ≤ 1 / 2 ∧
          |h| * (T.highRowSumNorm * 1 + T.lowRowSumNorm * 1) ≤ 1 / 2 ∧
          ∀ (hθ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
            (hh : |h| * T.toButcherTableau.rowSumNorm * 1 ≤ 1 / 2)
            (hhp : |h| * (T.highRowSumNorm * 1 + T.lowRowSumNorm * 1) ≤ 1 / 2),
            (1 / 4 : ℝ) * ε * h ^ 2 ≤
              ‖T.splitStep hf hfPert zero_le_one zero_le_one hθ hhp y₀ -
                T.toButcherTableau.rkStep hf zero_le_one hθ hh y₀‖) :=
  ⟨⟨decoupledMidpointSplitTableau, decoupledMidpointSplitTableau_toButcherTableau_isOrderTwo,
    decoupledMidpointSplitTableau_decoupled⟩,
    ⟨coupledMidpointSplitTableau, coupledMidpointSplitTableau_toButcherTableau_isOrderTwo,
      not_coupledMidpointSplitTableau_decoupled,
      exists_coupledMidpointSplitTableau_quadratic_lower_bound hε⟩⟩

end ConcreteWitnesses
